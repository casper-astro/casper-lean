import CasperLean.Blocks.VaccAsyncConfig
import CasperLean.Blocks.VaccAsyncSource

/-! Evaluated callback arguments. Numeric scalars carry their original class.
Other leaves carry a canonical isequaln payload and size. Nested cell keys use
a preorder sequence with a shape at each cell and a typed code at each leaf.
Expression evaluation and MATLAB serialization are external inputs. -/
namespace Casper.VaccAsync

inductive KeyToken where
  | cell (shape : List Nat)
  | leaf (className : String) (shape : List Nat) (payload : String)
  deriving DecidableEq

mutual
inductive Value where
  | number (className : String) (integer : Int)
  | logical (bit : Bool)
  | text (value : String)
  | nan
  | cell (shape : List Nat) (pairs : Pairs)
  | other (empty : Bool) (tokens : List KeyToken)
  deriving DecidableEq

inductive Pairs where
  | nil
  | cons (key : String) (value : Value) (rest : Pairs)
  deriving DecidableEq
end

abbrev Args := List (String × Value)

def dbl (n : Int) : Value := .number "double" n

def asInteger : Value → Option Int
  | .number _ n => some n
  | .logical b => some (if b then 1 else 0)
  | _ => none

def isEmptyValue : Value → Bool
  | .text s => s.isEmpty
  | .other empty _ => empty
  | .cell _ .nil => true
  | _ => false

def lookupArg (a : Args) (name : String) : Value :=
  ((a.find? (fun p => p.1 == name)).map Prod.snd).getD .nan

theorem lookup_first (k : String) (v : Value) (tail : Args) :
    lookupArg ((k,v) :: tail) k = v ∧ lookupArg [] k = .nan := by
  simp [lookupArg]

theorem lookup_names_only (k name : String) (v : Value) (tail : Args) (h : k ≠ name) :
    lookupArg ((k,v) :: tail) name = lookupArg tail name := by
  simp [lookupArg, h]

/-- Cell contents are stored in MATLAB expansion order. Dimensions remain
part of the snapshot identity even when lookup yields the same answer. -/
def asPairs (a : Args) : Pairs :=
  a.foldr (fun p tail => .cons p.1 p.2 tail) .nil

def defaultsCell (a : Args) : Value :=
  .cell (if a.isEmpty then [0,0] else [1,2 * a.length]) (asPairs a)

def firstPair (name : String) : Pairs → Option Value
  | .nil => none
  | .cons key v rest => if key = name then some v else firstPair name rest

/-- Enter only the first defaults cell, and only after a direct miss.
A missing name yields NaN. None denotes an invalid noncell fallback. -/
def searchDefaults (name : String) : Pairs → Option Value
  | .nil => some .nan
  | .cons key v rest =>
    if key = "defaults" then
      match v with
      | .cell _ nested =>
        match firstPair name nested with
        | some value => some value
        | none => searchDefaults name nested
      | _ => none
    else searchDefaults name rest

def getVar (a : Args) (name : String) : Option Value :=
  match firstPair name (asPairs a) with
  | some value => some value
  | none => searchDefaults name (asPairs a)

theorem direct_search (a : Args) (name : String) :
    firstPair name (asPairs a) = (a.find? (fun p => p.1 == name)).map Prod.snd := by
  induction a with
  | nil => rfl
  | cons p a ih =>
    change firstPair name (.cons p.1 p.2 (asPairs a)) = _
    by_cases h : p.1 = name <;> simp [firstPair, h, ih]

theorem get_var_direct (a : Args) (name : String) (value : Value)
    (h : (a.find? (fun p => p.1 == name)).map Prod.snd = some value) :
    getVar a name = some value := by
  simp [getVar, direct_search, h]

theorem defaults_search (a : Args) (name : String) :
    searchDefaults name (asPairs a) =
    match firstPair "defaults" (asPairs a) with
    | none => some .nan
    | some (.cell _ nested) =>
      match firstPair name nested with
      | some value => some value
      | none => searchDefaults name nested
    | _ => none := by
  induction a with
  | nil => rfl
  | cons p a ih =>
    have step : asPairs (p :: a) = .cons p.1 p.2 (asPairs a) := rfl
    rw [step]
    by_cases e : p.1 = "defaults"
    · cases h : p.2 <;> simp [firstPair, searchDefaults, e]
    · cases h : p.2 <;> simp [firstPair, searchDefaults, e, ih]

theorem get_var_missing (a : Args) (name : String)
    (h : firstPair name (asPairs a) = none)
    (hd : firstPair "defaults" (asPairs a) = none) :
    getVar a name = some .nan := by
  simp only [getVar, h, defaults_search, hd]

theorem get_var_nested (a nested : Args) (name : String) (shape : List Nat)
    (absent : firstPair name (asPairs a) = none)
    (cell : firstPair "defaults" (asPairs a) = some (.cell shape (asPairs nested))) :
    getVar a name = getVar nested name := by
  unfold getVar
  rw [absent, defaults_search, cell]

theorem defaults_cell_properties (a : Args) :
    isEmptyValue (defaultsCell a) = a.isEmpty ∧ asInteger (defaultsCell a) = none := by
  cases a <;> exact ⟨rfl,rfl⟩

/-- The four initializer calls prepend the empty defaults cell. User
defaults therefore cannot supply a missing mask field. -/
def maskArg (a : Args) (name : String) : Value :=
  (getVar (("defaults", defaultsCell []) :: a) name).getD .nan

theorem mask_argument_direct (a : Args) (name : String) (h : name ≠ "defaults") :
    maskArg a name = lookupArg a name := by
  change (match firstPair name (.cons "defaults" (defaultsCell []) (asPairs a)) with
    | some v => some v
    | none => searchDefaults name (.cons "defaults" (defaultsCell []) (asPairs a))).getD .nan = _
  simp only [firstPair, Ne.symm h, ↓reduceIte, direct_search, lookupArg]
  cases (a.find? (fun p => p.1 == name)).map Prod.snd <;> rfl

def callback (e a w b : Value) : Args :=
  [("vec_len", e), ("arith_type", a), ("n_bits", w), ("bin_pt", b)]

def defaultCallback : Args := callback (dbl 8) (.text "Signed") (dbl 64) (dbl 32)

structure Fields where
  vec : Value
  arith : Value
  bits : Value
  point : Value

def readMask (args : Args) : Fields :=
  ⟨maskArg args "vec_len", maskArg args "arith_type",
    maskArg args "n_bits", maskArg args "bin_pt"⟩

theorem mask_lookup_order (args : Args) :
    readMask args =
  ⟨lookupArg args "vec_len", lookupArg args "arith_type",
    lookupArg args "n_bits", lookupArg args "bin_pt"⟩ := by
  unfold readMask
  rw [mask_argument_direct _ _ (by decide), mask_argument_direct _ _ (by decide),
      mask_argument_direct _ _ (by decide), mask_argument_direct _ _ (by decide)]

theorem callback_order (e a w b : Value) :
    callback e a w b = [("vec_len", e), ("arith_type", a), ("n_bits", w), ("bin_pt", b)] ∧
    readMask (callback e a w b) = ⟨e, a, w, b⟩ := ⟨rfl, rfl⟩

/-- Invalid scalar forms give a failing value for their own guard, preserving
the first-error order. Only the two mask modes are decoded for the circuit. -/
def raw (m : Fields) : RawConfig :=
  ⟨(asInteger m.vec).getD 0, (asInteger m.bits).getD 0,
    (asInteger m.point).getD (-1), if m.arith = .text "Unsigned" then .unsigned else .signed⟩

theorem scalar_classes (cls : String) (n : Int) (s : String) (b : Bool) (ts : List KeyToken) :
    asInteger (.number cls n) = some n ∧ asInteger (.logical true) = some 1 ∧
    asInteger (.logical false) = some 0 ∧ asInteger (.text s) = none ∧
    asInteger .nan = none ∧ asInteger (.other b ts) = none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem scalar_validation (m : Fields) :
    numericFault (raw m) = none ↔
    ∃ e w b, asInteger m.vec = some e ∧ asInteger m.bits = some w ∧
      asInteger m.point = some b ∧ 0 < e ∧ 0 < w ∧ w ≤ 4096 ∧ 0 ≤ b ∧ b ≤ w := by
  cases he : asInteger m.vec <;> cases hw : asInteger m.bits <;> cases hb : asInteger m.point <;>
    simp [raw, numericFault, he, hw, hb] <;> (repeat' split) <;> simp_all <;> omega

theorem library_callback :
    sourceParameters = [("vec_len","8"), ("arith_type","Signed"),
      ("n_bits","64"), ("bin_pt","32")] ∧
    defaultCallback = [("vec_len",.number "double" 8), ("arith_type",.text "Signed"),
      ("n_bits",.number "double" 64), ("bin_pt",.number "double" 32)] ∧
    raw (readMask defaultCallback) = libraryDefaults := ⟨rfl,rfl,rfl⟩

inductive Variant where
  | addr | simple | asyncRam
  deriving DecidableEq

def variantName : Variant → String
  | .addr => "addr_bram_vacc"
  | .simple => "simple_bram_vacc"
  | .asyncRam => "vacc_async"

def detect (names : List String) : Option Variant :=
  if ["delay_bram","addr","we"].all names.contains then some .addr
  else if ["delay_bram","valid"].all names.contains then some .simple
  else if ["Dual Port RAM","valid_in","sync_out"].all names.contains then some .asyncRam
  else none

theorem graph_priority (xs : List String) :
    detect xs =
      if "delay_bram" ∈ xs ∧ "addr" ∈ xs ∧ "we" ∈ xs then some .addr
      else if "delay_bram" ∈ xs ∧ "valid" ∈ xs then some .simple
      else if "Dual Port RAM" ∈ xs ∧ "valid_in" ∈ xs ∧ "sync_out" ∈ xs then some .asyncRam
      else none := by simp [detect]

def managed (v : Variant) : List String :=
  ["Constant","Adder"] ++ match v with
    | .addr => ["delay_bram","pulse_ext","Counter"]
    | .simple => ["delay_bram","pulse_ext"]
    | .asyncRam => ["Dual Port RAM","Constant1","spect_cnt2"]

def dataChild : Variant → String
  | .addr => "Delay8"
  | .simple => "din"
  | .asyncRam => "Delay"

def required (v : Variant) := managed v ++ [dataChild v, "Mux"]

theorem graph_requirements :
    required .addr = ["Constant","Adder","delay_bram","pulse_ext","Counter","Delay8","Mux"] ∧
    required .simple = ["Constant","Adder","delay_bram","pulse_ext","din","Mux"] ∧
    required .asyncRam = ["Constant","Adder","Dual Port RAM","Constant1","spect_cnt2","Delay","Mux"] :=
  ⟨rfl,rfl,rfl⟩

inductive Failure where
  | maskType | validation (fault : ResolutionError) | graph | vectorLength
  | evaluation | unexpectedEmpty | numericBinding | invalidDefaults
  deriving DecidableEq

def graphGuard (v : Variant) (e : Int) : Option Failure :=
  match v with
  | .asyncRam => (depthFault e).map .validation
  | .addr => if e < 4 + 4 then some .vectorLength else none
  | .simple => if e < 2 + 4 then some .vectorLength else none

theorem graph_guard_exact (e : Int) :
    graphGuard .addr e = (if e ≤ 7 then some .vectorLength else none) ∧
    graphGuard .simple e = (if e ≤ 5 then some .vectorLength else none) ∧
    graphGuard .asyncRam e = (if e ≤ 2 ∨ 1024 ≤ e then some (.validation .depthRange)
      else if 53 < e then some (.validation .terminalPrecision) else none) := by
  unfold graphGuard
  simp only [depthFault]
  constructor
  · split <;> split <;> first | rfl | omega
  constructor
  · split <;> split <;> first | rfl | omega
  · repeat' first | rfl | omega | split

def preflight (mask : String) (names : List String) (r : RawConfig) : Except Failure Variant :=
  if mask ≠ "simple_bram_vacc" then .error .maskType
  else match numericFault r with
  | some err => .error (.validation err)
  | none => match detect names with
    | none => .error .graph
    | some v =>
      if (required v).all names.contains then
        match graphGuard v r.vecLen with
        | some err => .error err
        | none => .ok v
      else .error .graph

theorem preflight_order (mask : String) (xs : List String) (r : RawConfig) :
    preflight mask xs r =
    if mask = "simple_bram_vacc" then
      match numericFault r with
      | some fault => .error (.validation fault)
      | none => match detect xs with
        | none => .error .graph
        | some v => if ∀ name ∈ required v, name ∈ xs then
                      match graphGuard v r.vecLen with
                      | some err => .error err
                      | none => .ok v
                    else .error .graph
    else .error .maskType := by
  simp [preflight, ite_not]

def libraryNames := sourceNodes.map (fun p => p.2.1)

theorem library_graph : detect libraryNames = some .asyncRam ∧
    (required .asyncRam).all libraryNames.contains = true := by decide

theorem async_preflight_iff (r : RawConfig) :
    preflight "simple_bram_vacc" libraryNames r = .ok .asyncRam ↔
    3 ≤ r.vecLen ∧ r.vecLen ≤ 53 ∧ 1 ≤ r.width ∧ r.width ≤ 4096 ∧
      0 ≤ r.binaryPoint ∧ r.binaryPoint ≤ r.width := by
  rw [← guards_iff]
  cases hn : numericFault r <;> cases hd : depthFault r.vecLen <;>
    simp [preflight, hn, library_graph.1, library_graph.2, graphGuard, hd]

structure Binding where
  vec : Bool
  bits : Bool
  point : Bool

def workspaceMatches (ws : Args) (key : String) (n : Int) : Bool :=
  asInteger (lookupArg ws key) == some n

def bindings (ws : Args) (r : RawConfig) : Binding :=
  ⟨workspaceMatches ws "vec_len" r.vecLen, workspaceMatches ws "n_bits" r.width,
    workspaceMatches ws "bin_pt" r.binaryPoint⟩

theorem workspace_exact (ws : Args) (r : RawConfig) :
    ((bindings ws r).vec = true ↔ asInteger (lookupArg ws "vec_len") = some r.vecLen) ∧
    ((bindings ws r).bits = true ↔ asInteger (lookupArg ws "n_bits") = some r.width) ∧
    ((bindings ws r).point = true ↔ asInteger (lookupArg ws "bin_pt") = some r.binaryPoint) := by
  simp [bindings, workspaceMatches]

def extras (a : Args) := a.filter (fun p =>
  !["vec_len","n_bits","bin_pt","arith_type"].contains p.1)

def stateKey (v : Variant) (args ws : Args) : Args :=
  let m := readMask args
  let b := bindings ws (raw m)
  [("block_version", dbl 3), ("vacc_expr_version", dbl 4), ("vacc_variant", .text (variantName v)),
   ("vec_len",m.vec), ("n_bits",m.bits), ("bin_pt",m.point), ("arith_type",m.arith),
   ("vec_len_mask_bound",.logical b.vec), ("n_bits_mask_bound",.logical b.bits),
   ("bin_pt_mask_bound",.logical b.point)] ++ extras args

theorem ordered_typed_key (v : Variant) (args ws : Args) :
    stateKey v args ws =
      [("block_version",.number "double" 3), ("vacc_expr_version",.number "double" 4),
       ("vacc_variant",.text (match v with
         | .addr => "addr_bram_vacc" | .simple => "simple_bram_vacc" | .asyncRam => "vacc_async")),
       ("vec_len",lookupArg args "vec_len"), ("n_bits",lookupArg args "n_bits"),
       ("bin_pt",lookupArg args "bin_pt"), ("arith_type",lookupArg args "arith_type"),
       ("vec_len_mask_bound",.logical (asInteger (lookupArg ws "vec_len") == some (raw (readMask args)).vecLen)),
       ("n_bits_mask_bound",.logical (asInteger (lookupArg ws "n_bits") == some (raw (readMask args)).width)),
       ("bin_pt_mask_bound",.logical (asInteger (lookupArg ws "bin_pt") == some (raw (readMask args)).binaryPoint))]
      ++ args.filter (fun p => decide (p.1 ≠ "vec_len" ∧ p.1 ≠ "n_bits" ∧
        p.1 ≠ "bin_pt" ∧ p.1 ≠ "arith_type")) := by
  have h : extras args = args.filter (fun p => decide (p.1 ≠ "vec_len" ∧ p.1 ≠ "n_bits" ∧
        p.1 ≠ "bin_pt" ∧ p.1 ≠ "arith_type")) := by
    unfold extras
    congr 1
    funext p
    simp
  rw [stateKey, h]
  simp only [mask_lookup_order]
  cases v <;> rfl

end Casper.VaccAsync
