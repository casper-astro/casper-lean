import CasperLean.Blocks.BusReplicateResolved.CompleteStructure

namespace Casper.Blocks.BusReplicateResolved
open Casper.HW

/-- Scalar mask values after expression resolution, together with the resolved
floor/ceil fanouts. `none` is resolved empty replication. Fanout arithmetic is
an explicit frontend boundary, not an assumed block-correctness proposition. -/
structure Config where
  replication : Option ℤ
  latency : ℤ
  misc : String := "on"
  implementation : String := "core"
  firstFanout : ℕ := 1
  laterFanout : ℕ := 1

def libraryDefaults : Config := ⟨some 0,0,"on","core",1,1⟩
def initializerFallbacks : Config := ⟨some 8,4,"on","core",1,2⟩

/-- Normalization preserves signed inputs until after outcome classification.
The source compares strings exactly; nonstandard strings follow its else branch. -/
def Config.resolve (c : Config) : P where
  replication := (c.replication.getD 0).toNat
  latency := c.latency.toNat
  misc := c.misc == "on"
  behavioral := c.implementation == "behavioral"
  firstFanout := c.firstFanout
  laterFanout := c.laterFanout

def P.Usable (p : P) : Prop :=
  p.latency = 0 ∨
    ((p.latency ≤ 1 ∨ 0 < p.firstFanout) ∧
     (p.latency ≤ 2 ∨ 0 < p.laterFanout))

instance (p : P) : Decidable p.Usable := inferInstanceAs (Decidable (_ ∨ _))

/-- These are resolved-model domain outcomes, not claimed Simulink diagnostic
strings or an invented early MATLAB validation check. -/
inductive ConfigError
  | negativeReplication
  | missingSourceParent
  deriving DecidableEq, Repr

inductive ConfigOutcome
  | empty
  | rejected (error : ConfigError)
  | active (parameters : P)

/-- Empty/zero has priority over every latency/fanout value. The source's
nonpositive latency bypass does not use the resolved fanouts. -/
def classify (c : Config) : ConfigOutcome :=
  if c.replication = none ∨ c.replication = some 0 then .empty
  else if c.replication.getD 0 < 0 then .rejected .negativeReplication
  else if c.resolve.Usable then .active c.resolve
  else .rejected .missingSourceParent

def emptyDrawing : Netlist BR := ⟨[],[],fun _ => ""⟩

def ConfigError.message : ConfigError → String
  | .negativeReplication => "bus_replicate: negative replication outside resolved source construction"
  | .missingSourceParent => "bus_replicate: resolved fanout leaves a missing source parent"

/-- Public full initializer. The positive successful branch executes the source
loop transcription. Successful empty construction repairs only the separately
identified legacy zero error, while the legacy API itself stays unchanged. -/
def «initialize» (c : Config) : Except String (Netlist BR) :=
  match classify c with
  | .empty => .ok emptyDrawing
  | .rejected error => .error error.message
  | .active p => generate p

theorem classify_empty (c : Config)
    (h : c.replication = none ∨ c.replication = some 0) : classify c = .empty := by
  simp [classify,h]

theorem initialize_empty (c : Config)
    (h : c.replication = none ∨ c.replication = some 0) :
    «initialize» c = .ok emptyDrawing := by
  simp [«initialize»,classify_empty c h]

theorem empty_run (ins : Array (Array (Option TV))) (T : ℕ) :
    emptyDrawing.run ins T = #[] := by
  simp [emptyDrawing, Netlist.run]

theorem empty_priority (c : Config)
    (h : c.replication = none ∨ c.replication = some 0)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    «initialize» c = .ok emptyDrawing ∧ emptyDrawing.blocks = [] ∧
    emptyDrawing.wires = [] ∧ Netlist.sem fuel («initialize» c) ins T = #[] := by
  refine ⟨initialize_empty c h,rfl,rfl,?_⟩
  rw [initialize_empty c h]
  exact empty_run ins T

theorem classify_negative (c : Config) (r : ℤ)
    (hr : c.replication = some r) (hn : r < 0) :
    classify c = .rejected .negativeReplication := by
  simp [classify,hr,show r ≠ 0 by omega,hn]

theorem negative_error (c : Config) (r : ℤ)
    (hr : c.replication = some r) (hn : r < 0) :
    «initialize» c = .error ConfigError.negativeReplication.message := by
  simp [«initialize»,classify_negative c r hr hn]

theorem usable_tree (p : P) (hr : 0 < p.replication) (hu : p.Usable)
    (hl : 0 < p.latency) : p.TreeValid := by
  apply (busReplicate_treeValid_iff_resolvedFanouts p).mpr
  rcases hu with hzero | ⟨hf,hc⟩
  · omega
  · exact ⟨hr,hl,hf,hc⟩

theorem active_parameters (c : Config) (p : P) (h : classify c = .active p) :
    p = c.resolve ∧ 0 < p.replication ∧ p.Usable := by
  unfold classify at h
  split at h
  · cases h
  · next he =>
      split at h
      · cases h
      · next hn =>
          split at h
          · next hu =>
              cases h
              refine ⟨rfl,?_,hu⟩
              cases hr : c.replication with
              | none => simp [hr] at he
              | some r =>
                  have hr0 : r ≠ 0 := by simpa [hr] using he
                  simp only [hr,Option.getD_some] at hn
                  simp only [Config.resolve,hr,Option.getD_some]
                  omega
          · cases h

theorem active_generate (c : Config) (p : P) (h : classify c = .active p) :
    «initialize» c = generate p := by simp [«initialize»,h]

theorem rejected_error (c : Config) (e : ConfigError)
    (h : classify c = .rejected e) : «initialize» c = .error e.message := by
  simp [«initialize»,h]

theorem nonpositive_latency_bypass (c : Config) (r : ℤ)
    (hr : c.replication = some r) (hp : 0 < r) (hl : c.latency ≤ 0) :
    classify c = .active c.resolve ∧ c.resolve.latency = 0 := by
  have hz : c.resolve.latency = 0 := Int.toNat_eq_zero.mpr hl
  refine ⟨?_,hz⟩
  simp [classify,hr,show r ≠ 0 by omega,show ¬r < 0 by omega,
    P.Usable,hz]

theorem all_outcomes (c : Config) :
    (classify c = .empty ∧ «initialize» c = .ok emptyDrawing) ∨
    (∃ e, classify c = .rejected e ∧ «initialize» c = .error e.message) ∨
    (∃ p, classify c = .active p ∧ 0 < p.replication ∧
      (p.latency = 0 ∨ p.TreeValid) ∧ «initialize» c = generate p) := by
  cases hc : classify c with
  | empty => exact Or.inl ⟨rfl,by simp [«initialize»,hc]⟩
  | rejected e => exact Or.inr (Or.inl ⟨e,rfl,rejected_error c e hc⟩)
  | active p =>
      have hp := active_parameters c p hc
      refine Or.inr (Or.inr ⟨p,rfl,hp.2.1,?_,active_generate c p hc⟩)
      by_cases hl : p.latency = 0
      · exact Or.inl hl
      · exact Or.inr (usable_tree p hp.2.1 hp.2.2 (by omega))

end Casper.Blocks.BusReplicateResolved

/-! ## Evaluated MATLAB mask arguments

Values represent decoded arrays in linear order. Numeric classes describe the
stored value after MATLAB conversion. The separate complex constructor records
storage, which matters for validation even when the imaginary part is zero. -/
namespace Casper.Blocks.BusReplicateResolved.Mask

inductive Numeric where
  | double | single | int8 | uint8 | int16 | uint16 | int32 | uint32 | int64 | uint64
  deriving DecidableEq

inductive Class where
  | numeric (c : Numeric)
  | logical
  | char
  deriving DecidableEq

inductive Part where
  | finite (x : ℚ)
  | nan | posInf | negInf
  deriving DecidableEq

inductive Sample where
  | real (x : Part)
  | complex (re im : Part)
  deriving DecidableEq

inductive Value where
  | text (s : String)
  | array (cls : Class) (dims : List ℕ) (xs : List Sample)
  | cell (dims : List ℕ) (xs : List Value)


def shape : List ℕ → List ℕ
  | [] => [1,1]
  | [n] => [n,1]
  | r :: c :: ds => r :: c :: (ds.reverse.dropWhile (· == 1)).reverse

def Value.empty : Value → Bool
  | .text s => s.isEmpty
  | .array _ ds _ | .cell ds _ => ds.contains 0

def codeUnits (c : Char) : List ℕ :=
  let n := c.toNat
  if n < 65536 then [n]
  else [55296 + (n - 65536) / 1024, 56320 + (n - 65536) % 1024]

def integer (z : ℤ) : Sample := .real (.finite z)

def chars := Value.text

def utf16 (s : String) := s.toList.flatMap codeUnits

def scalar (c : Numeric) (z : ℤ) : Value := .array (.numeric c) [1,1] [integer z]
def dbl := scalar .double
def logical (b : Bool) : Value := .array .logical [1,1] [integer (if b then 1 else 0)]
def nanValue : Value := .array (.numeric .double) [1,1] [.real .nan]

def Sample.canonical : Sample → Sample
  | .complex r i => if i = .finite 0 then .real r else .complex r i
  | .real r => .real r

/-- Prefix encoding. Each cell header gives its shape and arity, so nested
cell boundaries, empty cells and argument order all survive flattening. -/
inductive Token where
  | array (cls : Class) (dims : List ℕ) (xs : List Sample)
  | cell (dims : List ℕ) (arity : ℕ)
  deriving DecidableEq

def normal (strict : Bool) : Value → List Token
  | .text s =>
    let u := utf16 s
    [.array (if strict then .char else .numeric .double) (if u.isEmpty then [0,0] else [1,u.length])
      ((u.map fun (n : ℕ) => integer n).map Sample.canonical)]
  | .array c ds xs =>
    [.array (if strict then c else .numeric .double) (shape ds) (xs.map Sample.canonical)]
  | .cell ds xs => .cell (shape ds) xs.length :: (xs.map (normal strict)).flatten

def hasNaN (x : Value) := (normal false x).any fun
  | .array _ _ xs => xs.any fun
    | .real r => r == .nan
    | .complex r i => r == .nan || i == .nan
  | .cell .. => false

def isequaln (x y : Value) := normal false x == normal false y
def isequal (x y : Value) := !hasNaN x && !hasNaN y && isequaln x y
def sameValues (x y : Value) := normal true x == normal true y

theorem equal_arrays (a b : Class) (d e : List ℕ) (xs ys : List Sample) :
    isequaln (.array a d xs) (.array b e ys) =
      (shape d == shape e && xs.map Sample.canonical == ys.map Sample.canonical) ∧
    sameValues (.array a d xs) (.array b e ys) =
      (a == b && shape d == shape e && xs.map Sample.canonical == ys.map Sample.canonical) := by
  constructor <;> apply Bool.eq_iff_iff.mpr <;> simp [isequaln, sameValues, normal, and_assoc]

theorem strict_cells (d e : List ℕ) (xs ys : List Value) :
    sameValues (.cell d xs) (.cell e ys) =
      (shape d == shape e && xs.length == ys.length &&
       (xs.map (normal true)).flatten == (ys.map (normal true)).flatten) := by
  apply Bool.eq_iff_iff.mpr
  simp [sameValues, normal, and_assoc]

theorem numeric_equivalence (a b : Numeric) (z : ℤ) :
    isequal (scalar a z) (.array (.numeric b) [1,1,1] [.complex (.finite z) (.finite 0)]) = true ∧
    sameValues (scalar a z) (scalar b z) = decide (a = b) := by
  constructor
  · simp [isequal, hasNaN, scalar, integer, equal_arrays, Sample.canonical, shape, normal]
  · apply Bool.eq_iff_iff.mpr
    simp [scalar, equal_arrays]

theorem utf16_supplementary (c : Char) (h : 65536 ≤ c.toNat) :
    utf16 (String.singleton c) =
      [55296 + (c.toNat - 65536) / 1024, 56320 + (c.toNat - 65536) % 1024] := by
  simp [utf16, codeUnits, Nat.not_lt.mpr h]

theorem equality_examples :
    isequal (chars "𝄞") (.array (.numeric .uint16) [1,2] [integer 55348,integer 56606]) = true ∧
    isequal (chars "A") (dbl 65) = true ∧ isequal (logical true) (scalar .int8 1) = true ∧
    isequaln nanValue nanValue = true ∧ isequal nanValue nanValue = false ∧
    sameValues (.cell [1,1] [.cell [1,1] [logical false]])
      (.cell [1,1] [.cell [1,1] [dbl 0]]) = false ∧
    sameValues (.cell [1,2] [dbl 1,dbl 2]) (.cell [2,1] [dbl 1,dbl 2]) = false := by
  simp only [isequal, isequaln, hasNaN, sameValues, chars, logical, nanValue, dbl, scalar, normal, List.map_cons, List.map_nil]
  decide +kernel

def nameIs (name : Value) (k : String) :=
  match name with
  | .text s => s == k
  | .array .char _ _ => sameValues name (chars k)
  | _ => false

/-- A name occupies only the odd slot of a MATLAB pair. -/
def findKey (key : String) : List Value → Option Value
  | name :: v :: rest => if nameIs name key then some v else findKey key rest
  | _ => none

theorem findKey_smaller (k : String) (xs : List Value) (v : Value)
    (h : findKey k xs = some v) : sizeOf v < sizeOf xs := by
  induction xs using findKey.induct k with
  | case1 n x rest hn =>
    simp [findKey,hn] at h
    subst x
    simp
    omega
  | case2 n x rest hn ih =>
    simp [findKey,hn] at h
    have := ih h
    simp
    omega
  | case3 t ht =>
    match t with
    | [] | [_] => simp [findKey] at h
    | _ :: _ :: _ => exact (ht _ _ _ rfl).elim

/-- Descent is strictly by subcell, with no bound on depth or list length. -/
def getVar (key : String) (xs : List Value) : Value :=
  match findKey key xs with
  | some v => v
  | none =>
    match _h : findKey "defaults" xs with
    | some (.cell _ ys) => getVar key ys
    | _ => nanValue
termination_by sizeOf xs
decreasing_by
  have := findKey_smaller _ _ _ _h
  simp at this
  omega

theorem lookup_first (k : String) (xs : List Value) (v : Value)
    (h : findKey k xs = some v) : getVar k xs = v := by rw [getVar, h]

theorem lookup_defaults (k : String) (xs ys : List Value) (ds : List ℕ)
    (miss : findKey k xs = none) (first : findKey "defaults" xs = some (.cell ds ys)) :
    getVar k xs = getVar k ys := by
  rw [getVar]
  simp only [miss]
  split <;> simp_all

theorem lookup_tail (k : String) (n v : Value) (xs : List Value)
    (h : nameIs n k = false) :
    findKey k (n :: v :: xs) = findKey k xs := by simp [findKey,h]

theorem lookup_missing (k : String) (xs : List Value) (h : findKey k xs = none)
    (hd : findKey "defaults" xs = none) : getVar k xs = nanValue := by
  rw [getVar]
  simp [h, hd]

abbrev Args := List (String × Value)
def values (xs : Args) := xs.flatMap fun (k,v) => [chars k,v]
def row (xs : Args) : Value := .cell [1,2 * xs.length] (values xs)
def defaults : Args :=
  [("replication",dbl 8), ("csp_latency",dbl 4), ("misc",chars "on"), ("implementation",chars "core")]
def parentKey (xs : Args) : Args := ("defaults",row defaults) :: xs
def callback (r l : Value) (impl misc : String) : Args :=
  [("replication",r), ("csp_latency",l), ("implementation",chars impl), ("misc",chars misc)]
def childKey (xs : Args) : Args := ("defaults",row [("inputNum",dbl 2)]) :: xs
def childCall (r : ℕ) : Args := [("inputNum",dbl r)]

theorem callback_order (r l : Value) (i m : String) :
    parentKey (callback r l i m) =
      [("defaults",.cell [1,8] [chars "replication",dbl 8, chars "csp_latency",dbl 4,
        chars "misc",chars "on", chars "implementation",chars "core"]),
       ("replication",r), ("csp_latency",l), ("implementation",chars i), ("misc",chars m)] ∧
    childKey (childCall 2) =
      [("defaults",.cell [1,2] [chars "inputNum",scalar .double 2]),("inputNum",scalar .double 2)] :=
  ⟨rfl,rfl⟩

end Casper.Blocks.BusReplicateResolved.Mask

namespace Casper.Blocks.BusReplicateResolved.Mask

/-- MATLAB validation inspects storage, class, size, finiteness and integrality.
In particular, a complex value can compare equal yet fail the real attribute. -/
def asInteger : Value → Option ℤ
  | .array (.numeric _) ds [.real (.finite q)] =>
    if shape ds = [1,1] ∧ q.den = 1 then some q.num else none
  | _ => none

def natural (x : Value) := (asInteger x).bind fun z =>
  if z < 0 then none else some z.toNat

def convertLogical : Value → Value
  | x@(.array .logical ds [s]) =>
    if shape ds = [1,1] then .array (.numeric .double) [1,1] [s] else x
  | x => x

inductive Count where
  | invalid
  | empty
  | valid (n : ℕ)

def validate (x : Value) : Count :=
  let y := convertLogical x
  if x.empty then .empty else
    match natural y with
    | none => .invalid
    | some n => .valid n

theorem numeric_validation (c : Numeric) (z : ℤ) :
    validate (scalar c z) = (if z < 0 then .invalid else .valid z.toNat) ∧
    natural (scalar c z) = (if z < 0 then none else some z.toNat) := by
  by_cases h : z < 0 <;>
    simp [validate, natural, asInteger, scalar, integer, convertLogical, shape, Value.empty, h]

theorem logical_validation (b : Bool) :
    convertLogical (logical b) = dbl (if b then 1 else 0) ∧
    validate (logical b) = .valid (if b then 1 else 0) ∧ natural (logical b) = none := by
  cases b <;> exact ⟨rfl,rfl,rfl⟩

theorem invalid_forms (c : Numeric) (q : ℚ) (h : q.den ≠ 1) (r i : Part)
    (ds : List ℕ) (xs : List Sample) (hn : shape ds ≠ [1,1]) (he : ds.contains 0 = false) :
    validate (.array (.numeric c) [1,1] [.real (.finite q)]) = .invalid ∧
    validate (.array (.numeric c) [1,1] [.complex r i]) = .invalid ∧
    validate (.array (.numeric c) [1,1] [.real .posInf]) = .invalid ∧
    validate (.array (.numeric c) [1,1] [.real .negInf]) = .invalid ∧
    validate nanValue = .invalid ∧
    validate (.array .char [1,1] xs) = .invalid ∧
    validate (.array .logical ds xs) = .invalid ∧
    validate (.array (.numeric c) ds xs) = .invalid := by
  have bad : ∀ ys, asInteger (.array (.numeric c) ds ys) = none := by
    intro ys
    unfold asInteger
    split <;> simp_all
  have stay : convertLogical (.array .logical ds xs) = .array .logical ds xs := by
    unfold convertLogical
    split <;> simp_all
  simp only [validate, stay, natural]
  simp only [convertLogical, Value.empty, he, bad]
  simp [asInteger, nanValue, h]

structure Field where
  raw : String
  evaluated : Bool
  edit : Bool

structure Context where
  block : String
  maskType : String
  field : String → Field
  slResolve : String → String → String → Option Value
  hashcell : Value → ℕ
  library : Bool

def evalParam (e : Context) (k : String) : Option Value :=
  let f := e.field k
  if f.raw.isEmpty || !f.evaluated || !f.edit then some (chars f.raw)
  else e.slResolve f.raw e.block "expression"

inductive Problem where
  | unresolved (name : String)
  | inconsistent (name : String)

def inspectEmpty (e : Context) (k : String) (v : Value) : Option Problem :=
  if v.empty && (e.field k).evaluated && !(e.field k).raw.isEmpty then
    match evalParam e k with
    | none => some (.unresolved k)
    | some x => if x.empty then none else some (.inconsistent k)
  else none

def checkAll (e : Context) : Args → Option Problem
  | [] => none
  | (k,v) :: xs => (inspectEmpty e k v).or (checkAll e xs)

structure State where
  version : Option Value := none
  hash : Option ℕ := none
  snapshot : Option Value := none
  parameters : Option Args := none
  persistent : Bool := false

def cacheHit (s : State) (hash : ℕ) (key : Value) : Bool :=
  match s.version, s.hash, s.snapshot with
  | some ver, some h, some snap => isequal ver (dbl 3) && h == hash && sameValues snap key
  | _, _, _ => false

def sameState (e : Context) (s : State) (args : Args) : Except Problem Bool :=
  match checkAll e args with
  | some p => .error p
  | none => .ok (cacheHit s (e.hashcell (row args)) (row args))

/-- Parameter writes are recorded in order. As with repeated setfield, the
last write to a name determines its value. Neither caller passes a separate key. -/
def save (e : Context) (args : Args) : State :=
  if e.library then {parameters := some args, persistent := true}
  else ⟨some (dbl 3),some (e.hashcell (row args)),some (row args),some args,true⟩

def parameter (s : State) (k : String) :=
  s.parameters.bind fun xs => xs.reverse.lookup k

def invalidate (s : State) :=
  if s.parameters.isSome && s.hash.isSome then {s with hash := none} else s

theorem cache_iff (s : State) (h : ℕ) (key : Value) :
    cacheHit s h key = true ↔
      (∃ ver, s.version = some ver ∧ isequal ver (dbl 3) = true) ∧
      s.hash = some h ∧
      ∃ snap, s.snapshot = some snap ∧ normal true snap = normal true key := by
  rcases s with ⟨_ | v,_ | g,_ | x,p,b⟩ <;>
    simp [cacheHit, sameValues, and_assoc]

theorem collision_miss (v x y : Value) (h : ℕ) (p : Option Args) (b : Bool)
    (hne : normal true x ≠ normal true y) :
    cacheHit ⟨some v,some h,some x,p,b⟩ h y = false := by
  simp [cacheHit, sameValues, hne]

theorem saved_state (e : Context) (args : Args) (h : e.library = false) :
    save e args = ⟨some (dbl 3),some (e.hashcell (row args)),some (row args),some args,true⟩ ∧
    cacheHit (save e args) (e.hashcell (row args)) (row args) = true ∧
    invalidate (save e args) = ⟨some (dbl 3),none,some (row args),some args,true⟩ := by
  have ver : isequal (dbl 3) (dbl 3) = true := by simp [isequal, isequaln, hasNaN, dbl, scalar, integer, normal, Sample.canonical]
  simp [save,h,invalidate,cacheHit,ver,sameValues]

theorem library_state (e : Context) (args : Args) (h : e.library = true) :
    save e args = ⟨none,none,none,some args,true⟩ := by simp [save,h]

theorem evaluated_edit (e : Context) (k : String) (f : e.field k = ⟨(e.field k).raw,true,true⟩)
    (raw : (e.field k).raw.isEmpty = false) :
    evalParam e k = e.slResolve (e.field k).raw e.block "expression" := by
  unfold evalParam
  rw [f]
  simp [raw]

theorem empty_failure_first (e : Context) (s : State) (k : String) (v : Value) (xs : Args)
    (h : v.empty = true) (ev : (e.field k).evaluated = true)
    (raw : (e.field k).raw.isEmpty = false) (edit : (e.field k).edit = true)
    (err : e.slResolve (e.field k).raw e.block "expression" = none) :
    sameState e s ((k,v)::xs) = .error (.unresolved k) := by
  simp [sameState, checkAll, inspectEmpty, h, ev, raw, evalParam, edit, err]

end Casper.Blocks.BusReplicateResolved.Mask

namespace Casper.Blocks.BusReplicateResolved.Mask

set_option maxRecDepth 4096 in
theorem lookup_callback (r l : Value) (i m : String) :
    let a := values (parentKey (callback r l i m))
    getVar "replication" a = r ∧ getVar "csp_latency" a = l ∧
    getVar "misc" a = chars m ∧ getVar "implementation" a = chars i := by
  dsimp only
  refine ⟨lookup_first _ _ _ ?_,lookup_first _ _ _ ?_,lookup_first _ _ _ ?_,lookup_first _ _ _ ?_⟩
  all_goals rfl

theorem lookup_child (r : ℕ) :
    getVar "inputNum" (values (childKey (childCall r))) = dbl r := by
  exact lookup_first _ _ _ rfl

end Casper.Blocks.BusReplicateResolved.Mask

namespace Casper.Blocks.BusReplicateResolved.Mask

theorem fallback_order (x y : Value) :
    getVar "replication" (values (parentKey [])) = dbl 8 ∧
    getVar "csp_latency" (values (parentKey [])) = dbl 4 ∧
    getVar "misc" (values (parentKey [])) = chars "on" ∧
    getVar "implementation" (values (parentKey [])) = chars "core" ∧
    getVar "k" (values [("defaults",row [("defaults",row [("k",x)])]),("defaults",row [("k",y)])]) = x ∧
    getVar "k" (values [("defaults",row [("k",y)]),("v",chars "k"),("k",x),("k",y)]) = x := by
  refine ⟨?_,?_,?_,?_,?_,lookup_first _ _ _ rfl⟩
  · exact (lookup_defaults _ _ (values defaults) [1,8] rfl rfl).trans (lookup_first _ _ _ rfl)
  · exact (lookup_defaults _ _ (values defaults) [1,8] rfl rfl).trans (lookup_first _ _ _ rfl)
  · exact (lookup_defaults _ _ (values defaults) [1,8] rfl rfl).trans (lookup_first _ _ _ rfl)
  · exact (lookup_defaults _ _ (values defaults) [1,8] rfl rfl).trans (lookup_first _ _ _ rfl)
  · apply (lookup_defaults _ _ (values [("defaults",row [("k",x)])]) [1,2] rfl rfl).trans
    exact (lookup_defaults _ _ (values [("k",x)]) [1,2] rfl rfl).trans (lookup_first _ _ _ rfl)

theorem scan_all (e : Context) (front back : Args) :
    checkAll e (front ++ back) = (checkAll e front).or (checkAll e back) := by
  induction front with
  | nil => rfl
  | cons a xs ih =>
    rcases a with ⟨k,v⟩
    cases h : inspectEmpty e k v <;> simp [checkAll,h,ih]

theorem edit_outcome (e : Context) (k : String) (v : Value) (empty : v.empty = true)
    (ev : (e.field k).evaluated = true) (raw : (e.field k).raw.isEmpty = false) :
    inspectEmpty e k v =
      if (e.field k).edit then
        match e.slResolve (e.field k).raw e.block "expression" with
        | none => some (.unresolved k)
        | some x => if x.empty then none else some (.inconsistent k)
      else some (.inconsistent k) := by
  cases he : (e.field k).edit <;>
    simp [inspectEmpty,empty,ev,raw,evalParam,he]; simp [chars,Value.empty,raw]

theorem literal_fields (e : Context) (k : String)
    (h : (e.field k).raw.isEmpty = true ∨ (e.field k).evaluated = false ∨ (e.field k).edit = false) :
    evalParam e k = some (chars (e.field k).raw) := by
  rcases h with h | h | h <;> simp [evalParam,h]

inductive Start where
  | maskError
  | validationError
  | expressionError (p : Problem)
  | cached
  | redraw (n : ℕ) (expired : State)

/-- Both masks validate before any comparison. A miss exposes the state at
the first line deletion, including on an interrupted redraw. -/
def afterValidation (e : Context) (s : State) (args : Args) (n : ℕ) : Start :=
  match sameState e s args with
  | .error p => .expressionError p
  | .ok true => .cached
  | .ok false => .redraw n (invalidate s)

def beginParent (e : Context) (s : State) (xs : Args) : Start :=
  if e.maskType != "bus_replicate" then .maskError else
    let args := parentKey xs
    match validate (getVar "replication" (values args)) with
    | .invalid => .validationError
    | .empty => afterValidation e s args 0
    | .valid n => afterValidation e s args n

def beginChild (e : Context) (s : State) (xs : Args) : Start :=
  if e.maskType != "bus_create" then .maskError else
    let args := childKey xs
    match natural (getVar "inputNum" (values args)) with
    | none => .validationError
    | some n => afterValidation e s args n

theorem child_validation (e : Context) (s : State) (x : Value) (t : e.maskType = "bus_create") :
    beginChild e s [("inputNum",x)] =
      match natural x with
      | none => .validationError
      | some n => afterValidation e s (childKey [("inputNum",x)]) n := by
  have hx : getVar "inputNum" (values (childKey [("inputNum",x)])) = x := lookup_first _ _ _ rfl
  simp [beginChild,t,hx]

theorem child_callback (e : Context) (s : State) (n : ℕ) (t : e.maskType = "bus_create") :
    childKey (childCall n) =
      [("defaults",.cell [1,2] [chars "inputNum",scalar .double 2]),("inputNum",scalar .double n)] ∧
    beginChild e s (childCall n) =
      afterValidation e s [("defaults",row [("inputNum",dbl 2)]),("inputNum",dbl n)] n := by
  refine ⟨rfl,?_⟩
  simp only [beginChild,lookup_child]
  simp [t,dbl,(numeric_validation _ _).2,childKey,childCall,show ¬ (n : ℤ) < 0 by omega]

theorem versioned_start (e : Context) (s : State) (args : Args) (n : ℕ) :
    afterValidation e s args n =
      match checkAll e args with
      | some p => .expressionError p
      | none => if cacheHit s (e.hashcell (row args)) (row args)
                then .cached else .redraw n (invalidate s) := by
  cases h : checkAll e args <;> cases hc : cacheHit s (e.hashcell (row args)) (row args) <;>
    simp [afterValidation,sameState,h,hc]

/-- A depth-one search may include the parent and repeat handles. The
source/link comparison and force flag are supplied after editor resolution. -/
structure Candidate where
  parent : String
  name : String
  isBlock : Bool
  handle : ℕ

inductive Reuse where
  | add (path : String)
  | update (h : ℕ)
  | unchanged (h : ℕ)
  | replace (h : ℕ) (path : String)
  | multiple

def reuse (parent name : String) (found : List Candidate) (compatible : ℕ → Bool)
    (force hasArgs : Bool) : Reuse :=
  let path := parent ++ "/" ++ name.replace "/" "//"
  let direct := found.filter fun x => x.isBlock && x.name == name && x.parent == parent
  match (direct.map Candidate.handle).eraseDups with
  | [] => .add path
  | [h] => if compatible h then (if hasArgs then .update h else .unchanged h)
           else if force then .update h else .replace h path
  | _ => .multiple

theorem direct_child (parent name : String) (xs : List Candidate) (c : ℕ → Bool)
    (force hasArgs : Bool) :
    reuse parent name xs c force hasArgs =
      match (xs.filter (fun x => x.isBlock && x.name == name && x.parent == parent)
               |>.map Candidate.handle |>.eraseDups) with
      | [] => .add (parent ++ "/" ++ name.replace "/" "//")
      | [h] => if c h then (if hasArgs then .update h else .unchanged h)
               else if force then .update h else .replace h (parent ++ "/" ++ name.replace "/" "//")
      | _ => .multiple := by rfl

end Casper.Blocks.BusReplicateResolved.Mask

namespace Casper.Blocks.BusReplicateResolved.Mask

/-! ## Shape, text and argument order at the MATLAB boundary -/

/-- A single explicit extent denotes a column. A scalar has two unit axes. -/
theorem shape_column (n : ℕ) :
    shape [] = [1,1] ∧ shape [1] = [1,1] ∧ shape [n] = [n,1] ∧
    shape [1,n] = [1,n] := ⟨rfl,rfl,rfl,rfl⟩

/-- The first two axes and all axes through the last non-unit extent survive.
The tail may contain internal singleton axes, zeros, or no extra axes at all. -/
theorem shape_higher (r c : ℕ) (tail : List ℕ) (padding : ℕ)
    (h : tail.getLast? ≠ some 1) :
    shape (r :: c :: (tail ++ List.replicate padding 1)) = r :: c :: tail := by
  have ht : tail.reverse.head? ≠ some 1 := by simpa using h
  have hp : ∀ a ∈ List.replicate padding 1, (a == 1) = true := by simp
  rw [shape, List.reverse_append, List.reverse_replicate, List.dropWhile_append_of_pos hp,
      List.dropWhile_beq_eq_self_of_head?_ne ht, List.reverse_reverse]

/-- The BMP includes controls and NUL. Every supplementary code point contributes
a high surrogate followed by a low surrogate, in the original string order. -/
theorem utf16_exact (s : String) :
    utf16 s = s.toList.flatMap fun c =>
      if c.toNat ≤ 0xffff then [c.toNat] else
        [0xd800 + (c.toNat - 0x10000) / 1024, 0xdc00 + (c.toNat - 0x10000) % 1024] := by
  unfold utf16
  apply congrArg (fun f : Char → List ℕ => s.toList.flatMap f)
  funext c
  simp only [codeUnits, show c.toNat < 65536 ↔ c.toNat ≤ 65535 by omega]

/-- Neither case conversion nor character filtering is part of normalization. -/
theorem text_snapshot (s : String) (strict : Bool) :
    normal strict (chars s) =
      [.array (if strict then .char else .numeric .double)
        (if (utf16 s).isEmpty then [0,0] else [1,(utf16 s).length])
        ((utf16 s).map fun n : ℕ => integer n)] := by
  simp [chars, normal, Function.comp_def, integer, Sample.canonical]

theorem strict_character_class (s : String) (c : Numeric) (ds : List ℕ) (xs : List Sample) :
    sameValues (chars s) (.array (.numeric c) ds xs) = false ∧
    sameValues (chars s) (.array .logical ds xs) = false := by
  simp [sameValues, chars, normal]

theorem control_and_case :
    utf16 (String.singleton (Char.ofNat 2)) = [2] ∧
    isequal (chars (String.singleton (Char.ofNat 2))) (dbl 2) = true ∧
    sameValues (chars (String.singleton (Char.ofNat 2))) (dbl 2) = false ∧
    isequal (chars "a") (chars "A") = false ∧
    isequaln (chars "a") (chars "A") = false ∧
    sameValues (chars "a") (chars "A") = false := by
  simp only [isequal, isequaln, hasNaN, sameValues, chars, dbl, scalar, normal]
  decide +kernel

/-- Match a decoded MATLAB character array exactly by its dimensions and
UTF-16 row. This also specifies when nonmatching arrays are skipped. -/
theorem char_array_name (k : String) (ds : List ℕ) (xs : List Sample) :
    nameIs (.array .char ds xs) k = true ↔
      shape ds = (if (utf16 k).isEmpty then [0,0] else [1,(utf16 k).length]) ∧
      xs.map Sample.canonical = (utf16 k).map fun n : ℕ => integer n := by
  change sameValues (.array .char ds xs) (chars k) = true ↔ _
  simp only [sameValues, text_snapshot, normal, beq_iff_eq]
  simp

/-- A matching character row is a key even with further pairs to its right. -/
theorem char_array_lookup (k : String) (v : Value) (rest : List Value) :
    getVar k (.array .char (if (utf16 k).isEmpty then [0,0] else [1,(utf16 k).length])
      ((utf16 k).map fun n : ℕ => integer n) :: v :: rest) = v := by
  apply lookup_first
  rw [findKey]
  have hit : nameIs (.array .char (if (utf16 k).isEmpty then [0,0] else [1,(utf16 k).length])
      ((utf16 k).map fun n : ℕ => integer n)) k = true := by
    rw [char_array_name]
    split <;> simp [shape, Function.comp_def, integer, Sample.canonical]
  exact ite_eq_left hit

/-- The alternating-slot scan agrees with first-match association-list lookup
for every list length, including duplicate names and intervening defaults. -/
theorem findKey_all_pairs (k : String) (xs : Args) :
    findKey k (values xs) = xs.lookup k := by
  induction xs with
  | nil => rfl
  | cons pair xs ih =>
    rcases pair with ⟨name,v⟩
    change findKey k (chars name :: v :: values xs) = _
    rw [findKey, ih, List.lookup_cons]
    have commute : nameIs (chars name) k = (k == name) := by
      apply Bool.eq_iff_iff.mpr
      change (name == k) = true ↔ (k == name) = true
      simp only [beq_iff_eq]
      exact eq_comm
    rw [commute]
    cases k == name <;> rfl

theorem lookup_unbounded (k : String) (v : Value) (rest : List Value) :
    getVar k (chars k :: v :: rest) = v := by
  apply lookup_first
  have hit : nameIs (chars k) k = true := by
    change (k == k) = true
    simp
  simp [findKey, hit]

/-- A saved field equals v precisely when the final write to that field stores
v. Both library and nonlibrary saves have the same parameter semantics. -/
theorem parameter_last (e : Context) (xs : Args) (k : String) (v : Value) :
    parameter (save e xs) k = some v ↔
      ∃ before after : Args, xs = before ++ (k,v) :: after ∧ ∀ p ∈ after, k ≠ p.1 := by
  have writes : (save e xs).parameters = some xs := by cases h : e.library <;> simp [save,h]
  simp only [parameter, writes, Option.bind_some, List.lookup_eq_some_iff]
  constructor
  · rintro ⟨l,r,h,hn⟩
    refine ⟨r.reverse,l.reverse,?_,?_⟩
    · simpa [List.append_assoc] using congrArg List.reverse h
    · simpa using hn
  · rintro ⟨l,r,rfl,hn⟩
    exact ⟨r.reverse,l.reverse,by simp [List.append_assoc],by simpa using hn⟩

/-- The lookup and save operations deliberately give opposite precedence to
duplicate names. The five trailing pairs also exercise a long direct hit. -/
theorem repeated_writes (e : Context) :
    parameter (save e [("replication",dbl 1),("replication",dbl 2)]) "replication" = some (dbl 2) ∧
    getVar "replication" (values [("replication",dbl 1),("replication",dbl 2),
      ("a",dbl 3),("b",dbl 4),("c",dbl 5),("d",dbl 6)]) = dbl 1 := by
  constructor
  · unfold save
    split <;> rfl
  · exact lookup_first _ _ _ rfl

end Casper.Blocks.BusReplicateResolved.Mask
