import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts
import CasperLean.Blocks.BiplexCplxUnscramblerFamilyStorageAligned

/-! The selected storage decision is an explicit resolved input. This includes
the source-generated FFTSize=1/BRAM mode when finite-precision evaluation makes
the coefficient threshold zero. MATLAB's numerical evaluator is not modeled;
every resulting Boolean storage choice is represented by the concrete runner.
-/
namespace Casper.BiplexCplxUnscrambler

open Casper.Blocks Casper.HW

/-- Fresh/source-generated execution after the initializer's storage comparison
has been resolved. The empty branch does not acquire a physical interface. -/
def executeWithStorage (r : RawParameters) (d bram : Bool)
    (ins : Array BcuStream) (T : Nat) : Option (Array BcuStream) :=
  match resolve r d with
  | .cleared => some #[]
  | .outsideCounterWidth => none
  | .outsideLatencyDomain => none
  | .childRejected => none
  | .active p => some (Storage.run p bram ins T)

theorem execute_with_storage_empty (r : RawParameters) (d bram : Bool)
    (ins : Array BcuStream) (T : Nat) (hz : r.fftSize = 0) :
    executeWithStorage r d bram ins T = some #[] := by
  simp [executeWithStorage, zero_priority r d hz]

theorem execute_with_storage_positive (r : RawParameters) (d bram : Bool)
    (ins : Array BcuStream) (T : Nat)
    (hf : 0 < r.fftSize) (hb : 0 ≤ r.bramLatency) (hc : childFits r) :
    executeWithStorage r d bram ins T =
      some (Storage.run (normalized r d) bram ins T) := by
  simp [executeWithStorage, positive_resolves r d hf hb hc]

/-- Every populated resolved storage mode satisfies the independently defined
state contract. The actual circuit interpreter composes primitive and generated
child runs; none of the output specification functions call that interpreter. -/
theorem full_contract_with_storage (r : RawParameters) (d bram : Bool)
    (ins : Array BcuStream) (T : Nat) (ty : Ty)
    (rst en : Nat → Bool) (x y : Nat → Nat)
    (hf : 0 < r.fftSize) (hb : 0 ≤ r.bramLatency) (hc : childFits r)
    (H : InputPrefix (normalized r d) ins T ty rst en x y) (t : Nat) (ht : t ≤ T) :
    ∃ outs : Array BcuStream,
      executeWithStorage r d bram ins T = some outs ∧
      outs.size = (if (normalized r d).async then 4 else 3) ∧
      (∀ q : Bool, (outs[if q then 1 else 0]?.bind (·[t]?)).getD none =
        some ⟨ty, Storage.outputData (normalized r d) (normalized_positive r d hf)
          bram ty rst en x y q t⟩) ∧
      (outs[2]?.bind (·[t]?)).getD none =
        some (syncTV (Storage.outputSync (normalized r d) (normalized_positive r d hf)
          bram rst en t)) ∧
      ((normalized r d).async = true → (outs[3]?.bind (·[t]?)).getD none =
        some (syncTV (Storage.outputValid (normalized r d) bram en t))) := by
  refine ⟨Storage.run (normalized r d) bram ins T,
    execute_with_storage_positive r d bram ins T hf hb hc, ?_⟩
  exact Storage.all_history_contract (normalized r d) (normalized_positive r d hf)
    bram ins T ty rst en x y H t ht

/-- Exact exponent arithmetic chooses a particular resolved drawing. -/
def execute (r : RawParameters) (d : Bool) (ins : Array BcuStream) (T : Nat) :
    Option (Array BcuStream) :=
  executeWithStorage r d (signedStorageThreshold r.fftSize.toNat r.coeffsBitLimit) ins T

theorem exact_storage_runner_bridge (r : RawParameters) (d : Bool)
    (ins : Array BcuStream) (T : Nat)
    (hf : 0 < r.fftSize) (hb : 0 ≤ r.bramLatency) (hc : childFits r) :
    execute r d ins T = some (Storage.run (normalized r d) (bcuBramMap (normalized r d)) ins T) := by
  rw [execute,signed_threshold_normalized r d,execute_with_storage_positive r d _ ins T hf hb hc]

/-- The two resolved size-one modes remain distinct. In particular the BRAM
mode uses two map clocks even though its exact-arithmetic counterpart is LUT. -/
theorem size_one_storage_modes (r : RawParameters) (d : Bool) (hf : r.fftSize = 1) :
    Storage.latency (normalized r d) false = 0 ∧
      Storage.latency (normalized r d) true = 2 := by
  simp [Storage.latency, normalized, hf]

theorem executeWithStorage_eq (r : RawParameters) (d bram : Bool)
    (ins : Array BcuStream) (T : Nat) :
    executeWithStorage r d bram ins T = (
      match resolve r d with
      | .cleared => some #[]
      | .outsideCounterWidth => none
      | .outsideLatencyDomain => none
      | .childRejected => none
      | .active p => some (Storage.run p bram ins T)) := rfl

theorem execute_eq (r : RawParameters) (d : Bool) (ins : Array BcuStream) (T : Nat) :
    execute r d ins T = (
      executeWithStorage r d (signedStorageThreshold r.fftSize.toNat r.coeffsBitLimit) ins T) := rfl

end Casper.BiplexCplxUnscrambler

namespace Casper.BiplexCplxUnscrambler.Mask

/-- Tags of evaluated MATLAB arrays. A real component is the exact value
after conversion to its storage format. The complexity flag records isreal
independently of whether all imaginary components happen to be zero. -/
inductive Kind where
  | logical | double | single | int8 | uint8 | int16 | uint16 | int32 | uint32 | int64 | uint64
  | char
  deriving DecidableEq, BEq

inductive Component where
  | finite (x : Rat) | nan | posInf | negInf
  deriving DecidableEq, BEq

structure Number where
  re : Component
  im : Component := .finite 0
  deriving DecidableEq, BEq

/-- Dimensions are the canonical MATLAB size vector, in column-major order.
A singleton is [1,1]. Zero axes, including interior axes, are retained. -/
inductive Value where
  | array (kind : Kind) (isComplex : Bool) (dims : List Nat) (data : List Number)
  | cell (dims : List Nat) (values : List Value)

def units (c : Char) : List Nat :=
  if c.toNat < 65536 then [c.toNat]
  else [55296 + (c.toNat - 65536) / 1024, 56320 + (c.toNat - 65536) % 1024]

def rowShape (n : Nat) : List Nat :=
  if n = 0 then [0,0] else [1,n]

def text (s : String) : Value :=
  let u := s.toList.flatMap units
  .array .char false (rowShape u.length) (u.map fun k => { re := .finite k })

def scalar (k : Kind) (x : Rat) : Value :=
  .array k false [1,1] [{ re := .finite x }]

def num (x : Rat) : Value :=
  scalar .double x

def vector (xs : List Int) : Value :=
  .array .double false (rowShape xs.length) (xs.map fun i => { re := .finite i })

def nanValue : Value :=
  .array .double false [1,1] [{ re := .nan }]

def empty (v : Value) : Bool :=
  match v with
  | .array _ _ dims _ | .cell dims _ => dims.contains 0

def sameClass (a b : Value) : Bool :=
  match a,b with
  | .array k _ _ _, .array l _ _ _ => k == l
  | .cell _ _, .cell _ _ => true
  | _,_ => false

def numericEq (nanOK : Bool) (a b : Number) : Bool :=
  a == b && (nanOK || (a.re != .nan && a.im != .nan))

mutual
def equalValue (strict nanOK : Bool) (a b : Value) : Bool :=
  match a,b with
  | .array k _ d xs, .array l _ e ys =>
    (!strict || k == l) && d == e && xs.length == ys.length &&
      (xs.zip ys).all (fun z => numericEq nanOK z.1 z.2)
  | .cell d xs, .cell e ys => d == e && equalCells strict nanOK xs ys
  | _,_ => false
termination_by structural a

def equalCells (strict nanOK : Bool) (xs ys : List Value) : Bool :=
  match xs,ys with
  | [],[] => true
  | a::as',b::bs => equalValue strict nanOK a b && equalCells strict nanOK as' bs
  | _,_ => false
termination_by structural xs
end

def isequal (a b : Value) : Bool :=
  equalValue false false a b

def isequaln (a b : Value) : Bool :=
  equalValue false true a b

def sameValues (a b : Value) : Bool :=
  equalValue true true a b

abbrev Args := List (String × Value)

def serialize (args : Args) : List Value :=
  args.flatMap fun x => [text x.1,x.2]

def packed (args : Args) : Value :=
  let xs := serialize args
  .cell (rowShape xs.length) xs

def isName (s : String) (v : Value) : Bool :=
  sameValues (text s) v

def direct (name : String) : List Value → Option Value
  | key::v::tail => if isName name key then some v else direct name tail
  | _ => none

mutual
/-- Seek the first defaults cell only after searching the entire current
layer. Nested values are read from the serialized cell itself. -/
def lookup (name : String) (xs : List Value) : Value :=
  match direct name xs with
  | some v => v
  | none =>
    match xs with
    | key::v::tail =>
      if isName "defaults" key then
        descend name v
      else lookup name tail
    | _ => nanValue
termination_by structural xs

def descend (name : String) (v : Value) : Value :=
  match v with
  | .cell _ sub => lookup name sub
  | _ => nanValue
termination_by structural v
end

def getVar (name : String) (args : Args) : Value :=
  lookup name (serialize args)

/-- validateattributes(..., scalar, real, finite, integer) with optional
logical coercion. Only the one-by-one shape is a scalar. -/
def integer (logicalOK : Bool) (v : Value) : Option Int :=
  match v with
  | .array k false [1,1] [⟨.finite x,.finite y⟩] =>
    if k != .char && (logicalOK || k != .logical) && x.den == 1 && y == 0
    then some x.num else none
  | _ => none

def natural (logicalOK : Bool) (v : Value) : Option Nat :=
  (integer logicalOK v).bind fun n => if n < 0 then none else some n.toNat

def parentDefaults : Args :=
  [("FFTSize",num 2),("bram_latency",num 2),("coeffs_bit_limit",num 8),("async",text "off")]

def parentMask : Args :=
  [("FFTSize",num 0),("bram_latency",num 3),("coeffs_bit_limit",num 8),("async",text "off")]

def withDefaults (defs args : Args) : Args :=
  ("defaults",packed defs)::args

def parentKey (args : Args) : Args :=
  withDefaults parentDefaults ([("draw_version",num 2),("vmc_parameter_version",num 1)] ++ args)

def barrelDefaults : Args :=
  [("n_inputs",num 1),("async",text "off"),("reg_retiming",text "on"),("draw_version",num 3)]

def reorderDefaults : Args :=
  [("drawing_version",num 1),("map",vector [0,7,1,3,2,5,6,4]),("n_bits",num 0),
   ("map_latency",num 2),("bram_latency",num 1),("fanout_latency",num 0),
   ("n_inputs",num 1),("double_buffer",num 0),("software_controlled",text "off"),
   ("bram_map",text "on")]

def replicateDefaults : Args :=
  [("replication",num 8),("csp_latency",num 4),("misc",text "on"),("implementation",text "core")]

def createDefaults : Args :=
  [("inputNum",num 2)]

def expandDefaults : Args :=
  [("mode",text "divisions of equal size"),("outputNum",num 2),("outputWidth",num 8),
   ("outputBinaryPt",num 7),("outputArithmeticType",num 1),("outputToWorkspace",text "off"),
   ("variablePrefix",text "out"),("outputToModelAsWell",text "off"),
   ("block_version",num 1),("draw_version",num 3)]

theorem comparison_modes (a b : Value) :
    isequal a b = equalValue false false a b ∧
    isequaln a b = equalValue false true a b ∧
    sameValues a b = equalValue true true a b := ⟨rfl,rfl,rfl⟩

theorem cell_comparison (s n : Bool) (d e : List Nat) (xs ys : List Value) :
    equalValue s n (.cell d xs) (.cell e ys) = (d == e && equalCells s n xs ys) := by
  rw [equalValue]

theorem recursive_comparison (s n : Bool) (a b : Value) (xs ys : List Value) :
    equalCells s n (a::xs) (b::ys) =
      (equalValue s n a b && equalCells s n xs ys) := by rw [equalCells]

theorem array_comparison (s n : Bool) (k l : Kind) (z w : Bool)
    (d e : List Nat) (xs ys : List Number) :
    equalValue s n (.array k z d xs) (.array l w e ys) =
      ((!s || k == l) && d == e && xs.length == ys.length &&
        (xs.zip ys).all (fun pair => numericEq n pair.1 pair.2)) := by rw [equalValue]

/-- Distinct containers cannot compare equal, even if both are empty.
This applies in both directions and in every comparison mode. -/
theorem mixed_comparison (strict nanOK : Bool) (k : Kind) (z : Bool)
    (d e : List Nat) (xs : List Number) (ys : List Value) :
    equalValue strict nanOK (.array k z d xs) (.cell e ys) = false ∧
    equalValue strict nanOK (.cell e ys) (.array k z d xs) = false :=
  ⟨rfl, rfl⟩

theorem comparison_examples :
    isequal (text "A") (num 65) = true ∧
    isequaln (text "😀") (vector [55357,56832]) = true ∧
    isequal nanValue nanValue = false ∧ sameValues nanValue nanValue = true ∧
    sameValues (num 3) (.array .double true [1,1] [{re := .finite 3}]) = true ∧
    isequal (scalar .uint64 3) (num 3) = true ∧
    sameValues (packed [("k",scalar .uint64 3)]) (packed [("k",num 3)]) = false ∧
    sameValues (.cell [0,2] []) (.cell [2,0] []) = false ∧
    isequaln (vector []) (.array .single false [0,2] []) = false := by decide

theorem lookup_examples :
    getVar "x" [("defaults",packed [("defaults",packed [("x",num 5)])])] = num 5 ∧
    getVar "x" [("defaults",packed [("x",num 3)]),("x",num 1),("x",num 2)] = num 1 ∧
    getVar "missing" [] = nanValue := by
  exact ⟨rfl,rfl,rfl⟩

end Casper.BiplexCplxUnscrambler.Mask

namespace Casper.BiplexCplxUnscrambler.Mask

structure Cache where
  version : Value := nanValue
  state : Option Int := none
  snapshot : Value := .cell [0,0] []
  parameters : Args := []
  persistent : Bool := false

/-- The external hash is always applied to the same ordered, evaluated key
as the snapshot. A collision cannot substitute for a typed match. -/
def sameState (hash : Value → Int) (c : Cache) (key : Args) : Bool :=
  isequal c.version (num 3) && c.state == some (hash (packed key)) &&
    sameValues c.snapshot (packed key)

def put (fields : Args) (pair : String × Value) : Args :=
  pair :: fields.filter (fun x => x.1 != pair.1)

def matchFields (strict : Bool) (old args : Args) : Bool :=
  old.length == args.length && args.all fun pair =>
    match old.lookup pair.1 with
    | some v => (!strict || sameClass v pair.2) && isequaln v pair.2
    | none => false

def sameStateExact (hash : Value → Int) (c : Cache) (key : Args) : Bool :=
  sameState hash c key && matchFields true c.parameters key

def saveState (hash : Value → Int) (library : Bool) (old : Cache)
    (separate : Option Args) (args : Args) : Cache :=
  let key := separate.getD args
  let fields := args.foldl put []
  if library then { parameters := fields, persistent := true }
  else if separate.isSome && old.persistent && matchFields true old.parameters fields &&
      sameState hash old key then old
  else { version := num 3, state := some (hash (packed key)), snapshot := packed key,
         parameters := fields, persistent := true }

def invalidate (c : Cache) : Cache :=
  { c with state := none }

theorem invalidated_misses (hash : Value → Int) (c : Cache) (key : Args) :
    sameState hash (invalidate c) key = false ∧
    (invalidate c).parameters = c.parameters := by simp [sameState,invalidate]

theorem collision_rejected (hash : Value → Int) (c : Cache) (key : Args)
    (h : sameValues c.snapshot (packed key) = false) :
    sameState hash c key = false := by simp [sameState,h]

theorem save_snapshot (hash : Value → Int) (old : Cache) (key : Args) :
    (saveState hash false old none key).version = num 3 ∧
    (saveState hash false old none key).state = some (hash (packed key)) ∧
    (saveState hash false old none key).snapshot = packed key := ⟨rfl,rfl,rfl⟩

structure Candidate where
  parent : String
  name : String
  isBlock : Bool
  handle : Rat

def handles (parent name : String) (hits : List Candidate) : List Rat :=
  let directHits := hits.filter fun x => x.isBlock && x.name == name && x.parent == parent
  (directHits.map Candidate.handle).eraseDups.insertionSort (· ≤ ·)

inductive Reuse where
  | add (path : String)
  | set (handle : Rat)
  | replace (handle : Rat) (path : String)
  | multiple
  deriving DecidableEq

def reuseBlock (parent name : String) (hits : List Candidate)
    (sourceMatches : Rat → Bool) (force : Bool) : Reuse :=
  let path := parent ++ "/" ++ String.ofList (name.toList.flatMap (fun c => if c = '/' then ['/','/'] else [c]))
  match handles parent name hits with
  | [] => .add path
  | [h] => if sourceMatches h || force then .set h else .replace h path
  | _ => .multiple

theorem handle_order :
    handles "p" "n" [⟨"p","n",true,7⟩,⟨"p","n",true,2⟩,⟨"p","n",true,7⟩,
      ⟨"p","n",false,1⟩,⟨"","n",true,0⟩,⟨"p","x",true,4⟩] = [2,7] ∧
    reuseBlock "p" "a/b" [] (fun _ => false) false = .add "p/a//b" := by
  constructor
  · decide +kernel
  · rfl

/-- Evaluated empty-mask rechecks are a host input. A failed re-evaluation
or a nonempty result aborts before the snapshot test. -/
structure Context where
  correct : Bool := true
  library : Bool := false
  old : Cache := {}
  hash : Value → Int
  emptyOK : String → Bool := fun _ => true
  redrawOK : Bool := true

def emptiesOK (ctx : Context) (args : Args) : Bool :=
  args.all (fun x => !empty x.2 || ctx.emptyOK x.1)

inductive Action where
  | wrongMask | unsupported | invalid | evaluationError | reuse | failed | cleared | active
  deriving BEq, DecidableEq

structure Outcome where
  action : Action
  cache : Cache
  resolved : Option RawParameters := none

def redraw (ctx : Context) (key : Args) (ok cleared : Bool) : Outcome :=
  if !ok then ⟨.failed,invalidate ctx.old,none⟩
  else ⟨if cleared then .cleared else .active,saveState ctx.hash ctx.library ctx.old none key,none⟩

def checkCache (ctx : Context) (key : Args) (exactFields : Bool) : Option Outcome :=
  if !emptiesOK ctx key then some ⟨.evaluationError,ctx.old,none⟩
  else if (if exactFields then sameStateExact ctx.hash ctx.old key else sameState ctx.hash ctx.old key)
    then some ⟨.reuse,ctx.old,none⟩
  else none

def parent (ctx : Context) (args : Args) : Outcome :=
  let read := fun s => getVar s (withDefaults parentDefaults args)
  if !ctx.correct then ⟨.wrongMask,ctx.old,none⟩ else
  match integer true (read "FFTSize"),integer true (read "coeffs_bit_limit") with
  | some f,some limit =>
    let b := natural true (read "bram_latency")
    if f ≠ 0 ∧ b = none then ⟨.invalid,ctx.old,none⟩ else
    let key := parentKey args
    match checkCache ctx key false with
    | some hit => hit
    | none =>
      let r : RawParameters := ⟨f,b.getD 0,limit,if isName "on" (read "async") then "on" else "off"⟩
      if f < 0 then ⟨.unsupported,invalidate ctx.old,none⟩ else
      let ok := ctx.redrawOK && (f == 0 || decide (childFits r))
      { redraw ctx key ok (f == 0) with resolved := some r }
  | _,_ => ⟨.unsupported,ctx.old,none⟩

theorem mask_first (ctx : Context) (args : Args) (h : ctx.correct = false) :
    parent ctx args = ⟨.wrongMask,ctx.old,none⟩ := by simp [parent,h]

theorem validation_before_cache (ctx : Context) (args : Args) (f limit : Int)
    (hc : ctx.correct = true) (hn : f ≠ 0)
    (hf : integer true (getVar "FFTSize" (withDefaults parentDefaults args)) = some f)
    (hl : integer true (getVar "coeffs_bit_limit" (withDefaults parentDefaults args)) = some limit)
    (hb : natural true (getVar "bram_latency" (withDefaults parentDefaults args)) = none) :
    parent ctx args = ⟨.invalid,ctx.old,none⟩ := by
  simp [parent,hc,hf,hl,hn,hb]

theorem validation_examples :
    natural true (scalar .logical 1) = some 1 ∧
    natural false (scalar .logical 1) = none ∧
    natural true (num (-1)) = none ∧ natural true (num ⟨3,2,by decide,by decide⟩) = none ∧
    natural true (.array .double true [1,1] [{re := .finite 2}]) = none ∧
    natural true (.array .double false [1,1] [{re := .posInf}]) = none ∧
    natural true nanValue = none ∧ natural true (vector [1,2]) = none := by decide

end Casper.BiplexCplxUnscrambler.Mask

namespace Casper.BiplexCplxUnscrambler.Mask

inductive Helper where
  | barrel | reorder | replicate | create | expand
  deriving BEq, DecidableEq

def defaults (h : Helper) : Args :=
  match h with
  | .barrel => barrelDefaults
  | .reorder => reorderDefaults
  | .replicate => replicateDefaults
  | .create => createDefaults
  | .expand => expandDefaults

def helperKey (h : Helper) (args : Args) : Args :=
  withDefaults (defaults h) (if h = .reorder then ("draw_version",num 5)::args else args)

def isNumeric (v : Value) : Bool :=
  match v with
  | .array k _ _ _ => k != .logical && k != .char
  | _ => false

def mapEntries (v : Value) : Option (List Nat) :=
  match v with
  | .array k false [m,n] xs =>
    if k == .char || (m != 1 && n != 1) || xs.length != m*n then none
    else xs.mapM fun x => natural true (.array k false [1,1] [x])
  | _ => none

/-- Cycle lengths combined by lcm. Revisiting a cycle from another starting
index leaves its lcm unchanged. Empty inputs return one before validation. -/
def checkedOrder (v : Value) : Option Nat :=
  if empty v then some 1 else
  (mapEntries v).bind fun xs =>
    if xs.mergeSort (· ≤ ·) == List.range xs.length then Casper.Blocks.computeOrder xs else none

def dimension (v : Value) : Option Nat :=
  (natural true v).filter (· > 0)

def delay (v : Value) : Option Nat :=
  (natural true v).filter (· ≤ 2147483647)

/-- The parent always requests the single-buffer, non-software mode.
Guard order follows reorder_init before any reuse or invalidation. -/
def reorderOK (read : String → Value) : Bool :=
  if empty (read "map") then true else
  (do
    let m ← delay (read "map_latency")
    let b ← delay (read "bram_latency")
    let f ← delay (read "fanout_latency")
    let count ← dimension (read "n_inputs")
    let xs ← mapEntries (read "map")
    let bits := Nat.log2 (xs.length-1) + 1
    guard (xs.length == 1 || 2^bits == xs.length)
    guard (natural true (read "double_buffer") == some 0)
    let order ← checkedOrder (read "map")
    let rep := if count ≤ 1 then 0 else Nat.log2 (count-1) + 1
    let pre := m + 1 + (if order = 2 then 0 else 1)
    pure (decide (b + f ≤ 2147483647 ∧ pre + rep ≤ 2147483647)) : Option Bool).getD false

/-- Equal divisions with output logging off, as drawn by reorder. The
division check is exact even on the flintmax boundary. -/
def expandOK (read : String → Value) : Bool :=
  (do
    let count ← natural false (read "outputNum")
    let width ← natural false (read "outputWidth")
    let bp ← integer false (read "outputBinaryPt")
    let kind ← natural false (read "outputArithmeticType")
    guard (count > 0 && width > 0 && width ≤ 9007199254740992)
    guard (count ≤ 9007199254740992 / width)
    guard (bp ≤ width && [0,1,2,9].contains kind)
    pure (kind != 2 || (width == 1 && bp == 0)) : Option Bool).getD false

def validate (h : Helper) (args : Args) : Bool :=
  let read := fun s => getVar s (withDefaults (defaults h) args)
  match h with
  | .barrel => (natural true (read "n_inputs")).isSome
  | .create => (natural false (read "inputNum")).isSome
  | .replicate => empty (read "replication") || (natural true (read "replication")).isSome
  | .reorder => reorderOK read
  | .expand => expandOK read

def clears (h : Helper) (args : Args) : Bool :=
  let read := fun s => getVar s (withDefaults (defaults h) args)
  match h with
  | .barrel => natural true (read "n_inputs") == some 0
  | .replicate => empty (read "replication") || natural true (read "replication") == some 0
  | .reorder => empty (read "map")
  | .create => natural false (read "inputNum") == some 0
  | .expand => false

def helper (ctx : Context) (h : Helper) (args : Args) : Outcome :=
  let key := helperKey h args
  let hit := checkCache ctx key (decide (h = .expand))
  if h = .barrel ∧ hit.isSome then hit.getD ⟨.failed,ctx.old,none⟩
  else if !ctx.correct then ⟨.wrongMask,ctx.old,none⟩
  else if !validate h args then ⟨.invalid,ctx.old,none⟩
  else match hit with
    | some outcome => outcome
    | none => redraw ctx key ctx.redrawOK (clears h args)

theorem helpers_validate_first (ctx : Context) (h : Helper) (args : Args)
    (hc : ctx.correct = true) (hn : h ≠ .barrel) (hv : validate h args = false) :
    helper ctx h args = ⟨.invalid,ctx.old,none⟩ := by
  simp [helper,hc,hn,hv]

theorem barrel_cache_first (ctx : Context) (args : Args) (out : Outcome)
    (hh : checkCache ctx (helperKey .barrel args) false = some out) :
    helper ctx .barrel args = out := by simp [helper,hh]

theorem defaults_recursion (name : String) (dims : List Nat) (xs : List Value) :
    descend name (.cell dims xs) = lookup name xs := by rw [descend]

theorem first_match (name : String) (xs : List Value) (v : Value)
    (h : direct name xs = some v) : lookup name xs = v := by
  cases xs with
  | nil => simp [direct] at h
  | cons k rest =>
    cases rest with
    | nil => simp [direct] at h
    | cons a tail => rw [lookup,h]

/-- After a direct miss, keep searching for the first defaults pair
past each unrelated key in the serialized argument list. -/
theorem lookup_skip (name : String) (key v : Value) (tail : List Value)
    (miss : direct name (key :: v :: tail) = none) (other : isName "defaults" key = false) :
    lookup name (key :: v :: tail) = lookup name tail := by
  rw [lookup, miss]
  simp only [other, Bool.false_eq_true, ↓reduceIte]

theorem serialized_defaults (name : String) (dims : List Nat) (xs tail : List Value)
    (h : direct name (text "defaults" :: .cell dims xs :: tail) = none) :
    lookup name (text "defaults" :: .cell dims xs :: tail) = lookup name xs := by
  rw [lookup,h]
  exact defaults_recursion name dims xs

theorem units_eq (c : Char) :
    units c = (
      if c.toNat < 65536 then [c.toNat]
      else [55296 + (c.toNat - 65536) / 1024, 56320 + (c.toNat - 65536) % 1024]) := rfl

theorem rowShape_eq (n : Nat) :
    rowShape n = (
      if n = 0 then [0,0] else [1,n]) := rfl

theorem text_eq (s : String) :
    text s = (
      let u := s.toList.flatMap units
      .array .char false (rowShape u.length) (u.map fun k => { re := .finite k })) := rfl

theorem scalar_eq (k : Kind) (x : Rat) :
    scalar k x = (
      .array k false [1,1] [{ re := .finite x }]) := rfl

theorem num_eq (x : Rat) :
    num x = (
      scalar .double x) := rfl

theorem vector_eq (xs : List Int) :
    vector xs = (
      .array .double false (rowShape xs.length) (xs.map fun i => { re := .finite i })) := rfl

theorem nanValue_eq :
    nanValue = (
      .array .double false [1,1] [{ re := .nan }]) := rfl

theorem empty_eq (v : Value) :
    empty v = (
      match v with
      | .array _ _ dims _ | .cell dims _ => dims.contains 0) := rfl

theorem sameClass_eq (a b : Value) :
    sameClass a b = (
      match a,b with
      | .array k _ _ _, .array l _ _ _ => k == l
      | .cell _ _, .cell _ _ => true
      | _,_ => false) := rfl

theorem numericEq_eq (nanOK : Bool) (a b : Number) :
    numericEq nanOK a b = (
      a == b && (nanOK || (a.re != .nan && a.im != .nan))) := rfl

theorem isequal_eq (a b : Value) :
    isequal a b = (
      equalValue false false a b) := rfl

theorem isequaln_eq (a b : Value) :
    isequaln a b = (
      equalValue false true a b) := rfl

theorem sameValues_eq (a b : Value) :
    sameValues a b = (
      equalValue true true a b) := rfl

theorem serialize_eq (args : Args) :
    serialize args = (
      args.flatMap fun x => [text x.1,x.2]) := rfl

theorem packed_eq (args : Args) :
    packed args = (
      let xs := serialize args
      .cell (rowShape xs.length) xs) := rfl

theorem isName_eq (s : String) (v : Value) :
    isName s v = (
      sameValues (text s) v) := rfl

theorem getVar_eq (name : String) (args : Args) :
    getVar name args = (
      lookup name (serialize args)) := rfl

theorem integer_eq (logicalOK : Bool) (v : Value) :
    integer logicalOK v = (
      match v with
      | .array k false [1,1] [⟨.finite x,.finite y⟩] =>
        if k != .char && (logicalOK || k != .logical) && x.den == 1 && y == 0
        then some x.num else none
      | _ => none) := rfl

theorem natural_eq (logicalOK : Bool) (v : Value) :
    natural logicalOK v = (
      (integer logicalOK v).bind fun n => if n < 0 then none else some n.toNat) := rfl

theorem parentDefaults_eq :
    parentDefaults = (
      [("FFTSize",num 2),("bram_latency",num 2),("coeffs_bit_limit",num 8),("async",text "off")]) := rfl

theorem parentMask_eq :
    parentMask = (
      [("FFTSize",num 0),("bram_latency",num 3),("coeffs_bit_limit",num 8),("async",text "off")]) := rfl

theorem withDefaults_eq (defs args : Args) :
    withDefaults defs args = (
      ("defaults",packed defs)::args) := rfl

theorem parentKey_eq (args : Args) :
    parentKey args = (
      withDefaults parentDefaults ([("draw_version",num 2),("vmc_parameter_version",num 1)] ++ args)) := rfl

theorem barrelDefaults_eq :
    barrelDefaults = (
      [("n_inputs",num 1),("async",text "off"),("reg_retiming",text "on"),("draw_version",num 3)]) := rfl

theorem reorderDefaults_eq :
    reorderDefaults = (
      [("drawing_version",num 1),("map",vector [0,7,1,3,2,5,6,4]),("n_bits",num 0),
       ("map_latency",num 2),("bram_latency",num 1),("fanout_latency",num 0),
       ("n_inputs",num 1),("double_buffer",num 0),("software_controlled",text "off"),
       ("bram_map",text "on")]) := rfl

theorem replicateDefaults_eq :
    replicateDefaults = (
      [("replication",num 8),("csp_latency",num 4),("misc",text "on"),("implementation",text "core")]) := rfl

theorem createDefaults_eq :
    createDefaults = (
      [("inputNum",num 2)]) := rfl

theorem expandDefaults_eq :
    expandDefaults = (
      [("mode",text "divisions of equal size"),("outputNum",num 2),("outputWidth",num 8),
       ("outputBinaryPt",num 7),("outputArithmeticType",num 1),("outputToWorkspace",text "off"),
       ("variablePrefix",text "out"),("outputToModelAsWell",text "off"),
       ("block_version",num 1),("draw_version",num 3)]) := rfl

theorem sameState_eq (hash : Value → Int) (c : Cache) (key : Args) :
    sameState hash c key = (
      isequal c.version (num 3) && c.state == some (hash (packed key)) &&
        sameValues c.snapshot (packed key)) := rfl

theorem put_eq (fields : Args) (pair : String × Value) :
    put fields pair = (
      pair :: fields.filter (fun x => x.1 != pair.1)) := rfl

theorem matchFields_eq (strict : Bool) (old args : Args) :
    matchFields strict old args = (
      old.length == args.length && args.all fun pair =>
        match old.lookup pair.1 with
        | some v => (!strict || sameClass v pair.2) && isequaln v pair.2
        | none => false) := rfl

theorem sameStateExact_eq (hash : Value → Int) (c : Cache) (key : Args) :
    sameStateExact hash c key = (
      sameState hash c key && matchFields true c.parameters key) := rfl

theorem saveState_eq (hash : Value → Int) (library : Bool) (old : Cache)
    (separate : Option Args) (args : Args) :
    saveState hash library old separate args = (
      let key := separate.getD args
      let fields := args.foldl put []
      if library then { parameters := fields, persistent := true }
      else if separate.isSome && old.persistent && matchFields true old.parameters fields &&
          sameState hash old key then old
      else { version := num 3, state := some (hash (packed key)), snapshot := packed key,
             parameters := fields, persistent := true }) := rfl

theorem invalidate_eq (c : Cache) :
    invalidate c = (
      { c with state := none }) := rfl

theorem handles_eq (parent name : String) (hits : List Candidate) :
    handles parent name hits = (
      let directHits := hits.filter fun x => x.isBlock && x.name == name && x.parent == parent
      (directHits.map Candidate.handle).eraseDups.insertionSort (· ≤ ·)) := rfl

theorem reuseBlock_eq (parent name : String) (hits : List Candidate)
    (sourceMatches : Rat → Bool) (force : Bool) :
    reuseBlock parent name hits sourceMatches force = (
      let path := parent ++ "/" ++ String.ofList (name.toList.flatMap (fun c => if c = '/' then ['/','/'] else [c]))
      match handles parent name hits with
      | [] => .add path
      | [h] => if sourceMatches h || force then .set h else .replace h path
      | _ => .multiple) := rfl

theorem emptiesOK_eq (ctx : Context) (args : Args) :
    emptiesOK ctx args = (
      args.all (fun x => !empty x.2 || ctx.emptyOK x.1)) := rfl

theorem redraw_eq (ctx : Context) (key : Args) (ok cleared : Bool) :
    redraw ctx key ok cleared = (
      if !ok then ⟨.failed,invalidate ctx.old,none⟩
      else ⟨if cleared then .cleared else .active,saveState ctx.hash ctx.library ctx.old none key,none⟩) := rfl

theorem checkCache_eq (ctx : Context) (key : Args) (exactFields : Bool) :
    checkCache ctx key exactFields = (
      if !emptiesOK ctx key then some ⟨.evaluationError,ctx.old,none⟩
      else if (if exactFields then sameStateExact ctx.hash ctx.old key else sameState ctx.hash ctx.old key)
        then some ⟨.reuse,ctx.old,none⟩
      else none) := rfl

theorem parent_eq (ctx : Context) (args : Args) :
    parent ctx args = (
      let read := fun s => getVar s (withDefaults parentDefaults args)
      if !ctx.correct then ⟨.wrongMask,ctx.old,none⟩ else
      match integer true (read "FFTSize"),integer true (read "coeffs_bit_limit") with
      | some f,some limit =>
        let b := natural true (read "bram_latency")
        if f ≠ 0 ∧ b = none then ⟨.invalid,ctx.old,none⟩ else
        let key := parentKey args
        match checkCache ctx key false with
        | some hit => hit
        | none =>
          let r : RawParameters := ⟨f,b.getD 0,limit,if isName "on" (read "async") then "on" else "off"⟩
          if f < 0 then ⟨.unsupported,invalidate ctx.old,none⟩ else
          let ok := ctx.redrawOK && (f == 0 || decide (childFits r))
          { redraw ctx key ok (f == 0) with resolved := some r }
      | _,_ => ⟨.unsupported,ctx.old,none⟩) := rfl

theorem defaults_eq (h : Helper) :
    defaults h = (
      match h with
      | .barrel => barrelDefaults
      | .reorder => reorderDefaults
      | .replicate => replicateDefaults
      | .create => createDefaults
      | .expand => expandDefaults) := rfl

theorem helperKey_eq (h : Helper) (args : Args) :
    helperKey h args = (
      withDefaults (defaults h) (if h = .reorder then ("draw_version",num 5)::args else args)) := rfl

theorem isNumeric_eq (v : Value) :
    isNumeric v = (
      match v with
      | .array k _ _ _ => k != .logical && k != .char
      | _ => false) := rfl

theorem mapEntries_eq (v : Value) :
    mapEntries v = (
      match v with
      | .array k false [m,n] xs =>
        if k == .char || (m != 1 && n != 1) || xs.length != m*n then none
        else xs.mapM fun x => natural true (.array k false [1,1] [x])
      | _ => none) := rfl

theorem checkedOrder_eq (v : Value) :
    checkedOrder v = (
      if empty v then some 1 else
      (mapEntries v).bind fun xs =>
        if xs.mergeSort (· ≤ ·) == List.range xs.length then Casper.Blocks.computeOrder xs else none) := rfl

theorem dimension_eq (v : Value) :
    dimension v = (
      (natural true v).filter (· > 0)) := rfl

theorem delay_eq (v : Value) :
    delay v = (
      (natural true v).filter (· ≤ 2147483647)) := rfl

theorem reorderOK_eq (read : String → Value) :
    reorderOK read = (
      if empty (read "map") then true else
      (do
        let m ← delay (read "map_latency")
        let b ← delay (read "bram_latency")
        let f ← delay (read "fanout_latency")
        let count ← dimension (read "n_inputs")
        let xs ← mapEntries (read "map")
        let bits := Nat.log2 (xs.length-1) + 1
        guard (xs.length == 1 || 2^bits == xs.length)
        guard (natural true (read "double_buffer") == some 0)
        let order ← checkedOrder (read "map")
        let rep := if count ≤ 1 then 0 else Nat.log2 (count-1) + 1
        let pre := m + 1 + (if order = 2 then 0 else 1)
        pure (decide (b + f ≤ 2147483647 ∧ pre + rep ≤ 2147483647)) : Option Bool).getD false) := rfl

theorem expandOK_eq (read : String → Value) :
    expandOK read = (
      (do
        let count ← natural false (read "outputNum")
        let width ← natural false (read "outputWidth")
        let bp ← integer false (read "outputBinaryPt")
        let kind ← natural false (read "outputArithmeticType")
        guard (count > 0 && width > 0 && width ≤ 9007199254740992)
        guard (count ≤ 9007199254740992 / width)
        guard (bp ≤ width && [0,1,2,9].contains kind)
        pure (kind != 2 || (width == 1 && bp == 0)) : Option Bool).getD false) := rfl

theorem validate_eq (h : Helper) (args : Args) :
    validate h args = (
      let read := fun s => getVar s (withDefaults (defaults h) args)
      match h with
      | .barrel => (natural true (read "n_inputs")).isSome
      | .create => (natural false (read "inputNum")).isSome
      | .replicate => empty (read "replication") || (natural true (read "replication")).isSome
      | .reorder => reorderOK read
      | .expand => expandOK read) := rfl

theorem clears_eq (h : Helper) (args : Args) :
    clears h args = (
      let read := fun s => getVar s (withDefaults (defaults h) args)
      match h with
      | .barrel => natural true (read "n_inputs") == some 0
      | .replicate => empty (read "replication") || natural true (read "replication") == some 0
      | .reorder => empty (read "map")
      | .create => natural false (read "inputNum") == some 0
      | .expand => false) := rfl

theorem helper_eq (ctx : Context) (h : Helper) (args : Args) :
    helper ctx h args = (
      let key := helperKey h args
      let hit := checkCache ctx key (decide (h = .expand))
      if h = .barrel ∧ hit.isSome then hit.getD ⟨.failed,ctx.old,none⟩
      else if !ctx.correct then ⟨.wrongMask,ctx.old,none⟩
      else if !validate h args then ⟨.invalid,ctx.old,none⟩
      else match hit with
        | some outcome => outcome
        | none => redraw ctx key ctx.redrawOK (clears h args)) := rfl

end Casper.BiplexCplxUnscrambler.Mask

namespace Casper.BiplexCplxUnscrambler.Graph
open Casper.Blocks Casper.HW Mask

abbrev Settings := List (String × String)
abbrev Node := String × String × Settings
abbrev Edge := String × Nat × String × Nat

/-- Port numbers in source notation are one-based. Each path below is
relative to its enclosing subsystem. Positions are presentation metadata. -/
structure Circuit where
  nodes : List Node
  wires : List Edge
  callback : Option (Helper × Args) := none

abbrev Hierarchy := List (List String × Circuit)

def mount (name : String) (child : Hierarchy) : Hierarchy :=
  child.map fun pair => (name::pair.1,pair.2)

def port (name : String) (input : Bool) (index : Nat) : Node :=
  (name,if input then "built-in/Inport" else "built-in/Outport",[("Port",toString index)])

def delayNode (name : String) (cycles : Nat) : Node :=
  (name,"xbsIndex_r4/Delay",[("reg_retiming","on"),("latency",toString cycles)])

def reinterpretNode : Node :=
  ("reinterpret1","xbsIndex_r4/Reinterpret",[("force_arith_type","on"),("arith_type","Unsigned"),
    ("force_bin_pt","on"),("bin_pt","0")])

def create : Circuit :=
  ⟨[port "bus_out" false 1,port "in1" true 1,reinterpretNode],
   [("in1",1,"reinterpret1",1),("reinterpret1",1,"bus_out",1)],
   some (.create,[("inputNum",num 1)])⟩

def replicateBus : Hierarchy :=
  [([],⟨[port "in" true 1,("bussify","casper_library_flow_control/bus_create",[("inputNum","1")]),
      port "out" false 1],[("in",1,"bussify",1),("bussify",1,"out",1)],
      some (.replicate,[("replication",num 1),("csp_latency",num 0),
        ("implementation",text "core"),("misc",text "off")])⟩)] ++ mount "bussify" [([],create)]

def expand (width : Nat) (bit : Bool) : Circuit :=
  ⟨[port "bus_in" true 1,("slice1","xbsIndex_r4/Slice",
      [("boolean_output",Prim.onOff bit),("nbits",toString width),("bit1","0")])] ++
    (if bit then [] else [reinterpretNode]) ++ [port "msb_lsb_out1" false 1],
    [("bus_in",1,"slice1",1)] ++
    (if bit then [("slice1",1,"msb_lsb_out1",1)]
     else [("slice1",1,"reinterpret1",1),("reinterpret1",1,"msb_lsb_out1",1)]),
    some (.expand,[("mode",text "divisions of equal size"),("outputNum",num 1),
      ("outputWidth",num width),("outputBinaryPt",num 0),
      ("outputArithmeticType",num (if bit then 2 else 0)),("show_format",text "off"),
      ("outputToWorkspace",text "off"),("variablePrefix",text "out"),("outputToModelAsWell",text "on")])⟩

def barrel (async : Bool) : Circuit :=
  ⟨[port "sel" true 1,port "sync_in" true 2,port "sync_out" false 1,delayNode "Delay_sync" 1,
    port "In1" true 3,port "Out1" false 2,("Mux1_1","xbsIndex_r4/Mux",[("latency","1")]),
    port "In2" true 4,port "Out2" false 3,("Mux2_1","xbsIndex_r4/Mux",[("latency","1")]),
    ("Slice1_1","xbsIndex_r4/Slice",[("bit1","-0")])] ++
    (if async then [port "en" true 5,port "dvalid" false 4,delayNode "den" 1] else []),
   [("sync_in",1,"Delay_sync",1),("Delay_sync",1,"sync_out",1),("sel",1,"Slice1_1",1),
    ("Slice1_1",1,"Mux1_1",1),("Slice1_1",1,"Mux2_1",1),("In1",1,"Mux1_1",2),
    ("In1",1,"Mux2_1",3),("Mux1_1",1,"Out1",1),("In2",1,"Mux2_1",2),
    ("In2",1,"Mux1_1",3),("Mux2_1",1,"Out2",1)] ++
    (if async then [("en",1,"den",1),("den",1,"dvalid",1)] else []),
   some (.barrel,[("n_inputs",num 1),("async",text (Prim.onOff async))])⟩

def memory (cycles : Nat) : String :=
  if cycles = 0 then "Distributed memory" else "Block RAM"

def overrideTag : String :=
  "casper:reorder:zero_latency:"

def configureBuffer (b : Nat) (resolved inactive : Bool) (mem tag : String) :
    Bool × String × String :=
  if b = 0 then
    if mem = "Block RAM" then (resolved || inactive,"Distributed memory",
      if tag.startsWith overrideTag then tag else overrideTag ++ tag)
    else (inactive,mem,tag)
  else if inactive && tag.startsWith overrideTag then
    (true,"Block RAM",(tag.drop overrideTag.length).toString)
  else (inactive,mem,tag)

def circular (f b : Nat) : Circuit :=
  let w := max f 2
  ⟨[port "din" true 1,port "en" true 2,
    ("Counter","xbsIndex_r4/Counter",[("cnt_type","Count Limited"),("cnt_to",toString (2^f-1)),
      ("operation","Up"),("start_count","0"),("cnt_by_val","1"),("arith_type","Unsigned"),
      ("n_bits",toString w),("bin_pt","0"),("load_pin","off"),("rst","off"),("en","on")]),
    ("Delay","xbsIndex_r4/Delay",[("latency",toString b),("reg_retiming","off"),("rst","off"),("en","off")]),
    ("Single Port RAM","xbsIndex_r4/Single Port RAM",[("depth",toString (2^w)),("initVector","0"),
      ("distributed_mem",memory b),("write_mode","Read Before Write"),("rst","off"),
      ("init_reg","0"),("en","off"),("latency",toString b),("optimize","Area"),
      ("Tag",if b = 0 then overrideTag else "")]),port "dout" false 1,port "valid" false 2],
   [("Single Port RAM",1,"dout",1),("Counter",1,"Single Port RAM",1),("din",1,"Single Port RAM",2),
    ("en",1,"Single Port RAM",3),("en",1,"Counter",1),("en",1,"Delay",1),("Delay",1,"valid",1)],none⟩

def markerConstant (name : String) (value width : Nat) : Node :=
  (name,"xbsIndex_r4/Constant",[("const",toString value),("arith_type","Unsigned"),
    ("n_bits",toString width),("bin_pt","0"),("explicit_period","on"),("period","1")])

def gate (name op : String) : Node :=
  (name,"xbsIndex_r4/Logical",[("logical_function",op),("inputs","2"),("en","off"),("latency","0")])

def countdown (f : Nat) : Circuit :=
  let w := max 2 (f+1)
  ⟨[port "In" true 1,port "en" true 2,markerConstant "Constant" 1 w,markerConstant "Constant1" 0 w,
    markerConstant "Constant2" (2^f) w,markerConstant "Constant3" 1 1,
    ("Counter","xbsIndex_r4/Counter",[("cnt_type","Free Running"),("operation","Down"),
      ("start_count","0"),("cnt_by_val","1"),("arith_type","Unsigned"),("n_bits",toString w),
      ("bin_pt","0"),("load_pin","on"),("rst","off"),("en","on")]),
    gate "Logical" "OR",gate "Logical1" "AND",gate "Logical2" "OR",
    ("Mux","xbsIndex_r4/Mux",[("inputs","2"),("en","off"),("latency","0")]),
    ("Relational","xbsIndex_r4/Relational",[("mode","a=b"),("en","off"),("latency","0")]),
    ("Relational1","xbsIndex_r4/Relational",[("mode","a!=b"),("en","off"),("latency","0")]),
    ("warn period Logical0","xbsReplacements_r4/Warning",[]),
    ("warn period Logical10","xbsReplacements_r4/Warning",[]),
    ("warn period Relational10","xbsReplacements_r4/Warning",[]),port "Out" false 1],
   [("en",1,"Logical1",2),("Logical",1,"Logical1",1),("Mux",1,"Out",1),("Constant3",1,"Mux",1),
    ("Relational",1,"Mux",3),("Relational1",1,"Logical",2),("In",1,"Mux",2),("In",1,"Counter",1),
    ("In",1,"Logical2",1),("In",1,"Logical",1),("Constant2",1,"Counter",2),
    ("Constant",1,"Relational",1),("Constant1",1,"Relational1",2),("Counter",1,"Relational",2),
    ("Counter",1,"Relational1",1),("Logical2",1,"Counter",3),("Logical1",1,"Logical2",2)],none⟩

def replicateNode (name : String) : Node :=
  (name,"casper_library_bus/bus_replicate",[("csp_latency","0"),("replication","1"),("misc","off")])

def expandNode (name : String) (width : Nat) (bit : Bool) : Node :=
  (name,"casper_library_flow_control/bus_expand",[("mode","divisions of equal size"),("outputNum","1"),
    ("outputWidth",toString width),("outputBinaryPt","0"),("outputArithmeticType",if bit then "2" else "0")])

def orderTwoNodes (f m b : Nat) (bram : Bool) : List Node :=
  let useRam := bram && m > 0
  [("Counter","xbsIndex_r4/Counter",[("n_bits",toString (f+1)),("cnt_type","Free Running"),
     ("use_behavioral_HDL","on"),("implementation","Fabric"),("arith_type","Unsigned"),("en","on"),("rst","on")]),
   ("Slice2","xbsIndex_r4/Slice",[("mode","Lower Bit Location + Width"),("nbits",toString f)]),
   delayNode "delay_sel" m,delayNode "delay_d0" m,replicateNode "addr_replicate",expandNode "addr_expand" f false,
   ("buf0","xbsIndex_r4/Single Port RAM",[("depth",toString (2^f)),("optimize","Speed"),
     ("distributed_mem",memory b),("write_mode","Read Before Write"),("latency",toString b)]),
   ("Slice1","xbsIndex_r4/Slice",[("mode","Upper Bit Location + Width"),("nbits","1")]),
   ("Mux","xbsIndex_r4/Mux",[("inputs","2"),("latency","1")]),
   ("map1","xbsIndex_r4/ROM",[("depth",toString (2^f)),("initVector","double(map)"),
     ("latency",toString m),("arith_type","Unsigned"),("n_bits",toString f),("bin_pt","0"),
     ("optimize",if useRam then "Speed" else "Area"),
     ("distributed_mem",if useRam then "Block RAM" else "Distributed memory")]),delayNode "delay_map1" 0]

def reorderNodes (f m b : Nat) (bram identityMap : Bool) : List Node :=
  let pre := m + if identityMap then 2 else 1
  [port "en" true 2,delayNode "delay_we0" pre,delayNode "delay_we1" pre,delayNode "delay_we2" pre,
   delayNode "delay_valid" b,port "valid" false 2,replicateNode "we_replicate",expandNode "we_expand" 1 true,
   port "sync" true 1,delayNode "pre_sync_delay" pre,
   ("or","xbsIndex_r4/Logical",[("logical_function","OR"),("latency","0")]),
   ("sync_delay_en","casper_library_delays/sync_delay_en",[("DelayLen",toString (2^f))]),
   delayNode "post_sync_delay" b,port "sync_out" false 1,port "din0" true 3,delayNode "delay_din0" pre,
   port "dout0" false 3] ++
   if identityMap then [("delay_din_bram0","casper_library_delays/delay_bram_en_plus",
     [("DelayLen",toString (2^f)),("bram_latency",toString b)])] else orderTwoNodes f m b bram

def reorderWires (identityMap : Bool) : List Edge :=
  [("en",1,"delay_we0",1),("en",1,"delay_we1",1),("en",1,"delay_we2",1),
   ("delay_we1",1,"delay_valid",1),("delay_valid",1,"valid",1),("delay_we2",1,"we_replicate",1),
   ("we_replicate",1,"we_expand",1),("sync",1,"pre_sync_delay",1),("delay_we0",1,"or",2),
   ("pre_sync_delay",1,"or",1),("or",1,"sync_delay_en",2),("pre_sync_delay",1,"sync_delay_en",1),
   ("sync_delay_en",1,"post_sync_delay",1),("post_sync_delay",1,"sync_out",1),("din0",1,"delay_din0",1)] ++
  if identityMap then
   [("delay_din0",1,"delay_din_bram0",1),("delay_din_bram0",1,"dout0",1),("we_expand",1,"delay_din_bram0",2)]
  else
   [("sync",1,"Counter",1),("en",1,"Counter",2),("Counter",1,"Slice2",1),("Slice2",1,"delay_d0",1),
    ("addr_replicate",1,"addr_expand",1),("we_expand",1,"buf0",3),("addr_expand",1,"buf0",1),
    ("delay_din0",1,"buf0",2),("buf0",1,"dout0",1),("Counter",1,"Slice1",1),("Slice1",1,"delay_sel",1),
    ("delay_sel",1,"Mux",1),("delay_d0",1,"Mux",2),("Mux",1,"addr_replicate",1),
    ("Slice2",1,"map1",1),("map1",1,"delay_map1",1),("delay_map1",1,"Mux",3)]

def reorderTree (p : BiplexCplxUnscramblerP) (bram second : Bool) : Hierarchy :=
  let f := p.FFTSize
  let b := p.bramLatency
  let idMap := !second && f ≤ 2
  let m := Storage.mapDelay p bram second
  let args := [("map",vector (bcuMap p second)),("n_bits",num 0),("n_inputs",num 1),
    ("bram_latency",num b),("map_latency",num m),("fanout_latency",num 0),("double_buffer",num 0),
    ("bram_map",text (Prim.onOff bram)),("software_controlled",text "off")]
  [([],⟨reorderNodes f m b bram idMap,reorderWires idMap,some (.reorder,args)⟩)] ++
    mount "we_replicate" replicateBus ++ [(["we_expand"],expand 1 true),(["sync_delay_en"],countdown f)] ++
    if idMap then [(["delay_din_bram0"],circular f b)]
    else mount "addr_replicate" replicateBus ++ [(["addr_expand"],expand f false)]

def counter (name : String) (p : BiplexCplxUnscramblerP) : Node :=
  (name,"xbsIndex_r4/Counter",[("n_bits",toString p.FFTSize),("rst","on"),("en",Prim.onOff p.async),
    ("explicit_period","Inferred from inputs"),("use_rpm","on")])

def threshold (name : String) (p : BiplexCplxUnscramblerP) : Node :=
  (name,"xbsIndex_r4/Constant",[("const",toString (2^(p.FFTSize-1))),("arith_type","Unsigned"),
    ("n_bits",toString p.FFTSize),("bin_pt","0"),("explicit_period","on")])

def selectNodes (suffix : String) (async : Bool) : List Node :=
  [("Relational" ++ suffix,"xbsIndex_r4/Relational",[("mode","a<=b"),("latency","0")]),
   ("Convert" ++ suffix,"xbsIndex_r4/Convert",[("arith_type","Unsigned"),("n_bits","1")] ++
      (if suffix = "" then [("bin_pt","0"),("latency","0")] else [("latency","0"),("bin_pt","0")])),
   ("barrel_switcher" ++ suffix,"casper_library_reorder/barrel_switcher",
      [("n_inputs","1"),("async",Prim.onOff async)])]

def reorderNode (p : BiplexCplxUnscramblerP) (bram second : Bool) : Node :=
  (if second then "reorder1" else "reorder","casper_library_reorder/reorder",
    [("map",mat2str (bcuMap p second)),("bram_latency",toString p.bramLatency),
     ("map_latency",toString (Storage.mapDelay p bram second)),("bram_map",Prim.onOff bram)])

def parentNodes (p : BiplexCplxUnscramblerP) (bram : Bool) : List Node :=
  [port "even" true 1,port "odd" true 2,port "sync" true 3] ++
  (if p.async then [port "en" true 4] else []) ++
  [counter "Counter" p,threshold "Constant1" p] ++ selectNodes "" p.async ++
  [reorderNode p bram false,reorderNode p bram true,("T0","built-in/Terminator",[])] ++
    (if p.async then [("l0","xbsIndex_r4/Logical",
      [("logical_function","AND"),("inputs","2"),("latency","0")])] else []) ++
    [threshold "Constant2" p,counter "Counter1" p] ++ selectNodes "1" p.async ++
  [port "pol1" false 1,port "pol2" false 2,port "sync_out" false 3] ++
  if p.async then [port "dvalid" false 4] else
   [("T1","built-in/Terminator",[]),("T2","built-in/Terminator",[]),
    ("Constant","xbsIndex_r4/Constant",[("gui_display_data_type","Boolean"),("arith_type","Boolean"),
      ("n_bits","1"),("bin_pt","0"),("explicit_period","on")])]

def parentWires (async : Bool) : List Edge :=
  [("sync",1,"Counter",1),("Counter",1,"Relational",2),("Constant1",1,"Relational",1),
   ("Relational",1,"Convert",1),("even",1,"barrel_switcher",3),("odd",1,"barrel_switcher",4),
   ("sync",1,"barrel_switcher",2),("Convert",1,"barrel_switcher",1)] ++
  (if async then [("en",1,"Counter",2),("en",1,"barrel_switcher",5)] else []) ++
  [("reorder1",1,"T0",1),("barrel_switcher",1,"reorder",1),("barrel_switcher",1,"reorder1",1),
   ("barrel_switcher",2,"reorder",3),("barrel_switcher",3,"reorder1",3)] ++
   (if async then [("reorder",1,"l0",1),("reorder",2,"l0",2),
     ("l0",1,"Counter1",1),("l0",1,"barrel_switcher1",2)]
    else [("reorder",1,"Counter1",1),("reorder",1,"barrel_switcher1",2)]) ++
   [("reorder",3,"barrel_switcher1",3),
   ("reorder1",3,"barrel_switcher1",4),("Constant2",1,"Relational1",1),("Counter1",1,"Relational1",2),
   ("Relational1",1,"Convert1",1),("Convert1",1,"barrel_switcher1",1),
   ("barrel_switcher1",2,"pol1",1),("barrel_switcher1",3,"pol2",1),("barrel_switcher1",1,"sync_out",1)] ++
  if async then [("barrel_switcher",4,"reorder",2),("barrel_switcher",4,"reorder1",2),
    ("reorder",2,"Counter1",2),("reorder1",2,"barrel_switcher1",5),("barrel_switcher1",4,"dvalid",1)]
  else [("reorder1",2,"T1",1),("reorder",2,"T2",1),("Constant",1,"reorder",2),("Constant",1,"reorder1",2)]

def generated (p : BiplexCplxUnscramblerP) (bram : Bool) : Hierarchy :=
  if p.FFTSize = 0 then [] else
  [([],⟨parentNodes p bram,parentWires p.async,none⟩),(["barrel_switcher"],barrel p.async)] ++
  mount "reorder" (reorderTree p bram false) ++ mount "reorder1" (reorderTree p bram true) ++
  [(["barrel_switcher1"],barrel p.async)]

def generatedNodes (p : BiplexCplxUnscramblerP) (bram : Bool) : List (List String × Node) :=
  (generated p bram).flatMap fun c => c.2.nodes.map (fun n => (c.1,n))

def generatedWires (p : BiplexCplxUnscramblerP) (bram : Bool) : List (List String × Edge) :=
  (generated p bram).flatMap fun c => c.2.wires.map (fun w => (c.1,w))

def barrelName (v : BiplexBarrelV) : String :=
  match v with
  | .mux1 => "Mux1_1"
  | .mux2 => "Mux2_1"
  | .slice => "Slice1_1"
  | other => biplexBarrelName other

def edges {α : Type} (name : α → String) (ws : List (Wire α)) : List Edge :=
  ws.map fun w => (name w.src,w.sp,name w.dst,w.dp)

/-- Relative to the original primitive netlist, insert l0 after T0 and
reroute both uses of reorder's raw sync in the asynchronous drawing. -/
theorem parent_topology (p : BiplexCplxUnscramblerP) (bram : Bool) :
    let names := (biplexCplxUnscramblerRaw p).blocks.map (fun n => biplexCplxUnscramblerName n.1)
    let ws := edges biplexCplxUnscramblerName (biplexCplxUnscramblerRaw p).wires
    (parentNodes p bram).map Prod.fst =
      (if p.async then names.take 12 ++ ["l0"] ++ names.drop 12 else names) ∧
    parentWires p.async = (if p.async then ws.take 15 ++
      [("reorder",1,"l0",1),("reorder",2,"l0",2),("l0",1,"Counter1",1),
       ("l0",1,"barrel_switcher1",2)] ++ ws.drop 17 else ws) := by
  obtain ⟨_,_,_,a,_⟩ := p
  cases a <;> exact ⟨rfl,rfl⟩

theorem barrel_topology (async : Bool) :
    (barrel async).nodes.map Prod.fst = (biplexBarrelRaw async).blocks.map (fun n => barrelName n.1) ∧
    (barrel async).wires = edges barrelName (biplexBarrelRaw async).wires := by
  cases async <;> exact ⟨rfl,rfl⟩

theorem reorder_topology (p : BiplexCplxUnscramblerP) (bram second : Bool) :
    let idMap := !second && p.FFTSize ≤ 2
    (reorderNodes p.FFTSize (Storage.mapDelay p bram second) p.bramLatency bram idMap).map Prod.fst =
      (Storage.drawing p bram second).blocks.map (fun n => reorderSyncName n.1) ∧
    reorderWires idMap = edges reorderSyncName (Storage.drawing p bram second).wires := by
  dsimp only
  cases second <;> by_cases h : p.FFTSize ≤ 2 <;>
    simp only [Storage.drawing,h, Bool.not_false,Bool.not_true,decide_true,decide_false,
      Bool.true_and,Bool.false_and,Bool.true_eq_false,and_true,and_false,ite_true,ite_false] <;>
    exact ⟨rfl,rfl⟩

theorem storage_parameters (p : BiplexCplxUnscramblerP) (bram second : Bool) :
    Storage.primitive p bram second =
      .lib (reorderNode p bram second).2.1 (reorderNode p bram second).2.2 3 3
        (Netlist.sem 64 (reorder (Storage.params p bram second))) := rfl

theorem sizes (p : BiplexCplxUnscramblerP) (bram : Bool) :
    (parentNodes p bram).length = 22 ∧
    (parentWires p.async).length = (if p.async then 33 else 28) := by
  obtain ⟨_,_,_,a,_⟩ := p
  cases a <;> exact ⟨rfl,rfl⟩

theorem mount_eq (name : String) (child : Hierarchy) :
    mount name child = (
      child.map fun pair => (name::pair.1,pair.2)) := rfl

theorem port_eq (name : String) (input : Bool) (index : Nat) :
    port name input index = (
      (name,if input then "built-in/Inport" else "built-in/Outport",[("Port",toString index)])) := rfl

theorem delayNode_eq (name : String) (cycles : Nat) :
    delayNode name cycles = (
      (name,"xbsIndex_r4/Delay",[("reg_retiming","on"),("latency",toString cycles)])) := rfl

theorem reinterpretNode_eq :
    reinterpretNode = (
      ("reinterpret1","xbsIndex_r4/Reinterpret",[("force_arith_type","on"),("arith_type","Unsigned"),
        ("force_bin_pt","on"),("bin_pt","0")])) := rfl

theorem create_eq :
    create = (
      ⟨[port "bus_out" false 1,port "in1" true 1,reinterpretNode],
       [("in1",1,"reinterpret1",1),("reinterpret1",1,"bus_out",1)],
       some (.create,[("inputNum",num 1)])⟩) := rfl

theorem replicateBus_eq :
    replicateBus = (
      [([],⟨[port "in" true 1,("bussify","casper_library_flow_control/bus_create",[("inputNum","1")]),
          port "out" false 1],[("in",1,"bussify",1),("bussify",1,"out",1)],
          some (.replicate,[("replication",num 1),("csp_latency",num 0),
            ("implementation",text "core"),("misc",text "off")])⟩)] ++ mount "bussify" [([],create)]) := rfl

theorem expand_eq (width : Nat) (bit : Bool) :
    expand width bit = (
      ⟨[port "bus_in" true 1,("slice1","xbsIndex_r4/Slice",
          [("boolean_output",Prim.onOff bit),("nbits",toString width),("bit1","0")])] ++
        (if bit then [] else [reinterpretNode]) ++ [port "msb_lsb_out1" false 1],
        [("bus_in",1,"slice1",1)] ++
        (if bit then [("slice1",1,"msb_lsb_out1",1)]
         else [("slice1",1,"reinterpret1",1),("reinterpret1",1,"msb_lsb_out1",1)]),
        some (.expand,[("mode",text "divisions of equal size"),("outputNum",num 1),
          ("outputWidth",num width),("outputBinaryPt",num 0),
          ("outputArithmeticType",num (if bit then 2 else 0)),("show_format",text "off"),
          ("outputToWorkspace",text "off"),("variablePrefix",text "out"),("outputToModelAsWell",text "on")])⟩) := rfl

theorem barrel_eq (async : Bool) :
    barrel async = (
      ⟨[port "sel" true 1,port "sync_in" true 2,port "sync_out" false 1,delayNode "Delay_sync" 1,
        port "In1" true 3,port "Out1" false 2,("Mux1_1","xbsIndex_r4/Mux",[("latency","1")]),
        port "In2" true 4,port "Out2" false 3,("Mux2_1","xbsIndex_r4/Mux",[("latency","1")]),
        ("Slice1_1","xbsIndex_r4/Slice",[("bit1","-0")])] ++
        (if async then [port "en" true 5,port "dvalid" false 4,delayNode "den" 1] else []),
       [("sync_in",1,"Delay_sync",1),("Delay_sync",1,"sync_out",1),("sel",1,"Slice1_1",1),
        ("Slice1_1",1,"Mux1_1",1),("Slice1_1",1,"Mux2_1",1),("In1",1,"Mux1_1",2),
        ("In1",1,"Mux2_1",3),("Mux1_1",1,"Out1",1),("In2",1,"Mux2_1",2),
        ("In2",1,"Mux1_1",3),("Mux2_1",1,"Out2",1)] ++
        (if async then [("en",1,"den",1),("den",1,"dvalid",1)] else []),
       some (.barrel,[("n_inputs",num 1),("async",text (Prim.onOff async))])⟩) := rfl

theorem memory_eq (cycles : Nat) :
    memory cycles = (
      if cycles = 0 then "Distributed memory" else "Block RAM") := rfl

theorem overrideTag_eq :
    overrideTag = (
      "casper:reorder:zero_latency:") := rfl

theorem configureBuffer_eq (b : Nat) (resolved inactive : Bool) (mem tag : String) :
    configureBuffer b resolved inactive mem tag = (
      if b = 0 then
        if mem = "Block RAM" then (resolved || inactive,"Distributed memory",
          if tag.startsWith overrideTag then tag else overrideTag ++ tag)
        else (inactive,mem,tag)
      else if inactive && tag.startsWith overrideTag then
        (true,"Block RAM",(tag.drop overrideTag.length).toString)
      else (inactive,mem,tag)) := rfl

theorem circular_eq (f b : Nat) :
    circular f b = (
      let w := max f 2
      ⟨[port "din" true 1,port "en" true 2,
        ("Counter","xbsIndex_r4/Counter",[("cnt_type","Count Limited"),("cnt_to",toString (2^f-1)),
          ("operation","Up"),("start_count","0"),("cnt_by_val","1"),("arith_type","Unsigned"),
          ("n_bits",toString w),("bin_pt","0"),("load_pin","off"),("rst","off"),("en","on")]),
        ("Delay","xbsIndex_r4/Delay",[("latency",toString b),("reg_retiming","off"),("rst","off"),("en","off")]),
        ("Single Port RAM","xbsIndex_r4/Single Port RAM",[("depth",toString (2^w)),("initVector","0"),
          ("distributed_mem",memory b),("write_mode","Read Before Write"),("rst","off"),
          ("init_reg","0"),("en","off"),("latency",toString b),("optimize","Area"),
          ("Tag",if b = 0 then overrideTag else "")]),port "dout" false 1,port "valid" false 2],
       [("Single Port RAM",1,"dout",1),("Counter",1,"Single Port RAM",1),("din",1,"Single Port RAM",2),
        ("en",1,"Single Port RAM",3),("en",1,"Counter",1),("en",1,"Delay",1),("Delay",1,"valid",1)],none⟩) := rfl

theorem markerConstant_eq (name : String) (value width : Nat) :
    markerConstant name value width = (
      (name,"xbsIndex_r4/Constant",[("const",toString value),("arith_type","Unsigned"),
        ("n_bits",toString width),("bin_pt","0"),("explicit_period","on"),("period","1")])) := rfl

theorem gate_eq (name op : String) :
    gate name op = (
      (name,"xbsIndex_r4/Logical",[("logical_function",op),("inputs","2"),("en","off"),("latency","0")])) := rfl

theorem countdown_eq (f : Nat) :
    countdown f = (
      let w := max 2 (f+1)
      ⟨[port "In" true 1,port "en" true 2,markerConstant "Constant" 1 w,markerConstant "Constant1" 0 w,
        markerConstant "Constant2" (2^f) w,markerConstant "Constant3" 1 1,
        ("Counter","xbsIndex_r4/Counter",[("cnt_type","Free Running"),("operation","Down"),
          ("start_count","0"),("cnt_by_val","1"),("arith_type","Unsigned"),("n_bits",toString w),
          ("bin_pt","0"),("load_pin","on"),("rst","off"),("en","on")]),
        gate "Logical" "OR",gate "Logical1" "AND",gate "Logical2" "OR",
        ("Mux","xbsIndex_r4/Mux",[("inputs","2"),("en","off"),("latency","0")]),
        ("Relational","xbsIndex_r4/Relational",[("mode","a=b"),("en","off"),("latency","0")]),
        ("Relational1","xbsIndex_r4/Relational",[("mode","a!=b"),("en","off"),("latency","0")]),
        ("warn period Logical0","xbsReplacements_r4/Warning",[]),
        ("warn period Logical10","xbsReplacements_r4/Warning",[]),
        ("warn period Relational10","xbsReplacements_r4/Warning",[]),port "Out" false 1],
       [("en",1,"Logical1",2),("Logical",1,"Logical1",1),("Mux",1,"Out",1),("Constant3",1,"Mux",1),
        ("Relational",1,"Mux",3),("Relational1",1,"Logical",2),("In",1,"Mux",2),("In",1,"Counter",1),
        ("In",1,"Logical2",1),("In",1,"Logical",1),("Constant2",1,"Counter",2),
        ("Constant",1,"Relational",1),("Constant1",1,"Relational1",2),("Counter",1,"Relational",2),
        ("Counter",1,"Relational1",1),("Logical2",1,"Counter",3),("Logical1",1,"Logical2",2)],none⟩) := rfl

theorem replicateNode_eq (name : String) :
    replicateNode name = (
      (name,"casper_library_bus/bus_replicate",[("csp_latency","0"),("replication","1"),("misc","off")])) := rfl

theorem expandNode_eq (name : String) (width : Nat) (bit : Bool) :
    expandNode name width bit = (
      (name,"casper_library_flow_control/bus_expand",[("mode","divisions of equal size"),("outputNum","1"),
        ("outputWidth",toString width),("outputBinaryPt","0"),("outputArithmeticType",if bit then "2" else "0")])) := rfl

theorem orderTwoNodes_eq (f m b : Nat) (bram : Bool) :
    orderTwoNodes f m b bram = (
      let useRam := bram && m > 0
      [("Counter","xbsIndex_r4/Counter",[("n_bits",toString (f+1)),("cnt_type","Free Running"),
         ("use_behavioral_HDL","on"),("implementation","Fabric"),("arith_type","Unsigned"),("en","on"),("rst","on")]),
       ("Slice2","xbsIndex_r4/Slice",[("mode","Lower Bit Location + Width"),("nbits",toString f)]),
       delayNode "delay_sel" m,delayNode "delay_d0" m,replicateNode "addr_replicate",expandNode "addr_expand" f false,
       ("buf0","xbsIndex_r4/Single Port RAM",[("depth",toString (2^f)),("optimize","Speed"),
         ("distributed_mem",memory b),("write_mode","Read Before Write"),("latency",toString b)]),
       ("Slice1","xbsIndex_r4/Slice",[("mode","Upper Bit Location + Width"),("nbits","1")]),
       ("Mux","xbsIndex_r4/Mux",[("inputs","2"),("latency","1")]),
       ("map1","xbsIndex_r4/ROM",[("depth",toString (2^f)),("initVector","double(map)"),
         ("latency",toString m),("arith_type","Unsigned"),("n_bits",toString f),("bin_pt","0"),
         ("optimize",if useRam then "Speed" else "Area"),
         ("distributed_mem",if useRam then "Block RAM" else "Distributed memory")]),delayNode "delay_map1" 0]) := rfl

theorem reorderNodes_eq (f m b : Nat) (bram identityMap : Bool) :
    reorderNodes f m b bram identityMap = (
      let pre := m + if identityMap then 2 else 1
      [port "en" true 2,delayNode "delay_we0" pre,delayNode "delay_we1" pre,delayNode "delay_we2" pre,
       delayNode "delay_valid" b,port "valid" false 2,replicateNode "we_replicate",expandNode "we_expand" 1 true,
       port "sync" true 1,delayNode "pre_sync_delay" pre,
       ("or","xbsIndex_r4/Logical",[("logical_function","OR"),("latency","0")]),
       ("sync_delay_en","casper_library_delays/sync_delay_en",[("DelayLen",toString (2^f))]),
       delayNode "post_sync_delay" b,port "sync_out" false 1,port "din0" true 3,delayNode "delay_din0" pre,
       port "dout0" false 3] ++
       if identityMap then [("delay_din_bram0","casper_library_delays/delay_bram_en_plus",
         [("DelayLen",toString (2^f)),("bram_latency",toString b)])] else orderTwoNodes f m b bram) := rfl

theorem reorderWires_eq (identityMap : Bool) :
    reorderWires identityMap = (
      [("en",1,"delay_we0",1),("en",1,"delay_we1",1),("en",1,"delay_we2",1),
       ("delay_we1",1,"delay_valid",1),("delay_valid",1,"valid",1),("delay_we2",1,"we_replicate",1),
       ("we_replicate",1,"we_expand",1),("sync",1,"pre_sync_delay",1),("delay_we0",1,"or",2),
       ("pre_sync_delay",1,"or",1),("or",1,"sync_delay_en",2),("pre_sync_delay",1,"sync_delay_en",1),
       ("sync_delay_en",1,"post_sync_delay",1),("post_sync_delay",1,"sync_out",1),("din0",1,"delay_din0",1)] ++
      if identityMap then
       [("delay_din0",1,"delay_din_bram0",1),("delay_din_bram0",1,"dout0",1),("we_expand",1,"delay_din_bram0",2)]
      else
       [("sync",1,"Counter",1),("en",1,"Counter",2),("Counter",1,"Slice2",1),("Slice2",1,"delay_d0",1),
        ("addr_replicate",1,"addr_expand",1),("we_expand",1,"buf0",3),("addr_expand",1,"buf0",1),
        ("delay_din0",1,"buf0",2),("buf0",1,"dout0",1),("Counter",1,"Slice1",1),("Slice1",1,"delay_sel",1),
        ("delay_sel",1,"Mux",1),("delay_d0",1,"Mux",2),("Mux",1,"addr_replicate",1),
        ("Slice2",1,"map1",1),("map1",1,"delay_map1",1),("delay_map1",1,"Mux",3)]) := rfl

theorem reorderTree_eq (p : BiplexCplxUnscramblerP) (bram second : Bool) :
    reorderTree p bram second = (
      let f := p.FFTSize
      let b := p.bramLatency
      let idMap := !second && f ≤ 2
      let m := Storage.mapDelay p bram second
      let args := [("map",vector (bcuMap p second)),("n_bits",num 0),("n_inputs",num 1),
        ("bram_latency",num b),("map_latency",num m),("fanout_latency",num 0),("double_buffer",num 0),
        ("bram_map",text (Prim.onOff bram)),("software_controlled",text "off")]
      [([],⟨reorderNodes f m b bram idMap,reorderWires idMap,some (.reorder,args)⟩)] ++
        mount "we_replicate" replicateBus ++ [(["we_expand"],expand 1 true),(["sync_delay_en"],countdown f)] ++
        if idMap then [(["delay_din_bram0"],circular f b)]
        else mount "addr_replicate" replicateBus ++ [(["addr_expand"],expand f false)]) := rfl

theorem counter_eq (name : String) (p : BiplexCplxUnscramblerP) :
    counter name p = (
      (name,"xbsIndex_r4/Counter",[("n_bits",toString p.FFTSize),("rst","on"),("en",Prim.onOff p.async),
        ("explicit_period","Inferred from inputs"),("use_rpm","on")])) := rfl

theorem threshold_eq (name : String) (p : BiplexCplxUnscramblerP) :
    threshold name p = (
      (name,"xbsIndex_r4/Constant",[("const",toString (2^(p.FFTSize-1))),("arith_type","Unsigned"),
        ("n_bits",toString p.FFTSize),("bin_pt","0"),("explicit_period","on")])) := rfl

theorem selectNodes_eq (suffix : String) (async : Bool) :
    selectNodes suffix async = (
      [("Relational" ++ suffix,"xbsIndex_r4/Relational",[("mode","a<=b"),("latency","0")]),
       ("Convert" ++ suffix,"xbsIndex_r4/Convert",[("arith_type","Unsigned"),("n_bits","1")] ++
          (if suffix = "" then [("bin_pt","0"),("latency","0")] else [("latency","0"),("bin_pt","0")])),
       ("barrel_switcher" ++ suffix,"casper_library_reorder/barrel_switcher",
          [("n_inputs","1"),("async",Prim.onOff async)])]) := rfl

theorem reorderNode_eq (p : BiplexCplxUnscramblerP) (bram second : Bool) :
    reorderNode p bram second = (
      (if second then "reorder1" else "reorder","casper_library_reorder/reorder",
        [("map",mat2str (bcuMap p second)),("bram_latency",toString p.bramLatency),
         ("map_latency",toString (Storage.mapDelay p bram second)),("bram_map",Prim.onOff bram)])) := rfl

theorem parentNodes_eq (p : BiplexCplxUnscramblerP) (bram : Bool) :
    parentNodes p bram = (
      [port "even" true 1,port "odd" true 2,port "sync" true 3] ++
      (if p.async then [port "en" true 4] else []) ++
      [counter "Counter" p,threshold "Constant1" p] ++ selectNodes "" p.async ++
      [reorderNode p bram false,reorderNode p bram true,("T0","built-in/Terminator",[])] ++
    (if p.async then [("l0","xbsIndex_r4/Logical",
      [("logical_function","AND"),("inputs","2"),("latency","0")])] else []) ++
    [threshold "Constant2" p,counter "Counter1" p] ++ selectNodes "1" p.async ++
      [port "pol1" false 1,port "pol2" false 2,port "sync_out" false 3] ++
      if p.async then [port "dvalid" false 4] else
       [("T1","built-in/Terminator",[]),("T2","built-in/Terminator",[]),
        ("Constant","xbsIndex_r4/Constant",[("gui_display_data_type","Boolean"),("arith_type","Boolean"),
          ("n_bits","1"),("bin_pt","0"),("explicit_period","on")])]) := rfl

theorem parentWires_eq (async : Bool) :
    parentWires async = (
      [("sync",1,"Counter",1),("Counter",1,"Relational",2),("Constant1",1,"Relational",1),
       ("Relational",1,"Convert",1),("even",1,"barrel_switcher",3),("odd",1,"barrel_switcher",4),
       ("sync",1,"barrel_switcher",2),("Convert",1,"barrel_switcher",1)] ++
      (if async then [("en",1,"Counter",2),("en",1,"barrel_switcher",5)] else []) ++
      [("reorder1",1,"T0",1),("barrel_switcher",1,"reorder",1),("barrel_switcher",1,"reorder1",1),
       ("barrel_switcher",2,"reorder",3),("barrel_switcher",3,"reorder1",3)] ++
       (if async then [("reorder",1,"l0",1),("reorder",2,"l0",2),
     ("l0",1,"Counter1",1),("l0",1,"barrel_switcher1",2)]
    else [("reorder",1,"Counter1",1),("reorder",1,"barrel_switcher1",2)]) ++
   [("reorder",3,"barrel_switcher1",3),
       ("reorder1",3,"barrel_switcher1",4),("Constant2",1,"Relational1",1),("Counter1",1,"Relational1",2),
       ("Relational1",1,"Convert1",1),("Convert1",1,"barrel_switcher1",1),
       ("barrel_switcher1",2,"pol1",1),("barrel_switcher1",3,"pol2",1),("barrel_switcher1",1,"sync_out",1)] ++
      if async then [("barrel_switcher",4,"reorder",2),("barrel_switcher",4,"reorder1",2),
        ("reorder",2,"Counter1",2),("reorder1",2,"barrel_switcher1",5),("barrel_switcher1",4,"dvalid",1)]
      else [("reorder1",2,"T1",1),("reorder",2,"T2",1),("Constant",1,"reorder",2),("Constant",1,"reorder1",2)]) := rfl

theorem generated_eq (p : BiplexCplxUnscramblerP) (bram : Bool) :
    generated p bram = (
      if p.FFTSize = 0 then [] else
      [([],⟨parentNodes p bram,parentWires p.async,none⟩),(["barrel_switcher"],barrel p.async)] ++
      mount "reorder" (reorderTree p bram false) ++ mount "reorder1" (reorderTree p bram true) ++
      [(["barrel_switcher1"],barrel p.async)]) := rfl

theorem generatedNodes_eq (p : BiplexCplxUnscramblerP) (bram : Bool) :
    generatedNodes p bram = (
      (generated p bram).flatMap fun c => c.2.nodes.map (fun n => (c.1,n))) := rfl

theorem generatedWires_eq (p : BiplexCplxUnscramblerP) (bram : Bool) :
    generatedWires p bram = (
      (generated p bram).flatMap fun c => c.2.wires.map (fun w => (c.1,w))) := rfl

theorem barrelName_eq (v : BiplexBarrelV) :
    barrelName v = (
      match v with
      | .mux1 => "Mux1_1"
      | .mux2 => "Mux2_1"
      | .slice => "Slice1_1"
      | other => biplexBarrelName other) := rfl

end Casper.BiplexCplxUnscrambler.Graph

namespace Casper.BiplexCplxUnscrambler
open Casper.Blocks Casper.HW Mask Graph

/-- Calls proceed in construction order. A matching child retains its
subtree, while the next sibling gets its own old cache. A failure prevents
the enclosing drawing from acquiring a valid snapshot. -/
def childrenOK (env : List String → Context) (skip : List (List String)) :
    Hierarchy → Bool
  | [] => true
  | (path,c)::tail =>
    if skip.any (fun ancestor => ancestor.isPrefixOf path) then childrenOK env skip tail else
    match c.callback with
    | none => childrenOK env skip tail
    | some (kind,args) =>
      match (helper (env path) kind args).action with
      | .reuse => childrenOK env (path::skip) tail
      | .active => childrenOK env skip tail
      | _ => false

/-- A completed traversal succeeds for any environment and skip list. -/
theorem children_done (env : List String → Context) (skip : List (List String)) :
    childrenOK env skip [] = true := rfl

theorem child_step (env : List String → Context) (skip : List (List String))
    (path : List String) (c : Circuit) (tail : Hierarchy) :
    childrenOK env skip ((path,c)::tail) =
    if skip.any (fun ancestor => ancestor.isPrefixOf path) then childrenOK env skip tail else
    match c.callback with
    | none => childrenOK env skip tail
    | some (kind,args) =>
      match (helper (env path) kind args).action with
      | .reuse => childrenOK env (path::skip) tail
      | .active => childrenOK env skip tail
      | _ => false := by rw [childrenOK]

/-- A reuse leaves the existing drawing in place. Execution is returned
only for a completed fresh/redrawn interface. -/
def initializeDrawing (ctx : Context) (args : Args) (env : List String → Context)
    (d bram : Bool) (ins : Array BcuStream) (T : Nat) :
    Outcome × Hierarchy × Option (Array BcuStream) :=
  let out := parent ctx args
  match out.action,out.resolved with
  | .cleared,_ => (out,[],some #[])
  | .active,some r =>
    let tree := generated (normalized r d) bram
    if childrenOK env [] tree then (out,tree,executeWithStorage r d bram ins T)
    else (⟨.failed,invalidate ctx.old,some r⟩,[],none)
  | _,_ => (out,[],none)

theorem typed_rejection (ctx : Context) (args : Args) (env : List String → Context)
    (d bram : Bool) (ins : Array BcuStream) (T : Nat) (f limit : Int)
    (hc : ctx.correct = true) (hn : f ≠ 0)
    (hf : integer true (getVar "FFTSize" (withDefaults parentDefaults args)) = some f)
    (hl : integer true (getVar "coeffs_bit_limit" (withDefaults parentDefaults args)) = some limit)
    (hb : natural true (getVar "bram_latency" (withDefaults parentDefaults args)) = none) :
    initializeDrawing ctx args env d bram ins T = (⟨.invalid,ctx.old,none⟩,[],none) := by
  rw [initializeDrawing,validation_before_cache ctx args f limit hc hn hf hl hb]

theorem completed_drawing (ctx : Context) (args : Args) (env : List String → Context)
    (d bram : Bool) (ins : Array BcuStream) (T : Nat) (r : RawParameters) (cache : Cache)
    (hp : parent ctx args = ⟨.active,cache,some r⟩)
    (hk : childrenOK env [] (generated (normalized r d) bram) = true)
    (hf : 0 < r.fftSize) (hb : 0 ≤ r.bramLatency) (hc : childFits r) :
    initializeDrawing ctx args env d bram ins T =
      (⟨.active,cache,some r⟩,generated (normalized r d) bram,
        some (Storage.run (normalized r d) bram ins T)) := by
  simp [initializeDrawing,hp,hk,execute_with_storage_positive r d bram ins T hf hb hc]

theorem initializeDrawing_eq (ctx : Context) (args : Args) (env : List String → Context)
    (d bram : Bool) (ins : Array BcuStream) (T : Nat) :
    initializeDrawing ctx args env d bram ins T = (
      let out := parent ctx args
      match out.action,out.resolved with
      | .cleared,_ => (out,[],some #[])
      | .active,some r =>
        let tree := generated (normalized r d) bram
        if childrenOK env [] tree then (out,tree,executeWithStorage r d bram ins T)
        else (⟨.failed,invalidate ctx.old,some r⟩,[],none)
      | _,_ => (out,[],none)) := rfl

end Casper.BiplexCplxUnscrambler

namespace Casper.BiplexCplxUnscrambler
open Casper.Blocks Casper.HW Mask Graph

/-- Source map validity for the sorted permutation check in compute_order.
The address vector enumerates a bijection, including the identity case. -/
theorem permutation_validation (p : BiplexCplxUnscramblerP) (hn : 0 < p.FFTSize) (b : Bool) :
    (bcuMap p b).length = 2^p.FFTSize ∧
    Function.Bijective (bcuPermutation p hn b) ∧
    (∀ i : Fin (2^p.FFTSize), (bcuMap p b)[i.val]? =
      some ((bcuPermutation p hn b i).val : Int)) ∧
    computeOrder ((bcuMap p b).map Int.toNat) =
      some (if b=false ∧ p.FFTSize≤2 then 1 else 2) :=
  ⟨bcuMap_length p b hn,(bcuPermutation p hn b).bijective,
   fun i => bcuMap_get p b i.val hn i.isLt,bcuMap_computeOrder p b hn⟩

theorem cache_hit (ctx : Context) (args : Args) (f limit : Int) (b : Nat)
    (hc : ctx.correct = true)
    (hf : integer true (getVar "FFTSize" (withDefaults parentDefaults args)) = some f)
    (hl : integer true (getVar "coeffs_bit_limit" (withDefaults parentDefaults args)) = some limit)
    (hb : natural true (getVar "bram_latency" (withDefaults parentDefaults args)) = some b)
    (he : emptiesOK ctx (parentKey args) = true)
    (hh : sameState ctx.hash ctx.old (parentKey args) = true) :
    parent ctx args = ⟨.reuse,ctx.old,none⟩ := by
  simp [parent,hc,hf,hl,hb,checkCache,he,hh]

/-- A miss on an active callback reaches the resolved execution parameters
directly from the evaluated list, retaining the original typed key. -/
theorem active_redraw (ctx : Context) (args : Args) (f limit : Int) (b : Nat)
    (hc : ctx.correct = true) (hn : 0 < f) (hw : f ≤ 9007199254740992)
    (hlat : b ≤ 2147483647) (hok : ctx.redrawOK = true)
    (hf : integer true (getVar "FFTSize" (withDefaults parentDefaults args)) = some f)
    (hl : integer true (getVar "coeffs_bit_limit" (withDefaults parentDefaults args)) = some limit)
    (hb : natural true (getVar "bram_latency" (withDefaults parentDefaults args)) = some b)
    (he : emptiesOK ctx (parentKey args) = true)
    (hh : sameState ctx.hash ctx.old (parentKey args) = false) :
    let mode := if isName "on" (getVar "async" (withDefaults parentDefaults args)) then "on" else "off"
    parent ctx args =
      ⟨.active,saveState ctx.hash ctx.library ctx.old none (parentKey args),some ⟨f,b,limit,mode⟩⟩ := by
  have hb' : (b : Int) ≤ 2147483647 := by omega
  simp [parent,hc,hf,hl,hb,checkCache,he,hh,redraw,hok,show f ≠ 0 by omega,
    show ¬f < 0 by omega,childFits,hw,hb']

theorem zero_latency_unchecked (ctx : Context) (args : Args) (limit : Int)
    (hc : ctx.correct = true) (hok : ctx.redrawOK = true)
    (hf : integer true (getVar "FFTSize" (withDefaults parentDefaults args)) = some 0)
    (hl : integer true (getVar "coeffs_bit_limit" (withDefaults parentDefaults args)) = some limit)
    (he : emptiesOK ctx (parentKey args) = true)
    (hh : sameState ctx.hash ctx.old (parentKey args) = false) :
    (parent ctx args).action = .cleared := by
  simp [parent,hc,hf,hl,checkCache,he,hh,redraw,hok]

theorem failed_redraw (ctx : Context) (key : Args) (clear : Bool) :
    (redraw ctx key false clear).action = .failed ∧
    (redraw ctx key false clear).cache = invalidate ctx.old := ⟨rfl,rfl⟩

theorem limit_edges :
    delay (num 2147483647) = some 2147483647 ∧ delay (num 2147483648) = none ∧
    childFits ⟨9007199254740992,2147483647,8,"off"⟩ ∧
    ¬childFits ⟨9007199254740993,0,8,"on"⟩ := by decide

theorem graph_empty (p : BiplexCplxUnscramblerP) (bram : Bool) (h : p.FFTSize = 0) :
    generatedNodes p bram = [] ∧ generatedWires p bram = [] := by
  simp [generatedNodes,generatedWires,generated,h]

theorem child_inventory (p : BiplexCplxUnscramblerP) (bram second : Bool) :
    (reorderTree p bram second).map Prod.fst =
      [[],["we_replicate"],["we_replicate","bussify"],["we_expand"],["sync_delay_en"]] ++
      if !second && p.FFTSize ≤ 2 then [["delay_din_bram0"]]
      else [["addr_replicate"],["addr_replicate","bussify"],["addr_expand"]] := by
  unfold reorderTree
  dsimp only
  split_ifs <;> rfl

end Casper.BiplexCplxUnscrambler

namespace Casper.BiplexCplxUnscrambler
namespace Simulink
open Casper.Simulink

open Casper.HW Casper.Blocks

variable (r : RawParameters) (d bram : Bool) (ty : Ty)

def inputs : Ports :=
  join (bus Bool ty) (bus (PLift ((normalized r d).async = true)) flagTy)

def outputs := inputs

def en (x : Casper.Simulink.Stream (inputs r d ty)) (s : Nat) : Bool :=
  if h : (normalized r d).async then (x s).data (.inr ⟨h⟩) != 0 else true

def encode (x : Casper.Simulink.Stream (inputs r d ty)) (t : Nat) : Bridge.Bank :=
  let base := #[Bridge.history (fun s => (x s).tv (.inl false)) t,
    Bridge.history (fun s => (x s).tv (.inl true)) t,
    Bridge.history (fun s => syncTV (x s).sync) t]
  if (normalized r d).async then base.push (Bridge.history (fun s => syncTV (en r d ty x s)) t)
  else base

def decode (t : Nat) (ys : Bridge.Bank) : PortFrame (outputs r d ty) :=
  ⟨fun i => Bridge.unpack _ (Bridge.read ys (Sum.elim Bool.toNat (fun _ => 3) i) t),
    ((Bridge.read ys 2 t).map TV.bits).getD 0 != 0⟩

def block : SimulinkBlock (inputs r d ty) (outputs r d ty) :=
  ⟨fun x t => decode r d ty t ((executeWithStorage r d bram (encode r d ty x t) t).getD #[])⟩

theorem spec (hf : 0 < r.fftSize) (hb : 0 ≤ r.bramLatency) (hc : childFits r)
    (x : Casper.Simulink.Stream (inputs r d ty)) (t : Nat) :
    let p := normalized r d
    let bits := fun b s => ((x s).data (.inl b)).toNat
    ∃ ys, (block r d bram ty).run x t = decode r d ty t ys ∧
      (∀ q : Bool, Bridge.read ys (if q then 1 else 0) t =
        some ⟨ty, Storage.outputData p (normalized_positive r d hf) bram ty
          (pulses x) (en r d ty x) (bits false) (bits true) q t⟩) ∧
      Bridge.read ys 2 t = some (syncTV (Storage.outputSync p (normalized_positive r d hf)
        bram (pulses x) (en r d ty x) t)) ∧
      (p.async = true → Bridge.read ys 3 t =
        some (syncTV (Storage.outputValid p bram (en r d ty x) t))) := by
  intro p bits
  have hp : InputPrefix p (encode r d ty x t) t ty (pulses x) (en r d ty x)
      (bits false) (bits true) := by
    constructor
    · intro s hs
      unfold encode
      split <;> simp [Bridge.history, pulses, show s < t + 1 by omega]
    · intro ha s hs
      simp [encode, p, ha, Bridge.history, show s < t + 1 by omega]
    all_goals
      intro s hs
      unfold encode
      split <;> simp [Bridge.history, show s < t + 1 by omega] <;> rfl
  obtain ⟨ys, he, _, hd, hs, hv⟩ :=
    full_contract_with_storage r d bram _ t ty _ _ _ _ hf hb hc hp t le_rfl
  exact ⟨ys, by simp [block, he], hd, hs, hv⟩

end Simulink
end Casper.BiplexCplxUnscrambler
