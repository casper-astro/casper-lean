import CasperLean.Blocks.BarrelSwitcherSource

/-!
# Barrel-switcher redraw control and executable register model

`initializerOutcome` is the represented control flow of
`barrel_switcher_init.m`; `resolve` maps the raw resolved arguments to a circuit
configuration. `step`/`run` interpret the populated drawing register by
register:

* `Mux<l+1>_<j>` (stage `j`, 0-based lane `l`) is a one-clock register whose
  select is `Slice<j>_<group>` and whose data inputs are `d0` = the same lane of the
  previous stage (or `In<l+1>` at stage 1) and `d1` = the lane wired by the
  literal `swRow` formula;
* `Slice<j>_<group>` reads bit `MSB-(j-1)` of `sel` (stage 1) or of `Delay<j-1>`;
* `Delay<1..n-1>` are the one-clock selector registers, `Delay_sync` and `den`
  are `n`-stage shift registers.

The initial contents of every register are an explicit argument. No data stage
has an enable input; `en` reaches only `den -> dvalid`. This interpreter is a
family-owned model of the drawn netlist, not `Netlist.run` or vendor simulation.
-/

namespace Casper.Blocks.BarrelSwitcher

/-- Raw resolved initializer arguments. `nInputs` is the evaluated `n_inputs`
    value (integer domain); `asyncOn` is the result of `strcmp(async, 'on')`.
    `none` means the argument is absent from the call, so the `defaults` cell
    of lines 41-46 supplies `1` and `'off'` through `get_var`. -/
structure RawCall where
  nInputs : Option Int
  asyncOn : Option Bool
  deriving DecidableEq

def resolvedN (r : RawCall) : Int := r.nInputs.getD 1

def resolvedAsync (r : RawCall) : Bool := r.asyncOn.getD false

/-- Represented outcomes of one `barrel_switcher_init` call. -/
inductive Outcome where
  | emptyError
  | cacheHit
  | maskTypeMismatch
  | invalidInput
  | storageEmpty
  | drawn
  deriving DecidableEq

/-- Integer specialization after same_state's empty-parameter checks. -/
def initializerOutcome (cacheHit maskMatches : Bool) (r : RawCall) : Outcome :=
  if cacheHit then Outcome.cacheHit
  else if maskMatches then
    (if resolvedN r < 0 then Outcome.invalidInput
     else if resolvedN r = 0 then Outcome.storageEmpty else Outcome.drawn)
  else Outcome.maskTypeMismatch

/-- Resolved circuit configuration. `n` is `n_inputs` (the circuit has `2^n`
    lanes), `async` the `en`/`dvalid` option, `selWidth` the width of the
    externally driven `sel` word, which the source does not fix. -/
structure Config where
  n : Nat
  async : Bool
  selWidth : Nat
  deriving DecidableEq

/-- A populated configuration that the MSB-relative slices can read:
    `Slice<n>_<group>` needs `sel` to have at least `n` bits. -/
def Legal (c : Config) : Prop := 1 ≤ c.n ∧ c.n ≤ c.selWidth

/-- Positive `n_inputs` gives a populated configuration; `selWidth` is the
    environment-supplied width of `sel`. -/
def resolve (r : RawCall) (selWidth : Nat) : Option Config :=
  if 0 < resolvedN r then
    some { n := (resolvedN r).toNat, async := resolvedAsync r, selWidth := selWidth }
  else none

/-- Inputs at one clock: the `sel` word, `sync_in`, `en` (read only when
    `async`), and the `2^n` data lanes (0-based; lane `l` is `In<l+1>`). -/
structure Input (α : Type) where
  sel : Nat
  sync : Bool
  en : Bool
  data : Nat → α

/-- Every register of the drawn circuit.
    `selDelay m` is `Delay<m>`, `mux j l` is `Mux<l+1>_<j>`,
    `syncDelay m` and `denDelay m` are stage `m` of `Delay_sync` and `den`. -/
structure State (α : Type) where
  selDelay : Nat → Nat
  mux : Nat → Nat → α
  syncDelay : Nat → Bool
  denDelay : Nat → Bool

/-- Public outputs at one clock; `dvalid` is `none` when the port is absent. -/
structure Output (α : Type) where
  syncOut : Bool
  dvalid : Option Bool
  data : Nat → α

/-- The `dvalid` port exists only when `async` is on. -/
def dvalidOf (async : Bool) (v : Bool) : Option Bool := if async then some v else none

/-- Xilinx two-input `Mux`: port 1 selects, `0 -> d0` (port 2), `1 -> d1` (port 3). -/
def mux2 {α : Type} (sel : Bool) (d0 d1 : α) : α := if sel then d1 else d0

theorem mux2_true {α : Type} (d0 d1 : α) : mux2 true d0 d1 = d1 := rfl

theorem mux2_false {α : Type} (d0 d1 : α) : mux2 false d0 d1 = d0 := rfl

/-- One-bit `Slice<j>_<group>` with `bit1 = -(j-1)` from the MSB of a `w`-bit word:
    bit position `w - j`. -/
def sliceBit (w j x : Nat) : Bool := x.testBit (w - j)

/-- Lane stride of stage `j`: the literal `2^n_inputs / 2^j`. -/
def stride (n j : Nat) : Nat := 2 ^ n / 2 ^ j

/-- 0-based source lane of port `d1` of stage `j`, lane `l`. -/
def d1Lane (n j l : Nat) : Nat := (l + stride n j) % 2 ^ n

/-- One clock of a shift register whose first stage loads `x`. -/
def shiftIn {β : Type} (x : β) (r : Nat → β) (m : Nat) : β := if m ≤ 1 then x else r (m - 1)

/-- Word read by `Slice<j>_<group>`: `sel` for `j = 1`, otherwise `Delay<j-1>`. -/
def sliceInput {α : Type} (s : State α) (x : Input α) (j : Nat) : Nat :=
  if j ≤ 1 then x.sel else s.selDelay (j - 1)

/-- Lanes entering stage `j`: the inputs for `j = 1`, else stage `j-1` registers. -/
def stageInput {α : Type} (s : State α) (x : Input α) (j : Nat) : Nat → α :=
  if j ≤ 1 then x.data else s.mux (j - 1)

/-- One synchronous clock of every register. -/
def step {α : Type} (c : Config) (s : State α) (x : Input α) : State α :=
  { selDelay := shiftIn x.sel s.selDelay
    mux := fun j l =>
      mux2 (sliceBit c.selWidth j (sliceInput s x j)) (stageInput s x j l)
        (stageInput s x j (d1Lane c.n j l))
    syncDelay := shiftIn x.sync s.syncDelay
    denDelay := if c.async then shiftIn x.en s.denDelay else s.denDelay }

/-- Register state after `t` clocks from the explicit initial state. -/
def run {α : Type} (c : Config) (init : State α) (inputs : Nat → Input α) : Nat → State α
  | 0 => init
  | t + 1 => step c (run c init inputs t) (inputs t)

/-- Registered public outputs of a state: `sync_out` is the last `Delay_sync`
    stage, `Out<l+1>` is `Mux<l+1>_<n>`, `dvalid` the last `den` stage. -/
def output {α : Type} (c : Config) (s : State α) : Output α :=
  { syncOut := s.syncDelay c.n
    dvalid := dvalidOf c.async (s.denDelay c.n)
    data := s.mux c.n }

/-- Public outputs at clock `t`. -/
def outputAt {α : Type} (c : Config) (init : State α) (inputs : Nat → Input α)
    (t : Nat) : Output α :=
  output c (run c init inputs t)

/-- Zero-filled registers with payload `z`, a concrete startup choice used by
    the witnesses (Xilinx register zero-initialization is vendor-external). -/
def zeroState {α : Type} (z : α) : State α :=
  { selDelay := fun _ => 0, mux := fun _ _ => z,
    syncDelay := fun _ => false, denDelay := fun _ => false }

/-! ## Evaluated MATLAB mask arguments

Shapes are MATLAB size vectors (at least two dimensions, no trailing
singleton dimensions past the second). Finite components denote the exact
represented values. The external evaluator supplies class-valid arrays. -/

inductive NumericClass where
  | double | single | int8 | uint8 | int16 | uint16 | int32 | uint32 | int64 | uint64 | logical
  deriving DecidableEq

inductive Component where
  | finite (value : Rat)
  | posInf | negInf | nan
  deriving DecidableEq

structure Scalar where
  realPart : Component
  imagPart : Option Component := none

inductive Value where
  | numeric (cls : NumericClass) (dims : List Nat) (data : List Scalar)
  | chars (dims : List Nat) (units : List UInt16)
  | stringScalar (units : List UInt16)
  | cell (dims : List Nat) (items : List Value)

def utf16 (c : Char) : List UInt16 :=
  let k := c.toNat
  if k < 65536 then [k.toUInt16] else
    [(55296 + (k - 65536) / 1024).toUInt16, (56320 + (k - 65536) % 1024).toUInt16]

def textValue (s : String) : Value :=
  let units := s.toList.flatMap utf16
  .chars (if units.isEmpty then [0,0] else [1,units.length]) units

def cellRow (xs : List Value) : Value := .cell [1,xs.length] xs

def scalar (c : NumericClass) (v : Component) : Value :=
  .numeric c [1,1] [⟨v,none⟩]

def number (n : Nat) : Value := scalar .double (.finite n)

def dimensions : Value → List Nat
  | .numeric _ d _ | .cell d _ | .chars d _ => d
  | .stringScalar _ => [1,1]

def sameClass : Value → Value → Bool
  | .numeric a _ _, .numeric b _ _ => a == b
  | .cell .., .cell .. | .chars .., .chars .. | .stringScalar .., .stringScalar .. => true
  | _, _ => false

def componentEq (nan : Bool) (a b : Component) : Bool :=
  a == b && (nan || a != .nan)

def scalarEq (nan : Bool) (a b : Scalar) : Bool :=
  componentEq nan a.realPart b.realPart &&
  componentEq nan (a.imagPart.getD (.finite 0)) (b.imagPart.getD (.finite 0))

def codes (units : List UInt16) : List Scalar :=
  units.map fun u => ⟨.finite u.toNat, none⟩

def charRow (d : List Nat) (xs : List UInt16) : Bool :=
  d == [1,xs.length] || (xs.isEmpty && d == [0,0])

/-- Class-sensitive mode implements same_values recursively. Loose mode
compares array contents across numeric, logical and character classes. -/
def valueEq (strict nan : Bool) (a b : Value) : Bool :=
  (!strict || sameClass a b) &&
  match a, b with
  | .numeric _ d xs, .numeric _ e ys => d == e && xs.isEqv ys (scalarEq nan)
  | .chars d xs, .numeric _ e ys => d == e && (codes xs).isEqv ys (scalarEq nan)
  | .numeric _ d xs, .chars e ys => d == e && xs.isEqv (codes ys) (scalarEq nan)
  | .chars d xs, .chars e ys => d == e && xs == ys
  | .stringScalar xs, .stringScalar ys => xs == ys
  | .chars d xs, .stringScalar ys | .stringScalar ys, .chars d xs => charRow d xs && xs == ys
  | .cell d xs, .cell e ys =>
    let rec compareItems : List Value → List Value → Bool
      | [], [] => true
      | u::us, v::vs => valueEq strict nan u v && compareItems us vs
      | _, _ => false
    d == e && compareItems xs ys
  | _, _ => false
termination_by structural a

def isequal := valueEq false false

def isequaln := valueEq false true

def sameValues := valueEq true true

/-- Look only in odd positions. Keep the membership proof for recursive lookup. -/
def firstPair (key : String) (args : List Value) : Option {v // v ∈ args} :=
  match args with
  | name::value::rest =>
    if isequal name (textValue key) && (sameClass name (textValue key) ||
        sameClass name (.stringScalar [])) then some ⟨value, by simp⟩
    else (firstPair key rest).map fun v => ⟨v.val, by simp [v.property]⟩
  | _ => none

def getVar (key : String) (args : List Value) : Value :=
  match firstPair key args with
  | some v => v.val
  | none =>
    match firstPair "defaults" args with
    | some ⟨.cell _ nested, _h⟩ => getVar key nested
    | _ => scalar .double .nan
termination_by sizeOf args
decreasing_by
  have := List.sizeOf_lt_of_mem _h
  simp only [Value.cell.sizeOf_spec] at this
  omega

def defaultArgs : List Value :=
  [textValue "n_inputs", number 1, textValue "async", textValue "off",
   textValue "reg_retiming", textValue "on", textValue "draw_version", number 3]

def serialized (args : List Value) : List Value :=
  textValue "defaults" :: cellRow defaultArgs :: args

/-- The checkbox accepts character or string text, never numeric character codes. -/
def textOn (v : Value) : Bool :=
  (sameClass v (textValue "on") || sameClass v (.stringScalar [])) && isequal v (textValue "on")

/-- The mask contract permits one scalar cell wrapper. A multi-element
cell is outside this scalar interface even when all its entries are on. -/
def checkbox : Value → Bool
  | .cell d xs =>
    match d, xs with
    | [1,1], [v] => textOn v
    | _, _ => false
  | v => textOn v

/-- Rounding of an already integral, nonnegative value to binary64, ties to even. -/
def asDouble (n : Nat) : Nat :=
  let stepSize := 2 ^ (n.log2 - 52)
  let q := n / stepSize
  let r := 2 * (n % stepSize)
  if r > stepSize || (r == stepSize && q % 2 == 1) then (q + 1) * stepSize else q * stepSize

def validatedN : Value → Option Nat
  | .numeric _ [1,1] [⟨.finite x, none⟩] =>
    if x.den = 1 ∧ 0 ≤ x.num then some (asDouble x.num.toNat) else none
  | _ => none

/-! ## same_state, save_state and invalidation -/

inductive Retry where
  | blank | empty | nonempty | throws
  deriving DecidableEq

inductive Check where
  | emptyMaskParamError | evaluationError | hit | miss
  deriving DecidableEq

/-- Only n_inputs has an evaluated mask field in this family. -/
def checkEmpty (retry : Retry) : List Value → Option Check
  | key::v::xs =>
    if sameValues key (textValue "n_inputs") && (dimensions v).contains 0 then
      match retry with
      | .nonempty => some .emptyMaskParamError
      | .throws => some .evaluationError
      | _ => checkEmpty retry xs
    else checkEmpty retry xs
  | _ => none

abbrev Fields := List (Value × Value)

/-- Successful setfield writes to a scalar parameter structure. Later names win. -/
def fields : List Value → Fields
  | key::v::xs =>
    let tail := fields xs
    if tail.any (fun p => sameValues key p.1) then tail else (key,v)::tail
  | _ => []

structure Cache where
  state : Option Nat := none
  version : Option Value := none
  snapshot : Option Value := none
  parameters : Option Fields := none
  persistent : Bool := false
  scalarStruct : Bool := true

abbrev HashCell := Value → Nat

def cacheMatch (hash : HashCell) (old : Cache) (key : Value) : Bool :=
  old.scalarStruct && old.version.any (fun v => isequal v (number 3)) &&
    old.state == some (hash key) && old.snapshot.any (fun s => sameValues s key)

def sameState (hash : HashCell) (old : Cache) (retry : Retry) (args : List Value) : Check :=
  match checkEmpty retry args with
  | some err => err
  | none => if cacheMatch hash old (cellRow args) then .hit else .miss

def invalidate (old : Cache) : Cache :=
  if old.scalarStruct && old.parameters.isSome && old.state.isSome then
    {old with state := none}
  else old

def saved (hash : HashCell) (library : Bool) (key : Value) (args : List Value) : Cache :=
  if library then { parameters := some (fields args), persistent := true }
  else { state := some (hash key), version := some (number 3), snapshot := some key,
         parameters := some (fields args), persistent := true }

def fieldsAgree (before after : Fields) : Bool :=
  before.length == after.length && after.all fun p => before.any fun q =>
    sameValues p.1 q.1 && isequaln p.2 q.2

def optionalFieldEq : Option Value → Option Value → Bool
  | none, none => true
  | some x, some y => isequaln x y
  | _, _ => false

def previousAgrees (a b : Cache) : Bool :=
  a.scalarStruct && a.state == b.state &&
  optionalFieldEq a.version b.version &&
  optionalFieldEq a.snapshot b.snapshot &&
  a.parameters.any (fun x => b.parameters.any (fieldsAgree x))

inductive SaveAction where
  | odd | unchanged | write | failed (why : Check)
  deriving DecidableEq

def saveKey (args : List Value) : Option (Value × List Value × List Value) :=
  match args with
  | .cell d xs :: tail => some (.cell d xs, xs, tail)
  | _ => none

/-- The ordinary path always writes. A separate key is saved in its original
shape, but same_state receives the comma-separated contents as varargin. -/
def saveState (hash : HashCell) (old : Cache) (retry : Retry) (library : Bool)
    (args : List Value) : SaveAction × Cache :=
  let separate := saveKey args
  let (key,items,params) := separate.getD (cellRow args,args,args)
  let next := saved hash library key params
  if params.length % 2 != 0 then (.odd,old)
  else if separate.isSome && old.persistent && previousAgrees old next then
    match sameState hash old retry items with
    | .hit =>
      if old.parameters.any (fun ps => (fields params).all fun p => ps.any fun q =>
          sameValues p.1 q.1 && sameClass p.2 q.2) then (.unchanged,old) else (.write,next)
    | .miss => (.write,next)
    | err => (.failed err,old)
  else (.write,next)

/-! ## Direct-child reuse and the callback -/

structure Found where
  parent : String
  name : String
  isBlock : Bool
  handle : Nat

def distinctHandles : List Nat → List Nat
  | [] => []
  | h::hs => if h ∈ hs then distinctHandles hs else h :: distinctHandles hs

theorem distinct_inventory (hs : List Nat) :
    (distinctHandles hs).Nodup ∧ (∀ x, x ∈ distinctHandles hs ↔ x ∈ hs) := by
  induction hs with
  | nil => simp [distinctHandles]
  | cons h hs ih =>
    rw [distinctHandles]
    split
    · rename_i hm
      refine ⟨ih.1, fun x => ?_⟩
      rw [ih.2, List.mem_cons]
      exact ⟨Or.inr, fun e => e.elim (fun h => h.symm ▸ hm) id⟩
    · simp [List.nodup_cons, ih.1, ih.2, *]

def handles (parent name : String) (found : List Found) : List Nat :=
  (distinctHandles ((found.filter fun f => f.isBlock && f.name == name && f.parent == parent).map
    Found.handle)).mergeSort

inductive Link where
  | inactive (ancestor : String)
  | resolved (reference : String)
  | unlinked (kind : String)
  | implicitLink (ancestor kind : String)
  | unknown

def builtin (kind : String) : String :=
  if kind == "SubSystem" || kind == "S-Function" then "" else "built-in/" ++ kind

def linkSource : Link → String
  | .inactive a | .resolved a => a
  | .unlinked k => builtin k
  | .implicitLink a k => if a.isEmpty then builtin k else a
  | .unknown => ""

inductive Reuse where
  | add (path : String) (child : Node)
  | configure (handle : Nat) (child : Node)
  | replace (handle : Nat) (path : String) (child : Node)
  | multiple

structure Search where
  fullName : String
  found : List Found
  link : Nat → Link
  forceReuse : Bool

def reuseBlock (s : Search) (node : Node) : Reuse :=
  let path := s.fullName ++ "/" ++ node.name.replace "/" "//"
  match handles s.fullName node.name s.found with
  | [] => .add path node
  | [h] =>
    let src := (linkSource (s.link h)).replace "\n" " "
    if src.toLower == node.template.toLower || s.forceReuse then .configure h node
    else .replace h path node
  | _ => .multiple

inductive Decision where
  | stop (outcome : Outcome)
  | redraw (n : Nat) (async : Bool)
  deriving DecidableEq

/-- same_state checks evaluated empties before looking at UserData.
On a miss, validation precedes every graph or cache mutation. -/
def initializeMask (hash : HashCell) (old : Cache) (retry : Retry) (mask : String)
    (args : List Value) : Decision :=
  let key := serialized args
  match sameState hash old retry key with
  | .hit => .stop .cacheHit
  | .miss =>
    if mask != sourceMaskType then .stop .maskTypeMismatch
    else
      let count := getVar "n_inputs" key
      let mode := getVar "async" key
      match validatedN count with
      | none => .stop .invalidInput
      | some n => .redraw n (checkbox mode)
  | _ => .stop .emptyError

inductive Event where
  | munge (args : List Value)
  | expire (cache : Cache)
  | readLines
  | deleteLine (handle : Nat)
  | reuse (action : Reuse)
  | connect (wire : Wire)
  | clean
  | save (action : SaveAction) (cache : Cache)

/-- Ordered deletion attempts. A failure after expiration leaves the old
parameter fields available to the mask, with no reusable state. -/
def deleteLines (old : Cache) (lines : List Nat) : List Event :=
  [.expire (invalidate old), .readLines] ++ lines.map Event.deleteLine

/-- Source schedule for a successful draw, stopping before the final clean
and save. Events are attempts. A host exception aborts the remaining suffix. -/
def drawEvents (s : Search) (n : Nat) (a : Bool) : List Event :=
  let reuse := fun node => Event.reuse (reuseBlock s node)
  let nodes := generatedNodes n a
  let wires := generatedWires n a
  let beforeGroups := 4 + 2 ^ n * (n+2) + (n-1)
  let afterGroups := 2 + (n-1) + sliceCount n + n * 2 ^ n
  if n = 0 then [] else
    (nodes.take 4).map reuse ++ (wires.take 2).map Event.connect ++
    ((nodes.drop 4).take (beforeGroups-4)).map reuse ++
    ((wires.drop 2).take (n-1)).map Event.connect ++
    drawLoop n (fun j => drawLoop (groupCount n) fun g =>
      [reuse (sliceNode j g)] ++ (groupWires n j g).map Event.connect) ++
    ((wires.drop afterGroups).take ((3 + 2*(n-1))*2^n)).map Event.connect ++
    (if a then (sideNodes n true).map reuse ++
      (wires.drop (afterGroups + (3 + 2*(n-1))*2^n)).map Event.connect else [])

def callback (hash : HashCell) (old : Cache) (retry : Retry) (mask : String)
    (args : List Value) (library : Bool) (lines : List Nat) (s : Search) : Outcome × List Event :=
  match initializeMask hash old retry mask args with
  | .stop reason => (reason,[])
  | .redraw n a =>
    let result := saveState hash (invalidate old) retry library (serialized args)
    (if n = 0 then .storageEmpty else .drawn,
      [.munge args] ++ deleteLines old lines ++ drawEvents s n a ++ [.clean,.save result.1 result.2])

theorem handle_inventory (parent name : String) (found : List Found) :
    (handles parent name found).Pairwise (· < ·) ∧
    (∀ h, h ∈ handles parent name found ↔ ∃ f ∈ found,
      (f.isBlock = true ∧ f.name = name) ∧ f.parent = parent ∧ f.handle = h) := by
  let raw := (found.filter fun f => f.isBlock && f.name == name && f.parent == parent).map Found.handle
  let cmp := fun a b : Nat => decide (a ≤ b)
  have perm := List.mergeSort_perm (distinctHandles raw) cmp
  constructor
  · have le := List.pairwise_mergeSort (le := cmp) (by simp [cmp]; omega)
      (by simp [cmp]; omega) (distinctHandles raw)
    have nd := perm.nodup_iff.mpr (distinct_inventory raw).1
    exact (le.and nd).imp fun h => Nat.lt_of_le_of_ne (of_decide_eq_true h.1) h.2
  · intro h
    rw [show handles parent name found = (distinctHandles raw).mergeSort cmp from rfl, perm.mem_iff, (distinct_inventory raw).2]
    simp [raw, and_assoc]

theorem recursive_snapshot (d e : List Nat) (a b : Value) (xs ys : List Value) :
    sameValues (.cell d (a::xs)) (.cell e (b::ys)) =
      (d == e && (sameValues a b && valueEq.compareItems true true xs ys)) := by
  unfold sameValues
  rw [valueEq.eq_def]
  simp [sameClass, valueEq.compareItems]

theorem string_scalar_comparison (strict nan : Bool) (xs ys : List UInt16) :
    valueEq strict nan (.stringScalar xs) (.stringScalar ys) = (xs == ys) := by
  rw [valueEq.eq_def]
  simp [sameClass]

theorem numeric_comparison (c k : NumericClass) (d e : List Nat) (xs ys : List Scalar) :
    isequal (.numeric c d xs) (.numeric k e ys) = (d == e && xs.isEqv ys (scalarEq false)) ∧
    isequaln (.numeric c d xs) (.numeric k e ys) = (d == e && xs.isEqv ys (scalarEq true)) ∧
    sameValues (.numeric c d xs) (.numeric k e ys) =
      (c == k && (d == e && xs.isEqv ys (scalarEq true))) := by
  simp only [isequal, isequaln, sameValues, valueEq.eq_def, sameClass, Bool.not_true,
    Bool.not_false, Bool.true_or, Bool.false_or, Bool.true_and, and_self]

theorem character_units (s : String) :
    textValue s = .chars (if (s.toList.flatMap utf16).isEmpty then [0,0]
      else [1,(s.toList.flatMap utf16).length]) (s.toList.flatMap utf16) ∧
    (∀ c, utf16 c = if c.toNat < 65536 then [c.toNat.toUInt16]
      else [(55296 + (c.toNat - 65536) / 1024).toUInt16,
            (56320 + (c.toNat - 65536) % 1024).toUInt16]) := ⟨rfl, fun _ => rfl⟩

theorem validation_exact (v : Value) :
    validatedN v = match v with
    | .numeric _ [1,1] [⟨.finite x,none⟩] =>
      if x.den = 1 ∧ 0 ≤ x.num then some (asDouble x.num.toNat) else none
    | _ => none := rfl

theorem lookup_first (key : String) (xs : List Value) (v : {x // x ∈ xs})
    (h : firstPair key xs = some v) : getVar key xs = v.val := by
  rw [getVar.eq_def, h]

theorem lookup_missing (key : String) (xs : List Value)
    (miss : firstPair key xs = none) (noDefaults : firstPair "defaults" xs = none) :
    getVar key xs = .numeric .double [1,1] [⟨.nan,none⟩] := by
  rw [getVar.eq_def, miss, noDefaults]
  rfl

theorem lookup_nested (key : String) (xs nested : List Value) (shape : List Nat)
    (mem : Value.cell shape nested ∈ xs) (miss : firstPair key xs = none)
    (fallback : firstPair "defaults" xs = some ⟨.cell shape nested,mem⟩) :
    getVar key xs = getVar key nested := by
  rw [getVar.eq_def, miss, fallback]

theorem serialized_defaults (args : List Value) :
    serialized args = textValue "defaults" :: cellRow
      [textValue "n_inputs", number 1, textValue "async", textValue "off",
       textValue "reg_retiming", textValue "on", textValue "draw_version", number 3] :: args := rfl

/-- The exact text of on is two UTF-16 units. -/
theorem async_text (xs : List UInt16) :
    checkbox (.stringScalar xs) = (xs == [111,110]) ∧
    checkbox (.chars [1,2] xs) = (xs == [111,110]) := by
  have on : textValue "on" = .chars [1,2] [111,110] := rfl
  simp [checkbox, textOn, on, isequal, sameClass, valueEq, charRow]
  exact Bool.beq_comm

theorem async_scalar_cell (v : Value) :
    checkbox (.cell [1,1] [v]) = textOn v := rfl

theorem async_nonscalar_cell (d : List Nat) (xs : List Value) (h : d ≠ [1,1]) :
    checkbox (.cell d xs) = false := by
  rw [checkbox]
  exact fun _ eq _ => h eq

/-- Exercise both text classes through get_var, validation and the redraw decision. -/
theorem async_redraw_examples :
    let draw := fun v => initializeMask (fun _ => 0) {} .blank "barrel_switcher"
      [textValue "async", v]
    let on := textValue "on"
    let str := Value.stringScalar [111,110]
    draw str = .redraw 1 true ∧
    draw (cellRow [on]) = .redraw 1 true ∧
    draw (cellRow [str]) = .redraw 1 true ∧
    draw (cellRow [textValue "off"]) = .redraw 1 false ∧
    draw (cellRow [on,on]) = .redraw 1 false ∧
    draw (cellRow [on,textValue "off"]) = .redraw 1 false ∧
    draw (.cell [0,0] []) = .redraw 1 false ∧
    draw (cellRow [cellRow [on]]) = .redraw 1 false := by
  decide +kernel

theorem rounding_halfway (n : Nat) (tie : 2 * (n % (2 ^ (n.log2 - 52))) = 2 ^ (n.log2 - 52)) :
    let stepSize := 2 ^ (n.log2 - 52)
    let q := n / stepSize
    asDouble n = (if q % 2 = 1 then q + 1 else q) * stepSize := by
  simp [asDouble, tie]
  split <;> rfl

theorem rounding_examples :
    asDouble 9007199254740993 = 9007199254740992 ∧
    asDouble 9007199254740995 = 9007199254740996 ∧
    validatedN (scalar .uint64 (.finite 9007199254740995)) = some 9007199254740996 := by
  decide +kernel

theorem cache_hit_iff (hash : HashCell) (old : Cache) (key : Value) :
    cacheMatch hash old key = true ↔ old.scalarStruct = true ∧
      (∃ v, old.version = some v ∧ isequal v (number 3) = true) ∧
      old.state = some (hash key) ∧ ∃ s, old.snapshot = some s ∧ sameValues s key = true := by
  simp [cacheMatch, Option.any_eq_true, and_assoc]

theorem collision_miss (hash : HashCell) (old : Cache) (key s : Value)
    (hs : old.snapshot = some s) (hne : sameValues s key = false) :
    cacheMatch hash old key = false := by
  simp [cacheMatch, hs, hne]

theorem expiration (old : Cache) (lines : List Nat) :
    deleteLines old lines = [.expire (invalidate old),.readLines] ++ lines.map Event.deleteLine ∧
    invalidate old = (if old.scalarStruct && old.parameters.isSome && old.state.isSome
      then {old with state := none} else old) ∧
    (old.scalarStruct → old.parameters.isSome → (invalidate old).state = none) := by
  refine ⟨rfl, rfl, ?_⟩
  intro h p
  cases e : old.state <;> simp [invalidate, h, p, e]

theorem saved_fields (hash : HashCell) (key : Value) (args : List Value) :
    saved hash false key args = ⟨some (hash key), some (number 3), some key,
      some (fields args), true, true⟩ ∧
    saved hash true key args = ⟨none,none,none,some (fields args),true,true⟩ := ⟨rfl,rfl⟩

theorem ordinary_save (hash : HashCell) (old : Cache) (r : Retry) (lib : Bool)
    (args : List Value) (h : args.length % 2 = 0) :
    saveState hash old r lib (serialized args) =
      (.write, saved hash lib (cellRow (serialized args)) (serialized args)) := by
  simp [saveState, saveKey, serialized, textValue, h, Nat.add_mod]

theorem same_state_order (hash : HashCell) (old : Cache) (r : Retry) (args : List Value) :
    sameState hash old r args = match checkEmpty r args with
    | some error => error
    | none => if cacheMatch hash old (cellRow args) then .hit else .miss := rfl

theorem typed_partition (hash : HashCell) (old : Cache) (r : Retry) (mask : String)
    (args : List Value) :
    let key := serialized args
    initializeMask hash old r mask args =
      match sameState hash old r key with
      | .hit => .stop .cacheHit
      | .miss => if mask != "barrel_switcher" then .stop .maskTypeMismatch else
        match validatedN (getVar "n_inputs" key) with
        | none => .stop .invalidInput
        | some n => .redraw n (checkbox (getVar "async" key))
      | _ => .stop .emptyError := rfl

theorem invalid_no_effects (hash : HashCell) (old : Cache) (r : Retry) (args : List Value)
    (lib : Bool) (lines : List Nat) (s : Search)
    (miss : sameState hash old r (serialized args) = .miss)
    (bad : validatedN (getVar "n_inputs" (serialized args)) = none) :
    callback hash old r "barrel_switcher" args lib lines s = (.invalidInput,[]) := by
  simp [callback, initializeMask, miss, sourceMaskType, bad]

theorem redraw_order (hash : HashCell) (old : Cache) (r : Retry) (mask : String)
    (args : List Value) (lib : Bool) (lines : List Nat) (s : Search) (n : Nat) (a : Bool)
    (h : initializeMask hash old r mask args = .redraw n a)
    (even : args.length % 2 = 0) :
    callback hash old r mask args lib lines s =
      (if n = 0 then .storageEmpty else .drawn,
       [.munge args] ++ deleteLines old lines ++ drawEvents s n a ++
       [.clean,.save .write (saved hash lib (cellRow (serialized args)) (serialized args))]) := by
  rw [callback, h]
  simp only [ordinary_save hash (invalidate old) r lib args even]

theorem direct_reuse (s : Search) (node : Node) :
    let path := s.fullName ++ "/" ++ node.name.replace "/" "//"
    reuseBlock s node =
      match handles s.fullName node.name s.found with
      | [] => .add path node
      | [h] => if ((linkSource (s.link h)).replace "\n" " ").toLower == node.template.toLower ||
          s.forceReuse then .configure h node else .replace h path node
      | _ => .multiple := rfl

theorem schedule_exact (s : Search) (n : Nat) (a : Bool) :
  drawEvents s n a =
  let reuse := fun node => Event.reuse (reuseBlock s node)
  let nodes := generatedNodes n a
  let wires := generatedWires n a
  let beforeGroups := 4 + 2 ^ n * (n+2) + (n-1)
  let afterGroups := 2 + (n-1) + sliceCount n + n * 2 ^ n
  if n = 0 then [] else
    (nodes.take 4).map reuse ++ (wires.take 2).map Event.connect ++
    ((nodes.drop 4).take (beforeGroups-4)).map reuse ++
    ((wires.drop 2).take (n-1)).map Event.connect ++
    drawLoop n (fun j => drawLoop (groupCount n) fun g =>
      [reuse (sliceNode j g)] ++ (groupWires n j g).map Event.connect) ++
    ((wires.drop afterGroups).take ((3 + 2*(n-1))*2^n)).map Event.connect ++
    (if a then (sideNodes n true).map reuse ++
      (wires.drop (afterGroups + (3 + 2*(n-1))*2^n)).map Event.connect else []) := rfl

theorem separate_save (hash : HashCell) (old : Cache) (r : Retry) (lib : Bool)
    (d : List Nat) (items params : List Value) :
    let next := saved hash lib (.cell d items) params
    saveState hash old r lib (.cell d items :: params) =
      if params.length % 2 != 0 then (.odd,old)
      else if old.persistent && previousAgrees old next then
        match sameState hash old r items with
        | .hit =>
          if old.parameters.any (fun ps => (fields params).all fun p => ps.any fun q =>
              sameValues p.1 q.1 && sameClass p.2 q.2) then (.unchanged,old) else (.write,next)
        | .miss => (.write,next)
        | err => (.failed err,old)
      else (.write,next) := rfl

theorem reuse_and_save_examples (s : Search) (node : Node) (h k : Nat) (tail : List Nat) :
    let key := cellRow [textValue "x",number 1]
    let params := [textValue "p",number 2]
    let hash : HashCell := fun _ => 1
    let old := saved hash false key params
    (saveState hash old .blank false (key::params)).1 = .unchanged ∧
    (saveState hash old .blank false [key,textValue "p",scalar .uint32 (.finite 2)]).1 = .write ∧
    (saveState hash old .blank false (cellRow [textValue "x",scalar .uint32 (.finite 1)]::params)).1 =
      .write ∧
    (saveState hash old .blank false [key,textValue "p"]).1 = .odd ∧
    fieldsAgree (fields [textValue "x",number 1,textValue "x",number 2]) [(textValue "x",number 2)] = true ∧
    (handles s.fullName node.name s.found = [] →
      reuseBlock s node = .add (s.fullName ++ "/" ++ node.name.replace "/" "//") node) ∧
    (handles s.fullName node.name s.found = [h] → s.forceReuse = true →
      reuseBlock s node = .configure h node) ∧
    (handles s.fullName node.name s.found = h::k::tail → reuseBlock s node = .multiple) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro e
    simp [reuseBlock,e]
  · intro e f
    simp [reuseBlock,e,f]
  · intro e
    simp [reuseBlock,e]

theorem component_comparison (nan : Bool) (x y : Scalar) :
    scalarEq nan x y =
      ((x.realPart == y.realPart && (nan || x.realPart != .nan)) &&
       (x.imagPart.getD (.finite 0) == y.imagPart.getD (.finite 0) &&
         (nan || x.imagPart.getD (.finite 0) != .nan))) := rfl

theorem char_numeric_comparison (nan : Bool) (d e : List Nat) (us : List UInt16)
    (cls : NumericClass) (xs : List Scalar) :
    valueEq false nan (.chars d us) (.numeric cls e xs) =
      (d == e && (us.map fun u => (⟨.finite u.toNat, none⟩ : Scalar)).isEqv xs (scalarEq nan)) ∧
    valueEq false nan (.numeric cls e xs) (.chars d us) =
      (e == d && xs.isEqv (codes us) (scalarEq nan)) ∧
    sameValues (.chars d us) (.numeric cls e xs) = false := by
  simp only [sameValues, valueEq.eq_def, sameClass, codes, Bool.not_true, Bool.not_false,
    Bool.true_or, Bool.false_or, Bool.true_and, Bool.false_and, and_self]

theorem shapes_exact (cls : NumericClass) (v : Component) (d e : List Nat) :
    dimensions (scalar cls v) = [1,1] ∧
    sameValues (.cell d []) (.cell e []) = (d == e) ∧
    sameValues (.numeric cls d []) (.numeric cls e []) = (d == e) ∧
    isequaln (.chars d []) (.numeric cls e []) = (d == e) := by
  simp [dimensions, scalar, sameValues, isequaln, valueEq, valueEq.compareItems, sameClass,
    codes, List.isEqv]

theorem empty_preflight (r : Retry) (key v : Value) (xs : List Value) :
    checkEmpty r (key::v::xs) =
      if sameValues key (textValue "n_inputs") && (dimensions v).contains 0 then
        match r with
        | .nonempty => some .emptyMaskParamError
        | .throws => some .evaluationError
        | _ => checkEmpty r xs
      else checkEmpty r xs := by
  cases r <;> rfl

theorem first_key (key : String) (name v : Value) (tail : List Value) :
    (firstPair key (name::v::tail)).map Subtype.val =
      if isequal name (textValue key) && (sameClass name (textValue key) ||
        sameClass name (.stringScalar [])) then some v else (firstPair key tail).map Subtype.val := by
  rw [firstPair]
  split <;> simp

theorem agreement_exact (a b : Cache) :
    previousAgrees a b =
      (a.scalarStruct && a.state == b.state &&
       optionalFieldEq a.version b.version && optionalFieldEq a.snapshot b.snapshot &&
       a.parameters.any (fun xs => b.parameters.any fun ys =>
         xs.length == ys.length && ys.all fun p => xs.any fun q =>
           sameValues p.1 q.1 && isequaln p.2 q.2)) := rfl

theorem reuse_sources (a k : String) :
    linkSource (.inactive a) = a ∧ linkSource (.resolved a) = a ∧
    linkSource (.unlinked k) =
      (if k == "SubSystem" || k == "S-Function" then "" else "built-in/" ++ k) ∧
    linkSource (.implicitLink a k) = (if a.isEmpty then builtin k else a) ∧
    linkSource .unknown = "" := ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Bridge from the typed redraw to the Legal domain of full_contract. -/
theorem redraw_config (hash : HashCell) (old : Cache) (r : Retry) (mask : String)
    (args : List Value) (n w : Nat) (a : Bool) (hn : 1 ≤ n) (hw : n ≤ w)
    (h : initializeMask hash old r mask args = .redraw n a) :
    sameState hash old r (serialized args) = .miss ∧ mask = "barrel_switcher" ∧
    validatedN (getVar "n_inputs" (serialized args)) = some n ∧
    a = checkbox (getVar "async" (serialized args)) ∧ Legal ⟨n,a,w⟩ := by
  cases miss : sameState hash old r (serialized args) <;>
    simp [initializeMask, sourceMaskType, miss] at h
  by_cases hm : mask = "barrel_switcher"
  · cases val : validatedN (getVar "n_inputs" (serialized args)) <;> simp [hm, val] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨rfl, hm, rfl, rfl, hn, hw⟩
  · simp [hm] at h

end Casper.Blocks.BarrelSwitcher
