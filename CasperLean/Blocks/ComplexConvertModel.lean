import CasperLean.Blocks.ComplexConvertConfig

/-! Executable, typed child composition for the pinned `complex_convert` graph.
The entry point is `runPrefix` / `outputAt`, using `transition` and two finite
shift registers. It is not `Casper.HW.Netlist.run` or recursive `eval`.
Every public sample is a present fixed-width word. `origin` is proof-only event
identity: `none` denotes initialization, never a hardware valid signal. -/

namespace Casper.ComplexConvert

abbrev Word (width : Nat) := Fin (pow2 width)

def zeroWord (width : Nat) : Word width := ⟨0, pow2_pos width⟩

/-- Source slice primitives anchor real at the actual input MSB and imaginary
at its LSB. The intended packed input has `width = nIn + nIn`; wider and
overlapping slices are also represented. The admitted slice domain is
`nIn ≤ width`. No incoming signedness or binary point survives reinterpret. -/
def splitWord (nIn width : Nat) (input : Word width) : Word nIn × Word nIn :=
  (⟨(input.val / pow2 (width - nIn)) % pow2 nIn,
    Nat.mod_lt _ (pow2_pos _)⟩,
   ⟨input.val % pow2 nIn, Nat.mod_lt _ (pow2_pos _)⟩)

def convertWord (c : Configuration) (input : Word c.nIn) : Word c.nOut :=
  ⟨convertBits c.quantization c.overflow c.nOut c.bpIn c.bpOut
      (signedDecode c.nIn input.val),
    convertBits_lt _ _ _ _ _ _⟩

inductive Channel where
  | real | imaginary
  deriving DecidableEq, Repr

def selectChannel {α : Type} (p : α × α) : Channel → α
  | .real => p.1
  | .imaginary => p.2

/-- The typed routing record is executable wiring, not just a diagram. -/
structure Routing where
  toRealConverter : Channel
  toImaginaryConverter : Channel
  toHighOutput : Channel
  toLowOutput : Channel
  deriving DecidableEq, Repr

def sourceRouting : Routing := ⟨.real, .imaginary, .real, .imaginary⟩

/-- Incoming metadata is deliberately erased by c_to_ri's signed reinterpret.
The width controls the actual real slice anchor. -/
structure InputType where
  width : Nat
  signed : Bool := false
  binaryPoint : Int := 0
  deriving DecidableEq, Repr

/-- A represented circuit carries its resolved parent parameters and actual
wiring. A generator admission error is a Lean-domain classification, not an
assertion about the order of MATLAB/vendor exceptions. -/
structure Circuit where
  configuration : Configuration
  inputType : InputType
  routing : Routing

def generate (c : Configuration) (inputType : InputType) : Option Circuit :=
  if Valid c ∧ c.nIn ≤ inputType.width then
    some ⟨c, inputType, sourceRouting⟩
  else none

abbrev sourceCircuit (c : Configuration) (inputType : InputType) : Circuit :=
  ⟨c, inputType, sourceRouting⟩

/-- A pipeline token has a physical component word and a ghost source event. -/
structure Token (width : Nat) where
  word : Word width
  origin : Option Nat
  deriving DecidableEq, Repr

def initialToken (width : Nat) : Token width := ⟨zeroWord width, none⟩

def convertedInputs (g : Circuit) (time : Nat) (input : Word g.inputType.width) :
    Token g.configuration.nOut × Token g.configuration.nOut :=
  let parts := splitWord g.configuration.nIn g.inputType.width input
  (⟨convertWord g.configuration (selectChannel parts g.routing.toRealConverter), some time⟩,
   ⟨convertWord g.configuration (selectChannel parts g.routing.toImaginaryConverter), some time⟩)

/-- A register bank has exactly L cells; latency zero has no cells. -/
abbrev LaneState (α : Type) (latency : Nat) := Fin latency → α

def laneInitial {α : Type} (latency : Nat) (zero : α) : LaneState α latency :=
  fun _ => zero

def laneNext {α : Type} (latency : Nat) (state : LaneState α latency) (input : α) :
    LaneState α latency :=
  fun i => if h : i.val + 1 < latency then state ⟨i.val + 1, h⟩ else input

def laneRead {α : Type} (latency : Nat) (state : LaneState α latency) (input : α) : α :=
  if h : 0 < latency then state ⟨0, h⟩ else input

def laneStateAt {α : Type} (latency : Nat) (zero : α) (input : Nat → α) :
    Nat → LaneState α latency
  | 0 => laneInitial latency zero
  | time + 1 => laneNext latency (laneStateAt latency zero input time) (input time)

def laneOutput {α : Type} (latency : Nat) (zero : α) (input : Nat → α) (time : Nat) : α :=
  laneRead latency (laneStateAt latency zero input time) (input time)

abbrev State (c : Configuration) :=
  LaneState (Token c.nOut) c.latency × LaneState (Token c.nOut) c.latency

def initialState (c : Configuration) : State c :=
  (laneInitial c.latency (initialToken c.nOut),
   laneInitial c.latency (initialToken c.nOut))

/-- Two component tokens before their bit-preserving unsigned reinterpret and
concatenation. The first component is physically the high half. -/
abbrev Output (width : Nat) := Token width × Token width

structure PublicWord where
  width : Nat
  signed : Bool
  binaryPoint : Int
  bits : Nat
  deriving DecidableEq, Repr

/-- The output is unsigned with binary point zero; component binary points
remain interpretation metadata of the two decoded halves. -/
def packOutput (width : Nat) (out : Output width) : PublicWord :=
  ⟨width + width, false, 0, out.1.word.val * pow2 width + out.2.word.val⟩

/-- One actual sample transition: split and reinterpret, independently
convert both components, read/shift both pipelines, route, then concatenate.
There are no reset, enable, valid, stall or backpressure inputs. -/
def transition (g : Circuit) (state : State g.configuration) (time : Nat)
    (input : Word g.inputType.width) : State g.configuration × Output g.configuration.nOut :=
  let incoming := convertedInputs g time input
  let emitted :=
    (laneRead g.configuration.latency state.1 incoming.1,
     laneRead g.configuration.latency state.2 incoming.2)
  let next :=
    (laneNext g.configuration.latency state.1 incoming.1,
     laneNext g.configuration.latency state.2 incoming.2)
  (next, (selectChannel emitted g.routing.toHighOutput,
          selectChannel emitted g.routing.toLowOutput))

def stateAt (g : Circuit) (input : Nat → Word g.inputType.width) : Nat → State g.configuration
  | 0 => initialState g.configuration
  | time + 1 => (transition g (stateAt g input time) time (input time)).1

def outputAt (g : Circuit) (input : Nat → Word g.inputType.width) (time : Nat) :
    Output g.configuration.nOut :=
  (transition g (stateAt g input time) time (input time)).2

/-- Exclusive finite horizon: exactly T public samples, including startup.
The input is a total signal, so draining is continued sampling after the last
event of interest, not an unmodeled enable/fairness assumption. -/
def runPrefix (g : Circuit) (input : Nat → Word g.inputType.width) (horizon : Nat) :
    List PublicWord :=
  List.ofFn (fun i : Fin horizon => packOutput g.configuration.nOut (outputAt g input i.val))


/-! ## Evaluated MATLAB values and state helpers

Arrays carry their MATLAB size and column-major entries after evaluation.
The domain uses canonical MATLAB sizes, class-appropriate values and matching
element counts. A real number has zero imaginary part. No floating arithmetic
is performed while comparing already represented values. -/

inductive ArrayClass where
  | double | single | int8 | uint8 | int16 | uint16 | int32 | uint32 | int64 | uint64
  | logical | char
  deriving DecidableEq

inductive Component where
  | finite (value : Rat)
  | posInf | negInf | nan
  deriving DecidableEq

abbrev Number := Component × Component
abbrev Shape := List Nat

inductive Value where
  | array (cls : ArrayClass) (shape : Shape) (data : List Number)
  | cell (shape : Shape) (entries : List Value)

def realNumber (n : Int) : Number := (.finite (Rat.ofInt n), .finite 0)

def scalar (c : ArrayClass) (n : Int) := Value.array c [1,1] [realNumber n]
def number (n : Int) := scalar .double n
def missing := Value.array .double [1,1] [(.nan,.finite 0)]
def emptyCell := Value.cell [0,0] []

def utf16 (s : String) : List Nat := s.toList.flatMap fun c =>
  let u := c.toNat
  if u < 65536 then [u] else
    [0xD800 + (u - 65536) / 1024, 0xDC00 + (u - 65536) % 1024]

def text (s : String) : Value :=
  let units := utf16 s
  .array .char (if units.isEmpty then [0,0] else [1,units.length])
    (units.map fun u => realNumber (Int.ofNat u))

def classOf : Value → Option ArrayClass
  | .array c _ _ => some c
  | .cell .. => none

def isEmpty : Value → Bool
  | .array _ dims _ | .cell dims _ => dims.contains 0

def entryEqual (nanOK : Bool) (x y : Number) : Bool :=
  decide (x = y) && (nanOK || decide (x.1 ≠ .nan ∧ x.2 ≠ .nan))

mutual
def compareValue (typed nanOK : Bool) : Value → Value → Bool
  | .array c s x, .array d t y =>
    (!typed || decide (c = d)) && decide (s = t) && x.isEqv y (entryEqual nanOK)
  | .cell s x, .cell t y => decide (s = t) && compareCells typed nanOK x y
  | _, _ => false

def compareCells (typed nanOK : Bool) : List Value → List Value → Bool
  | [], [] => true
  | a :: xs, b :: ys => compareValue typed nanOK a b && compareCells typed nanOK xs ys
  | _, _ => false
end

def isequal := compareValue false false
def isequaln := compareValue false true
def sameValues := compareValue true true

theorem equality_arrays (c d : ArrayClass) (s t : Shape) (xs ys : List Number) :
    isequal (.array c s xs) (.array d t ys) =
      (decide (s = t) && xs.isEqv ys (entryEqual false)) ∧
    isequaln (.array c s xs) (.array d t ys) =
      (decide (s = t) && xs.isEqv ys (entryEqual true)) ∧
    sameValues (.array c s xs) (.array d t ys) =
      (decide (c = d) && decide (s = t) && xs.isEqv ys (entryEqual true)) :=
  ⟨rfl,rfl,rfl⟩

theorem entry_exact (b : Bool) (x y : Number) :
    entryEqual b x y = true ↔ x = y ∧ (b = true ∨ (x.1 ≠ .nan ∧ x.2 ≠ .nan)) := by
  simp [entryEqual]

theorem equality_cells (p n : Bool) (s t : Shape) (x y : Value) (xs ys : List Value)
    (c : ArrayClass) (a : List Number) :
    compareValue p n (.cell s xs) (.cell t ys) =
      (decide (s = t) && compareCells p n xs ys) ∧
    compareValue p n (.array c s a) (.cell t ys) = false ∧
    compareValue p n (.cell t ys) (.array c s a) = false ∧
    compareCells p n [] [] = true ∧
    compareCells p n [] (y :: ys) = false ∧ compareCells p n (x :: xs) [] = false ∧
    compareCells p n (x :: xs) (y :: ys) =
      (compareValue p n x y && compareCells p n xs ys) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem recursive_snapshot (s t : Shape) (x y : Value) (xs ys : List Value) :
    sameValues (.cell s (x::xs)) (.cell t (y::ys)) = true ↔
      s = t ∧ sameValues x y = true ∧ compareCells true true xs ys = true := by
  change (decide (s = t) && (sameValues x y && compareCells true true xs ys)) = true ↔ _
  simp

theorem utf16_exact (s : String) :
    utf16 s = s.toList.flatMap (fun c =>
      if c.toNat ≤ 65535 then [c.toNat] else
        [55296 + (c.toNat - 65536) / 1024, 56320 + (c.toNat - 65536) % 1024]) ∧
    text s = .array .char (if (utf16 s).isEmpty then [0,0] else [1,(utf16 s).length])
      ((utf16 s).map fun u => realNumber (Int.ofNat u)) := by
  exact ⟨by simp [utf16, Nat.lt_succ_iff], rfl⟩

theorem empty_shapes (s t : Shape) (c d : ArrayClass) :
    isEmpty (.array c s []) = s.contains 0 ∧ isEmpty (.cell s []) = s.contains 0 ∧
    isequaln (.array c s []) (.array d t []) = decide (s = t) ∧
    sameValues (.cell s []) (.cell t []) = decide (s = t) := by
  refine ⟨rfl,rfl,?_,?_⟩ <;> by_cases h : s = t <;> simp [isequaln, sameValues,
    compareValue, compareCells, List.isEqv, h]

theorem numeric_singleton (c d : ArrayClass) (x : Int) :
    scalar c x = .array c [1,1] [(.finite (Rat.ofInt x),.finite 0)] ∧
    isequal (scalar c x) (scalar d x) = true ∧
    sameValues (scalar c x) (scalar d x) = decide (c = d) := by
  refine ⟨rfl,?_,?_⟩ <;>
    simp [scalar, isequal, sameValues, compareValue, List.isEqv, entryEqual, realNumber]

theorem value_boundaries :
    isequal (text "😀") (.array .uint16 [1,2] [realNumber 55357,realNumber 56832]) = true ∧
    isequal (text "A") (scalar .uint8 65) = true ∧
    isequal missing missing = false ∧ isequaln missing missing = true ∧
    sameValues (.cell [1,1] [missing]) (.cell [1,1] [missing]) = true ∧
    sameValues (.cell [1,1] [text "A"]) (.cell [1,1] [number 65]) = false ∧
    isequaln (.cell [1,1] [text "A"]) (.cell [1,1] [number 65]) = true ∧
    isequaln (.array .double [0,2] []) (.array .single [2,0] []) = false ∧
    isequaln (.array .double [0,0] []) (.array .single [2,0] []) = false ∧
    isequal (number 3) (.array .single [1,1] [(.finite 3,.finite 1)]) = false := by decide

abbrev Args := List (String × Value)

def serialize (args : Args) : List Value := args.flatMap fun (k,v) => [text k,v]

def rowCell (args : Args) : Value := .cell [1,2 * args.length] (serialize args)

/-- The direct scan advances by two. A matching value can never serve as a key. -/
def direct (k : String) : List Value → Option Value
  | name :: v :: rest => if sameValues name (text k) then some v else direct k rest
  | _ => none

mutual
def getVar (k : String) : List Value → Value
  | name :: v :: rest =>
    if sameValues name (text k) then v
    else match direct k rest with
    | some found => found
    | none => if sameValues name (text "defaults") then fromDefaults k v else getVar k rest
  | _ => missing

def fromDefaults (k : String) : Value → Value
  | .cell _ entries => getVar k entries
  | .array .. => missing
end

theorem lookup_equations (k : String) (a v : Value) (rest : List Value) (s : Shape) :
    direct k (a :: v :: rest) =
      (if sameValues a (text k) then some v else direct k rest) ∧
    direct k [] = none ∧ direct k [a] = none ∧
    getVar k (a :: v :: rest) =
      (if sameValues a (text k) then v else
        match direct k rest with
        | some found => found
        | none => if sameValues a (text "defaults") then fromDefaults k v else getVar k rest) ∧
    fromDefaults k (.cell s rest) = getVar k rest ∧
    getVar k [] = missing ∧ getVar k [a] = missing ∧
    missing = .array .double [1,1] [(.nan,.finite 0)] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem serialized_pairs (k : String) (v : Value) (a : Args) :
    serialize [] = [] ∧ serialize ((k,v)::a) = text k :: v :: serialize a ∧
    rowCell a = .cell [1,2 * a.length] (serialize a) := ⟨rfl,rfl,rfl⟩

theorem lookup_witness (v w : Value) :
    getVar "x" (serialize [("a",text "x"),("x",v),("x",w)]) = v ∧
    getVar "x" (serialize [("defaults",rowCell [("x",v)]),("x",w)]) = w ∧
    getVar "x" (serialize [("defaults",rowCell [("defaults",rowCell [("x",v)])]),
      ("defaults",rowCell [("x",w)])]) = v ∧
    getVar "x" (serialize [("defaults",emptyCell),("defaults",rowCell [("x",w)])]) = missing :=
  ⟨rfl,rfl,rfl,rfl⟩

/-! ## Empty-value validation and versioned UserData -/

/-- `evaluated` records the same_state @ match. `index` is the first @digits
match, if any. Styles and workspace resolution are supplied by the block. -/
structure Field where
  raw : String
  evaluated : Bool
  index : Option Nat
  style : Nat → String
  resolve : String → String → Option Value

abbrev Fields := String → Field

def evalParam (f : Field) : Option Value :=
  if f.raw.isEmpty then some (text f.raw)
  else match f.index with
    | none => some (text f.raw)
    | some i => if f.style i = "edit" then f.resolve f.raw "expression" else some (text f.raw)

inductive EmptyError where
  | unresolved (name : String)
  | unexpected (name : String)

def validateOne (name : String) (v : Value) (f : Field) : Option EmptyError :=
  if isEmpty v && f.evaluated && !f.raw.isEmpty then
    match evalParam f with
    | none => some (.unresolved name)
    | some result => if isEmpty result then none else some (.unexpected name)
  else none

def validateEmpty (fields : Fields) : Args → Option EmptyError
  | [] => none
  | (k,v)::xs => match validateOne k v (fields k) with
    | some e => some e
    | none => validateEmpty fields xs

theorem eval_param_exact (f : Field) :
    evalParam f = (if f.raw.isEmpty then some (text f.raw) else
      match f.index with
      | none => some (text f.raw)
      | some i => if f.style i = "edit" then f.resolve f.raw "expression" else some (text f.raw)) := rfl

theorem validation_exact (fs : Fields) (k : String) (v : Value) (xs : Args) :
    validateOne k v (fs k) =
      (if isEmpty v && (fs k).evaluated && !(fs k).raw.isEmpty then
        match evalParam (fs k) with
        | none => some (.unresolved k)
        | some result => if isEmpty result then none else some (.unexpected k)
       else none) ∧
    validateEmpty fs [] = none ∧ validateEmpty fs ((k,v)::xs) =
      (match validateOne k v (fs k) with
       | some e => some e
       | none => validateEmpty fs xs) := ⟨rfl,rfl,rfl⟩

/-- Arbitrary observed hashcell, including collisions. Unreadable UserData is
represented by none. Parameter pairs form a log with last-write lookup. -/
abbrev Hash := Value → Nat

structure Stored where
  version : Option Value
  state : Value
  snapshot : Option Value
  parameters : Args
  extraFields : Bool := false

structure Cache where
  data : Option Stored
  persistent : Bool

def matchKey (h : Hash) (s : Stored) (a : Args) : Bool :=
  s.version.any (fun v => isequal v (number 3)) &&
  !isEmpty s.state && isequal s.state (scalar .uint32 (h (rowCell a))) &&
  s.snapshot.any (fun v => sameValues v (rowCell a))

def sameState (fs : Fields) (h : Hash) (old : Cache) (a : Args) : Except EmptyError Bool :=
  match validateEmpty fs a with
  | some e => .error e
  | none => .ok (old.data.any fun s => matchKey h s a)

theorem same_state_iff (fs : Fields) (h : Hash) (old : Cache) (a : Args) :
    sameState fs h old a = .ok true ↔
      validateEmpty fs a = none ∧ ∃ s, old.data = some s ∧
      (∃ v, s.version = some v ∧ isequal v (number 3) = true) ∧ isEmpty s.state = false ∧
      isequal s.state (scalar .uint32 (h (rowCell a))) = true ∧
      ∃ snap, s.snapshot = some snap ∧ sameValues snap (rowCell a) = true := by
  cases hv : validateEmpty fs a <;> simp [sameState,hv,matchKey,Option.any_eq_true,and_assoc]

theorem validation_precedes_hit (fs : Fields) (h : Hash) (old : Cache) (a : Args)
    (e : EmptyError) (he : validateEmpty fs a = some e) :
    sameState fs h old a = .error e := by simp [sameState, he]

theorem snapshot_mismatch (h : Hash) (s : Stored) (a : Args)
    (hneq : s.snapshot.any (fun v => sameValues v (rowCell a)) = false) :
    matchKey h s a = false := by simp [matchKey, hneq]

def storedData (h : Hash) (lib : Bool) (key : Value) (params : Args) : Stored :=
  if lib then ⟨none,.array .double [0,0] [],none,params,false⟩
  else ⟨some (number 3),scalar .uint32 (h key),some key,params,false⟩

def parameter (a : Args) (k : String) := a.reverse.lookup k

def compareFields (eq : Value → Value → Bool) (a b : Args) : Bool :=
  b.all fun p => (parameter a p.1).any fun x => (parameter b p.1).any (eq x)

def equalOptional : Option Value → Option Value → Bool
  | none, none => true
  | some x, some y => isequaln x y
  | _, _ => false

def equalStruct (s t : Stored) : Bool :=
  !s.extraFields && !t.extraFields && equalOptional s.version t.version &&
  isequaln s.state t.state && equalOptional s.snapshot t.snapshot &&
  compareFields isequaln s.parameters t.parameters && compareFields isequaln t.parameters s.parameters

def sameClasses (s t : Stored) : Bool :=
  compareFields (fun x y => decide (classOf x = classOf y)) s.parameters t.parameters

/-- A leading cell supplies a separate drawing key. The remaining complete
pairs populate parameters. A dangling name causes the odd-length return. -/
structure SaveArgs where
  leading : Option (Shape × Args)
  pairs : Args
  dangling : Option String := none

def drawingKey (a : SaveArgs) : Value := match a.leading with
  | none => rowCell a.pairs
  | some (dims,key) => .cell dims (serialize key)

inductive SaveResult where
  | odd
  | skip
  | write (updated : Cache)
  | failed (error : EmptyError)

def saveState (fs : Fields) (h : Hash) (lib : Bool) (old : Cache) (a : SaveArgs) : SaveResult :=
  if a.dangling.isSome then .odd
  else
    let next := storedData h lib (drawingKey a) a.pairs
    let write := SaveResult.write ⟨some next,true⟩
    match a.leading, old.data with
    | some (_,key), some prev =>
      if old.persistent && equalStruct prev next then
        match sameState fs h old key with
        | .error e => .failed e
        | .ok hit => if hit && sameClasses prev next then .skip else write
      else write
    | _, _ => write

theorem storage_exact (h : Hash) (key : Value) (a : Args) (k : String) :
    storedData h true key a = ⟨none,.array .double [0,0] [],none,a,false⟩ ∧
    storedData h false key a = ⟨some (number 3),scalar .uint32 (h key),some key,a,false⟩ ∧
    parameter a k = a.reverse.lookup k := ⟨rfl,rfl,rfl⟩

theorem struct_exact (s t : Stored) (a b : Args) (eq : Value → Value → Bool) :
    equalStruct s t = (!s.extraFields && !t.extraFields && equalOptional s.version t.version &&
      isequaln s.state t.state && equalOptional s.snapshot t.snapshot &&
      compareFields isequaln s.parameters t.parameters && compareFields isequaln t.parameters s.parameters) ∧
    sameClasses s t = compareFields (fun x y => decide (classOf x = classOf y)) s.parameters t.parameters ∧
    compareFields eq a b = (b.all fun p =>
      (parameter a p.1).any fun x => (parameter b p.1).any (eq x)) := ⟨rfl,rfl,rfl⟩

theorem optional_exact (x y : Value) :
    equalOptional none none = true ∧ equalOptional none (some y) = false ∧
    equalOptional (some x) none = false ∧ equalOptional (some x) (some y) = isequaln x y ∧
    classOf (.cell [0,0] []) = none := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem class_exact (c : ArrayClass) (s : Shape) (xs : List Number) (ys : List Value) :
    classOf (.array c s xs) = some c ∧ classOf (.cell s ys) = none := ⟨rfl,rfl⟩

theorem ordinary_save (fs : Fields) (h : Hash) (lib : Bool) (old : Cache) (a : Args) :
    saveState fs h lib old ⟨none,a,none⟩ =
      .write ⟨some (storedData h lib (rowCell a) a),true⟩ := by
  cases old.data <;> rfl

theorem odd_save (fs : Fields) (h : Hash) (lib : Bool) (old : Cache)
    (k : Option (Shape × Args)) (a : Args) (n : String) :
    saveState fs h lib old ⟨k,a,some n⟩ = .odd := rfl

theorem separate_save (fs : Fields) (h : Hash) (lib persistent : Bool) (s : Stored)
    (dims : Shape) (key params : Args) :
    let next := storedData h lib (.cell dims (serialize key)) params
    let write := SaveResult.write ⟨some next,true⟩
    saveState fs h lib ⟨some s,persistent⟩ ⟨some (dims,key),params,none⟩ =
      (if persistent && equalStruct s next then
        match sameState fs h ⟨some s,persistent⟩ key with
        | .error e => .failed e
        | .ok hit => if hit && sameClasses s next then .skip else write
       else write) := rfl

theorem separate_no_previous (fs : Fields) (h : Hash) (lib persistent : Bool)
    (dims : Shape) (key params : Args) :
    saveState fs h lib ⟨none,persistent⟩ ⟨some (dims,key),params,none⟩ =
      .write ⟨some (storedData h lib (.cell dims (serialize key)) params),true⟩ := rfl

end Casper.ComplexConvert
