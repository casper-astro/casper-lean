import Std
import Init.Data.Rat.Lemmas

/-!
Executable, source-shaped model of exactly `casper_library_misc/of1`.
The pinned miscellaneous-library subsystem is a direct-feedthrough simulation
circuit. Its mask describes an ADC overflow check, but it contains no storage.
Numeric constants are resolved *before* this interpreter; the exact rational
integer-exponent adapter is a separate, total specialization. No physical clock,
MATLAB evaluator, vendor datatype compiler, or signed-zero bit pattern is modeled.
-/
namespace CasperLean.Of1

/-- Exact finite values and the three nonfinite comparison classes. NaN payloads
and the sign of zero are intentionally not represented. -/
inductive Number where
  | finite (value : Rat)
  | negInf
  | posInf
  | nan
  deriving DecidableEq, Repr

/-- Executable comparison: finite values are compared by integer cross products. -/
def less : Number → Number → Bool
  | .finite a, .finite b => decide (a.num * (b.den : Int) < b.num * (a.den : Int))
  | .negInf, .finite _ => true
  | .negInf, .posInf => true
  | .finite _, .posInf => true
  | _, _ => false

/-- Boolean-input multiplication, including infinity times zero and NaN. This
resolved arithmetic interpreter does not insert finite rounding: multiplication
is only by zero or one. The source Gain defaults include inherited datatypes,
Floor rounding and disabled saturation; their frontend resolution is external. -/
def multiplyFlag : Number → Bool → Number
  | .finite q, b => .finite (if b then q else 0)
  | .negInf, true => .negInf
  | .posInf, true => .posInf
  | .nan, _ => .nan
  | _, false => .nan

/-- Per-comparator constants after raw expression evaluation and input-type
conversion. The two ports may inherit different types. These fields are
resolution data, not additional source mask parameters. -/
structure Resolved where
  low0 : Number
  high0 : Number
  low1 : Number
  high1 : Number
  gain : Number
  deriving DecidableEq, Repr

structure Samples where
  s0 : Number
  s1 : Number
  deriving DecidableEq, Repr

/-- Both source mask edits remain signed; negative values are not rejected. -/
structure Parameters where
  n_adc_bits : Int
  bit_num : Int
  deriving DecidableEq, Repr

def libraryDefaults : Parameters := ⟨8, 0⟩

/-- Exact arithmetic interpretation of the source expressions, for all integer
exponents. Raw MATLAB power evaluation and casting are separate boundaries. -/
def resolveExact (p : Parameters) : Resolved :=
  { low0 := .finite 0, high0 := .finite ((2 : Rat) ^ p.n_adc_bits - 1)
    low1 := .finite 0, high1 := .finite ((2 : Rat) ^ p.n_adc_bits - 1)
    gain := .finite ((2 : Rat) ^ p.bit_num) }

inductive NodeId where
  | s0 | s1 | high0 | high1 | low0 | low1 | gain | any | out
  deriving DecidableEq, Repr

def sourceSid : NodeId → Nat
  | .s0 => 87 | .s1 => 88 | .high0 => 89 | .high1 => 90
  | .low0 => 91 | .low1 => 92 | .gain => 93 | .any => 94 | .out => 95

inductive Bound where
  | low0 | high0 | low1 | high1
  deriving DecidableEq, Repr

def resolveBound (c : Resolved) : Bound → Number
  | .low0 => c.low0 | .high0 => c.high0
  | .low1 => c.low1 | .high1 => c.high1

inductive Relation where
  | below | above
  deriving DecidableEq, Repr

inductive Primitive where
  | input0 | input1
  | compare (rel : Relation) (bound : Bound)
  | disjunction | multiply | output
  deriving DecidableEq, Repr

structure Node where
  id : NodeId
  primitive : Primitive
  inputs : List NodeId
  deriving DecidableEq, Repr

/-- Source graph in topological evaluation order. SIDs 93 and 94 are reordered
relative to XML serialization because the OR drives the Gain. -/
def circuit : List Node :=
  [⟨.s0, .input0, []⟩,
   ⟨.s1, .input1, []⟩,
   ⟨.high0, .compare .above .high0, [.s0]⟩,
   ⟨.high1, .compare .above .high1, [.s1]⟩,
   ⟨.low0, .compare .below .low0, [.s0]⟩,
   ⟨.low1, .compare .below .low1, [.s1]⟩,
   ⟨.any, .disjunction, [.low0, .high0, .low1, .high1]⟩,
   ⟨.gain, .multiply, [.any]⟩,
   ⟨.out, .output, [.gain]⟩]

inductive Value where
  | number (value : Number)
  | flag (value : Bool)
  deriving DecidableEq, Repr

abbrev Environment := NodeId → Option Value

def emptyEnvironment : Environment := fun _ => none

def writeValue (e : Environment) (id : NodeId) (v : Option Value) : Environment :=
  fun queried => if queried = id then v else e queried

/-- Primitive semantics includes arity and signal-sort checks. `none` is an
interpreter error, not a hardware-valid signal or an absent sample convention. -/
def evalPrimitive (c : Resolved) (s : Samples) : Primitive → List (Option Value) → Option Value
  | .input0, [] => some (.number s.s0)
  | .input1, [] => some (.number s.s1)
  | .compare .below b, [some (.number x)] => some (.flag (less x (resolveBound c b)))
  | .compare .above b, [some (.number x)] => some (.flag (less (resolveBound c b) x))
  | .disjunction, [some (.flag a), some (.flag b), some (.flag d), some (.flag e)] =>
      some (.flag (a || b || d || e))
  | .multiply, [some (.flag b)] => some (.number (multiplyFlag c.gain b))
  | .output, [some (.number x)] => some (.number x)
  | _, _ => none

def evalNode (c : Resolved) (s : Samples) (e : Environment) (node : Node) : Environment :=
  writeValue e node.id (evalPrimitive c s node.primitive (node.inputs.map e))

def runGraph (c : Resolved) (s : Samples) : Environment :=
  circuit.foldl (evalNode c s) emptyEnvironment

/-- The executable public scalar entry point. It really runs every source node. -/
def runEvent (c : Resolved) (s : Samples) : Option Number :=
  match runGraph c s .out with
  | some (.number x) => some x
  | _ => none

/-- A resolved common output shape. `[]` is scalar (one element); dimensions
containing zero have no elements. Shape compatibility is a frontend boundary. -/
def elementCount (shape : List Nat) : Nat := shape.foldr (· * ·) 1

/-- Either a scalar broadcast or an already compatible vector/matrix/tensor. -/
inductive Port (shape : List Nat) where
  | scalar (value : Number)
  | array (values : Fin (elementCount shape) → Number)

def atLane {shape : List Nat} (p : Port shape) (lane : Fin (elementCount shape)) : Number :=
  match p with
  | .scalar v => v
  | .array values => values lane

structure Frame (shape : List Nat) where
  constants : Fin (elementCount shape) → Resolved
  s0 : Port shape
  s1 : Port shape

def frameSamples {shape : List Nat} (f : Frame shape) (lane : Fin (elementCount shape)) : Samples :=
  ⟨atLane f.s0 lane, atLane f.s1 lane⟩

def runFrame {shape : List Nat} (f : Frame shape) : Fin (elementCount shape) → Option Number :=
  fun lane => runEvent (f.constants lane) (frameSamples f lane)

structure Observation where
  event : Nat
  lane : Nat
  value : Number
  deriving DecidableEq, Repr

/-- Every evaluated event carries its own configuration; this permits tuning
without assuming any undocumented configuration constancy. -/
def runStream {shape : List Nat} (input : Nat → Frame shape)
    (event : Nat) (lane : Fin (elementCount shape)) : Option Observation :=
  (runFrame (input event) lane).map (fun v => ⟨event, lane.val, v⟩)

def runPrefix {shape : List Nat} (input : Nat → Frame shape) (count : Nat)
    (lane : Fin (elementCount shape)) : List (Option Observation) :=
  (List.range count).map (fun event => runStream input event lane)

/-- There is no persistent circuit state; this is not a register model. -/
abbrev State := Unit

def initialState : State := ()

def step (state : State) (c : Resolved) (s : Samples) : State × Option Number :=
  (state, runEvent c s)

/-- The literal library-mask defaults; no initializer fallback exists. -/
theorem library_defaults : libraryDefaults.n_adc_bits = 8 ∧ libraryDefaults.bit_num = 0 := by decide

/-- A resolved event may have its own shape. This represents inherited
variable-size signals without imposing a constant shape across evaluations. -/
structure DynamicFrame where
  shape : List Nat
  frame : Frame shape

/-- The lane type is determined by the current event's shape. -/
def runDynamicStream (input : Nat → DynamicFrame) (event : Nat)
    (lane : Fin (elementCount (input event).shape)) : Option Observation :=
  (runFrame (input event).frame lane).map (fun v => ⟨event, lane.val, v⟩)

/-- Lane order is increasing flattened index; an empty event remains an empty
list rather than being removed from the event history. -/
def runDynamicEvent (input : Nat → DynamicFrame) (event : Nat) :
    List (Option Observation) :=
  List.ofFn (fun lane => runDynamicStream input event lane)

def runDynamicPrefix (input : Nat → DynamicFrame) (count : Nat) :
    List (List (Option Observation)) :=
  (List.range count).map (runDynamicEvent input)

end CasperLean.Of1
