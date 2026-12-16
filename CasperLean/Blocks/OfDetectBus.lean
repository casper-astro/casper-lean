import CasperLean.Blocks.XpsAdcOf1Contract

/-!
Source-shaped exact-number interpreter for `xps_library/ADCs/of_detect_bus`.
Each generated child executes the accepted nine-node `of1` graph, with
its own binary weight. The Sum executes sequential exact rational addition. Resolved shape reduction is
explicit; vendor datatype resolution and conversion are separate boundaries.
-/
namespace CasperLean.OfDetectBus

abbrev Number := XpsAdcOf1.Number

/-- Signed raw integer edits; the initializer rejects invalid sizes and widths. -/
structure Parameters where
  nStreams : Int
  bit_width : Int
  deriving DecidableEq, Repr

def libraryDefaults : Parameters := ⟨8, 8⟩

/-- Comparator constants after input-type resolution. The repaired source sets the
child gain to its pair bit; these are inherited constants, not extra parent mask edits. -/
structure Thresholds where
  low0 : Number
  high0 : Number
  low1 : Number
  high1 : Number
  deriving DecidableEq, Repr

def defaultThresholds : Thresholds :=
  ⟨.finite 0, .finite 255, .finite 0, .finite 255⟩

def childConfiguration (t : Thresholds) (index : Nat := 0) : XpsAdcOf1.Resolved :=
  ⟨t.low0, t.high0, t.low1, t.high1, .finite ((2 ^ index : Nat) : Rat)⟩

/-- Exact interpretation of the propagated positive integer ADC width. -/
def exactThresholds (width : Int) : Thresholds :=
  ⟨.finite 0, .finite ((2 : Rat) ^ width - 1),
   .finite 0, .finite ((2 : Rat) ^ width - 1)⟩

/-- A scalar expands to every lane of the resolved common input shape. -/
inductive Signal where
  | scalar (value : Number)
  | lanes (values : Nat → Number)

def atLane (s : Signal) (lane : Nat) : Number :=
  match s with
  | .scalar value => value
  | .lanes values => values lane

structure Input where
  signals : Nat → Signal
  thresholds : Nat → Nat → Thresholds

def sample (input : Input) (port lane : Nat) : Number :=
  atLane (input.signals port) lane

def defaultInput (signals : Nat → Signal) : Input :=
  ⟨signals, fun _ _ => defaultThresholds⟩

/-- The exact-width adapter changes constants, never sample or lane identities. -/
def withWidth (width : Int) (input : Input) : Input :=
  ⟨input.signals, fun _ _ => exactThresholds width⟩

/-- Resolved Sum modes. `axis outer reduced inner` uses the flattened input
index `(outerIndex * reduced + reductionIndex) * inner + innerIndex`.
It covers any resolved axis, including zero and singleton dimensions.
The choice of collapse mode is not explicitly set by the pinned source. -/
inductive Layout where
  | elementwise (lanes : Nat)
  | allElements (lanes : Nat)
  | axis (outer reduced inner : Nat)
  deriving DecidableEq, Repr

def inputLanes : Layout → Nat
  | .elementwise lanes => lanes
  | .allElements lanes => lanes
  | .axis outer reduced inner => outer * reduced * inner

def outputLanes : Layout → Nat
  | .elementwise lanes => lanes
  | .allElements _ => 1
  | .axis outer _ inner => outer * inner

/-- Multi-input Sum is elementwise; a single input is a dimensional reduction.
This is the resolved model domain, not an invented MATLAB validation guard. -/
def layoutSupported (pairs : Nat) : Layout → Prop
  | .elementwise _ => 2 ≤ pairs
  | .allElements _ => pairs = 1
  | .axis _ _ _ => pairs = 1

def axisLane (reduced inner output reduction : Nat) : Nat :=
  (output / inner * reduced + reduction) * inner + output % inner

structure Child where
  index : Nat
  first : Nat
  second : Nat
  n_adc_bits : Int
  bit_num : Int
  deriving DecidableEq, Repr

def child (pairs index : Nat) : Child :=
  ⟨index, index, index + pairs, 8, index⟩

/-- The initializer propagates this width and the independent pair index. -/
def configuredChild (width : Int) (pairs index : Nat) : Child :=
  { child pairs index with n_adc_bits := width }

def children (pairs : Nat) : List Child :=
  (List.range pairs).map (child pairs)

inductive NodeId where
  | inlet (index : Nat)
  | detector (index : Nat)
  | adder
  | outlet
  deriving DecidableEq, Repr

structure Edge where
  source : NodeId
  destination : NodeId
  port : Nat
  deriving DecidableEq, Repr

def childEdges (c : Child) : List Edge :=
  [⟨.inlet c.first, .detector c.index, 1⟩,
   ⟨.inlet c.second, .detector c.index, 2⟩,
   ⟨.detector c.index, .adder, c.index + 1⟩]

def wiring (pairs : Nat) : List Edge :=
  (children pairs).flatMap childEdges ++ [⟨.adder, .outlet, 1⟩]

/-- Complete generated public graph, including both inputs of every child. -/
def generatedNodes (pairs : Nat) : List NodeId :=
  [.adder, .outlet] ++ (List.range pairs).flatMap (fun index =>
    [.inlet index, .inlet (index + pairs), .detector index])

def generatedWires (pairs : Nat) : List Edge := wiring pairs

/-- The evaluator consumes the source graph only when every required node and
wire exists. This guard makes disconnection mutations affect the datapath. -/
def graphReady (pairs : Nat) : Bool :=
  decide (NodeId.adder ∈ generatedNodes pairs) &&
  decide (NodeId.outlet ∈ generatedNodes pairs) &&
  decide (Edge.mk .adder .outlet 1 ∈ generatedWires pairs) &&
  (List.range pairs).all (fun index => decide (
    NodeId.inlet index ∈ generatedNodes pairs ∧
    NodeId.inlet (index + pairs) ∈ generatedNodes pairs ∧
    NodeId.detector index ∈ generatedNodes pairs ∧
    Edge.mk (.inlet index) (.detector index) 1 ∈ generatedWires pairs ∧
    Edge.mk (.inlet (index + pairs)) (.detector index) 2 ∈ generatedWires pairs ∧
    Edge.mk (.detector index) .adder (index + 1) ∈ generatedWires pairs))

structure Job where
  detector : Child
  lane : Nat
  deriving DecidableEq, Repr

/-- Compilation of the generated children and resolved Sum shape into calls.
Only the represented output lanes are public; out-of-range queries extend the
interpreter mathematically and make no frontend-realizability claim. -/
def jobs (pairs : Nat) (layout : Layout) (output : Nat) : List Job :=
  match layout with
  | .elementwise _ => (children pairs).map (fun c => ⟨c, output⟩)
  | .allElements lanes => (List.range lanes).map (fun lane => ⟨child pairs 0, lane⟩)
  | .axis _ reduced inner => (List.range reduced).map
      (fun reduction => ⟨child pairs 0, axisLane reduced inner output reduction⟩)

def evaluateChild (input : Input) (job : Job) : Option Number :=
  XpsAdcOf1.runEvent
    (childConfiguration (input.thresholds job.detector.index job.lane) job.detector.index)
    ⟨sample input job.detector.first job.lane,
     sample input job.detector.second job.lane⟩

/-- Runtime sort check for the source Sum. `none` denotes an interpreter error,
never a hardware-valid signal or an absent-time convention. -/
def evaluateFinite (input : Input) (job : Job) : Option Rat :=
  match evaluateChild input job with
  | some (.finite value) => some value
  | _ => none

/-- The source '+' list is executed left-to-right with an exact accumulator. -/
def executeSum (input : Input) : List Job → Rat → Option Rat
  | [], accumulator => some accumulator
  | job :: rest, accumulator =>
      match evaluateFinite input job with
      | none => none
      | some value => executeSum input rest (accumulator + value)

def runEvent (pairs : Nat) (layout : Layout) (input : Input) (output : Nat) : Option Rat :=
  if graphReady pairs then executeSum input (jobs pairs layout output) 0 else none

structure Origin where
  pair : Nat
  lane : Nat
  deriving DecidableEq, Repr

def jobOrigin (job : Job) : Origin := ⟨job.detector.index, job.lane⟩

structure Observation where
  event : Nat
  outputLane : Nat
  contributors : List Origin
  value : Rat
  deriving DecidableEq, Repr

def runStream (pairs : Nat) (layout : Layout) (input : Nat → Input)
    (event output : Nat) : Option Observation :=
  (runEvent pairs layout (input event) output).map
    (fun value => ⟨event, output, (jobs pairs layout output).map jobOrigin, value⟩)

def runPrefix (pairs : Nat) (layout : Layout) (input : Nat → Input)
    (count output : Nat) : List (Option Observation) :=
  (List.range count).map (fun event => runStream pairs layout input event output)

abbrev State := Unit

def initialState : State := ()

def step (state : State) (pairs : Nat) (layout : Layout) (input : Input)
    (output : Nat) : State × Option Rat :=
  (state, runEvent pairs layout input output)

/-- The only default child gain and comparison constants are taken from the
accepted exact-integer interpretation of the pinned child mask. -/
theorem child_defaults : childConfiguration defaultThresholds =
    XpsAdcOf1.resolveExact XpsAdcOf1.libraryDefaults := by
  decide +kernel

end CasperLean.OfDetectBus
