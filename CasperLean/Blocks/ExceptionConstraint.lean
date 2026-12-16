import Std

/-!
Source-grounded resolved model of xps_library/Utilities/exception_constraint.
Pinned mlib_devel: 399af2dbf3766648359443b6389f79f72bb1368b.

The hardware interpreter is a one-register represented circuit, not Netlist.run.
The command-stage interpreter validates exact integer or integral-float counts.
Other resolved numeric types are rejected. The full width/module/endpoint
resolver is modeled in ExceptionConstraintMask. The physical initial value of the vendor Delay is not specified
by the catalog SLX, so the interpreter takes its initial state as an argument.
-/

namespace Casper.Blocks.ExceptionConstraint

universe u

def falsePathText : String := "False Path Constraint"

def multicycleText : String := "Multicycle Constraint"

inductive ConstraintKind where
  | falsePath
  | multicycle
  | unknown
  deriving DecidableEq

def constraintKind (text : String) : ConstraintKind :=
  if text = falsePathText then .falsePath
  else if text = multicycleText then .multicycle
  else .unknown

/-- Exhaustive outcomes at the external numeric-resolution boundary. -/
inductive CycleValue where
  | integer (value : Int)
  | integralFloat (value : Int)
  | rendered (setupText holdText : String)
  | subtractionError (message : String)
  deriving DecidableEq

structure Config where
  fullpath : String
  name : String
  constraintType : String
  cycles : CycleValue

def defaultConfig (fullpath name : String) : Config :=
  ⟨fullpath, name, multicycleText, .integer 4⟩

/-- The popup callback changes editor enablement, never the cycle value. -/
def cyclesEditorEnabled (constraintType : String) : Bool :=
  !(constraintType == falsePathText)

def modelName (fullpath : String) : String :=
  String.ofList (fullpath.toList.takeWhile (fun c => c != '/'))

def parentCell (fullpath : String) : String :=
  modelName fullpath ++ "_inst/" ++ modelName fullpath ++ "_struct"

def netSelector (fullpath name : String) : String :=
  let _ := fullpath
  let _ := name
  "$exception_through"

/-- Exact RawConstraint newline operation, including already-terminated text. -/
def rawConstraint (text : String) : String :=
  if text.endsWith "\n" then text else text ++ "\n"

def invalidCycleMessage : String := "invalid multicycle setup count"

def cycleStrings : CycleValue → Except String (String × String)
  | .integer n | .integralFloat n =>
      if 1 ≤ n ∧ n ≤ 2147483647 then .ok (toString n, toString (n - 1))
      else .error invalidCycleMessage
  | .rendered _ _ | .subtractionError _ => .error invalidCycleMessage

inductive Directive where
  | falsePath (selector : String)
  | setup (selector count : String)
  | hold (selector count : String)
  deriving DecidableEq

def emitDirective : Directive → String
  | .falsePath selector => rawConstraint ("set_false_path -through " ++ selector)
  | .setup selector count =>
      rawConstraint ("set_multicycle_path -setup -through " ++ selector ++ " " ++ count)
  | .hold selector count =>
      rawConstraint ("set_multicycle_path -hold -through " ++ selector ++ " " ++ count)

/-- Both multicycle strings are resolved before any commands are returned. -/
def planConstraints (cfg : Config) : Except String (List Directive) :=
  let selector := netSelector cfg.fullpath cfg.name
  match constraintKind cfg.constraintType with
  | .falsePath => .ok [.falsePath selector]
  | .multicycle =>
      match cycleStrings cfg.cycles with
      | .error message => .error message
      | .ok counts => .ok [.setup selector counts.1, .hold selector counts.2]
  | .unknown => .ok []

/-- Ordered command stage; the full resolver must validate endpoints before application. -/
def genConstraints (cfg : Config) : Except String (List String) :=
  match planConstraints cfg with
  | .error message => .error message
  | .ok commands => .ok (commands.map emitDirective)

inductive Node where
  | signalIn
  | delay
  | signalOut
  deriving DecidableEq

/-- This primitive's operational meaning is exactly one register without controls. -/
inductive Primitive where
  | oneClockDelay
  deriving DecidableEq

structure Circuit where
  primitive : Primitive
  names : Node → String
  wires : List (Node × Node)
  sourceBlock : String
  sourceType : String
  inputPorts : List String
  outputPorts : List String
  resetEnabled : Bool
  enableEnabled : Bool
  retimingEnabled : Bool
  latency : Nat

def generateCircuit (delayName : String) : Circuit where
  primitive := .oneClockDelay
  names := fun node => match node with
    | .signalIn => "signal_in"
    | .delay => delayName
    | .signalOut => "signal_out"
  wires := [(.signalIn, .delay), (.delay, .signalOut)]
  sourceBlock := "hdlBasic/Delay"
  sourceType := "Delay Block"
  inputPorts := ["signal_in"]
  outputPorts := ["signal_out"]
  resetEnabled := false
  enableEnabled := false
  retimingEnabled := false
  latency := 1

/-- Wiring is actually interpreted: the first wire to the requested sink wins. -/
def sourceOf : List (Node × Node) → Node → Option Node
  | [], _ => none
  | (source, destination) :: rest, target =>
      if destination = target then some source else sourceOf rest target

def sampleNode {α : Type u} (state input : Option α) : Node → Option α
  | .signalIn => input
  | .delay => state
  | .signalOut => none

def sampleWire {α : Type u} (circuit : Circuit) (target : Node)
    (state input : Option α) : Option α :=
  match sourceOf circuit.wires target with
  | none => none
  | some node => sampleNode state input node

structure StepResult (α : Type u) where
  state : Option α
  output : Option α

/-- A simultaneous clock samples the old register for output and latches input. -/
def step {α : Type u} (circuit : Circuit) (state input : Option α) : StepResult α :=
  match circuit.primitive with
  | .oneClockDelay =>
      ⟨sampleWire circuit .delay state input, sampleWire circuit .signalOut state input⟩

def stateAt {α : Type u} (circuit : Circuit) (initial : Option α)
    (input : Nat → Option α) : Nat → Option α
  | 0 => initial
  | t + 1 => (step circuit (stateAt circuit initial input t) (input t)).state

def run {α : Type u} (circuit : Circuit) (initial : Option α)
    (input : Nat → Option α) (t : Nat) : Option α :=
  (step circuit (stateAt circuit initial input t) (input t)).output

def runPrefix {α : Type u} (circuit : Circuit) (initial : Option α)
    (input : Nat → Option α) : Nat → List (Option α)
  | 0 => []
  | n + 1 => runPrefix circuit initial input n ++ [run circuit initial input n]

structure Event (α : Type u) where
  index : Nat
  payload : α

def tagInput {α : Type u} (input : Nat → Option α) (t : Nat) : Option (Event α) :=
  (input t).map (fun value => ⟨t, value⟩)

theorem configuration_partition (text : String) :
    text = falsePathText ∨ text = multicycleText ∨
      (text ≠ falsePathText ∧ text ≠ multicycleText) := by
  by_cases hf : text = falsePathText
  · exact Or.inl hf
  · by_cases hm : text = multicycleText
    · exact Or.inr (Or.inl hm)
    · exact Or.inr (Or.inr ⟨hf, hm⟩)

theorem default_configuration (fullpath name : String) :
    (defaultConfig fullpath name).constraintType = multicycleText ∧
    (defaultConfig fullpath name).cycles = .integer 4 := by
  exact ⟨rfl, rfl⟩

theorem hardware_structure (delayName : String) :
    (generateCircuit delayName).wires = [(.signalIn, .delay), (.delay, .signalOut)] ∧
    (generateCircuit delayName).inputPorts = ["signal_in"] ∧
    (generateCircuit delayName).outputPorts = ["signal_out"] ∧
    (generateCircuit delayName).names .delay = delayName ∧
    (generateCircuit delayName).sourceBlock = "hdlBasic/Delay" ∧
    (generateCircuit delayName).sourceType = "Delay Block" ∧
    (generateCircuit delayName).latency = 1 ∧
    (generateCircuit delayName).resetEnabled = false ∧
    (generateCircuit delayName).enableEnabled = false ∧
    (generateCircuit delayName).retimingEnabled = false := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Casper.Blocks.ExceptionConstraint
