/-
  The productive single-column branch of the pinned fir_dbl_col parent.

  The parent interpreter follows its explicit source-wire tables and invokes
  the independently accepted FirDblTap interpreter.  The public contract uses
  direct input-clock indexing and fixed-point arithmetic specifications.
  FirDblColSource covers validation, cache and multi-lane geometry.
-/
import CasperLean.Blocks.FirDblTapWitnesses

namespace Casper.FirDblCol

abbrev Config := Casper.FirDblTap.Config
abbrev Word := Casper.FirDblTap.Word

inductive InputPort | frontReal | frontImag | backReal | backImag
  deriving DecidableEq, Repr

inductive OutputPort
  | frontReal | frontImag | backReal | backImag | realSum | imagSum
  deriving DecidableEq, Repr

inductive Pair | real | imag
  deriving DecidableEq, Repr

def inputName : InputPort → String
  | .frontReal => "real1" | .frontImag => "imag1"
  | .backReal => "real_back1" | .backImag => "imag_back1"

def outputName : OutputPort → String
  | .frontReal => "real_out1" | .frontImag => "imag_out1"
  | .backReal => "real_back_out1" | .backImag => "imag_back_out1"
  | .realSum => "real_sum" | .imagSum => "imag_sum"

def inputNumber : InputPort → Nat
  | .frontReal => 1 | .frontImag => 2 | .backReal => 3 | .backImag => 4

def outputNumber : OutputPort → Nat
  | .frontReal => 1 | .frontImag => 2 | .backReal => 3 | .backImag => 4
  | .realSum => 5 | .imagSum => 6

def allInputs : List InputPort := [.frontReal, .frontImag, .backReal, .backImag]
def allOutputs : List OutputPort :=
  [.frontReal, .frontImag, .backReal, .backImag, .realSum, .imagSum]

def tapLane : InputPort → Casper.FirDblTap.Lane
  | .frontReal => .a | .frontImag => .b | .backReal => .c | .backImag => .d

def parentLane : Casper.FirDblTap.Lane → InputPort
  | .a => .frontReal | .b => .frontImag | .c => .backReal | .d => .backImag

def tapPort : OutputPort → Casper.FirDblTap.Port
  | .frontReal => .a_out | .frontImag => .b_out
  | .backReal => .c_out | .backImag => .d_out
  | .realSum => .real | .imagSum => .imag

def tapPair : Pair → Casper.FirDblTap.PairLane
  | .real => .real | .imag => .imag

def pairLeft : Pair → InputPort | .real => .frontReal | .imag => .frontImag
def pairRight : Pair → InputPort | .real => .backReal | .imag => .backImag
def pairOutput : Pair → OutputPort | .real => .realSum | .imag => .imagSum
def forwardOutput : InputPort → OutputPort
  | .frontReal => .frontReal | .frontImag => .frontImag
  | .backReal => .backReal | .backImag => .backImag

structure InputWire where
  source : InputPort
  target : Casper.FirDblTap.Lane
  deriving DecidableEq, Repr

structure OutputWire where
  source : Casper.FirDblTap.Port
  target : OutputPort
  deriving DecidableEq, Repr

/-- Exact four parent-to-tap connections for n_inputs=1.  The back permutation
    N+1-i is the identity in this branch; no adder tree is instantiated. -/
def inputWires : List InputWire :=
  [⟨.frontReal,.a⟩, ⟨.frontImag,.b⟩, ⟨.backReal,.c⟩, ⟨.backImag,.d⟩]

/-- Exact six tap-to-parent connections, including the two direct sum wires. -/
def outputWires : List OutputWire :=
  [⟨.a_out,.frontReal⟩, ⟨.b_out,.frontImag⟩,
   ⟨.c_out,.backReal⟩, ⟨.d_out,.backImag⟩,
   ⟨.real,.realSum⟩, ⟨.imag,.imagSum⟩]

def inputDriver (pin : Casper.FirDblTap.Lane) : Option InputPort :=
  (inputWires.find? (fun wire => wire.target == pin)).map InputWire.source

def outputDriver (port : OutputPort) : Option Casper.FirDblTap.Port :=
  (outputWires.find? (fun wire => wire.target == port)).map OutputWire.source

abbrev Inputs := InputPort → Nat → Option Word

/-- Child inputs are obtained from source-wire lookup, not from an assumed
    child-correctness condition.  A disconnected pin yields modeled absence. -/
def tapInputs (inputs : Inputs) : Casper.FirDblTap.Inputs :=
  fun pin t => (inputDriver pin).bind (fun port => inputs port t)

structure Event where
  port : InputPort
  clock : Nat
  deriving DecidableEq, Repr

structure Token where
  value : Word
  origins : List Event
  deriving DecidableEq, Repr

def liftEvent (event : Casper.FirDblTap.Event) : Event :=
  ⟨parentLane event.lane, event.clock⟩

def liftToken (token : Casper.FirDblTap.Token) : Token :=
  ⟨token.value, token.origins.map liftEvent⟩

/-- Executable parent: resolve the output connection, run the actual child
    expression interpreter, then relabel its proven event provenance. -/
def execute (cfg : Config) (inputs : Inputs) (port : OutputPort) (t : Nat) :
    Option Token :=
  (outputDriver port).bind (fun pin =>
    (Casper.FirDblTap.execute cfg (tapInputs inputs) pin t).map liftToken)

def publicOutput (cfg : Config) (inputs : Inputs) (port : OutputPort) (t : Nat) :
    Option Word := (execute cfg inputs port t).map Token.value

def sumLatency (cfg : Config) : Nat := cfg.addLatency + cfg.multLatency

def latency (cfg : Config) : OutputPort → Nat
  | .frontReal | .frontImag | .backReal | .backImag => 1
  | .realSum | .imagSum => sumLatency cfg

/-- Independent fixed-point expression.  It contains neither the parent nor
    child executable evaluator.  All inherited template choices are explicit
    in cfg.resolution, including Full/User precision and rounding/overflow. -/
def pairValueSpec (cfg : Config) (pair : Pair) (x y : Word) : Word :=
  Casper.FirDblTap.mulSpec
    (Casper.FirDblTap.multPrecision cfg.resolution (tapPair pair))
    (Casper.FirDblTap.coeff cfg)
    (Casper.FirDblTap.addSpec (cfg.resolution.subtract (tapPair pair))
      (Casper.FirDblTap.addPrecision cfg.resolution (tapPair pair)) x y)

def pairAt (cfg : Config) (inputs : Inputs) (pair : Pair) (n : Nat) : Option Token := do
  let x ← inputs (pairLeft pair) n
  let y ← inputs (pairRight pair) n
  pure ⟨pairValueSpec cfg pair x y,
    [⟨pairLeft pair,n⟩, ⟨pairRight pair,n⟩]⟩

def forwardSpec (inputs : Inputs) (port : InputPort) (t : Nat) : Option Token :=
  if t = 0 then none else
    (inputs port (t - 1)).map (fun word => ⟨word, [⟨port,t-1⟩]⟩)

def sumSpec (cfg : Config) (inputs : Inputs) (pair : Pair) (t : Nat) : Option Token :=
  if t < sumLatency cfg then none else pairAt cfg inputs pair (t - sumLatency cfg)

/-- Independent public contract for all six physical output names. -/
def specification (cfg : Config) (inputs : Inputs) : OutputPort → Nat → Option Token
  | .frontReal => forwardSpec inputs .frontReal
  | .frontImag => forwardSpec inputs .frontImag
  | .backReal => forwardSpec inputs .backReal
  | .backImag => forwardSpec inputs .backImag
  | .realSum => sumSpec cfg inputs .real
  | .imagSum => sumSpec cfg inputs .imag

def contributors : OutputPort → List InputPort
  | .frontReal => [.frontReal] | .frontImag => [.frontImag]
  | .backReal => [.backReal] | .backImag => [.backImag]
  | .realSum => [.frontReal,.backReal] | .imagSum => [.frontImag,.backImag]

def eventIdentity (port : OutputPort) (n : Nat) : List Event :=
  (contributors port).map (fun input => ⟨input,n⟩)

def runPrefix (cfg : Config) (inputs : Inputs) (port : OutputPort) (n : Nat) :
    List (Option Token) := (List.range n).map (execute cfg inputs port)

def outputsAt (cfg : Config) (inputs : Inputs) (t : Nat) : List (Option Word) :=
  allOutputs.map (fun port => publicOutput cfg inputs port t)

/-- Internal register-state views of the represented child circuit. -/
def forwardState (inputs : Inputs) (port : InputPort) (t : Nat) :
    Fin 1 → Option Casper.FirDblTap.Token :=
  Casper.FirDblTap.stageState none 1
    (Casper.FirDblTap.eval (tapInputs inputs) (.input (tapLane port))) t

def addInput (cfg : Config) (inputs : Inputs) (pair : Pair) :
    Nat → Option Casper.FirDblTap.Token :=
  Casper.FirDblTap.eval (tapInputs inputs)
    (.add (cfg.resolution.subtract (tapPair pair))
      (Casper.FirDblTap.addPrecision cfg.resolution (tapPair pair))
      (.input (tapLane (pairLeft pair))) (.input (tapLane (pairRight pair))))

def addState (cfg : Config) (inputs : Inputs) (pair : Pair) (t : Nat) :
    Fin cfg.addLatency → Option Casper.FirDblTap.Token :=
  Casper.FirDblTap.stageState none cfg.addLatency (addInput cfg inputs pair) t

def multInput (cfg : Config) (inputs : Inputs) (pair : Pair) :
    Nat → Option Casper.FirDblTap.Token :=
  Casper.FirDblTap.eval (tapInputs inputs)
    (.mul (Casper.FirDblTap.multPrecision cfg.resolution (tapPair pair))
      (.constant (Casper.FirDblTap.coeff cfg))
      (Casper.FirDblTap.addNodeExpr cfg (tapPair pair)))

def multState (cfg : Config) (inputs : Inputs) (pair : Pair) (t : Nat) :
    Fin cfg.multLatency → Option Casper.FirDblTap.Token :=
  Casper.FirDblTap.stageState none cfg.multLatency (multInput cfg inputs pair) t

theorem parent_tap_lane_inverse (port : InputPort) : parentLane (tapLane port) = port := by
  cases port <;> rfl

theorem tap_parent_lane_inverse (pin : Casper.FirDblTap.Lane) : tapLane (parentLane pin) = pin := by
  cases pin <;> rfl

theorem input_driver_complete (pin : Casper.FirDblTap.Lane) :
    inputDriver pin = some (parentLane pin) := by cases pin <;> rfl

theorem output_driver_complete (port : OutputPort) :
    outputDriver port = some (tapPort port) := by cases port <;> rfl

theorem tap_inputs_routed (inputs : Inputs) (pin : Casper.FirDblTap.Lane) (t : Nat) :
    tapInputs inputs pin t = inputs (parentLane pin) t := by
  simp [tapInputs, input_driver_complete]

theorem execute_child_composition (cfg : Config) (inputs : Inputs)
    (port : OutputPort) (t : Nat) :
    execute cfg inputs port t =
      (Casper.FirDblTap.execute cfg (tapInputs inputs) (tapPort port) t).map liftToken := by
  simp [execute, output_driver_complete]

theorem single_column_interface :
    allInputs.map inputName = ["real1", "imag1", "real_back1", "imag_back1"] ∧
    allOutputs.map outputName =
      ["real_out1", "imag_out1", "real_back_out1", "imag_back_out1", "real_sum", "imag_sum"] ∧
    allInputs.map inputNumber = [1,2,3,4] ∧
    allOutputs.map outputNumber = [1,2,3,4,5,6] ∧
    inputWires.length = 4 ∧ outputWires.length = 6 := by decide

theorem single_column_no_controls :
    ¬ "reset" ∈ allInputs.map inputName ∧
    ¬ "enable" ∈ allInputs.map inputName ∧
    ¬ "sync" ∈ allInputs.map inputName ∧
    ¬ "ready" ∈ allInputs.map inputName ∧
    ¬ "valid" ∈ allOutputs.map outputName ∧
    ¬ "overflow" ∈ allOutputs.map outputName := by decide

theorem source_wire_unique :
    (inputWires.map InputWire.target).Nodup ∧
    (outputWires.map OutputWire.target).Nodup ∧
    allInputs.Nodup ∧ allOutputs.Nodup := by decide

theorem parent_child_graph_execution (cfg : Config) (inputs : Inputs)
    (port : OutputPort) (t : Nat) :
    (Casper.FirDblTap.eval (tapInputs inputs)
      (Casper.FirDblTap.nodeExpr cfg
        (Casper.FirDblTap.outputNode (tapPort port))) t).map liftToken =
      execute cfg inputs port t := by
  rw [Casper.FirDblTap.source_public_execution, execute_child_composition]

end Casper.FirDblCol
