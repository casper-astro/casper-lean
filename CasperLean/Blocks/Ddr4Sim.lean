import CasperLean.Blocks.Ddr4Source

/-!
Executable interpretation of the stored DDR4 simulation stub, not a DDR memory
model. The interpreter follows the 27 source nodes and their predecessor wiring.
Every public output is driven by the constant through a typed Gateway In. Every
public input is discarded after its Gateway Out. Payloads are arbitrary because
none contribute to an output. A `none` is an interpreter/fuel/horizon absence,
not a claim about a physical floating signal, a reset value, or hardware validity.
-/
namespace Casper.Blocks.Ddr4.Sim

inductive Value (Payload : Type) where
  | raw (value : Payload)
  | number (value : Int)
  | word512 (value : BitVec 512)
  | boolean (value : Bool)

abbrev Inputs (Payload : Type) := InputPort → Option Payload
abbrev Observation (Payload : Type) := OutputPort → Option (Value Payload)

/-- Typed zero conversion is exact; unsigned conversion uses 512-bit modular encoding. -/
def gatewayIn (port : OutputPort) : Option (Value Payload) → Option (Value Payload)
  | some (.number x) =>
      match port with
      | .dout => some (.word512 (BitVec.ofInt 512 x))
      | _ => some (.boolean (decide (x ≠ 0)))
  | _ => none

/-- Fuel decreases on source graph edges. There are no register or memory nodes. -/
def eval : Nat → Inputs Payload → SourceNode → Option (Value Payload)
  | 0, _, _ => none
  | fuel + 1, inputs, node =>
      match node with
      | .zero => some (.number 0)
      | .input p => (inputs p).map Value.raw
      | .gatewayOut p => eval fuel inputs (.input p)
      | .terminator _ => none
      | .gatewayIn p => gatewayIn p (eval fuel inputs .zero)
      | .output p => eval fuel inputs (.gatewayIn p)

/-- Public execution starts with enough fuel for the longest public-output path. -/
def execute (_cfg : MaskConfig) (inputs : Inputs Payload) : Observation Payload :=
  fun p => eval 3 inputs (.output p)

/-- Independent public specification: four constant observations, with their actual types. -/
def requiredValue : OutputPort → Value Payload
  | .dout => .word512 0
  | .outVld => .boolean false
  | .userCmdReady => .boolean false
  | .ddrFifoReady => .boolean false

def Contract (observed : Observation Payload) : Prop :=
  ∀ p, observed p = some (requiredValue p)

theorem eval_constant (fuel : Nat) (inputs : Inputs Payload) :
    eval (fuel + 1) inputs .zero = some (.number 0) := rfl

theorem eval_gateway_out (fuel : Nat) (inputs : Inputs Payload) (p : InputPort) :
    eval (fuel + 2) inputs (.gatewayOut p) = (inputs p).map Value.raw := rfl

theorem eval_terminator (fuel : Nat) (inputs : Inputs Payload) (p : InputPort) :
    eval fuel inputs (.terminator p) = none := by cases fuel <;> rfl

/-- Width-generic zero encoding; proved without evaluating any concrete `2 ^ w`. -/
theorem ofInt_zero_width (w : Nat) : BitVec.ofInt w 0 = (0 : BitVec w) :=
  BitVec.ofInt_ofNat w 0

theorem gateway_zero (p : OutputPort) :
    gatewayIn p (some (.number 0)) = some (requiredValue (Payload := Payload) p) := by
  cases p with
  | dout =>
      show some (Value.word512 (BitVec.ofInt 512 0)) = some (Value.word512 0)
      rw [ofInt_zero_width 512]
  | outVld => rfl
  | userCmdReady => rfl
  | ddrFifoReady => rfl

theorem eval_gateway_in_step (fuel : Nat) (inputs : Inputs Payload) (p : OutputPort) :
    eval (fuel + 2) inputs (.gatewayIn p) = gatewayIn p (eval (fuel + 1) inputs .zero) := rfl

theorem eval_gateway_in (fuel : Nat) (inputs : Inputs Payload) (p : OutputPort) :
    eval (fuel + 2) inputs (.gatewayIn p) = some (requiredValue p) := by
  rw [eval_gateway_in_step, eval_constant, gateway_zero]

theorem eval_output_step (fuel : Nat) (inputs : Inputs Payload) (p : OutputPort) :
    eval (fuel + 3) inputs (.output p) = eval (fuel + 2) inputs (.gatewayIn p) := rfl

theorem eval_output (fuel : Nat) (inputs : Inputs Payload) (p : OutputPort) :
    eval (fuel + 3) inputs (.output p) = some (requiredValue p) := by
  rw [eval_output_step, eval_gateway_in]

/-- The executable graph interpreter meets the independent four-output contract. -/
theorem family_contract (cfg : MaskConfig) (inputs : Inputs Payload) : Contract (execute cfg inputs) := by
  intro p
  exact eval_output 0 inputs p

theorem four_outputs (cfg : MaskConfig) (inputs : Inputs Payload) :
    execute cfg inputs .dout = some (.word512 0) ∧
    execute cfg inputs .outVld = some (.boolean false) ∧
    execute cfg inputs .userCmdReady = some (.boolean false) ∧
    execute cfg inputs .ddrFifoReady = some (.boolean false) :=
  ⟨family_contract cfg inputs .dout, family_contract cfg inputs .outVld,
    family_contract cfg inputs .userCmdReady, family_contract cfg inputs .ddrFifoReady⟩

theorem output_fuel_independent (cfg : MaskConfig) (inputs : Inputs Payload) (fuel : Nat) (p : OutputPort) :
    eval (fuel + 3) inputs (.output p) = execute cfg inputs p := by
  rw [eval_output, family_contract cfg inputs p]

theorem insufficient_fuel (inputs : Inputs Payload) (p : OutputPort) :
    eval 0 inputs (.output p) = none ∧ eval 1 inputs (.output p) = none ∧
    eval 2 inputs (.output p) = none := by cases p <;> exact ⟨rfl, rfl, rfl⟩

theorem input_irrelevance (a b : MaskConfig) (xs ys : Inputs Payload) :
    execute a xs = execute b ys := by
  funext p
  rw [family_contract a xs p, family_contract b ys p]

theorem no_width_or_period_mode (cfg : MaskConfig) (width period : String) (inputs : Inputs Payload) :
    execute { cfg with width := width, samplePeriod := period } inputs = execute cfg inputs := rfl

/-- No state is introduced for the stateless stored subsystem. -/
abbrev State := Unit
def initialState : State := ()
def step (cfg : MaskConfig) (_state : State) (inputs : Inputs Payload) : State × Observation Payload :=
  ((), execute cfg inputs)

def stateAt (cfg : MaskConfig) (history : Nat → Inputs Payload) : Nat → State
  | 0 => initialState
  | t + 1 => (step cfg (stateAt cfg history t) (history t)).1

structure Sample (Payload : Type) where
  clock : Nat
  outputs : Observation Payload

def trace (cfg : MaskConfig) (history : Nat → Inputs Payload) (t : Nat) : Sample Payload :=
  ⟨t, (step cfg (stateAt cfg history t) (history t)).2⟩

theorem state_invariant (cfg : MaskConfig) (history : Nat → Inputs Payload) (t : Nat) :
    stateAt cfg history t = () := by cases t <;> rfl

/-- Arbitrary finite times quantify all unbounded histories, including arbitrary missing inputs. -/
theorem trace_contract (cfg : MaskConfig) (history : Nat → Inputs Payload) (t : Nat) :
    (trace cfg history t).clock = t ∧ Contract (trace cfg history t).outputs ∧
    stateAt cfg history t = () := by
  exact ⟨rfl, family_contract cfg (history t), state_invariant cfg history t⟩

theorem startup_is_present (cfg : MaskConfig) (history : Nat → Inputs Payload) (p : OutputPort) :
    (trace cfg history 0).outputs p = some (requiredValue p) := family_contract cfg (history 0) p

/-- A bounded observer of the same infinite trace; the end-of-horizon `none` is formal only. -/
def run (cfg : MaskConfig) (history : Nat → Inputs Payload) (horizon t : Nat) : Option (Sample Payload) :=
  if t < horizon then some (trace cfg history t) else none

theorem run_inside (cfg : MaskConfig) (history : Nat → Inputs Payload) {horizon t : Nat} (h : t < horizon) :
    run cfg history horizon t = some (trace cfg history t) := by simp [run, h]

theorem run_outside (cfg : MaskConfig) (history : Nat → Inputs Payload) {horizon t : Nat} (h : ¬ t < horizon) :
    run cfg history horizon t = none := by simp [run, h]

theorem empty_run (cfg : MaskConfig) (history : Nat → Inputs Payload) (t : Nat) :
    run cfg history 0 t = none := by simp [run]

theorem prefix_consistency (cfg : MaskConfig) (history : Nat → Inputs Payload) {small large t : Nat}
    (hs : t < small) (hle : small ≤ large) :
    run cfg history small t = run cfg history large t := by
  rw [run_inside cfg history hs, run_inside cfg history (Nat.lt_of_lt_of_le hs hle)]

theorem history_prefix_consistency (cfg : MaskConfig) (a b : Nat → Inputs Payload) (t : Nat) :
    trace cfg a t = trace cfg b t := by
  unfold trace step
  rw [input_irrelevance cfg cfg (a t) (b t)]

/-- Data delivery requires the actual public valid bit, rather than mere sample presence. -/
def delivery (sample : Sample Payload) : Option (BitVec 512) :=
  match sample.outputs .outVld, sample.outputs .dout with
  | some (.boolean true), some (.word512 data) => some data
  | _, _ => none

theorem no_simulated_delivery (cfg : MaskConfig) (history : Nat → Inputs Payload) (t : Nat) :
    delivery (trace cfg history t) = none := rfl

theorem no_memory_progress (cfg : MaskConfig) (history : Nat → Inputs Payload) :
    ¬ ∃ t data, delivery (trace cfg history t) = some data := by
  rintro ⟨t, data, h⟩
  rw [no_simulated_delivery] at h
  cases h

/-- A continuously asserted request and downstream ready cannot make the simulation stub deliver. -/
theorem distinguishing_progress_witness (cfg : MaskConfig) :
    ∃ history : Nat → Inputs Bool,
      (∀ t, history t .vld = some true ∧ history t .userRdReady = some true) ∧
      (∀ t, delivery (trace cfg history t) = none) := by
  refine ⟨fun _ _ => some true, ?_, ?_⟩
  · intro t
    exact ⟨rfl, rfl⟩
  · intro t
    exact no_simulated_delivery cfg _ t

theorem missing_inputs_do_not_poison_output (cfg : MaskConfig) (p : OutputPort) :
    execute cfg (fun _ => (none : Option Nat)) p = some (requiredValue p) :=
  family_contract cfg _ p

theorem all_port_samples_present (cfg : MaskConfig) (inputs : Inputs Payload) :
    ∀ p, ∃ v, execute cfg inputs p = some v := by
  intro p
  exact ⟨requiredValue p, family_contract cfg inputs p⟩

end Casper.Blocks.Ddr4.Sim
