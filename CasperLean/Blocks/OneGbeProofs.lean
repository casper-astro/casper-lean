import CasperLean.Core.Ports
import CasperLean.Blocks.OneGbeModel

namespace Casper.OneGbe

/-- Independent arithmetic contract by public port, without calling the graph,
its interpreter, its format table, or its conversion primitive. -/
def expectedWord (p : InputPort) (x : Sample) : Int :=
  match p with
  | .txData => (x.numerator / (2 ^ x.fractionalBits : Nat)) % 256
  | .txDestIp => (x.numerator / (2 ^ x.fractionalBits : Nat)) % 4294967296
  | .txDestPort => (x.numerator / (2 ^ x.fractionalBits : Nat)) % 65536
  | _ => (x.numerator / (2 ^ x.fractionalBits : Nat)) % 2

/-- Independently stated public relation over observations and input histories.
Event identity contains both cycle and port, even when payload words coincide. -/
def PublicSpec (history : Nat → Input) (observations : Nat → Observation) : Prop :=
  (∀ t p, (observations t).outputs p = some 0) ∧
  (∀ t p, (observations t).gateways p =
    some ⟨t, p, expectedWord p (history t p)⟩)

theorem convert_zero (f : Format) :
    convertSample f (integerSample 0) = integerSample 0 := by
  cases f <;> simp [convertSample, integerSample, truncateSample]

theorem convert_refines_arithmetic (p : InputPort) (x : Sample) :
    (convertSample (inputFormat p) x).numerator = expectedWord p x := by
  cases p <;> rfl

theorem eval_output (x : Input) (p : OutputPort) (extra : Nat) :
    eval x (extra + 3) (.output p) = some (integerSample 0) := by
  simp [eval, convert_zero]

theorem eval_gateway (x : Input) (p : InputPort) (extra : Nat) :
    eval x (extra + 3) (.gatewayOut p) = some (convertSample (inputFormat p) (x p)) := by
  simp [eval]

theorem eval_terminator (x : Input) (p : InputPort) (extra : Nat) :
    eval x (extra + 4) (.terminator p) = none := by
  simp [eval]

theorem graph_inputs_used_at_current_sample (c : Config) (x : Input) (t : Nat) (p : InputPort) :
    (execute c x t).gateways p = some ⟨t, p, expectedWord p (x p)⟩ := by
  simp [execute, decodedWord, eval, convert_refines_arithmetic]

theorem graph_outputs_zero (c : Config) (x : Input) (t : Nat) (p : OutputPort) :
    (execute c x t).outputs p = some 0 := by
  change decodedWord (eval x (1 + 3) (.output p)) = some 0
  rw [eval_output]
  rfl

theorem values_state (c : Config) (history : Nat → Input) :
    (∀ t p, (run c history t).outputs p = some 0) ∧
    (∀ state x t, (step c state x t).1 = ()) := by
  constructor
  · intro t p
    exact graph_outputs_zero c (history t) t p
  · intro state x t
    rfl

theorem numerical (c : Config) (history : Nat → Input) (t : Nat) (p : InputPort) :
    (run c history t).gateways p = some ⟨t, p, expectedWord p (history t p)⟩ :=
  graph_inputs_used_at_current_sample c (history t) t p

theorem full_contract (c : Config) (history : Nat → Input) :
    PublicSpec history (run c history) ∧
    (∀ state x t, (step c state x t).1 = ()) ∧
    (build c).config = c ∧ (build c).graph = nodes := by
  exact ⟨⟨(values_state c history).1, numerical c history⟩,
    (values_state c history).2, rfl, rfl⟩

/-- No loss or duplicated identity at the observable input gateway boundary.
This says nothing about loss after the external hardware boundary. -/
theorem identity_order (c : Config) (history : Nat → Input)
    (t u : Nat) (p q : InputPort) (e : Event)
    (ht : (run c history t).gateways p = some e)
    (hu : (run c history u).gateways q = some e) : t = u ∧ p = q := by
  rw [numerical] at ht hu
  have ht' := Option.some.inj ht
  have hu' := Option.some.inj hu
  constructor
  · exact (congrArg Event.cycle ht').trans (congrArg Event.cycle hu').symm
  · exact (congrArg Event.port ht').trans (congrArg Event.port hu').symm

theorem event_order (c : Config) (history : Nat → Input) (t u : Nat) (p q : InputPort)
    (e f : Event) (he : (run c history t).gateways p = some e)
    (hf : (run c history u).gateways q = some f) :
    (e.cycle < f.cycle ↔ t < u) := by
  rw [numerical] at he hf
  have he' := congrArg Event.cycle (Option.some.inj he)
  have hf' := congrArg Event.cycle (Option.some.inj hf)
  simpa only [he'.symm, hf'.symm]

theorem timing (c : Config) (history : Nat → Input) (t : Nat) (p : InputPort) :
    ((run c history t).gateways p).map Event.cycle = some t ∧
    ((run c history t).gateways p).map Event.port = some p ∧
    (run c history 0).outputs .rxVal = some 0 := by
  rw [numerical]
  exact ⟨rfl, rfl, (values_state c history).1 0 .rxVal⟩

/-- Arbitrary reset/valid/ack histories have no hidden priority or stored state
in this wrapper; all control ports are forwarded at the same tick. -/
theorem controls_restart (c d : Config) (x y : Nat → Input) (t : Nat) :
    (∀ p, (run c x t).outputs p = (run d y t).outputs p) ∧
    (∀ p, x t p = y t p → (run c x t).gateways p = (run d y t).gateways p) := by
  constructor
  · intro p
    rw [(values_state c x).1, (values_state d y).1]
  · intro p h
    rw [numerical, numerical, h]

/-- Every input sample is presented to its hardware gateway without a service
assumption; receipt from the network is not a simulation output guarantee. -/
theorem progress (c : Config) (history : Nat → Input) (t : Nat) (p : InputPort) :
    ∃ e, (run c history t).gateways p = some e ∧ e.cycle = t ∧ e.port = p := by
  exact ⟨⟨t, p, expectedWord p (history t p)⟩, numerical c history t p, rfl, rfl⟩

theorem prefix_length (c : Config) (history : Nat → Input) (n : Nat) :
    (runPrefix c history n).length = n := by
  simp [runPrefix]

theorem prefix_consistency (c : Config) (history : Nat → Input) (n : Nat) :
    runPrefix c history (n + 1) = runPrefix c history n ++ [run c history n] := by
  simp [runPrefix, List.range_succ]

theorem causal (c : Config) (x y : Nat → Input) (t : Nat)
    (h : x t = y t) : run c x t = run c y t := by
  simp only [run, step, h]

/-- Increasing interpreter fuel cannot introduce latency or change a result. -/
theorem fuel_stability (x : Input) (p : InputPort) (q : OutputPort) (n : Nat) :
    eval x (n + 3) (.gatewayOut p) = eval x 3 (.gatewayOut p) ∧
    eval x (n + 3) (.output q) = eval x 3 (.output q) := by
  rw [eval_gateway, eval_gateway x p 0, eval_output, eval_output x q 0]
  exact ⟨rfl, rfl⟩

theorem word_bounds (p : InputPort) (x : Sample) :
    0 ≤ expectedWord p x ∧ expectedWord p x < (2 ^ inputWidth p : Nat) := by
  cases p <;> simp only [expectedWord, inputWidth]
  all_goals exact ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩

theorem output_shape (c : Config) (history : Nat → Input) (t : Nat) (p : OutputPort) :
    ∃ v, (run c history t).outputs p = some v ∧
      0 ≤ v ∧ v < (2 ^ outputValueWidth p : Nat) := by
  refine ⟨0, (values_state c history).1 t p, by decide, ?_⟩
  cases p <;> decide

def productiveInput : Input
  | .txData => integerSample 42
  | .txVal => integerSample 1
  | .txDestIp => integerSample 3232246026
  | .txDestPort => integerSample 4321
  | .txEof => integerSample 1
  | _ => integerSample 0

theorem productive_witness (c : Config) (t : Nat) :
    (run c (fun _ => productiveInput) t).gateways .txData = some ⟨t, .txData, 42⟩ ∧
    (run c (fun _ => productiveInput) t).gateways .txVal = some ⟨t, .txVal, 1⟩ ∧
    (run c (fun _ => productiveInput) t).gateways .txEof = some ⟨t, .txEof, 1⟩ := by
  simp [numerical, expectedWord, productiveInput, integerSample]

theorem no_receive_delivery (c : Config) (history : Nat → Input) :
    ¬ ∃ t, (run c history t).outputs .rxVal = some 1 := by
  intro ⟨t, h⟩
  rw [(values_state c history).1] at h
  contradiction

/-- A permanently productive transmit history still has no simulated receive event. -/
theorem no_loopback_counterexample (c : Config) :
    (∀ t, (run c (fun _ => productiveInput) t).gateways .txVal = some ⟨t, .txVal, 1⟩) ∧
    ¬ ∃ t, (run c (fun _ => productiveInput) t).outputs .rxVal = some 1 := by
  exact ⟨fun t => (productive_witness c t).2.1, no_receive_delivery c _⟩

theorem negative_and_overflow_witnesses :
    expectedWord .txData ⟨-1, 0⟩ = 255 ∧
    expectedWord .txData ⟨256, 0⟩ = 0 ∧
    expectedWord .txDestPort ⟨65537, 0⟩ = 1 ∧
    expectedWord .txDestIp ⟨4294967296, 0⟩ = 0 ∧
    expectedWord .txData ⟨-1, 1⟩ = 255 ∧
    expectedWord .txData ⟨3, 1⟩ = 1 ∧
    expectedWord .txVal ⟨-1, 4⟩ = 1 := by decide

/-- Boolean ports truncate then wrap at one bit, as the stored Convert metadata
declares; a fractional or even nonzero input is not coerced to 1. -/
theorem boolean_truncate_wrap_witnesses :
    expectedWord .txVal ⟨1, 4⟩ = 0 ∧
    expectedWord .txVal ⟨2, 0⟩ = 0 ∧
    expectedWord .txVal ⟨3, 0⟩ = 1 ∧
    expectedWord .txEof ⟨3, 1⟩ = 1 ∧
    expectedWord .rxAck ⟨-2, 0⟩ = 0 := by decide

theorem simultaneous_controls_witness (c : Config) (t : Nat) :
    let h : Nat → Input := fun _ _ => integerSample 1
    (run c h t).gateways .txRst = some ⟨t, .txRst, 1⟩ ∧
    (run c h t).gateways .rxRst = some ⟨t, .rxRst, 1⟩ ∧
    (run c h t).gateways .txVal = some ⟨t, .txVal, 1⟩ ∧
    (run c h t).gateways .rxAck = some ⟨t, .rxAck, 1⟩ ∧
    (run c h t).outputs .rxVal = some 0 := by
  dsimp only
  simp [numerical, expectedWord, integerSample, (values_state c _).1]

theorem equal_payload_identity_witness (c : Config) (t : Nat) :
    (run c (fun _ => productiveInput) t).gateways .txData ≠
      (run c (fun _ => productiveInput) (t + 1)).gateways .txData := by
  rw [(productive_witness c t).1, (productive_witness c (t + 1)).1]
  intro h
  have hc := congrArg Event.cycle (Option.some.inj h)
  change t = t + 1 at hc
  omega

end Casper.OneGbe

namespace Casper.OneGbe
namespace Simulink
open Casper.Simulink

def portType : Format → Casper.HW.Ty
  | .boolean => flagTy
  | .unsigned w => unsignedTy w

def inputs : Ports := ⟨InputPort, portType ∘ inputFormat, false⟩
def outputs : Ports := ⟨OutputPort, portType ∘ outputFormat, false⟩

def readPins (x : PortFrame inputs) : Input := fun p => integerSample (x.data p).toNat

def block (c : Config) : SimulinkBlock inputs outputs :=
  ⟨fun x t =>
    let o := run c (readPins ∘ x) t
    ⟨fun p => BitVec.ofInt _ ((o.outputs p).getD 0), false⟩⟩

/-- Receive pins are tied low in simulation. The transmit gateways
retain their port and clock identities. -/
theorem spec (c : Config) (x : Stream inputs) (t : Nat) :
    (∀ p, ((block c).run x t).data p = 0) ∧
    (∀ p, (run c (readPins ∘ x) t).gateways p =
      some ⟨t, p, expectedWord p (readPins (x t) p)⟩) := by
  have h := (full_contract c (readPins ∘ x)).1
  refine ⟨fun p => ?_, h.2 t⟩
  change BitVec.ofInt _ (((run c (readPins ∘ x) t).outputs p).getD 0) = _
  rw [h.1 t p]
  simp

end Simulink
end Casper.OneGbe
