import CasperLean.Blocks.SimpleBramVaccProofs
import CasperLean.Blocks.SimpleBramVaccMemory
import CasperLean.Blocks.SimpleBramVaccPhysicalIdentity
import CasperLean.Core.Ports

namespace Casper.SimpleBramVacc

/-- Complete contract for the explicit represented circuit, independent of
MATLAB/vendor execution and independent of the repository's Netlist.run. -/
structure Contract (c : Config) (input : Nat → Sample) (newAcc : Nat → Bool) : Prop where
  values : ∀ t, (output c input newAcc t).dout = specification c input newAcc t
  valid : ∀ t, (output c input newAcc t).valid = validSpec c.length newAcc t
  memory : ∀ t, (run c input newAcc t).data.memory.length = c.memorySize
  pending : ∀ t i, i < c.length →
    slot 0 (run c input newAcc t).data.flatten i =
      if t + i < c.length then 0 else injected c input newAcc (t + i - c.length)
  startup : ∀ t, t < c.length → (output c input newAcc t).dout = 0
  latency : ∀ t, (output c input newAcc (t + c.length)).dout = injected c input newAcc t
  unique : ∀ t, (contributors c newAcc t).Nodup
  lane : ∀ t e, e ∈ contributors c newAcc t → e % c.length = t % c.length
  delivered : ∀ t, t ∈ contributors c newAcc (t + c.length)
  current : ∀ t, (contributors c newAcc (t + c.length)).getLast? = some t
  identity : IdentityContract c input newAcc
  physicalIdentity : PhysicalIdentityContract c input newAcc

/-- No desired-output, child-correctness or refinement hypothesis is required. -/
theorem complete_contract (c : Config) (input : Nat → Sample) (newAcc : Nat → Bool) :
    Contract c input newAcc :=
  ⟨arbitrary_history c input newAcc, output_valid c input newAcc,
    memory_size c input newAcc, flattened_slots c input newAcc,
    dout_startup c input newAcc, dout_delayed c input newAcc,
    contributors_nodup c newAcc, contribution_lane c newAcc,
    input_is_delivered c newAcc, newest_event c newAcc,
    complete_identity_contract c input newAcc, complete_physical_identity_contract c input newAcc⟩

/-- End-to-end refinement from actual point-write addressed RAM through the
pipeline circuit to the independent event-sum and input-edge specifications. -/
theorem physical_complete_contract (c : Config) (input : Nat → Sample)
    (newAcc : Nat → Bool) (t : Nat) :
    (physicalOutput c input newAcc t).dout = specification c input newAcc t ∧
      (physicalOutput c input newAcc t).valid = validSpec c.length newAcc t := by
  rw [physical_output_refinement]
  exact ⟨arbitrary_history c input newAcc t, output_valid c input newAcc t⟩

theorem source_graph :
    publicInputs = ["new_acc", "din"] ∧ publicOutputs = ["dout", "valid"] ∧
    nodeKinds = [("1002", "AddSub"), ("1003", "Constant"), ("1004", "Mux"),
      ("1005", "delay_bram"), ("1006", "pulse_ext")] ∧
    wiring = [("new_acc", "pulse_ext.in"), ("din", "Adder.a"),
      ("pulse_ext.out", "Mux.sel"), ("pulse_ext.out", "valid"),
      ("Constant.out", "Mux.d1"), ("delay_bram.out", "Mux.d0"),
      ("Mux.out", "Adder.b"), ("Adder.out", "delay_bram.in"),
      ("delay_bram.out", "dout")] := by exact ⟨rfl, rfl, rfl, rfl⟩

/-- All observations exist, including continuous invalid data and startup. -/
theorem output_presence (c : Config) (input : Nat → Sample) (newAcc : Nat → Bool) (t : Nat) :
    observe c input newAcc t = some (output c input newAcc t) := rfl

/-- Matching finite input prefixes produce matching complete circuit states.
This connects the stream runner to arbitrary finite-prefix executions. -/
theorem prefix_consistency (c : Config) (x y : Nat → Sample) (u v : Nat → Bool) (t : Nat)
    (hx : ∀ k, k < t → x k = y k) (hu : ∀ k, k < t → u k = v k) :
    run c x u t = run c y v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hstate := ih (fun k hk => hx k (by omega)) (fun k hk => hu k (by omega))
    simp only [run, hstate, hx t (by omega), hu t (by omega)]

/-- Public valid is determined by input-edge clocks, not data payload equality. -/
theorem public_valid_contract (c : Config) (input : Nat → Sample) (newAcc : Nat → Bool) (t : Nat) :
    (output c input newAcc t).valid = true ↔
      t < c.length ∨ ∃ s, s < t ∧ risingEdge newAcc s = true ∧ t ≤ s + c.length := by
  change valid c.length (run c input newAcc t).control = true ↔ _
  rw [control_projection]
  exact valid_iff_recent_edge _ _ _

/-- The only service condition concerns input rising edges. Every delivered
word still has the unconditional independent event-sum value contract. -/
theorem progress (c : Config) (input : Nat → Sample) (newAcc : Nat → Bool)
    (service : ∀ deadline, ∃ s, deadline ≤ s ∧ risingEdge newAcc s = true) :
    ∀ deadline, ∃ t, deadline ≤ t ∧ (output c input newAcc t).valid = true ∧
      (output c input newAcc t).dout = specification c input newAcc t := by
  intro deadline
  obtain ⟨t, ht, hv⟩ := progress_of_recurring_edges c.length (length_positive c) newAcc service deadline
  refine ⟨t, ht, ?_, arbitrary_history c input newAcc t⟩
  simpa only [output, control_projection] using hv

def unitInput (c : Config) : Nat → Sample := fun _ => ⟨1, c.binaryPoint⟩

/-- Productive positive-size witness for every width, both signedness choices,
and every admitted output binary point, with concrete input-side control service. -/
theorem productive_witness (c : Config) (t : Nat) :
    (output c (unitInput c) alternatingInput (t + c.length)).valid = true ∧
      (output c (unitInput c) alternatingInput (t + c.length)).dout = 1 ∧
      contributors c alternatingInput (t + c.length) = [t] := by
  have hv := alternating_valid_all c t
  have hvs : validSpec c.length alternatingInput t = true := by
    simpa only [control_valid_refinement] using hv
  refine ⟨?_, ?_, clear_cuts_history c alternatingInput t hvs⟩
  · simpa only [output, control_projection] using alternating_valid_all c (t + c.length)
  · rw [feedback_equation, hvs]
    simp [scaledInput, unitInput]

/-- Startup zeros and a nonzero first injection distinguish the exact delay
from both shorter and longer plausible feedback models. -/
theorem exact_latency_witness (c : Config) :
    (∀ t, t < c.length → (output c (unitInput c) (fun _ => false) t).dout = 0) ∧
      (output c (unitInput c) (fun _ => false) c.length).dout = 1 := by
  refine ⟨dout_startup c _ _, ?_⟩
  have h := feedback_equation c (unitInput c) (fun _ => false) 0
  have hv : validSpec c.length (fun _ => false) 0 = true := by
    simp [validSpec, age, lastStart, length_positive c]
  simpa [hv, unitInput, scaledInput] using h

/-- This is the original source behavior, not a repaired interpretation of
valid as 'a completed integration since an observed new_acc'. -/
theorem cold_valid_counterexample (c : Config) :
    (output c (unitInput c) (fun _ => false) 0).valid = true ∧
      (output c (unitInput c) (fun _ => false) 0).dout = 0 ∧
      contributors c (fun _ => false) 0 = [] := by
  refine ⟨?_, dout_startup c _ _ 0 (length_positive c), contributors_startup c _ 0 (length_positive c)⟩
  simpa only [output, control_projection] using startup_valid c.length (length_positive c) (fun _ => false)

/-- CASPER-354. Direct public and physical observations for arbitrary histories,
including overlap. The comparator is observed before the edge updates count. -/
theorem embedded_pulse_timing (c : Config) (x : Nat → Sample) (u : Nat → Bool) (t : Nat) :
    ((physicalOutput c x u t).valid = true ↔
      t < c.length ∨ ∃ s, s < t ∧ u s = true ∧ (s = 0 ∨ u (s - 1) = false) ∧
        t ≤ s + c.length) ∧
    (output c x u t).valid = (physicalOutput c x u t).valid ∧
    wordValid c.length (wordControlRun c.length u t) = (physicalOutput c x u t).valid := by
  rw [physical_output_refinement, word_valid_refinement]
  refine ⟨?_, rfl, (output_valid c x u t).symm⟩
  simp only [public_valid_contract, input_edge_exact, and_assoc]

theorem embedded_pulse_restart (c : Config) (x : Nat → Sample) (u : Nat → Bool)
    (s j : Nat) (onset : u s = true) (low : s = 0 ∨ u (s - 1) = false) :
    (controlRun c.length u (s + 1)).count = 0 ∧
    (j < c.length → (physicalOutput c x u (s + 1 + j)).valid = true) ∧
    ((∀ k, s ≤ k → k ≤ s + j → u k = true) →
      (physicalOutput c x u (s + 1 + j)).valid = decide (j < c.length)) := by
  have he := (input_edge_exact u s).mpr ⟨onset, low⟩
  rw [physical_output_refinement]
  simp only [output, control_projection]
  exact ⟨edge_resets_next_clock _ _ _ he, edge_window _ _ _ _ he,
    fun high => (held_interval_timing _ _ _ _ low high).1⟩

end Casper.SimpleBramVacc

namespace Casper.SimpleBramVacc
namespace Simulink
open Casper.Simulink Casper.HW

variable (ty : Ty) (c : Config)

/-- The input pulse drives new_acc. The extended valid window is a separate output. -/
def inputs : Ports := single ty

def outputs : Ports :=
  ⟨Bool, fun valid => if valid then flagTy else
    ⟨c.width, if c.arithmetic == .signed then .signed else .unsigned,
      c.binaryPoint, false⟩, true⟩

def samples (x : Stream (inputs ty)) (t : Nat) : Sample := ⟨((x t).tv ()).val, ty.bp⟩

def decode (x : Stream (inputs ty)) (t : Nat) (y : Output c) : PortFrame (outputs c) :=
  ⟨fun i : Bool => BitVec.ofNat _ (if i then y.valid.toNat else y.dout.toNat),
    shift c.length false (pulses x) t⟩

def block : SimulinkBlock (inputs ty) (outputs c) :=
  ⟨fun x t => decode ty c x t (output c (samples ty x) (pulses x) t)⟩

theorem spec :
    Spec (block ty c) (fun x t => decode ty c x t
      ⟨specification c (samples ty x) (pulses x) t, validSpec c.length (pulses x) t⟩) := by
  intro x
  funext t
  have h := complete_contract c (samples ty x) (pulses x)
  dsimp only
  rw [← h.values t, ← h.valid t]
  rfl

theorem sync : SyncContract (block ty c) c.length := ⟨rfl, rfl, fun _ => rfl⟩

end Simulink
end Casper.SimpleBramVacc
