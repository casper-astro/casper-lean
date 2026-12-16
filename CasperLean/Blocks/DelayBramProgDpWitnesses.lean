import CasperLean.Blocks.DelayBramProgDpProofs
import CasperLean.Blocks.DelayBramProgDpStructure

/-!
# Productive and distinguishing witnesses

These are kernel-checked examples and quantified subclasses of the full history
contract. Equal payloads deliberately accompany different event stamps. Dynamic
read commands can duplicate, reorder and permanently lose events; those facts
are properties of the source-shaped resolved circuit, not repaired behavior.
-/

namespace CasperLean.DelayBramProgDp

def synchronousSmall : Config := ⟨1, 0, false⟩

def asynchronousSmall : Config := ⟨1, 0, true⟩

def collisionInputs (time : Nat) : Input Nat := ⟨time + 10, 1, true⟩

/-- The smallest nonempty RAM has two addresses. A cross-port collision at
clock two returns the previous cell under the explicitly resolved old-memory rule. -/
theorem smallest_ram_old_read_collision :
    (run synchronousSmall 0 collisionInputs 2).wrAddr = 0 ∧
    (run synchronousSmall 0 collisionInputs 2).rdAddr = 0 ∧
    observe synchronousSmall 0 collisionInputs 2 = some ⟨some 0, 10⟩ ∧
    (step synchronousSmall (run synchronousSmall 0 collisionInputs 2)
      (collisionInputs 2)).memory 0 = ⟨some 2, 12⟩ := by
  decide

/-- One address register and two RAM output registers produce three clocks
even when the requested delay word is zero. -/
theorem address_cycle_is_not_elided :
    let cfg : Config := ⟨1, 2, false⟩
    let inputs := zeroDelayInputs (fun t => t + 10) (fun _ => true)
    observe cfg 0 inputs 0 = none ∧
    observe cfg 0 inputs 1 = none ∧
    observe cfg 0 inputs 2 = some ⟨none, 0⟩ ∧
    observe cfg 0 inputs 3 = some ⟨some 0, 10⟩ := by
  decide

/-- A permanently low async enable still allows physical-clock writes and reads. -/
theorem stalled_counter_does_not_stall_data :
    let inputs := zeroDelayInputs (fun t => t + 10) (fun _ => false)
    (run asynchronousSmall 0 inputs 2).wrAddr = 0 ∧
    (run asynchronousSmall 0 inputs 2).memory 0 = ⟨some 1, 11⟩ ∧
    observe asynchronousSmall 0 inputs 1 = some ⟨some 0, 10⟩ ∧
    observe asynchronousSmall 0 inputs 2 = some ⟨some 1, 11⟩ := by
  decide

def retuningConfig : Config := ⟨2, 0, false⟩

/-- Every payload is identical, so only the event stamp can expose the fault. -/
def retuningInputs (time : Nat) : Input Nat :=
  ⟨7, if time = 1 then 1 else if time = 3 then 2 else 0, true⟩

theorem retuning_duplicates_and_reorders :
    observe retuningConfig 0 retuningInputs 1 = some ⟨some 0, 7⟩ ∧
    observe retuningConfig 0 retuningInputs 2 = some ⟨some 0, 7⟩ ∧
    observe retuningConfig 0 retuningInputs 3 = some ⟨some 2, 7⟩ ∧
    observe retuningConfig 0 retuningInputs 4 = some ⟨some 1, 7⟩ := by
  decide

/-- Select address one until the first event has been overwritten at clock four. -/
def avoidingInputs (time : Nat) : Input Nat := ⟨time + 10, (time + 3) % 4, true⟩

/-- An explicit unbounded loss counterexample: event zero is never delivered.
The proof uses the later write at address zero, not any assumption about outputs. -/
theorem retuning_can_lose_an_event_forever (time : Nat) :
    observe retuningConfig 0 avoidingInputs time ≠ some (eventCell avoidingInputs 0) := by
  intro h
  by_cases ht : time ≤ 4
  · have hp : time = 0 ∨ time = 1 ∨ time = 2 ∨ time = 3 ∨ time = 4 := by omega
    rcases hp with hp | hp | hp | hp | hp <;> subst time <;> revert h <;> decide
  · have selected := (delivered_event_iff retuningConfig 0 avoidingInputs time 0).mp h
    have latest : LatestAt retuningConfig avoidingInputs time
        (readAddress retuningConfig avoidingInputs time) 0 := by
      simpa [retuningConfig] using selected.2
    have hzero : writeAddress retuningConfig avoidingInputs 0 = 0 := by decide
    have hfour : writeAddress retuningConfig avoidingInputs 4 = 0 := by decide
    have atZero : readAddress retuningConfig avoidingInputs time = 0 := by
      simpa [hzero] using latest.2.1
    exact latest.2.2 4 (by decide) (by omega) (by simpa [hfour] using atZero)

/-- The zero-delay useful-operation theorem preserves words at every width,
including the degenerate zero-bit payload type, without interpreting signedness. -/
theorem all_payload_widths_preserved (cfg : Config) (width : Nat)
    (data : Nat → BitVec width) (enable : Nat → Bool) (time : Nat) :
    dout cfg (0 : BitVec width) (zeroDelayInputs data enable)
      (time + 1 + cfg.latency) = some (data time) := by
  unfold dout
  rw [zero_delay_stream_contract]
  rfl

/-- Packing is a data-path invariant: both lanes, metadata and their identity
are copied together for arbitrary values and arbitrary enable histories. -/
theorem pair_and_metadata_preserved (cfg : Config) (zero : α × β × γ)
    (data : Nat → α × β × γ) (enable : Nat → Bool) (time : Nat) :
    dout cfg zero (zeroDelayInputs data enable) (time + 1 + cfg.latency) =
      some (data time) := by
  unfold dout
  rw [zero_delay_stream_contract]
  rfl

/-- Zero RAM width is a successful empty interface, including negative latency
and an unresolved checkbox; it is not a depth-one runtime instance. -/
theorem empty_branch_priority_witness :
    Source.classify ⟨0, -3, "unresolved"⟩ = .empty ∧
    (Source.construction ⟨0, -3, "unresolved"⟩).inputIds = [] ∧
    (Source.construction ⟨0, -3, "unresolved"⟩).outputIds = [] := by
  decide

theorem smallest_positive_parameter_witness :
    Source.classify ⟨1, 0, "on"⟩ = .runtime ⟨1, 0, true⟩ ∧
    Source.classify ⟨1, 0, "off"⟩ = .runtime ⟨1, 0, false⟩ ∧
    asynchronousSmall.depth = 2 := by
  decide

end CasperLean.DelayBramProgDp
