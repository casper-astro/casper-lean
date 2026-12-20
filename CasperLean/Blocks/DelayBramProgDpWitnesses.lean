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

theorem smallest_ram_max_delay :
    (run synchronousSmall 0 collisionInputs 2).wrAddr = 3 ∧
    (run synchronousSmall 0 collisionInputs 2).rdAddr = 1 ∧
    observe synchronousSmall 0 collisionInputs 2 = some ⟨some 0, 10⟩ := by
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

theorem stalled_memory_and_pipeline :
    let cfg : Config := ⟨2, 1, true⟩
    let inputs := zeroDelayInputs (fun t => t + 10) (fun t => decide (t ≠ 8))
    (run cfg 0 inputs 9).wrAddr = 1 ∧
    (run cfg 0 inputs 9).memory 1 = ⟨some 0, 10⟩ ∧
    observe cfg 0 inputs 9 = some ⟨some 6, 16⟩ ∧
    observe cfg 0 inputs 10 = some ⟨some 7, 17⟩ := by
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

/-- Skip event zero by first reading an unwritten address, then requesting zero delay. -/
def avoidingInputs (time : Nat) : Input Nat := ⟨time + 10, if time = 0 then 1 else 0, true⟩

theorem retuning_can_lose_an_event_forever (time : Nat) :
    observe retuningConfig 0 avoidingInputs time ≠ some (eventCell avoidingInputs 0) := by
  match time with
  | 0 | 1 => decide
  | t + 2 =>
    have h := zero_delay_delivery retuningConfig 0 avoidingInputs (t+1)
      (by simp [avoidingInputs]) (fun _ => rfl)
    intro he
    have bad := eventCell_injective avoidingInputs (Option.some.inj (h.symm.trans he))
    omega

/-- The zero-delay useful-operation theorem preserves words at every width,
including the degenerate zero-bit payload type, without interpreting signedness. -/
theorem all_payload_widths_preserved (cfg : Config) (width : Nat)
    (data : Nat → BitVec width) (time : Nat) :
    dout cfg (0 : BitVec width) (fixedDelayInputs data 0)
      (time + 1 + cfg.latency) = some (data time) := by
  unfold dout
  rw [fixed_delay_stream_contract _ _ _ _ (depth_positive cfg)]
  rfl

/-- Packing is a data-path invariant: both lanes, metadata and their identity
are copied together for arbitrary values and continuous service. -/
theorem pair_and_metadata_preserved (cfg : Config) (zero : α × β × γ)
    (data : Nat → α × β × γ) (time : Nat) :
    dout cfg zero (fixedDelayInputs data 0) (time + 1 + cfg.latency) =
      some (data time) := by
  unfold dout
  rw [fixed_delay_stream_contract _ _ _ _ (depth_positive cfg)]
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
    asynchronousSmall.depth = 4 := by
  decide

end CasperLean.DelayBramProgDp
