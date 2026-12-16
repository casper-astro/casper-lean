import CasperLean.Contracts.VaccContract

namespace Casper.Contracts.Vacc

/-- Cold valid is already high at0..7 and low at8..9, before the first edge. -/
theorem initial_valid_table : ∀ t : Fin 10,
    valid (controlRun scheduled t.val)=decide (t.val<8) := by decide +kernel

/-- Every initial high-valid clock clears feedback. The first delayed words
therefore depend only on input, even with arbitrary initial memory. -/
theorem initial_clear_value (input : Nat → BitVec 12) (initial : State)
    (t : Nat) (ht : t<8) :
    output input scheduled initial (t+8)=BitVec.ofInt 16 (input t).toInt := by
  have hv : valid (controlRun scheduled t)=true := by
    simpa [ht] using initial_valid_table ⟨t,by omega⟩
  rw [feedback_equation,hv]
  simp

/-- The first triggered valid window is not a completed four-vector report:
its first six words are single input words2..7. -/
theorem first_trigger_single (input : Nat → BitVec 12) (initial : State) (j : Fin 6) :
    output input scheduled initial (10+j.val)=BitVec.ofInt 16 (input (2+j.val)).toInt ∧
      valid (controlRun scheduled (10+j.val))=true := by
  constructor
  · rw [show 10+j.val=(2+j.val)+8 by omega]
    exact initial_clear_value input initial (2+j.val) (by omega)
  · simpa [show j.val<8 by omega] using valid_epoch 0 ⟨j.val,by omega⟩

/-- Its final two valid words are partial sums8+0 and9+1, not full reports. -/
theorem first_trigger_partial (input : Nat → BitVec 12) (initial : State) (j : Fin 2) :
    output input scheduled initial (16+j.val)=
      BitVec.ofInt 16 ((input (8+j.val)).toInt+(input j.val).toInt) ∧
      valid (controlRun scheduled (16+j.val))=true := by
  constructor
  · have hv : valid (controlRun scheduled (8+j.val))=false := by
      simpa [show ¬8+j.val<8 by omega] using initial_valid_table ⟨8+j.val,by omega⟩
    rw [show 16+j.val=(8+j.val)+8 by omega,feedback_equation,hv]
    have hi : output input scheduled initial (8+j.val)=BitVec.ofInt 16 (input j.val).toInt := by
      simpa only [Nat.add_comm] using initial_clear_value input initial j.val (by omega)
    rw [hi]
    simp [BitVec.ofInt_add]
  · have he : 16+j.val=10+(6+j.val) := by omega
    rw [he]
    simpa [show 6+j.val<8 by omega] using valid_epoch 0 ⟨6+j.val,by omega⟩

/-- A false "valid implies completed four-vector report" interpretation fails
already at startup, with no trigger and arbitrary initial feedback words. -/
theorem initial_report_counterexample :
    output (fun _ => 0) scheduled (fun _ => 1) 0=1 ∧
      valid (controlRun scheduled 0)=true := by exact ⟨rfl,rfl⟩

/-- Explicit early triggered reports, separate from completed four-vector data. -/
structure FillContract (input : Nat → BitVec 12) (initial : State) : Prop where
  singles : ∀ j : Fin 6,
    output input scheduled initial (10+j.val)=BitVec.ofInt 16 (input (2+j.val)).toInt ∧
      valid (controlRun scheduled (10+j.val))=true
  partials : ∀ j : Fin 2,
    output input scheduled initial (16+j.val)=
      BitVec.ofInt 16 ((input (8+j.val)).toInt+(input j.val).toInt) ∧
      valid (controlRun scheduled (16+j.val))=true

theorem complete_contract_with_fill (input : Nat → BitVec 12) (initial : State) :
    StreamContract input initial ∧ FillContract input initial := by
  exact ⟨complete_contract input initial,
    ⟨first_trigger_single input initial,first_trigger_partial input initial⟩⟩

end Casper.Contracts.Vacc
