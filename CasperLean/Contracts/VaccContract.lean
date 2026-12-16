import CasperLean.Contracts.VaccFrames

namespace Casper.Contracts.Vacc

/-- The complete selected eight-lane, four-vector contract. Arbitrary initial
feedback is intentional: completed reports must not depend on RAM startup. -/
structure StreamContract (input : Nat → BitVec 12) (initial : State) : Prop where
  every_clock : ∀ t, output input scheduled initial t =
    BitVec.ofInt 16 (history input scheduled initial t)
  startup : ∀ t : Fin 8, output input scheduled initial t.val=initial ⟨7-t.val,by omega⟩
  valid_schedule : ∀ f (j : Fin 32),
    valid (controlRun scheduled (10+32*f+j.val)) = decide (j.val<8)
  completed : ∀ f (j : Fin 8),
    valid (controlRun scheduled (42+32*f+j.val))=true ∧
      (output input scheduled initial (42+32*f+j.val)).toInt=frameSum input f j
  headroom : ∀ f (j : Fin 8), |frameSum input f j|≤8192
  progress : ∀ deadline, ∃ t, deadline≤t ∧ valid (controlRun scheduled t)=true ∧
    (output input scheduled initial t).toInt=frameSum input deadline 0

/-- No child behavior, output-valid or result-pin premise is assumed. -/
theorem complete_contract (input : Nat → BitVec 12) (initial : State) :
    StreamContract input initial :=
  ⟨arbitrary_history input scheduled initial,output_startup input scheduled initial,
    valid_epoch,complete_frame input initial,frame_bound input,progress_after input initial⟩

/-- Productive operation holds even for zero input and arbitrary old memory. -/
theorem contract_nonvacuous (initial : State) : StreamContract (fun _ => 0) initial :=
  complete_contract _ initial

/-- All admitted inputs have a unique integration/vector/lane identity. -/
theorem input_identity (f g : Nat) (k l : Fin 4) (i j : Fin 8) :
    10+32*f+8*k.val+i.val=10+32*g+8*l.val+j.val ↔ f=g ∧ k=l ∧ i=j := by
  constructor
  · intro h
    have hf : f=g := by omega
    have hk : k=l := by apply Fin.ext; omega
    have hi : i=j := by apply Fin.ext; omega
    exact ⟨hf,hk,hi⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

/-- Every input clock after startup is accounted for by the integration map. -/
theorem input_identity_total (t : Nat) (ht : 10≤t) :
    ∃ f : Nat, ∃ k : Fin 4, ∃ j : Fin 8, t=10+32*f+8*k.val+j.val := by
  refine ⟨(t-10)/32,⟨((t-10)%32)/8,by omega⟩,⟨(t-10)%8,by omega⟩,?_⟩
  change t=10+32*((t-10)/32)+8*(((t-10)%32)/8)+(t-10)%8
  omega

/-- Every contributing sample has a precise positive delivery latency. -/
theorem delivery_latency (f : Nat) (k : Fin 4) (j : Fin 8) :
    42+32*f+j.val = (10+32*f+8*k.val+j.val)+(32-8*k.val) ∧
      8≤32-8*k.val := by omega

/-- Frame order and lane order are the public result ordering. -/
theorem output_order (f g : Nat) (i j : Fin 8) :
    42+32*f+i.val < 42+32*g+j.val ↔ f<g ∨ (f=g ∧ i.val<j.val) := by omega

/-- BP14 interpretation preserves the exact integration sum: zero error. -/
theorem fixed_point_exact (input : Nat → BitVec 12) (initial : State) (f : Nat) (j : Fin 8) :
    ((output input scheduled initial (42+32*f+j.val)).toInt:ℚ)/16384 =
      ∑ k ∈ Finset.range 4, ((input (10+32*f+8*k+j.val)).toInt:ℚ)/16384 := by
  rw [(complete_frame input initial f j).2]
  simp [frameSum,Finset.sum_div]

/-- Output-valid at cold startup does not entail receipt of any new_acc trigger.
This actual initialized-control behavior is preserved, not silently strengthened. -/
theorem startup_without_trigger :
    valid (controlRun (fun _ => false) 0)=true ∧
      (∀ t, (fun _ : Nat => false) t=false) := ⟨rfl,fun _ => rfl⟩

end Casper.Contracts.Vacc
