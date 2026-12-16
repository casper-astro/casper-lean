import CasperLean.Contracts.VaccFeedback
import Mathlib.Data.BitVec

namespace Casper.Contracts.Vacc

/-- Independent ordered four-vector integration specification. -/
def frameSum (input : Nat → BitVec 12) (f : Nat) (j : Fin 8) : Int :=
  ∑ k ∈ Finset.range 4, (input (10+32*f+8*k+j.val)).toInt

/-- Each pass through the physical eight-clock feedback path adds the next
vector at the same lane, and the first pass discards arbitrary old state. -/
theorem partial_frame (input : Nat → BitVec 12) (initial : State)
    (f : Nat) (j : Fin 8) (n : Nat) (hn : n<4) :
    output input scheduled initial (18+32*f+8*n+j.val) =
      BitVec.ofInt 16 (∑ k ∈ Finset.range (n+1),
        (input (10+32*f+8*k+j.val)).toInt) := by
  induction n with
  | zero =>
    have hv : valid (controlRun scheduled (10+32*f+j.val)) = true := by
      simpa using valid_epoch f ⟨j.val,by omega⟩
    have he : 18+32*f+8*0+j.val=(10+32*f+j.val)+8 := by omega
    rw [he,feedback_equation,hv]
    simp
  | succ n ih =>
    have hv : valid (controlRun scheduled (18+32*f+8*n+j.val)) = false := by
      have h := valid_epoch f ⟨8*(n+1)+j.val,by omega⟩
      have he : 10+32*f+(8*(n+1)+j.val)=18+32*f+8*n+j.val := by omega
      rw [he] at h
      simpa [show ¬8*(n+1)+j.val<8 by omega] using h
    have he : 18+32*f+8*(n+1)+j.val=(18+32*f+8*n+j.val)+8 := by omega
    rw [he,feedback_equation,hv,ih (by omega)]
    simp only [Bool.false_eq_true,ite_false]
    have hx : 18+32*f+8*n+j.val=10+32*f+8*(n+1)+j.val := by omega
    rw [hx]
    conv_rhs => rw [Finset.sum_range_succ]
    simp only [BitVec.ofInt_add]
    exact add_comm _ _

/-- Exact completed public word, independent of initial feedback memory. -/
theorem local_word (input : Nat → BitVec 12) (initial : State) (f : Nat) (j : Fin 8) :
    output input scheduled initial (42+32*f+j.val) = BitVec.ofInt 16 (frameSum input f j) := by
  simpa only [frameSum, show 18+32*f+8*3+j.val=42+32*f+j.val by omega] using
    partial_frame input initial f j 3 (by decide)

/-- Completion slots coincide with the next clear window; valid does not mean
that the same-clock input is the value being returned. -/
theorem local_valid (f : Nat) (j : Fin 8) :
    valid (controlRun scheduled (42+32*f+j.val)) = true := by
  have he : 42+32*f+j.val = 10+32*(f+1)+j.val := by omega
  rw [he]
  simpa using valid_epoch (f+1) ⟨j.val,by omega⟩

/-- Signed twelve-bit inputs, including -2048, have derived headroom. -/
theorem input_bound (x : BitVec 12) : |x.toInt|≤2048 := by
  have lo := BitVec.le_toInt x
  have hi := BitVec.toInt_lt (x:=x)
  norm_num at lo hi
  exact abs_le.mpr ⟨lo,by omega⟩

theorem frame_bound (input : Nat → BitVec 12) (f : Nat) (j : Fin 8) :
    |frameSum input f j| ≤ 8192 := by
  unfold frameSum
  calc
    _ ≤ ∑ k ∈ Finset.range 4, |(input (10+32*f+8*k+j.val)).toInt| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range 4, (2048:Int) :=
      Finset.sum_le_sum fun _ _ => input_bound _
    _ = _ := by decide

/-- No overflow, quantization or saturation error for any legal raw input. -/
theorem frame_encoding_exact (input : Nat → BitVec 12) (f : Nat) (j : Fin 8) :
    (BitVec.ofInt 16 (frameSum input f j)).toInt=frameSum input f j := by
  have h := abs_le.mp (frame_bound input f j)
  apply BitVec.toInt_ofInt_eq_self (by decide)
  · norm_num
    omega
  · norm_num
    omega

theorem complete_frame (input : Nat → BitVec 12) (initial : State) (f : Nat) (j : Fin 8) :
    valid (controlRun scheduled (42+32*f+j.val)) = true ∧
    (output input scheduled initial (42+32*f+j.val)).toInt = frameSum input f j := by
  refine ⟨local_valid f j,?_⟩
  rw [local_word,frame_encoding_exact]

/-- Output frame and lane identities cannot alias or reorder. -/
theorem output_identity (f g : Nat) (i j : Fin 8) :
    42+32*f+i.val=42+32*g+j.val ↔ f=g ∧ i=j := by
  constructor
  · intro h
    refine ⟨by omega,?_⟩
    apply Fin.ext
    omega
  · rintro ⟨rfl,rfl⟩
    rfl

theorem progress_after (input : Nat → BitVec 12) (initial : State) (deadline : Nat) :
    ∃ t, deadline≤t ∧ valid (controlRun scheduled t)=true ∧
      (output input scheduled initial t).toInt=frameSum input deadline 0 := by
  exact ⟨42+32*deadline,by omega,by simpa using complete_frame input initial deadline 0⟩

end Casper.Contracts.Vacc
