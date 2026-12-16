/- Exact source-counter phase and half-frame selector after an isolated sync.
Reset affects the next sample; the barrel adds a further physical register. -/
import CasperLean.Blocks.BiplexCplxUnscramblerControl

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Both counter branches stay in the actual unsigned counter range. -/
theorem bcuPhase_lt (p : BiplexCplxUnscramblerP) (rst en : ℕ → Bool) (t : ℕ) :
    bcuPhase p rst en t < 2^p.FFTSize := by
  have hp : 0 < 2^p.FFTSize := by positivity
  unfold bcuPhase
  induction t with
  | zero => simp [twiddleStageTwoPhase]
  | succ t ih =>
    simp only [twiddleStageTwoPhase]
    split
    · exact hp
    · split
      · exact ih
      · exact Nat.mod_lt _ hp

/-- A synchronous source counter ignores the unused enable function. -/
theorem bcuPhase_sync (p : BiplexCplxUnscramblerP) (ha : p.async=false)
    (rst en : ℕ → Bool) (t : ℕ) :
    bcuPhase p rst en t=twiddleStageTwoPhase p.FFTSize false rst (fun _ => false) t := by
  unfold bcuPhase
  rw [ha]
  induction t with
  | zero => rfl
  | succ t ih => simp [twiddleStageTwoPhase,ih]

/-- The comparator/convert output is exactly the counter's half-frame bit. -/
theorem bcuSelect_div (p : BiplexCplxUnscramblerP) (hn : 0 < p.FFTSize)
    (rst en : ℕ → Bool) (t : ℕ) :
    bcuSelect p rst en t=bcuPhase p rst en t/2^(p.FFTSize-1) := by
  have hpow : 2^p.FFTSize=2^(p.FFTSize-1)*2 := by
    calc
      2^p.FFTSize=2^(p.FFTSize-1+1) := by congr 1; omega
      _=2^(p.FFTSize-1)*2 := pow_succ _ _
  have hb := bcuPhase_lt p rst en t
  unfold bcuSelect
  split
  · rename_i h
    symm
    apply Nat.div_eq_of_lt_le
    · simpa using h
    · omega
  · rename_i h
    symm
    exact Nat.div_eq_of_lt (by omega)

theorem bcuSelect_lt_two (p : BiplexCplxUnscramblerP) (rst en : ℕ → Bool) (t : ℕ) :
    bcuSelect p rst en t < 2 := by
  unfold bcuSelect
  split <;> omega

/-- The one-bit unsigned selector is read by the actual barrel as its own value. -/
@[simp] theorem bcuSelect_selection (p : BiplexCplxUnscramblerP) (rst en : ℕ → Bool)
    (t : ℕ) :
    bcbSelection ⟨{w:=1},bcuSelect p rst en t⟩=bcuSelect p rst en t := by
  simp [bcbSelection,Nat.mod_eq_of_lt (bcuSelect_lt_two p rst en t)]

/-- Exact synchronous phase, including clocks before and at the reset pulse. -/
theorem bcuPhase_impulse (p : BiplexCplxUnscramblerP) (ha : p.async=false)
    (en : ℕ → Bool) (t0 t : ℕ) :
    bcuPhase p (syncImpulse t0) en t=
      (if t ≤ t0 then t else t-(t0+1))%2^p.FFTSize := by
  rw [bcuPhase_sync p ha,fsdFrame_phase_impulse]

/-- The first frame sample is the cycle following the actual input sync pulse. -/
theorem bcuPhase_impulse_after (p : BiplexCplxUnscramblerP) (ha : p.async=false)
    (en : ℕ → Bool) (t0 k : ℕ) :
    bcuPhase p (syncImpulse t0) en (t0+1+k)=k%2^p.FFTSize := by
  rw [bcuPhase_impulse p ha]
  simp [show ¬t0+1+k ≤ t0 by omega]

/-- Actual selector phase at every post-reset clock, including subsequent frames. -/
theorem bcuSelect_impulse_after (p : BiplexCplxUnscramblerP) (hn : 0 < p.FFTSize)
    (ha : p.async=false) (en : ℕ → Bool) (t0 k : ℕ) :
    bcuSelect p (syncImpulse t0) en (t0+1+k)=(k%2^p.FFTSize)/2^(p.FFTSize-1) := by
  rw [bcuSelect_div p hn,bcuPhase_impulse_after p ha]

/-- Physical counter, comparator and converter produce that exact frame selector. -/
theorem bcurSelector0_impulse_after (p : BiplexCplxUnscramblerP)
    (hn : 0 < p.FFTSize) (ha : p.async=false)
    (ins : Array BcuStream) (T : ℕ) (tyR : Ty) (t0 k : ℕ)
    (hr : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none=
      some ⟨tyR,if syncImpulse t0 s then 1 else 0⟩)
    (ht : t0+1+k ≤ T) :
    (bcurAt (bcurConv ins T (bcurRel ins T (bcurConstant p ins T) (bcurCounter0 p ins T)))
      T 0)[t0+1+k]?.getD none=
      some ⟨{w:=1},(k%2^p.FFTSize)/2^(p.FFTSize-1)⟩ := by
  rw [bcurSelector0_value p hn ins T tyR tyR (syncImpulse t0) (fun _ => false)
    hr (by simp [ha]) _ ht,bcuSelect_impulse_after p hn ha]

end Casper.Blocks
