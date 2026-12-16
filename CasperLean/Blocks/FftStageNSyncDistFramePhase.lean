/- Isolated-sync timing of the actual distributed commutator counter.
The counter is observed before its current reset/update. No external
frame convention or ideal delay is substituted for that state recurrence. -/
import CasperLean.Blocks.FftStageNSyncDistSync

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Ordinary registers move an isolated Boolean pulse without changing it. -/
theorem fsdFrame_delayed_impulse (L t0 : ℕ) :
    delayed L false (syncImpulse t0)=syncImpulse (t0+L) := by
  funext t
  by_cases h : L≤t
  · simp only [delayed,h,↓reduceIte,syncImpulse]
    have he : (t-L=t0) ↔ (t=t0+L) := by omega
    simp only [he]
  · have he : ¬t=t0+L := by omega
    simp only [delayed,h,↓reduceIte,syncImpulse,he,decide_false]

/-- Exact pre-update counter phase, including the reset cycle itself. -/
theorem fsdFrame_phase_impulse (w t0 t : ℕ) :
    twiddleStageTwoPhase w false (syncImpulse t0) (fun _ => false) t=
      (if t≤t0 then t else t-(t0+1))%2^w := by
  induction t with
  | zero => simp [twiddleStageTwoPhase]
  | succ t ih =>
    rw [twiddleStageTwoPhase,ih]
    by_cases h : t=t0
    · subst t
      simp [syncImpulse]
    · simp only [syncImpulse,h,decide_false,Bool.false_eq_true,↓reduceIte,
        Bool.false_and]
      by_cases ht : t<t0
      · simp [show t≤t0 by omega,show t+1≤t0 by omega,Nat.add_mod]
      · simp only [show ¬t≤t0 by omega,show ¬t+1≤t0 by omega,↓reduceIte]
        rw [show t+1-(t0+1)=(t-(t0+1))+1 by omega]
        simp [Nat.add_mod]

/-- Source fanout delays the reset; reset affects the next counter sample. -/
theorem fsdPhase_impulse (p : FftStageNP) (t0 t : ℕ) :
    fsdPhase p (syncImpulse t0) t=
      (if t≤t0+fftStageNFanLatency p then t else t-(t0+fftStageNFanLatency p+1))%
        (2*fftStageNDepth p) := by
  unfold fsdPhase fsdReset
  rw [fsdFrame_delayed_impulse,fsdFrame_phase_impulse]
  simp [fftStageNDepth,pow_succ,Nat.mul_comm]

/-- All post-reset counter samples, with no lower-bound side condition. -/
theorem fsdPhase_impulse_after (p : FftStageNP) (t0 k : ℕ) :
    fsdPhase p (syncImpulse t0) (t0+fftStageNFanLatency p+1+k)=k%(2*fftStageNDepth p) := by
  rw [fsdPhase_impulse]
  simp [show ¬t0+fftStageNFanLatency p+1+k≤t0+fftStageNFanLatency p by omega]

/-- The mux selector is the MSB of that exact post-reset counter. -/
theorem fsdSelect_impulse_after (p : FftStageNP) (t0 k : ℕ) :
    fsdSelect p (syncImpulse t0) (t0+fftStageNFanLatency p+1+k)=
      (k%(2*fftStageNDepth p))/fftStageNDepth p := by
  unfold fsdSelect
  rw [fsdPhase_impulse_after]
  change (k%(2*fftStageNDepth p))/fftStageNDepth p%2=_
  exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by
    have := Nat.mod_lt k (show 0<2*fftStageNDepth p by
      have : 0<fftStageNDepth p := pow_pos (by omega) _
      omega)
    omega))

/-- The real countdown child emits the isolated sync at its own exact cycle.
The counter's post-reset index zero occurs one cycle after its delayed reset. -/
theorem fsdSync_impulse (p : FftStageNP) (t0 t : ℕ) :
    fsdSync p (syncImpulse t0) t=
      decide (t=t0+fftStageNMuxLatency p+2*fftStageNFanLatency p+fftStageNDepth p) := by
  unfold fsdSync fsdSyncInput
  rw [fsdFrame_delayed_impulse,syncOutput_impulse]
  congr 2
  omega

end Casper.Blocks
