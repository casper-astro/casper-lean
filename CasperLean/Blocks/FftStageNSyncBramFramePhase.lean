/- Isolated-sync timing of the source BRAM commutator's pre-update counter.
The BRAM-alignment register delays both data and reset before the counter. -/
import CasperLean.Blocks.FftStageNSyncBramData
import CasperLean.Blocks.FftStageNSyncDistFramePhase

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Exact counter phase on the isolated reset cycle and thereafter. -/
theorem fsbPhase_impulse (p : FftStageNP) (t0 t : ℕ) :
    fsbPhase p (syncImpulse t0) t=
      (if t≤t0+fftStageNFanLatency p+p.bramLatency then t
       else t-(t0+fftStageNFanLatency p+p.bramLatency+1))%
        (2*fftStageNDepth p) := by
  unfold fsbPhase fsbReset
  rw [fsdFrame_delayed_impulse,fsdFrame_phase_impulse]
  simp [fftStageNDepth,pow_succ,Nat.mul_comm,Nat.add_assoc]

/-- The first post-reset counter sample has index zero. -/
theorem fsbPhase_impulse_after (p : FftStageNP) (t0 k : ℕ) :
    fsbPhase p (syncImpulse t0)
      (t0+fftStageNFanLatency p+p.bramLatency+1+k)=k%(2*fftStageNDepth p) := by
  rw [fsbPhase_impulse]
  simp [show ¬t0+fftStageNFanLatency p+p.bramLatency+1+k≤
    t0+fftStageNFanLatency p+p.bramLatency by omega]

/-- The actual mux selector is the high bit of the counter. -/
theorem fsbSelect_impulse_after (p : FftStageNP) (t0 k : ℕ) :
    fsbSelect p (syncImpulse t0)
      (t0+fftStageNFanLatency p+p.bramLatency+1+k)=
      (k%(2*fftStageNDepth p))/fftStageNDepth p := by
  unfold fsbSelect
  rw [fsbPhase_impulse_after]
  change (k%(2*fftStageNDepth p))/fftStageNDepth p%2=_
  exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by
    have := Nat.mod_lt k (show 0<2*fftStageNDepth p by
      have : 0<fftStageNDepth p := pow_pos (by omega) _
      omega)
    omega))

/-- The original cyclic sync child emits its isolated pulse at the actual cycle. -/
theorem fsbSync_impulse (p : FftStageNP) (t0 t : ℕ) :
    fsbSync p (syncImpulse t0) t=
      decide (t=t0+fftStageNMuxLatency p+2*fftStageNFanLatency p+
        2*p.bramLatency+fftStageNDepth p) := by
  unfold fsbSync fsbSyncInput
  rw [fsdFrame_delayed_impulse,syncOutput_impulse]
  congr 2
  omega

end Casper.Blocks
