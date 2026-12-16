/- Exact source-side boundary for the biplex indexing algebra.
These theorems use real commutator values and actual coefficient addresses;
they do not identify rounded/clipped ROM words with ideal trigonometry. -/
import CasperLean.FFT.BiplexIndices
import CasperLean.Blocks.FftStageNSyncDistFrameProofs
import CasperLean.Blocks.CoeffGenStageSharedOutput

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist

/-- Every post-reset physical-A sample follows the bit-swap coordinate map,
with the actual final bus_delay mask retained. -/
theorem biplexSource_commutator_A (p : FftStageNP) (t0 k : ℕ) (x y : ℕ → ℕ) :
    fsdDataA p x y (syncImpulse t0) (fsdFrameStart p t0+k)=
      (if (biplexSwap (fftStageNDepth p) k 0).2=0
        then x (t0+1+(biplexSwap (fftStageNDepth p) k 0).1)
        else y (t0+1+(biplexSwap (fftStageNDepth p) k 0).1))%2^(fsdPackedWidth p) := by
  have hd : 0<fftStageNDepth p := pow_pos (by omega) _
  obtain ⟨b,j,hj,hk|hk⟩ := fsdFrame_offset_cases p k
  · subst k
    rw [show fsdFrameStart p t0+(2*fftStageNDepth p*b+j)=
      fsdFrameStart p t0+2*fftStageNDepth p*b+j by omega,(fsdFrame_pair_A p t0 b j hj x y).1]
    have hs := biplexSwap_block (fftStageNDepth p) b 0 j 0 hd (by omega) hj
    simp only [Nat.mul_zero,Nat.add_zero] at hs
    simp only [hs]
    simp [Nat.add_assoc]
  · subst k
    rw [show fsdFrameStart p t0+(2*fftStageNDepth p*b+fftStageNDepth p+j)=
      fsdFrameStart p t0+2*fftStageNDepth p*b+fftStageNDepth p+j by omega,
      (fsdFrame_pair_B p t0 b j hj x y).1]
    have hs := biplexSwap_block (fftStageNDepth p) b 1 j 0 hd (by omega) hj
    simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one] at hs
    simp only [hs]
    simp [Nat.add_assoc]

/-- Physical B follows the same coordinate permutation. The physical-A bypass
is raw; only a source-B word is masked by its first delay. -/
theorem biplexSource_commutator_B (p : FftStageNP) (t0 k : ℕ) (x y : ℕ → ℕ) :
    fsdDataB p x y (syncImpulse t0) (fsdFrameStart p t0+k)=
      if (biplexSwap (fftStageNDepth p) k 1).2=0
        then x (t0+1+(biplexSwap (fftStageNDepth p) k 1).1)
        else y (t0+1+(biplexSwap (fftStageNDepth p) k 1).1)%2^(fsdPackedWidth p) := by
  have hd : 0<fftStageNDepth p := pow_pos (by omega) _
  obtain ⟨b,j,hj,hk|hk⟩ := fsdFrame_offset_cases p k
  · subst k
    rw [show fsdFrameStart p t0+(2*fftStageNDepth p*b+j)=
      fsdFrameStart p t0+2*fftStageNDepth p*b+j by omega,(fsdFrame_pair_A p t0 b j hj x y).2]
    have hs := biplexSwap_block (fftStageNDepth p) b 0 j 1 hd (by omega) hj
    simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one] at hs
    simp only [hs]
    simp [Nat.add_assoc]
  · subst k
    rw [show fsdFrameStart p t0+(2*fftStageNDepth p*b+fftStageNDepth p+j)=
      fsdFrameStart p t0+2*fftStageNDepth p*b+fftStageNDepth p+j by omega,
      (fsdFrame_pair_B p t0 b j hj x y).2]
    have hs := biplexSwap_block (fftStageNDepth p) b 1 j 1 hd (by omega) hj
    simp only [Nat.mul_one] at hs
    simp only [hs]
    simp [Nat.add_assoc]

/-- Actual table-address progression after isolated reset. The source holds
one address for 2^(FFTSize-stage) samples and reverses the stage-1 index bits.
ROM latency and the stored numerical words remain separate from this address. -/
theorem biplexSource_coefficient_address (p : CoeffGenP) (stage t0 k : ℕ)
    (ha : p.async=false) :
    coeffGenStageAddress p stage (syncImpulse t0) (fun _ => false) (t0+1+k)=
      reverseBits (stage-1) ((k/2^(p.FFTSize-stage))%2^(stage-1)) := by
  unfold coeffGenStageAddress
  rw [ha,fsdFrame_phase_impulse]
  simp only [show ¬t0+1+k≤t0 by omega,↓reduceIte,Nat.add_sub_cancel_left,
    pow_add,Nat.mod_mul_left_div_self,Nat.mod_mod,cgBitRev_eq_reverseBits,
    Int.toNat_natCast]

/-- The same address formula at the real successful table plan, including
its source-derived in-order bit-reversal choice. -/
theorem biplexSource_table_address (p : CoeffGenP) (stage t0 k : ℕ)
    (hs : 2 ≤ stage) (hf : stage≤p.FFTSize) (ha : p.async=false)
    (plan : CoeffGenTablePlan) (hp : coeffGenTablePlan (coeffGenStageParams p stage)=.ok plan) :
    coeffGenStageTheta p stage plan (syncImpulse t0) (fun _ => false) (t0+1+k)=
      reverseBits (stage-1) ((k/2^(p.FFTSize-stage))%2^(stage-1)) := by
  rw [coeffGenStage_theta_eq p stage hs hf plan hp,
    biplexSource_coefficient_address p stage t0 k ha]

/-- Each source group holds the precise bit-reversed coefficient address for
one D-sample window. It repeats independently for successive half-frame groups. -/
theorem biplexSource_coefficient_group (p : CoeffGenP) (stage t0 frame group j : ℕ)
    (ha : p.async=false) (hg : group<2^(stage-1)) (hj : j<2^(p.FFTSize-stage)) :
    coeffGenStageAddress p stage (syncImpulse t0) (fun _ => false)
      (t0+1+(2^(p.FFTSize-stage)*(2^(stage-1)*frame+group)+j))=
      reverseBits (stage-1) group := by
  rw [biplexSource_coefficient_address p stage t0 _ ha,
    Nat.mul_add_div (pow_pos (by omega) _),Nat.div_eq_of_lt hj,Nat.add_zero]
  simp [Nat.mod_eq_of_lt hg]

end Casper.FFT
