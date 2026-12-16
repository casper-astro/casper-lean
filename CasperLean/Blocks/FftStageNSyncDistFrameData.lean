/- Exact indexed sample pairs after an isolated source sync.
The +1 origin is intentional: source counters expose their pre-update state. -/
import CasperLean.Blocks.FftStageNSyncDistFramePhase

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- First cycle of the complete post-reset A/A pairing window. -/
def fsdFrameStart (p : FftStageNP) (t0 : ℕ) : ℕ :=
  t0+fftStageNMuxLatency p+2*fftStageNFanLatency p+fftStageNDepth p+1

/-- Retiming A exposes the original mux decision and the real final mask. -/
theorem fsdDataA_retime (p : FftStageNP) (x y : ℕ → ℕ) (rst : ℕ → Bool) (s : ℕ) :
    fsdDataA p x y rst (s+fftStageNMuxLatency p+fftStageNFanLatency p+fftStageNDepth p)=
      (if fsdSelect p rst s=0 then fsdFront p x s else fsdFirstDelay p y s)%2^(fsdPackedWidth p) := by
  simp only [fsdDataA,delayed_add,fsdMuxBits,Bool.false_eq_true,↓reduceIte]

/-- B's bypass path retains its unrestricted raw input word. -/
theorem fsdDataB_retime (p : FftStageNP) (x y : ℕ → ℕ) (rst : ℕ → Bool) (s : ℕ) :
    fsdDataB p x y rst (s+fftStageNMuxLatency p+fftStageNFanLatency p)=
      if fsdSelect p rst s=0 then fsdFirstDelay p y s else fsdFront p x s := by
  simp only [fsdDataB,delayed_add,fsdMuxBits,↓reduceIte]

private theorem select_first (p : FftStageNP) (t0 b j : ℕ) (hj : j<fftStageNDepth p) :
    fsdSelect p (syncImpulse t0)
      (t0+fftStageNFanLatency p+1+(2*fftStageNDepth p*b+j))=0 := by
  rw [fsdSelect_impulse_after]
  have hd : 0<fftStageNDepth p := pow_pos (by omega) _
  rw [Nat.add_mod]
  simp only [Nat.mul_mod_right,Nat.zero_add,Nat.mod_mod]
  rw [Nat.mod_eq_of_lt (show j<2*fftStageNDepth p by omega),Nat.div_eq_of_lt hj]

private theorem select_second (p : FftStageNP) (t0 b j : ℕ) (hj : j<fftStageNDepth p) :
    fsdSelect p (syncImpulse t0)
      (t0+fftStageNFanLatency p+1+(2*fftStageNDepth p*b+(fftStageNDepth p+j)))=1 := by
  rw [fsdSelect_impulse_after]
  have hd : 0<fftStageNDepth p := pow_pos (by omega) _
  rw [Nat.add_mod]
  simp only [Nat.mul_mod_right,Nat.zero_add,Nat.mod_mod]
  rw [Nat.mod_eq_of_lt (show fftStageNDepth p+j<2*fftStageNDepth p by omega)]
  rw [Nat.add_div_left j hd,Nat.div_eq_of_lt hj]

/-- First half of each post-reset period pairs two samples from physical A,
separated by the exact source delay depth. A is masked; B takes the raw bypass. -/
theorem fsdFrame_pair_A (p : FftStageNP) (t0 b j : ℕ) (hj : j<fftStageNDepth p)
    (x y : ℕ → ℕ) :
    fsdDataA p x y (syncImpulse t0) (fsdFrameStart p t0+2*fftStageNDepth p*b+j)=
      x (t0+1+2*fftStageNDepth p*b+j)%2^(fsdPackedWidth p) ∧
    fsdDataB p x y (syncImpulse t0) (fsdFrameStart p t0+2*fftStageNDepth p*b+j)=
      x (t0+1+2*fftStageNDepth p*b+fftStageNDepth p+j) := by
  constructor
  · rw [show fsdFrameStart p t0+2*fftStageNDepth p*b+j=
        (t0+fftStageNFanLatency p+1+(2*fftStageNDepth p*b+j))+
          fftStageNMuxLatency p+fftStageNFanLatency p+fftStageNDepth p by unfold fsdFrameStart; omega,
      fsdDataA_retime,select_first p t0 b j hj]
    simp only [↓reduceIte,fsdFront]
    rw [show t0+fftStageNFanLatency p+1+(2*fftStageNDepth p*b+j)=
      (t0+1+2*fftStageNDepth p*b+j)+fftStageNFanLatency p by omega,delayed_add]
  · rw [show fsdFrameStart p t0+2*fftStageNDepth p*b+j=
        (t0+fftStageNFanLatency p+1+(2*fftStageNDepth p*b+(fftStageNDepth p+j)))+
          fftStageNMuxLatency p+fftStageNFanLatency p by unfold fsdFrameStart; omega,
      fsdDataB_retime,select_second p t0 b j hj]
    simp only [Nat.one_ne_zero,↓reduceIte,fsdFront]
    rw [show t0+fftStageNFanLatency p+1+(2*fftStageNDepth p*b+(fftStageNDepth p+j))=
      (t0+1+2*fftStageNDepth p*b+fftStageNDepth p+j)+fftStageNFanLatency p by omega,delayed_add]

/-- Second half pairs the two corresponding physical-B samples. Both paths
retain the actual bus_delay mask, including unrestricted original raw words. -/
theorem fsdFrame_pair_B (p : FftStageNP) (t0 b j : ℕ) (hj : j<fftStageNDepth p)
    (x y : ℕ → ℕ) :
    fsdDataA p x y (syncImpulse t0)
      (fsdFrameStart p t0+2*fftStageNDepth p*b+fftStageNDepth p+j)=
      y (t0+1+2*fftStageNDepth p*b+j)%2^(fsdPackedWidth p) ∧
    fsdDataB p x y (syncImpulse t0)
      (fsdFrameStart p t0+2*fftStageNDepth p*b+fftStageNDepth p+j)=
      y (t0+1+2*fftStageNDepth p*b+fftStageNDepth p+j)%2^(fsdPackedWidth p) := by
  constructor
  · rw [show fsdFrameStart p t0+2*fftStageNDepth p*b+fftStageNDepth p+j=
        (t0+fftStageNFanLatency p+1+(2*fftStageNDepth p*b+(fftStageNDepth p+j)))+
          fftStageNMuxLatency p+fftStageNFanLatency p+fftStageNDepth p by unfold fsdFrameStart; omega,
      fsdDataA_retime,select_second p t0 b j hj]
    simp only [Nat.one_ne_zero,↓reduceIte,fsdFirstDelay]
    rw [show t0+fftStageNFanLatency p+1+(2*fftStageNDepth p*b+(fftStageNDepth p+j))=
      (t0+fftStageNFanLatency p+1+(2*fftStageNDepth p*b+j))+fftStageNDepth p by omega,delayed_add]
    unfold fsdFront
    rw [show t0+fftStageNFanLatency p+1+(2*fftStageNDepth p*b+j)=
      (t0+1+2*fftStageNDepth p*b+j)+fftStageNFanLatency p by omega,delayed_add,Nat.mod_mod]
  · rw [show fsdFrameStart p t0+2*fftStageNDepth p*b+fftStageNDepth p+j=
        (t0+fftStageNFanLatency p+1+(2*fftStageNDepth p*(b+1)+j))+
          fftStageNMuxLatency p+fftStageNFanLatency p by unfold fsdFrameStart; ring,
      fsdDataB_retime,select_first p t0 (b+1) j hj]
    simp only [↓reduceIte,fsdFirstDelay]
    rw [show t0+fftStageNFanLatency p+1+(2*fftStageNDepth p*(b+1)+j)=
      (t0+1+2*fftStageNDepth p*b+fftStageNDepth p+j+fftStageNFanLatency p)+fftStageNDepth p by ring,
      delayed_add]
    simp only [fsdFront,delayed_add]

end Casper.Blocks
