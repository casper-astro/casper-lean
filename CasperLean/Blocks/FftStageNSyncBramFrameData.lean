/- Exact BRAM commutator sample pairs after an isolated sync.
The source counter exposes its pre-update state, so the pair origin is t0+1. -/
import CasperLean.Blocks.FftStageNSyncBramFramePhase

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- First complete post-reset A/A pair, after both BRAM alignment stages. -/
def fsbFrameStart (p : FftStageNP) (t0 : ℕ) : ℕ :=
  t0+fftStageNMuxLatency p+2*fftStageNFanLatency p+2*p.bramLatency+fftStageNDepth p+1

/-- Retime A through the real mux and second RAM, including its packed mask. -/
theorem fsbDataA_retime (p : FftStageNP) (x y : ℕ → ℕ) (rst : ℕ → Bool) (s : ℕ) :
    fsbDataA p x y rst
      (s+fftStageNMuxLatency p+fftStageNFanLatency p+p.bramLatency+fftStageNDepth p)=
      (if fsbSelect p rst s=0 then fsbFront p x s else fsbRamDelay p y s)%2^(fsdPackedWidth p) := by
  unfold fsbDataA fsbRamDelay
  rw [show s+fftStageNMuxLatency p+fftStageNFanLatency p+p.bramLatency+fftStageNDepth p=
    (s+fftStageNMuxLatency p)+(fftStageNDepth p+fftStageNFanLatency p+p.bramLatency) by omega,
    delayed_add]
  simp only [fsbMuxBits,delayed_add,Bool.false_eq_true,↓reduceIte,fsbRamDelay]

/-- The aligned B bypass keeps its original unrestricted raw A input. -/
theorem fsbDataB_retime (p : FftStageNP) (x y : ℕ → ℕ) (rst : ℕ → Bool) (s : ℕ) :
    fsbDataB p x y rst
      (s+fftStageNMuxLatency p+fftStageNFanLatency p+p.bramLatency)=
      if fsbSelect p rst s=0 then fsbRamDelay p y s else fsbFront p x s := by
  unfold fsbDataB
  rw [show s+fftStageNMuxLatency p+fftStageNFanLatency p+p.bramLatency=
    (s+fftStageNMuxLatency p)+(fftStageNFanLatency p+p.bramLatency) by omega,
    delayed_add]
  simp only [fsbMuxBits,delayed_add,↓reduceIte]

private theorem select_first (p : FftStageNP) (t0 b j : ℕ) (hj : j<fftStageNDepth p) :
    fsbSelect p (syncImpulse t0)
      (t0+fftStageNFanLatency p+p.bramLatency+1+(2*fftStageNDepth p*b+j))=0 := by
  rw [fsbSelect_impulse_after]
  have hd : 0<fftStageNDepth p := pow_pos (by omega) _
  rw [Nat.add_mod]
  simp only [Nat.mul_mod_right,Nat.zero_add,Nat.mod_mod]
  rw [Nat.mod_eq_of_lt (show j<2*fftStageNDepth p by omega),Nat.div_eq_of_lt hj]

private theorem select_second (p : FftStageNP) (t0 b j : ℕ) (hj : j<fftStageNDepth p) :
    fsbSelect p (syncImpulse t0)
      (t0+fftStageNFanLatency p+p.bramLatency+1+
        (2*fftStageNDepth p*b+(fftStageNDepth p+j)))=1 := by
  rw [fsbSelect_impulse_after]
  have hd : 0<fftStageNDepth p := pow_pos (by omega) _
  rw [Nat.add_mod]
  simp only [Nat.mul_mod_right,Nat.zero_add,Nat.mod_mod]
  rw [Nat.mod_eq_of_lt (show fftStageNDepth p+j<2*fftStageNDepth p by omega)]
  rw [Nat.add_div_left j hd,Nat.div_eq_of_lt hj]

/-- First half pairs physical A samples D cycles apart. The second RAM masks A;
the bypass to B preserves the unrestricted physical input word. -/
theorem fsbFrame_pair_A (p : FftStageNP) (t0 b j : ℕ) (hj : j<fftStageNDepth p)
    (x y : ℕ → ℕ) :
    fsbDataA p x y (syncImpulse t0) (fsbFrameStart p t0+2*fftStageNDepth p*b+j)=
      x (t0+1+2*fftStageNDepth p*b+j)%2^(fsdPackedWidth p) ∧
    fsbDataB p x y (syncImpulse t0) (fsbFrameStart p t0+2*fftStageNDepth p*b+j)=
      x (t0+1+2*fftStageNDepth p*b+fftStageNDepth p+j) := by
  constructor
  · rw [show fsbFrameStart p t0+2*fftStageNDepth p*b+j=
        (t0+fftStageNFanLatency p+p.bramLatency+1+(2*fftStageNDepth p*b+j))+
          fftStageNMuxLatency p+fftStageNFanLatency p+p.bramLatency+fftStageNDepth p by
            unfold fsbFrameStart; omega,
      fsbDataA_retime,select_first p t0 b j hj]
    simp only [↓reduceIte,fsbFront]
    rw [show t0+fftStageNFanLatency p+p.bramLatency+1+(2*fftStageNDepth p*b+j)=
      (t0+1+2*fftStageNDepth p*b+j)+(fftStageNFanLatency p+p.bramLatency) by omega,
      delayed_add]
  · rw [show fsbFrameStart p t0+2*fftStageNDepth p*b+j=
        (t0+fftStageNFanLatency p+p.bramLatency+1+
          (2*fftStageNDepth p*b+(fftStageNDepth p+j)))+
          fftStageNMuxLatency p+fftStageNFanLatency p+p.bramLatency by unfold fsbFrameStart; omega,
      fsbDataB_retime,select_second p t0 b j hj]
    simp only [Nat.one_ne_zero,↓reduceIte,fsbFront]
    rw [show t0+fftStageNFanLatency p+p.bramLatency+1+
      (2*fftStageNDepth p*b+(fftStageNDepth p+j))=
      (t0+1+2*fftStageNDepth p*b+fftStageNDepth p+j)+
        (fftStageNFanLatency p+p.bramLatency) by omega,delayed_add]

/-- Second half pairs physical B samples D cycles apart; both pass through a RAM. -/
theorem fsbFrame_pair_B (p : FftStageNP) (t0 b j : ℕ) (hj : j<fftStageNDepth p)
    (x y : ℕ → ℕ) :
    fsbDataA p x y (syncImpulse t0)
      (fsbFrameStart p t0+2*fftStageNDepth p*b+fftStageNDepth p+j)=
      y (t0+1+2*fftStageNDepth p*b+j)%2^(fsdPackedWidth p) ∧
    fsbDataB p x y (syncImpulse t0)
      (fsbFrameStart p t0+2*fftStageNDepth p*b+fftStageNDepth p+j)=
      y (t0+1+2*fftStageNDepth p*b+fftStageNDepth p+j)%2^(fsdPackedWidth p) := by
  constructor
  · rw [show fsbFrameStart p t0+2*fftStageNDepth p*b+fftStageNDepth p+j=
        (t0+fftStageNFanLatency p+p.bramLatency+1+
          (2*fftStageNDepth p*b+(fftStageNDepth p+j)))+
          fftStageNMuxLatency p+fftStageNFanLatency p+p.bramLatency+fftStageNDepth p by
            unfold fsbFrameStart; omega,
      fsbDataA_retime,select_second p t0 b j hj]
    simp only [Nat.one_ne_zero,↓reduceIte,fsbRamDelay]
    rw [show t0+fftStageNFanLatency p+p.bramLatency+1+
      (2*fftStageNDepth p*b+(fftStageNDepth p+j))=
      (t0+1+2*fftStageNDepth p*b+j)+
        (fftStageNDepth p+fftStageNFanLatency p+p.bramLatency) by omega,delayed_add,Nat.mod_mod]
  · rw [show fsbFrameStart p t0+2*fftStageNDepth p*b+fftStageNDepth p+j=
        (t0+fftStageNFanLatency p+p.bramLatency+1+(2*fftStageNDepth p*(b+1)+j))+
          fftStageNMuxLatency p+fftStageNFanLatency p+p.bramLatency by unfold fsbFrameStart; ring,
      fsbDataB_retime,select_first p t0 (b+1) j hj]
    simp only [↓reduceIte,fsbRamDelay]
    rw [show t0+fftStageNFanLatency p+p.bramLatency+1+(2*fftStageNDepth p*(b+1)+j)=
      (t0+1+2*fftStageNDepth p*b+fftStageNDepth p+j)+
        (fftStageNDepth p+fftStageNFanLatency p+p.bramLatency) by ring,delayed_add]

end Casper.Blocks
