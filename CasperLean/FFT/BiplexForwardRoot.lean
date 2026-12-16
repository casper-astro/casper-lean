/- A concrete forward-transform complex root for the ideal reference DFT. -/
import CasperLean.FFT.BiplexErrorConeFrame
import Mathlib.RingTheory.RootsOfUnity.Complex

namespace Casper.FFT

/-- Standard forward-DFT root for a `2^m`-point transform. This is an ideal
complex number; it is not an assertion about the generated coefficient ROM. -/
noncomputable def biplexForwardRoot (m : ℕ) : ℂ :=
  Complex.exp (((-(2:ℝ)*Real.pi/(2:ℝ)^m : ℝ) : ℂ)*Complex.I)

/-- The ideal root has unit norm at every transform size. -/
theorem biplexForwardRoot_norm (m : ℕ) : ‖biplexForwardRoot m‖=1 := by
  rw [biplexForwardRoot,Complex.norm_exp_mul_I,Complex.ofReal_im,neg_zero,Real.exp_zero]

/-- The standard forward root is primitive at the actual power-of-two size. -/
theorem biplexForwardRoot_primitive (m : ℕ) :
    IsPrimitiveRoot (biplexForwardRoot m) (2^m) := by
  have h := (Complex.isPrimitiveRoot_exp (2^m) (by positivity)).inv
  have he : (((-(2:ℝ)*Real.pi/(2:ℝ)^m : ℝ) : ℂ)*Complex.I) =
      -(2*(Real.pi : ℂ)*Complex.I/(2:ℂ)^m) := by
    push_cast
    ring
  rw [biplexForwardRoot,he,Complex.exp_neg]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using h

/-- The concrete forward root meets the butterfly FFT's half-turn condition. -/
theorem biplexForwardRoot_halfNeg (m : ℕ) : HalfNeg m (biplexForwardRoot m) := by
  cases m with
  | zero => exact Or.inl rfl
  | succ s =>
    right
    simp only [Nat.add_sub_cancel]
    unfold biplexForwardRoot
    rw [← Complex.exp_nat_mul]
    have hn : (2:ℂ)^s ≠ 0 := pow_ne_zero _ (by norm_num)
    have he : ((2^s : ℕ) : ℂ) *
        (((-(2:ℝ)*Real.pi/(2:ℝ)^(s+1) : ℝ) : ℂ)*Complex.I) =
          -((Real.pi : ℂ)*Complex.I) := by
      push_cast
      rw [pow_succ]
      field_simp [hn]
    rw [he,Complex.exp_neg,Complex.exp_pi_mul_I]
    norm_num

/-- Its components use the conventional `cos θ - i sin θ` forward sign. -/
theorem biplexForwardRoot_re (m : ℕ) :
    (biplexForwardRoot m).re=Real.cos (2*Real.pi/(2:ℝ)^m) := by
  have ha : -(2:ℝ)*Real.pi/(2:ℝ)^m= -(2*Real.pi/(2:ℝ)^m) := by ring
  rw [biplexForwardRoot,ha,Complex.exp_mul_I]
  simp only [Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,mul_zero,mul_one,
    Complex.cos_ofReal_re,Complex.sin_ofReal_im,sub_zero,add_zero,Real.cos_neg]

theorem biplexForwardRoot_im (m : ℕ) :
    (biplexForwardRoot m).im= -Real.sin (2*Real.pi/(2:ℝ)^m) := by
  have ha : -(2:ℝ)*Real.pi/(2:ℝ)^m= -(2*Real.pi/(2:ℝ)^m) := by ring
  rw [biplexForwardRoot,ha,Complex.exp_mul_I]
  simp only [Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,
    Complex.cos_ofReal_im,Complex.sin_ofReal_re,zero_add,add_zero,Real.sin_neg]

open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Concrete forward-DFT error bound at the actual core-to-unscrambler
connection. The local estimates cover the selected finite frame and retain
all source coefficient and rounding effects. -/
theorem fbrUnscrInputs_forward_dft_frame_norm (p : FftBiplexP)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (hd : ∀ j<(fftBiplexCoreParams p).FFTSize,
      fftStageNUsesBram (biplexCoreStageParams (fftBiplexCoreParams p) (j+1))=false)
    (hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (ins : Array FbrStream) (T : ℕ) (tyShift : Ty) (v : Bool → ℕ → ℕ → TV)
    (shift : ℕ → ℕ) (t0 lane s frame pol time port : ℕ)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift (syncImpulse t0))
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift)
    (hsize : p.FFTSize=s+1) (dynamic : ℕ → Bool)
    (hl : pol<2) (htime : time<2^s) (hp : port<2)
    (hT : biplexMachineFrameStart (fftBiplexCoreParams p) t0 (fftBiplexCoreParams p).FFTSize+
      (2^(s+1)*frame+2^s*pol+time)≤T) (ε : ℕ → ℝ)
    (hres : let c := fftBiplexCoreParams p
      let M := biplexLocalObservedComplex c q o (fbrPacked p v false) (fbrPacked p v true) shift t0 lane
      ∀ k t r, 1 ≤ k → k ≤ s+1 → 2^(s+1)*frame ≤ t →
        t < 2^(s+1)*(frame+1) → r<2 →
        ‖biplexScaledObservedResidual (s+1) (biplexForwardRoot (s+1))
          (biplexSourceGain c dynamic) M k t r‖≤ε k) :
    let c := fftBiplexCoreParams p
    let i := 2^(s+1)*frame+2^s*pol+time
    let t := biplexMachineFrameStart c t0 c.FFTSize+i
    ∃ word : TV, ((fbrUnscrInputs p ins T)[port]?.bind (·[t]?)).getD none=some word ∧
      ‖biplexDecodeComplex c lane (s+1) word.bits -
        (1/2 : ℂ)^(biplexSourceShiftCount c dynamic (s+1))*
          dft (2^(s+1)) (biplexForwardRoot (s+1))
            (fun n => fbrPhysicalComplex p v lane t0 pol (2^(s+1)*frame+n))
              (biplexOutputBin s time port)‖≤
                biplexScaledBudget (biplexSourceGainBound c dynamic) ε (s+1) := by
  exact fbrUnscrInputs_source_dft_frame_norm p d hd hc q o hq ho ins T tyShift v shift t0 lane
    s frame pol time port H G hsize (biplexForwardRoot (s+1))
      (biplexForwardRoot_halfNeg (s+1)) dynamic hl htime hp hT ε hres

end Casper.FFT
