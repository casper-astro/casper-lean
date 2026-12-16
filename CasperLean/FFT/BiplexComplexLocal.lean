/- Complex embedding of the actual decoded local source arithmetic. -/
import CasperLean.FFT.BiplexDecodedResiduals
import CasperLean.FFT.BiplexCoreError

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Exact embedding of the two rational machine components. -/
def biplexRatComplex (re im : ℚ) : ℂ := ⟨(re:ℝ),(im:ℝ)⟩

def biplexPackedComplex (n w : ℕ) (bp : ℤ) (word lane : ℕ) : ℂ :=
  biplexRatComplex (biplexComponent (2*n) w bp word (2*lane))
    (biplexComponent (2*n) w bp word (2*lane+1))

def biplexLocalComplex (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (index shift a b port lane : ℕ) : ℂ :=
  biplexRatComplex (biplexLocalDecoded p q o index shift a b port (2*lane))
    (biplexLocalDecoded p q o index shift a b port (2*lane+1))

def biplexLocalOutputError (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (index shift a b port lane : ℕ) : ℂ :=
  let bf := fftStageNButterfly p
  let B := biplexLocalB p q o index b
  biplexRatComplex
    (biplexOutputResidual bf q o shift (biplexArithmeticInteger bf a B port (2*lane)))
    (biplexOutputResidual bf q o shift (biplexArithmeticInteger bf a B port (2*lane+1)))

/-- Pack masking is invisible to every declared decoded component. -/
theorem biplexPackedComplex_mask (n w : ℕ) (bp : ℤ) (word lane : ℕ) (hl : lane<n) :
    biplexPackedComplex n w bp (word%2^(2*n*w)) lane=biplexPackedComplex n w bp word lane := by
  unfold biplexPackedComplex biplexComponent
  rw [biplexField_mask _ _ _ _ (by omega),biplexField_mask _ _ _ _ (by omega)]

/-- Both rational component identities form a complex identity of the actual
local output. Scaling is intentional source behavior; E is its final converter. -/
theorem biplexLocalComplex_algebra (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (index shift a b port lane : ℕ) (hs : shift<2) (hw : 0<p.inputBitWidth)
    (hp : port<2) (hl : lane<p.nInputs) :
    biplexLocalComplex p q o index shift a b port lane=
      let bf := fftStageNButterfly p
      let A := biplexPackedComplex p.nInputs p.inputBitWidth (fftStageNBinPt p) a lane
      let B := biplexPackedComplex p.nInputs (butterflyArithmeticBWidth bf)
        (fftStageNBinPt p) (biplexLocalB p q o index b) lane
      (biplexShiftScale (biplexOutputDown bf shift):ℂ)*(if port=0 then A+B else A-B)+
        biplexLocalOutputError p q o index shift a b port lane := by
  have hr := biplexLocalNow_algebra p q o index shift a b port (2*lane) hs hw hp (by omega)
  have hi := biplexLocalNow_algebra p q o index shift a b port (2*lane+1) hs hw hp (by omega)
  dsimp only at hr hi ⊢
  apply Complex.ext
  · simp only [biplexLocalComplex,biplexLocalOutputError,biplexPackedComplex,biplexRatComplex,
      Complex.add_re,Complex.mul_re,Complex.ratCast_re,Complex.ratCast_im,zero_mul,sub_zero]
    split_ifs with h
    · simp only [h,↓reduceIte] at hr
      simpa [h] using congrArg (fun r : ℚ => (r:ℝ)) hr
    · simp only [h,↓reduceIte] at hr
      simpa [h] using congrArg (fun r : ℚ => (r:ℝ)) hr
  · simp only [biplexLocalComplex,biplexLocalOutputError,biplexPackedComplex,biplexRatComplex,
      Complex.add_im,Complex.mul_im,Complex.ratCast_re,Complex.ratCast_im,zero_mul,add_zero]
    split_ifs with h
    · simp only [h,↓reduceIte] at hi
      simpa [h] using congrArg (fun r : ℚ => (r:ℝ)) hi
    · simp only [h,↓reduceIte] at hi
      simpa [h] using congrArg (fun r : ℚ => (r:ℝ)) hi

end Casper.FFT
