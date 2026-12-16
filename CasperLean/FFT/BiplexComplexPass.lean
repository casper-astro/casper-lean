/- The actual first stage's pass-through has no twiddle discrepancy. -/
import CasperLean.FFT.BiplexComplexScaledResidual

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Source stage one passes its decoded B predecessor without coefficient or
conversion error inside the twiddle child. The outer converter remains real. -/
theorem biplexStageTwiddled_pass (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane index : ℕ)
    (hb : 0≤biplexCoreBinPt p) (hl : lane<p.nInputs) :
    let ij := biplexSwap (2^(p.FFTSize-1)) index 1
    biplexStageTwiddled p q o x y shift t0 lane 0 index=
      biplexLocalObservedComplex p q o x y shift t0 lane 0 ij.1 ij.2 := by
  have hwidth : butterflyArithmeticBWidth (fftStageNButterfly (biplexCoreStageParams p 1))=
      (biplexCoreStageParams p 1).inputBitWidth := by
    simp [butterflyArithmeticBWidth,ButterflyP.twiddleType,fftStageNButterfly,biplexCoreStageParams,fftStageNCoeffs]
  have hB (b : ℕ) : biplexLocalB (biplexCoreStageParams p 1) q o index b=b := by
    simp [biplexLocalB,biplexCoreStageParams]
  dsimp only
  unfold biplexStageTwiddled
  simp only [Nat.zero_add,hwidth,hB]
  exact biplexComplexPairB p q o x y shift t0 lane 0 index hl hb

/-- At stage one the ideal source exponent is zero, exactly matching pass-through. -/
theorem biplexStageTwiddleError_pass (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane index : ℕ) (ω : ℂ)
    (hb : 0≤biplexCoreBinPt p) (hl : lane<p.nInputs) :
    biplexStageTwiddleError p q o x y shift t0 lane 0 index ω=0 := by
  rw [biplexStageTwiddleError,biplexStageTwiddled_pass p q o x y shift t0 lane index hb hl]
  simp [biplexStageRoot,reverseBits]

/-- If the reference gain agrees with the physical source selector, stage one
has only its actual output-converter residual. -/
theorem biplexScaledResidual_pass (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane index port : ℕ) (ω : ℂ) (gain : ℕ → ℂ)
    (hw : 0<(biplexCoreStageParams p 1).inputBitWidth)
    (hb : 0≤biplexCoreBinPt p) (hp : port<2) (hl : lane<p.nInputs)
    (hg : gain 1=biplexStageScale p shift t0 0 index) :
    biplexScaledObservedResidual p.FFTSize ω gain
      (biplexLocalObservedComplex p q o x y shift t0 lane) 1 index port=
      biplexStageOutputError p q o x y shift t0 lane 0 index port := by
  have h := biplexScaledResidual_source p q o x y shift t0 lane 0 index port ω gain hw hb hp hl
  dsimp only at h
  rw [biplexStageTwiddleError_pass p q o x y shift t0 lane index ω hb hl,hg] at h
  simpa using h

end Casper.FFT
