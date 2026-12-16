/- Coarse magnitude and final converter bounds for every actual output mode.
These retain overflow and do not certify a small numerical approximation error. -/
import CasperLean.FFT.BiplexTableCoarse

namespace Casper.FFT
open Casper Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- All real source shift choices have gain at most one. -/
theorem biplexShiftScale_norm_le (down : Bool) : ‖(biplexShiftScale down:ℂ)‖≤1 := by
  cases down <;> norm_num [biplexShiftScale]

/-- Magnitude of the actual finite-width local output, including all growth,
static and dynamic modes, without restricting its raw operands. -/
theorem biplexLocalComplex_coarse (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (index shift a b port lane : ℕ) (hw : 0<p.inputBitWidth) (hl : lane<p.nInputs) :
    ‖biplexLocalComplex p q o index shift a b port lane‖≤
      ((2*biplexFormatMagnitude (biplexLocalComponentWidth p) (fftStageNBinPt p):ℚ):ℝ) := by
  exact biplexPackedComplex_bound p.nInputs (biplexLocalComponentWidth p)
    (biplexLocalNow p q o index shift a b port).bits lane (fftStageNBinPt p)
    (by unfold biplexLocalComponentWidth; omega) hl

/-- Bound the true final converter residual by finite output range plus the
unrounded source sum magnitude. Overflow remains included and may dominate. -/
theorem biplexLocalOutputError_coarse (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (index shift a b port lane : ℕ) (hs : shift<2) (hw : 0<p.inputBitWidth)
    (hp : port<2) (hl : lane<p.nInputs) :
    ‖biplexLocalOutputError p q o index shift a b port lane‖≤
      ((2*biplexFormatMagnitude (biplexLocalComponentWidth p) (fftStageNBinPt p):ℚ):ℝ)+
        (((2*biplexFormatMagnitude p.inputBitWidth (fftStageNBinPt p):ℚ):ℝ)+
          ((2*biplexFormatMagnitude (butterflyArithmeticBWidth (fftStageNButterfly p)) (fftStageNBinPt p):ℚ):ℝ)) := by
  let A := biplexPackedComplex p.nInputs p.inputBitWidth (fftStageNBinPt p) a lane
  let B := biplexPackedComplex p.nInputs (butterflyArithmeticBWidth (fftStageNButterfly p))
    (fftStageNBinPt p) (biplexLocalB p q o index b) lane
  let S : ℂ := (biplexShiftScale (biplexOutputDown (fftStageNButterfly p) shift):ℂ)
  have he : biplexLocalOutputError p q o index shift a b port lane=
      biplexLocalComplex p q o index shift a b port lane-S*(if port=0 then A+B else A-B) := by
    rw [biplexLocalComplex_algebra p q o index shift a b port lane hs hw hp hl]
    dsimp only [A,B,S]
    ring
  have ha := biplexPackedComplex_bound p.nInputs p.inputBitWidth a lane (fftStageNBinPt p) hw hl
  have hb := biplexPackedComplex_bound p.nInputs (butterflyArithmeticBWidth (fftStageNButterfly p))
    (biplexLocalB p q o index b) lane (fftStageNBinPt p)
    (by have h := butterflyArithmeticBWidth_ge (fftStageNButterfly p); change p.inputBitWidth≤_ at h; omega) hl
  have hsum : ‖if port=0 then A+B else A-B‖≤‖A‖+‖B‖ := by
    split_ifs
    · exact norm_add_le _ _
    · exact norm_sub_le _ _
  rw [he]
  refine le_trans (norm_sub_le _ _) ?_
  rw [norm_mul]
  have hs0 : ‖S‖≤1 := biplexShiftScale_norm_le _
  calc
    _≤‖biplexLocalComplex p q o index shift a b port lane‖+(‖A‖+‖B‖) := by
      gcongr
      exact le_trans (mul_le_mul_of_nonneg_left hsum (norm_nonneg _))
        (by nlinarith [norm_nonneg A,norm_nonneg B])
    _≤_ := add_le_add (biplexLocalComplex_coarse p q o index shift a b port lane hw hl) (add_le_add ha hb)

/-- Actual observed stage operand magnitude in its declared input format. -/
theorem biplexObservedComplex_coarse (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index port : ℕ)
    (hw : 0<biplexCoreStageWidth p (k+1)) (hl : lane<p.nInputs) :
    ‖biplexLocalObservedComplex p q o x y shift t0 lane k index port‖≤
      ((2*biplexFormatMagnitude (biplexCoreStageWidth p (k+1)) (biplexCoreBinPt p):ℚ):ℝ) := by
  exact biplexPackedComplex_bound p.nInputs _ _ lane (biplexCoreBinPt p) hw hl

/-- The true final stage-converter residual has a coarse finite-format bound
without representability assumptions or abstract magnitude premises. -/
theorem biplexStageOutputError_coarse (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index port : ℕ)
    (hw : 0<(biplexCoreStageParams p (k+1)).inputBitWidth) (hp : port<2) (hl : lane<p.nInputs) :
    let sp := biplexCoreStageParams p (k+1)
    ‖biplexStageOutputError p q o x y shift t0 lane k index port‖≤
      ((2*biplexFormatMagnitude (biplexLocalComponentWidth sp) (fftStageNBinPt sp):ℚ):ℝ)+
        (((2*biplexFormatMagnitude sp.inputBitWidth (fftStageNBinPt sp):ℚ):ℝ)+
          ((2*biplexFormatMagnitude (butterflyArithmeticBWidth (fftStageNButterfly sp)) (fftStageNBinPt sp):ℚ):ℝ)) := by
  exact biplexLocalOutputError_coarse _ q o index _ _ _ port lane (biplexLocalShift_lt _ _ _) hw hp hl

end Casper.FFT
