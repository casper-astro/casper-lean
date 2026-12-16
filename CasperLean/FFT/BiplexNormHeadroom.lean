/- Norm-based range estimates for the actual decoded FFT operands. -/
import CasperLean.FFT.BiplexMixedHeadroomBudget

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Either decoded integer component, scaled by its true binary point, is
bounded by the complex lane norm. No packed-word fit assumption is needed. -/
theorem biplexPackedComponent_abs_le_norm (n w word lane c : ℕ) (bp : ℤ)
    (hc : c < 2) :
    (|ofBits true w (field (List.replicate (2 * n) w) word (2 * lane + c))| : ℝ) *
      ((2 : ℚ) ^ (-bp) : ℝ) ≤ ‖biplexPackedComplex n w bp word lane‖ := by
  have hpos : (0 : ℝ) < ((2 : ℚ) ^ (-bp) : ℝ) := by positivity
  interval_cases c
  · have h := Complex.abs_re_le_norm (biplexPackedComplex n w bp word lane)
    simpa [biplexPackedComplex, biplexRatComplex, biplexComponent, biplexDyadic,
      abs_mul, abs_of_pos hpos] using h
  · have h := Complex.abs_im_le_norm (biplexPackedComplex n w bp word lane)
    simpa [biplexPackedComplex, biplexRatComplex, biplexComponent, biplexDyadic,
      abs_mul, abs_of_pos hpos] using h

/-- A complex-norm bound on the actual A and twiddled B implies both source
integer headroom inequalities, retaining the table path's extra B bit. -/
theorem biplexLocalOutputHeadroom_of_norms (p : FftStageNP)
    (q : BusConvertQuant) (o : Ovf) (index shift a b lane : ℕ)
    (h : ‖biplexPackedComplex p.nInputs p.inputBitWidth (fftStageNBinPt p) a lane‖ +
      ‖biplexPackedComplex p.nInputs (butterflyArithmeticBWidth (fftStageNButterfly p))
        (fftStageNBinPt p) (biplexLocalB p q o index b) lane‖ ≤
      (biplexOutputOperandHeadroom (fftStageNButterfly p) shift : ℝ) *
        ((2 : ℚ) ^ (-fftStageNBinPt p) : ℝ)) :
    BiplexLocalOutputOperandHeadroom p q o index shift a b lane := by
  intro c hc
  have ha := biplexPackedComponent_abs_le_norm p.nInputs p.inputBitWidth a lane c
    (fftStageNBinPt p) hc
  have hb := biplexPackedComponent_abs_le_norm p.nInputs
    (butterflyArithmeticBWidth (fftStageNButterfly p))
    (biplexLocalB p q o index b) lane c (fftStageNBinPt p) hc
  have hsum := le_trans (add_le_add ha hb) h
  rw [← add_mul] at hsum
  have hpos : (0 : ℝ) < ((2 : ℚ) ^ (-fftStageNBinPt p) : ℝ) := by positivity
  have hi := (mul_le_mul_iff_left₀ hpos).mp hsum
  exact_mod_cast hi

/-- The same sufficient condition at the actual mixed-memory predecessor
coordinate and actual source twiddle output. -/
theorem biplexMixedOutputHeadroom_of_norms (p : BiplexCoreP)
    (q : BusConvertQuant) (o : Ovf) (x y shift : ℕ → ℕ)
    (t0 lane k index : ℕ) (hl : lane < p.nInputs) (hbp : 0 ≤ biplexCoreBinPt p)
    (h :
      ‖biplexMixedObservedComplex p q o x y shift t0 lane k
        (biplexSwap (2 ^ (p.FFTSize - (k + 1))) index 0).1
        (biplexSwap (2 ^ (p.FFTSize - (k + 1))) index 0).2‖ +
      ‖biplexMixedStageTwiddled p q o x y shift t0 lane k index‖ ≤
      (biplexOutputOperandHeadroom (fftStageNButterfly (biplexCoreStageParams p (k + 1)))
        (biplexMixedStageControl p shift t0 k index) : ℝ) *
        ((2 : ℚ) ^ (-biplexCoreBinPt p) : ℝ)) :
    let sp := biplexCoreStageParams p (k + 1)
    let previous := biplexMixedLocalTrace p q o x y shift t0 k
    BiplexLocalOutputOperandHeadroom sp q o index
      (biplexMixedStageControl p shift t0 k index)
      (biplexLocalPairA sp previous index) (biplexLocalPairB sp previous index) lane := by
  apply biplexLocalOutputHeadroom_of_norms
  rw [biplexMixedComplexPairA p q o x y shift t0 lane k index hl hbp,
    biplexCore_stage_binpt p (k + 1) hbp]
  rw [show fftStageNDepth (biplexCoreStageParams p (k + 1)) =
    2 ^ (p.FFTSize - (k + 1)) from rfl]
  simpa only [biplexMixedStageTwiddled,
    biplexCore_stage_binpt p (k + 1) hbp] using h

/-- Actual decoded stage magnitudes propagate through the actual twiddle and
source scale, with one output LSB under nearest-rounding operand headroom. -/
theorem biplexMixedObservedComplex_norm_step (p : BiplexCoreP)
    (d : BiplexCoreSyncDomain p) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index port : ℕ)
    (hq : q.mode ≠ .truncate)
    (hw : 1 < (biplexCoreStageParams p (k + 1)).inputBitWidth)
    (hl : lane < p.nInputs) (hp : port < 2)
    (hhead : BiplexMixedStageOperandHeadroom p q o x y shift t0 lane k index) :
    ‖biplexMixedObservedComplex p q o x y shift t0 lane (k + 1) index port‖ ≤
      ‖biplexMixedStageScale p shift t0 k index‖ *
        (‖biplexMixedObservedComplex p q o x y shift t0 lane k
          (biplexSwap (2 ^ (p.FFTSize - (k + 1))) index 0).1
          (biplexSwap (2 ^ (p.FFTSize - (k + 1))) index 0).2‖ +
        ‖biplexMixedStageTwiddled p q o x y shift t0 lane k index‖) +
        ((2 : ℚ) ^ (-biplexCoreBinPt p) : ℝ) := by
  rw [biplexMixedObservedComplex_step p q o x y shift t0 lane k index port
    (by omega) d.binpt_nonneg hp hl]
  let A := biplexMixedObservedComplex p q o x y shift t0 lane k
    (biplexSwap (2 ^ (p.FFTSize - (k + 1))) index 0).1
    (biplexSwap (2 ^ (p.FFTSize - (k + 1))) index 0).2
  let B := biplexMixedStageTwiddled p q o x y shift t0 lane k index
  have hAB : ‖(if port = 0 then A + B else A - B)‖ ≤ ‖A‖ + ‖B‖ := by
    split_ifs
    · exact norm_add_le A B
    · exact norm_sub_le A B
  have ho := biplexMixedStageOutputError_nearest_of_operand_headroom p d q o
    x y shift t0 lane k index port hq hw hl hhead
  calc
    _ ≤ ‖biplexMixedStageScale p shift t0 k index * (if port = 0 then A + B else A - B)‖ +
        ‖biplexMixedStageOutputError p q o x y shift t0 lane k index port‖ := norm_add_le _ _
    _ ≤ ‖biplexMixedStageScale p shift t0 k index‖ * (‖A‖ + ‖B‖) +
        ((2 : ℚ) ^ (-biplexCoreBinPt p) : ℝ) := by
      rw [norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hAB (norm_nonneg _)) ho

end Casper.FFT
