/- Positive input-radius witnesses for real fixed-width shifted FFT formats. -/
import CasperLean.FFT.FftBiplexShiftedRangeConditions
import CasperLean.FFT.FftBiplexEight

namespace Casper.FFT
open Casper.Blocks

/-- The existing 18-bit, bp17 eight-point source has sufficient format
headroom for every fitted input complex norm at most one quarter. This is a
scalar safety fact; it does not evaluate or approximate the generated ROM. -/
theorem fftBiplexEight_shifted_range_safe :
    BiplexShiftedRangeSafe (fftBiplexCoreParams fftBiplexEightP) (1 / 4 : ℝ) := by
  constructor
  · norm_num
  · norm_num [fftBiplexCoreParams, fftBiplexEightP]
  · norm_num [fftBiplexCoreParams, fftBiplexEightP, biplexShiftedRange,
      biplexCoreBinPt, fftBiplexBinPt, biplexMixedTableInputLimit, biplexDyadic,
      butterflyTwiddleParams, fftStageNButterfly, fftStageNBinPt,
      biplexCoreStageParams, biplexCoreStageWidth]
  · norm_num [fftBiplexCoreParams, fftBiplexEightP, biplexShiftedRange,
      biplexCoreBinPt, fftBiplexBinPt]

/-- A 16-point source with the same 18-bit, bp17 format and four hardcoded
half shifts. The initial word radius is chosen conservatively. -/
def fftBiplexSixteenShiftedP : FftBiplexP :=
  {FFTSize := 4, hardcodeShifts := true, shiftSchedule := [1, 1, 1, 1]}

/-- The 16-point format also has a positive certified input ball; actual
coefficient discrepancies remain symbolic in any later error theorem. -/
theorem fftBiplexSixteen_shifted_range_safe :
    BiplexShiftedRangeSafe (fftBiplexCoreParams fftBiplexSixteenShiftedP) (1 / 8 : ℝ) := by
  constructor
  · norm_num
  · norm_num [fftBiplexCoreParams, fftBiplexSixteenShiftedP]
  · norm_num [fftBiplexCoreParams, fftBiplexSixteenShiftedP, biplexShiftedRange,
      biplexCoreBinPt, fftBiplexBinPt, biplexMixedTableInputLimit, biplexDyadic,
      butterflyTwiddleParams, fftStageNButterfly, fftStageNBinPt,
      biplexCoreStageParams, biplexCoreStageWidth]
  · norm_num [fftBiplexCoreParams, fftBiplexSixteenShiftedP, biplexShiftedRange,
      biplexCoreBinPt, fftBiplexBinPt]

end Casper.FFT
