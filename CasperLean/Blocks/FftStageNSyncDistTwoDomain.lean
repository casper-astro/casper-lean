/- Actual stage-two source selection and legal unmodified child delay domain. -/
import CasperLean.Blocks.FftStageNSyncDistPassInputs
import CasperLean.Blocks.ButterflyStageTwoOutput

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Stage two retains the source negative-delay validation conditions. -/
structure FftStageNSyncDistTwoDomain (p : FftStageNP) : Prop where
  stage_two : p.FFTStage=2
  fft_min : 2 ≤ p.FFTSize
  inputs_pos : 0<p.nInputs
  input_width_pos : 0<p.inputBitWidth
  input_bp : fftStageNBinPt p ≤ p.inputBitWidth
  synchronous : p.async=false
  distributed : fftStageNUsesBram p=false
  fixed_point : p.floatingPoint=false
  mca_pos : 0<twiddleStageTwoMca (butterflyTwiddleParams (fftStageNButterfly p))
  latency_legal : 2 ≤ p.bramLatency+p.multLatency+butterflyPassAddL (fftStageNButterfly p)

/-- The source's coefficients and step period genuinely select stage two. -/
theorem fsdTwo_coeffs (p : FftStageNP) (d : FftStageNSyncDistTwoDomain p) :
    (fftStageNButterfly p).coeffs=[0,1] := by
  simp [fftStageNButterfly,fftStageNCoeffs,d.stage_two,List.range_succ]

theorem fsdTwo_step (p : FftStageNP) (d : FftStageNSyncDistTwoDomain p) :
    (fftStageNButterfly p).stepPeriod=(fftStageNButterfly p).FFTSize-2 := by
  simp only [fftStageNButterfly,fftStageNDistance,d.stage_two]
  have := d.fft_min
  omega

theorem fsdTwo_type (p : FftStageNP) (d : FftStageNSyncDistTwoDomain p) :
    (fftStageNButterfly p).twiddleType="twiddle_stage_2" :=
  butterflyStageTwo_type _ (fsdTwo_coeffs p d) (fsdTwo_step p d)

theorem fsdTwo_subSem (p : FftStageNP) (d : FftStageNSyncDistTwoDomain p) :
    subSem (twiddle (fftStageNButterfly p).twiddleType (butterflyTwiddleParams (fftStageNButterfly p)))=
      .ok (butterflyStageTwoTwSem (fftStageNButterfly p)) :=
  butterflyStageTwo_subSem _ (fsdTwo_coeffs p d) (fsdTwo_step p d) d.inputs_pos d.mca_pos d.latency_legal

/-- Actual source graph success, including all stage-two validation and cleanup. -/
theorem fftStageN_sync_dist_two_generate (p : FftStageNP) (d : FftStageNSyncDistTwoDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o) :
    fftStageN p=.ok (fsdRaw (fftStageNSyncDistResolved p)) := by
  have hbf := butterfly_generate_clean (fftStageNButterfly p) d.synchronous
    (by change p.nInputs≠0; have := d.inputs_pos; omega)
    (by change p.FFTSize≠0; have := d.fft_min; omega) (by rw [fsdTwo_type p d]; decide)
    (butterflyStageTwoTwSem (fftStageNButterfly p)) (fsdTwo_subSem p d)
    q.code (butterflyGrowthLane (fftStageNButterfly p) q o).overflowCode
    (by change butterflyQuantCode p.quantization=_; rw [hq]; exact butterflyGeneralTable_quant q)
    (by change butterflyOverflowCode p.overflow=_; rw [ho]; exact butterflyGeneralTable_overflow _ q o)
  have hd := busDelayComplex_generate (List.replicate p.nInputs p.inputBitWidth) (fftStageNDepth p) false true
  rw [←fsdDelayParams_eq p d.synchronous] at hd
  exact fftStageN_sync_dist_generate p (by have := d.inputs_pos; omega) (by have := d.fft_min; omega)
    (by rw [d.stage_two]; omega) (by rw [d.stage_two]; exact d.fft_min) d.synchronous d.distributed d.fixed_point
    _ _ _ hd (syncDelay_eq _) hbf

theorem fftStageN_sync_dist_two_sem (p : FftStageNP) (d : FftStageNSyncDistTwoDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T : ℕ) (ins : Array FSDStream) :
    Netlist.sem fuel (fftStageN p) ins T=fftStageNSyncDistStreams (fftStageNSyncDistResolved p) ins T := by
  rw [fftStageN_sync_dist_two_generate p d q o hq ho]
  exact fsdRaw_run _ _ _

end Casper.Blocks
