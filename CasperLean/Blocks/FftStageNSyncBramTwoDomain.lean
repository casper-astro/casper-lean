/- The source stage-two initializer binds the actual phase-controlled twiddle. -/
import CasperLean.Blocks.FftStageNSyncBramFits
import CasperLean.Blocks.ButterflyStageTwoInputs
import CasperLean.Blocks.ButterflyGeneralTableProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Stage-two synchronous BRAM source and its implemented twiddle latency domain. -/
structure FftStageNSyncBramTwoDomain (p : FftStageNP) (word : ℕ) : Prop where
  data : FftStageNSyncBramDataDomain p word
  stage_two : p.FFTStage=2
  fft_size : 2≤p.FFTSize
  input_bp : fftStageNBinPt p≤p.inputBitWidth
  use_bram : fftStageNUsesBram p=true
  fixed_point : p.floatingPoint=false
  mca : 0<twiddleStageTwoMca (butterflyTwiddleParams (fftStageNButterfly p))
  alignment : 2≤(fftStageNButterfly p).bramLatency+(fftStageNButterfly p).multLatency+
    butterflyPassAddL (fftStageNButterfly p)

theorem fsbTwo_coeffs (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramTwoDomain p word) :
    (fftStageNButterfly p).coeffs=[0,1] := by
  simp [fftStageNButterfly,fftStageNCoeffs,d.stage_two,List.range_succ]

theorem fsbTwo_step (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramTwoDomain p word) :
    (fftStageNButterfly p).stepPeriod=(fftStageNButterfly p).FFTSize-2 := by
  simp only [fftStageNButterfly,fftStageNDistance,d.stage_two]
  have := d.fft_size
  omega

theorem fsbTwo_type (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramTwoDomain p word) :
    (fftStageNButterfly p).twiddleType="twiddle_stage_2" :=
  butterflyStageTwo_type (fftStageNButterfly p) (fsbTwo_coeffs p word d) (fsbTwo_step p word d)

theorem fsbTwo_subSem (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramTwoDomain p word) :
    subSem (twiddle (fftStageNButterfly p).twiddleType (butterflyTwiddleParams (fftStageNButterfly p)))=
      .ok (butterflyStageTwoTwSem (fftStageNButterfly p)) :=
  butterflyStageTwo_subSem (fftStageNButterfly p) (fsbTwo_coeffs p word d) (fsbTwo_step p word d)
    d.data.inputsPositive d.mca d.alignment

/-- Every original child initializer succeeds, with the real stage-two runner. -/
theorem fftStageN_sync_bram_two_generate (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramTwoDomain p word) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o) :
    fftStageN p=.ok (fsbRaw (fftStageNSyncBramResolved p)) := by
  have hb := butterfly_generate_clean (fftStageNButterfly p) d.data.sync
    (by change p.nInputs≠0; have := d.data.inputsPositive; omega)
    (by change p.FFTSize≠0; have := d.fft_size; omega)
    (by rw [fsbTwo_type p word d]; decide) (butterflyStageTwoTwSem (fftStageNButterfly p))
    (fsbTwo_subSem p word d) q.code (butterflyGrowthLane (fftStageNButterfly p) q o).overflowCode
    (by rw [show (fftStageNButterfly p).quantization=p.quantization from rfl,hq]; exact butterflyGeneralTable_quant q)
    (by rw [show (fftStageNButterfly p).overflow=p.overflow from rfl,ho]; exact butterflyGeneralTable_overflow _ _ _)
  have hv := fsbZeroValid p d.data.inputsPositive d.data.widthPositive d.data.distancePositive
    d.data.fanoutPositive d.data.capacity
  have hm := busSinglePortRamZero_generate (fftStageNBramParams p) hv word d.data.selectedWord
  exact fftStageN_sync_bram_generate p (by have := d.data.inputsPositive; omega)
    (by have := d.fft_size; omega) (by rw [d.stage_two]; decide)
    (by rw [d.stage_two]; exact d.fft_size) d.data.sync d.use_bram d.fixed_point _ _ _ hm (syncDelay_eq _) hb

theorem fftStageN_sync_bram_two_sem (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramTwoDomain p word) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T : ℕ) (ins : Array FSBStream) :
    Netlist.sem fuel (fftStageN p) ins T=fftStageNSyncBramStreams (fftStageNSyncBramResolved p) ins T := by
  rw [fftStageN_sync_bram_two_generate p word d q o hq ho]
  exact fsbRaw_run _ _ _

theorem fsbTwo_data_sample (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramTwoDomain p word)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t port : ℕ) (ins : Array FSBStream) (hp : port<2) :
    ((Netlist.sem fuel (fftStageN p) ins T)[port]?.bind (·[t]?)).getD none=
      ((Netlist.sem 64 (butterfly (fftStageNButterfly p)) (fsbButterflyInputs p ins T) T)[port]?.bind
        (·[t]?)).getD none := by
  rw [fftStageN_sync_bram_two_sem p word d q o hq ho]
  interval_cases port <;> simpa [fftStageNSyncBramStreams] using fsbButterfly_sample p ins T _ t (by omega)

theorem fsbTwo_sync_sample (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramTwoDomain p word)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array FSBStream) :
    ((Netlist.sem fuel (fftStageN p) ins T)[3]?.bind (·[t]?)).getD none=
      ((Netlist.sem 64 (butterfly (fftStageNButterfly p)) (fsbButterflyInputs p ins T) T)[3]?.bind
        (·[t]?)).getD none := by
  rw [fftStageN_sync_bram_two_sem p word d q o hq ho]
  simpa [fftStageNSyncBramStreams] using fsbButterfly_sample p ins T 3 t (by omega)

end Casper.Blocks
