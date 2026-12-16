/- The source stage-one initializer binds the real pass-through butterfly. -/
import CasperLean.Blocks.FftStageNSyncBramFits
import CasperLean.Blocks.ButterflyGeneralTableProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Synchronous stage-one BRAM configuration in the supported zero-RAM domain. -/
structure FftStageNSyncBramPassDomain (p : FftStageNP) (word : ℕ) : Prop where
  data : FftStageNSyncBramDataDomain p word
  stage_one : p.FFTStage=1
  fft_size : 1≤p.FFTSize
  input_bp : fftStageNBinPt p≤p.inputBitWidth
  use_bram : fftStageNUsesBram p=true
  fixed_point : p.floatingPoint=false

@[simp] theorem fsbPass_coeffs (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramPassDomain p word) :
    (fftStageNButterfly p).coeffs=[0] := by simp [fftStageNButterfly,fftStageNCoeffs,d.stage_one]

/-- The original stage source succeeds with the actual pass-through child, not
an assumed replacement. The source-selected growth/shift graph remains intact. -/
theorem fftStageN_sync_bram_pass_generate (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramPassDomain p word) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o) :
    fftStageN p=.ok (fsbRaw (fftStageNSyncBramResolved p)) := by
  have hb := butterfly_pass_generate (fftStageNButterfly p) d.data.sync d.data.inputsPositive
    (by have := d.fft_size; simp [fftStageNButterfly]; omega) (fsbPass_coeffs p word d) rfl
    q.code (butterflyGrowthLane (fftStageNButterfly p) q o).overflowCode
    (by rw [show (fftStageNButterfly p).quantization=p.quantization from rfl,hq]; exact butterflyGeneralTable_quant q)
    (by rw [show (fftStageNButterfly p).overflow=p.overflow from rfl,ho]; exact butterflyGeneralTable_overflow _ _ _)
  have hv := fsbZeroValid p d.data.inputsPositive d.data.widthPositive d.data.distancePositive
    d.data.fanoutPositive d.data.capacity
  have hm := busSinglePortRamZero_generate (fftStageNBramParams p) hv word d.data.selectedWord
  exact fftStageN_sync_bram_generate p (by have := d.data.inputsPositive; omega)
    (by have := d.fft_size; omega) (by rw [d.stage_one]; decide)
    (by rw [d.stage_one]; exact d.fft_size) d.data.sync d.use_bram d.fixed_point _ _ _ hm (syncDelay_eq _) hb

/-- Full source-initialized stage runner with actual nested child semantics. -/
theorem fftStageN_sync_bram_pass_sem (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramPassDomain p word) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T : ℕ) (ins : Array FSBStream) :
    Netlist.sem fuel (fftStageN p) ins T=fftStageNSyncBramStreams (fftStageNSyncBramResolved p) ins T := by
  rw [fftStageN_sync_bram_pass_generate p word d q o hq ho]
  exact fsbRaw_run _ _ _

theorem fsbPass_butterfly_type (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramPassDomain p word) :
    (fftStageNButterfly p).twiddleType="twiddle_pass_through" := by
  simp [ButterflyP.twiddleType,fftStageNButterfly,fftStageNCoeffs,d.stage_one]

theorem fsbPass_data_sample (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramPassDomain p word)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t port : ℕ) (ins : Array FSBStream) (hp : port<2) :
    ((Netlist.sem fuel (fftStageN p) ins T)[port]?.bind (·[t]?)).getD none=
      ((Netlist.sem 64 (butterfly (fftStageNButterfly p)) (fsbButterflyInputs p ins T) T)[port]?.bind
        (·[t]?)).getD none := by
  rw [fftStageN_sync_bram_pass_sem p word d q o hq ho]
  interval_cases port <;> simpa [fftStageNSyncBramStreams] using fsbButterfly_sample p ins T _ t (by omega)

theorem fsbPass_sync_sample (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramPassDomain p word)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T t : ℕ) (ins : Array FSBStream) :
    ((Netlist.sem fuel (fftStageN p) ins T)[3]?.bind (·[t]?)).getD none=
      ((Netlist.sem 64 (butterfly (fftStageNButterfly p)) (fsbButterflyInputs p ins T) T)[3]?.bind
        (·[t]?)).getD none := by
  rw [fftStageN_sync_bram_pass_sem p word d q o hq ho]
  simpa [fftStageNSyncBramStreams] using fsbButterfly_sample p ins T 3 t (by omega)

end Casper.Blocks
