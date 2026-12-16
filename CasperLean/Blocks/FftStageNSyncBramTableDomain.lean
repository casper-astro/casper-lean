/- Actual source initializer for a synchronous BRAM stage with stock table coefficients. -/
import CasperLean.Blocks.FftStageNSyncBramFits
import CasperLean.Blocks.ButterflyGeneralTableResetValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Source-reachable stock table masks and the explicit translated-zero RAM domain. -/
structure FftStageNSyncBramTableDomain (p : FftStageNP) (word : ℕ) : Prop where
  data : FftStageNSyncBramDataDomain p word
  stage_lower : 3≤p.FFTStage
  stage_upper : p.FFTStage≤p.FFTSize
  input_bp : fftStageNBinPt p≤p.inputBitWidth
  coeff_width : p.coeffBitWidth=18
  coeff_limit : p.coeffsBitLimit=8
  sharing : p.coeffSharing=true
  decimation : p.coeffDecimation=true
  use_bram : fftStageNUsesBram p=true
  fixed_point : p.floatingPoint=false

/-- The actual source coefficient list and step period meet the table-child domain. -/
theorem fsbTable_butterfly_domain (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramTableDomain p word) :
    ButterflyGeneralTableDomain (fftStageNButterfly p) p.FFTStage := by
  refine ⟨?_,d.data.sync,?_,rfl⟩
  · exact ⟨d.stage_lower,d.stage_upper,d.data.inputsPositive,d.data.widthPositive,d.input_bp,
      d.data.fanoutPositive,d.coeff_width,d.coeff_limit,d.sharing,d.decimation,rfl⟩
  · have hs : p.FFTStage≠1 := by have := d.stage_lower; omega
    simp [fftStageNButterfly,fftStageNCoeffs,coeffGenStageCoeffs,hs]

/-- Every actual child initializer succeeds on this source mask. -/
theorem fftStageN_sync_bram_table_generate (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramTableDomain p word) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o) :
    fftStageN p=.ok (fsbRaw (fftStageNSyncBramResolved p)) := by
  obtain ⟨plan,hbf⟩ := butterflyGeneralTable_generate_exists (fftStageNButterfly p) p.FFTStage
    (fsbTable_butterfly_domain p word d) q o hq ho
  have hv := fsbZeroValid p d.data.inputsPositive d.data.widthPositive d.data.distancePositive
    d.data.fanoutPositive d.data.capacity
  have hm := busSinglePortRamZero_generate (fftStageNBramParams p) hv word d.data.selectedWord
  exact fftStageN_sync_bram_generate p (by have := d.data.inputsPositive; omega)
    (by have := d.stage_lower; have := d.stage_upper; omega) (by have := d.stage_lower; omega)
    d.stage_upper d.data.sync d.use_bram d.fixed_point _ _ _ hm (syncDelay_eq _) hbf

/-- The successful source stage runs its original nested RAM, sync and butterfly. -/
theorem fftStageN_sync_bram_table_sem (p : FftStageNP) (word : ℕ)
    (d : FftStageNSyncBramTableDomain p word) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T : ℕ) (ins : Array FSBStream) :
    Netlist.sem fuel (fftStageN p) ins T=fftStageNSyncBramStreams (fftStageNSyncBramResolved p) ins T := by
  rw [fftStageN_sync_bram_table_generate p word d q o hq ho]
  exact fsbRaw_run _ _ _

end Casper.Blocks
