/- Actual FFT-stage masks and successful stock table-child initialization. -/
import CasperLean.Blocks.FftStageNSyncDistSync
import CasperLean.Blocks.ButterflyGeneralTableResetValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Original source conditions for synchronous distributed stock table stages. -/
structure FftStageNSyncDistTableDomain (p : FftStageNP) : Prop where
  stage_lower : 3 ≤ p.FFTStage
  stage_upper : p.FFTStage ≤ p.FFTSize
  inputs_pos : 0<p.nInputs
  input_width_pos : 0<p.inputBitWidth
  input_bp : fftStageNBinPt p ≤ p.inputBitWidth
  fanout_pos : 0<p.maxFanout
  coeff_width : p.coeffBitWidth=18
  coeff_limit : p.coeffsBitLimit=8
  sharing : p.coeffSharing=true
  decimation : p.coeffDecimation=true
  synchronous : p.async=false
  distributed : fftStageNUsesBram p=false
  fixed_point : p.floatingPoint=false

/-- The stage computes its real butterfly coefficients and step period. -/
theorem fsdTable_butterfly_domain (p : FftStageNP) (d : FftStageNSyncDistTableDomain p) :
    ButterflyGeneralTableDomain (fftStageNButterfly p) p.FFTStage := by
  refine ⟨?_,d.synchronous,?_,rfl⟩
  · exact ⟨d.stage_lower,d.stage_upper,d.inputs_pos,d.input_width_pos,d.input_bp,
      d.fanout_pos,d.coeff_width,d.coeff_limit,d.sharing,d.decimation,rfl⟩
  · have hs : p.FFTStage≠1 := by have := d.stage_lower; omega
    simp [fftStageNButterfly,fftStageNCoeffs,coeffGenStageCoeffs,hs]

/-- Literal delay mask, including its complex expansion and original fanout metadata. -/
theorem fsdDelayParams_eq (p : FftStageNP) (ha : p.async=false) :
    fftStageNDelayParams p=busDelayComplexParams (List.replicate p.nInputs p.inputBitWidth)
      (fftStageNDepth p) false true := by
  simp only [fftStageNDelayParams,busDelayComplexParams,busDelaySyncParams,ha]
  congr 1
  induction p.nInputs with
  | zero => rfl
  | succ n ih =>
    simpa only [List.bind_eq_flatMap,List.pure_def,List.replicate_succ,List.map_cons,
      List.flatMap_cons,List.singleton_append] using congrArg (List.cons (p.inputBitWidth : ℤ)) ih

/-- Every real child initializer succeeds; no graph or semantic success is assumed. -/
theorem fftStageN_sync_dist_table_generate (p : FftStageNP) (d : FftStageNSyncDistTableDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o) :
    fftStageN p=.ok (fsdRaw (fftStageNSyncDistResolved p)) := by
  obtain ⟨plan,hbf⟩ := butterflyGeneralTable_generate_exists (fftStageNButterfly p) p.FFTStage
    (fsdTable_butterfly_domain p d) q o hq ho
  have hd := busDelayComplex_generate (List.replicate p.nInputs p.inputBitWidth) (fftStageNDepth p) false true
  rw [←fsdDelayParams_eq p d.synchronous] at hd
  exact fftStageN_sync_dist_generate p (by have := d.inputs_pos; omega)
    (by have := d.stage_lower; have := d.stage_upper; omega) (by have := d.stage_lower; omega)
    d.stage_upper d.synchronous d.distributed d.fixed_point _ _ _ hd (syncDelay_eq _) hbf

/-- Exact source-initialized enclosing runner for the entire stock stage domain. -/
theorem fftStageN_sync_dist_table_sem (p : FftStageNP) (d : FftStageNSyncDistTableDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel T : ℕ) (ins : Array FSDStream) :
    Netlist.sem fuel (fftStageN p) ins T=fftStageNSyncDistStreams (fftStageNSyncDistResolved p) ins T := by
  rw [fftStageN_sync_dist_table_generate p d q o hq ho]
  exact fsdRaw_run _ _ _

end Casper.Blocks
