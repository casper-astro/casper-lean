/- Exact source-plan instantiation for the distributed 16-point source. -/
import CasperLean.FFT.FftBiplexSixteen
import CasperLean.Blocks.FftBiplexCoreSource
import CasperLean.Blocks.BiplexCoreInitWarm

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The actual stage initializer's BRAM selector is false for every stage
index: the source distance is at most four while the configured limit is eight. -/
theorem fftBiplexSixteen_stage_distributed (k : ℕ) :
    fftStageNUsesBram (biplexCoreStageParams (fftBiplexCoreParams fftBiplexSixteenShiftedP) k)=false := by
  have h : ¬ (4-k>8) := by omega
  simp [fftStageNUsesBram,biplexCoreStageParams,biplexCoreStageBram,fftBiplexCoreParams,
    fftBiplexSixteenShiftedP,h]

/-- No reached source stage requires a BRAM translation callback. -/
theorem fftBiplexSixteen_no_source_bram (k : ℕ) :
    ¬BciSourceIndex (fftBiplexCoreParams fftBiplexSixteenShiftedP) k := by
  intro h
  have hh := h.2.2
  rw [fftBiplexSixteen_stage_distributed] at hh
  contradiction

/-- The actual source plan is constructible because its BRAM-index domain is
empty; it does not postulate any numerical translation result. -/
def fftBiplexSixteenSourcePlan : BiplexCoreInitSourcePlan (fftBiplexCoreParams fftBiplexSixteenShiftedP) where
  stage := fun k h => False.elim (fftBiplexSixteen_no_source_bram k h)

/-- Every source plan yields the unchanged original formal initializer,
including all source guards and error branches. No RAM word equality or
numerical callback fact is used. -/
theorem fftBiplexSixteen_source_eq_any_plan
    (plan : BiplexCoreInitSourcePlan (fftBiplexCoreParams fftBiplexSixteenShiftedP)) :
    fftBiplexInitSource fftBiplexSixteenShiftedP plan=fftBiplex fftBiplexSixteenShiftedP := by
  let c := fftBiplexCoreParams fftBiplexSixteenShiftedP
  have hstage : bciSourceStage c plan = fun k => fftStageN (biplexCoreStageParams c k) := by
    funext k
    have hn : ¬BciSourceIndex c k := fftBiplexSixteen_no_source_bram k
    simp [bciSourceStage,hn]
  unfold fftBiplexInitSource biplexCoreInitSource
  rw [hstage,biplexCoreStageSource_original,fftBiplexCoreSource_original]

/-- The concrete callback-free plan identifies the actual source wrapper. -/
theorem fftBiplexSixteen_source_eq :
    fftBiplexInitSource fftBiplexSixteenShiftedP fftBiplexSixteenSourcePlan=fftBiplex fftBiplexSixteenShiftedP :=
  fftBiplexSixteen_source_eq_any_plan fftBiplexSixteenSourcePlan

/-- Original and source-plan wrappers have identical actual optional-stream
semantics, including startup, missing samples and varying metadata. -/
theorem fftBiplexSixteen_source_sem (fuel T : ℕ) (ins : Array FbrStream) :
    Netlist.sem fuel (fftBiplexInitSource fftBiplexSixteenShiftedP fftBiplexSixteenSourcePlan) ins T=
      Netlist.sem fuel (fftBiplex fftBiplexSixteenShiftedP) ins T := by
  rw [fftBiplexSixteen_source_eq]

/-- All stage cutoffs vanish because the source selects distributed delays. -/
theorem fftBiplexSixteen_warmup :
    biplexCoreInitWarmup (fftBiplexCoreParams fftBiplexSixteenShiftedP)=0 := by
  unfold biplexCoreInitWarmup
  simp only [fsnInitCutoff,fftBiplexSixteen_stage_distributed,Bool.false_eq_true,↓reduceIte]
  simp [fftBiplexCoreParams,fftBiplexSixteenShiftedP]

/-- Every input marker satisfies the actual finite source warmup. -/
theorem fftBiplexSixteen_warm (t0 : ℕ) :
    BiplexCoreInitWarm (fftBiplexCoreParams fftBiplexSixteenShiftedP) t0 :=
  biplexCoreInitWarmup_valid _ t0 (by rw [fftBiplexSixteen_warmup]; omega)

end Casper.FFT
