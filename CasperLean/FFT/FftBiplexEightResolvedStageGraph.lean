/- Declared eight-point stage-three graph with the explicit resolved cosine ROM.
The existing source graph contexts, arithmetic children and control paths are
retained. No equality with the original Float-generated image is asserted. -/
import CasperLean.FFT.FftBiplexEightResolvedRom
import CasperLean.Blocks.TwiddleGeneralTableResolved
import CasperLean.Blocks.FftStageNSyncDistTableValues
namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def fftBiplexEightResolvedStageP : FftStageNP :=
  biplexCoreStageParams (fftBiplexCoreParams fftBiplexEightP) 3

def fftBiplexEightResolvedButterflyP : ButterflyP :=
  fftStageNButterfly fftBiplexEightResolvedStageP

def fftBiplexEightResolvedTwiddleP : TwiddleP :=
  butterflyTwiddleParams fftBiplexEightResolvedButterflyP

def fftBiplexEightResolvedCoeffP : CoeffGenP :=
  twiddleGeneralCoeffParams fftBiplexEightResolvedTwiddleP

/-- Execute the actual source planner; the fallback is excluded by the theorem below. -/
def fftBiplexEightResolvedPlan : CoeffGenTablePlan :=
  match coeffGenTablePlan fftBiplexEightResolvedCoeffP with
  | .ok pl => pl
  | .error _ => ⟨false,0,[]⟩

theorem fftBiplexEightResolved_plan :
    coeffGenTablePlan fftBiplexEightResolvedCoeffP = .ok fftBiplexEightResolvedPlan ∧
      fftBiplexEightResolvedPlan.cosinParams.lookup "store"=some "1" ∧
      fftBiplexEightResolvedPlan.cosinParams.lookup "pack"=some "off" ∧
      fftBiplexEightResolvedPlan.cosinParams.lookup "bram"=some "distributed RAM" := by
  have h := coeffGenStage_shared_plan_exists fftBiplexEightResolvedCoeffP 3
    (by decide) (by decide) (by decide) (by decide) (by norm_num [fftBiplexEightResolvedCoeffP,
      fftBiplexEightResolvedTwiddleP,fftBiplexEightResolvedButterflyP,fftBiplexEightResolvedStageP,
      fftBiplexCoreParams,fftBiplexEightP,biplexCoreStageParams,fftStageNButterfly,butterflyTwiddleParams,
      twiddleGeneralCoeffParams])
  change ∃ pl, coeffGenTablePlan fftBiplexEightResolvedCoeffP = .ok pl ∧
    pl.cosinParams.lookup "store"=some "1" ∧ pl.cosinParams.lookup "pack"=some "off" ∧
    pl.cosinParams.lookup "bram"=some "distributed RAM" at h
  obtain ⟨pl,hp,hs,hpack,hbram⟩ := h
  have he : fftBiplexEightResolvedPlan=pl := by simp [fftBiplexEightResolvedPlan,hp]
  simpa [he] using And.intro hp (And.intro hs (And.intro hpack hbram))

def fftBiplexEightResolvedCosinOverride : Option (Array TGStream → ℕ → Array TGStream) :=
  some (fun ins T => fftBiplexEightResolvedCosin.run ins T)

def fftBiplexEightResolvedTwiddleContext : TwiddleGeneralRunContext :=
  twiddleGeneralTableResolvedContext fftBiplexEightResolvedTwiddleP
    fftBiplexEightResolvedPlan fftBiplexEightResolvedCosinOverride .roundInf .saturate

def fftBiplexEightResolvedTwiddle : Netlist TW :=
  fftBiplexEightResolvedTwiddleContext.graph

theorem fftBiplexEightResolvedTwiddle_generate :
    twiddleGeneral fftBiplexEightResolvedTwiddleP fftBiplexEightResolvedCosinOverride =
      .ok fftBiplexEightResolvedTwiddle := by
  exact twiddleGeneralTableResolved_generate _ _ _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    fftBiplexEightResolved_plan.1 .roundInf .saturate rfl rfl

def fftBiplexEightResolvedButterfly : Netlist BF :=
  butterflyRaw fftBiplexEightResolvedButterflyP BusConvertQuant.roundInf.code
    (twiddleGeneralOverflowValue .saturate)
    (fun ins T => fftBiplexEightResolvedTwiddle.run ins T)

def fftBiplexEightResolvedStageContext : FftStageNSyncDistContext :=
  {fftStageNSyncDistResolved fftBiplexEightResolvedStageP with
    butterfly := fun ins T => fftBiplexEightResolvedButterfly.run ins T}

def fftBiplexEightResolvedStage : Netlist FSN :=
  fsdRaw fftBiplexEightResolvedStageContext

/-- This declared artifact uses exactly the source distributed-stage graph,
with only the explicitly resolved butterfly child bound in its original slot. -/
theorem fftBiplexEightResolvedStage_layout :
    fftBiplexEightResolvedStage =
      fftStageNRaw fftBiplexEightResolvedStageP
        (Netlist.sem 64 (busDelay (fftStageNDelayParams fftBiplexEightResolvedStageP)))
        (fun _ _ => #[])
        (Netlist.sem 64 (syncDelay "sync_delay" (fftStageNDepth fftBiplexEightResolvedStageP)))
        (fun ins T => fftBiplexEightResolvedButterfly.run ins T) := by
  exact (fftStageNRaw_sync_dist fftBiplexEightResolvedStageContext (by decide) (by decide) _).symm

theorem fftBiplexEightResolvedStage_clean :
    fftBiplexEightResolvedStage.clean=fftBiplexEightResolvedStage := fsdRaw_clean _

theorem fftBiplexEightResolvedStage_run (ins : Array FSDStream) (T : ℕ) :
    fftBiplexEightResolvedStage.run ins T =
      fftStageNSyncDistStreams fftBiplexEightResolvedStageContext ins T := fsdRaw_run _ _ _

/-- Actual source-generated general-twiddle runner with the declared ROM leaf. -/
theorem fftBiplexEightResolvedTwiddle_run (ins : Array TGStream) (T : ℕ) :
    fftBiplexEightResolvedTwiddle.run ins T =
      twiddleGeneralRunStreams fftBiplexEightResolvedTwiddleContext ins T :=
  twiddleGeneralRaw_run _ _ _

/-- Original butterfly scheduler and arithmetic children around the resolved
source table twiddle. -/
theorem fftBiplexEightResolvedButterfly_run (ins : Array TGStream) (T : ℕ) :
    fftBiplexEightResolvedButterfly.run ins T =
      butterflyRunStreams fftBiplexEightResolvedButterflyP BusConvertQuant.roundInf.code
        (twiddleGeneralOverflowValue .saturate)
        (twiddleGeneralRunStreams fftBiplexEightResolvedTwiddleContext) ins T := by
  rw [fftBiplexEightResolvedButterfly,butterflyRaw_run]
  simp_rw [fftBiplexEightResolvedTwiddle_run]

end Casper.FFT
