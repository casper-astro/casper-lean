/- Physical stage ports and the unchanged source commutator boundary. -/
import CasperLean.FFT.FftBiplexEightResolvedStageGraph
namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private theorem resolved_fsd_sample (p : FftStageNP)
    (bf : Array FSDStream → ℕ → Array FSDStream)
    (ins : Array FSDStream) (T q t : ℕ) (hq : q < 4) :
    ((fsdButterfly {fftStageNSyncDistResolved p with butterfly := bf} ins T)[q]?.bind (·[t]?)).getD none =
      ((bf (fsdButterflyInputs p ins T) T)[q]?.bind (·[t]?)).getD none := by
  unfold fsdButterfly fsdStep
  simp only [fsdPrim,fftStageNSyncDistResolved]
  exact run_lib_sample ins T "casper_library_ffts/butterfly_direct"
    (fftStageNButterflyMask p) 4 4 _ _ q t hq

/-- The resolved butterfly receives the original commutator, sync and shift
streams; replacing the table leaf changes none of these upstream nodes. -/
theorem fftBiplexEightResolvedStage_butterfly_sample
    (ins : Array FSDStream) (T q t : ℕ) (hq : q < 4) :
    ((fsdButterfly fftBiplexEightResolvedStageContext ins T)[q]?.bind (·[t]?)).getD none =
      ((fftBiplexEightResolvedButterfly.run
        (fsdButterflyInputs fftBiplexEightResolvedStageP ins T) T)[q]?.bind (·[t]?)).getD none := by
  exact resolved_fsd_sample fftBiplexEightResolvedStageP
    (fun xs n => fftBiplexEightResolvedButterfly.run xs n) ins T q t hq

/-- Both physical data outputs are the actual resolved butterfly's outputs. -/
theorem fftBiplexEightResolvedStage_data_sample
    (ins : Array FSDStream) (T t port : ℕ) (hp : port<2) :
    ((fftBiplexEightResolvedStage.run ins T)[port]?.bind (·[t]?)).getD none =
      ((fftBiplexEightResolvedButterfly.run
        (fsdButterflyInputs fftBiplexEightResolvedStageP ins T) T)[port]?.bind (·[t]?)).getD none := by
  rw [fftBiplexEightResolvedStage_run]
  interval_cases port <;> simpa [fftStageNSyncDistStreams] using
    fftBiplexEightResolvedStage_butterfly_sample ins T _ t (by omega)

/-- The stage's physical sync port retains the source butterfly sync path. -/
theorem fftBiplexEightResolvedStage_sync_sample
    (ins : Array FSDStream) (T t : ℕ) :
    ((fftBiplexEightResolvedStage.run ins T)[3]?.bind (·[t]?)).getD none =
      ((fftBiplexEightResolvedButterfly.run
        (fsdButterflyInputs fftBiplexEightResolvedStageP ins T) T)[3]?.bind (·[t]?)).getD none := by
  rw [fftBiplexEightResolvedStage_run]
  simpa [fftStageNSyncDistStreams] using
    fftBiplexEightResolvedStage_butterfly_sample ins T 3 t (by omega)

end Casper.FFT
