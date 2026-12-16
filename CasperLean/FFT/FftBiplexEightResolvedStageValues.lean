/- Actual distributed third-stage outputs with the declared ROM image. -/
import CasperLean.FFT.FftBiplexEightResolvedButterflyValues
import CasperLean.FFT.FftBiplexEightResolvedStagePorts
import CasperLean.FFT.FftBiplexEightResolvedCore
namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
local notation "P" => fftBiplexEightResolvedStageP

/-- The original commutator feeds both resolved arithmetic operands and its
real Boolean countdown reset. No shift assumption is needed in this static branch. -/
theorem fftBiplexEightResolvedStage_input_prefix
    (ins : Array FSDStream) (T : ℕ) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncDistPrefix P ins T x y rst) :
    FftBiplexEightResolvedTwiddlePrefix (fsdButterflyInputs P ins T) T
      (fsdPackedA P x y rst) (fsdPackedB P x y rst) (fsdSync P rst) := by
  have h := fsdTable_input_prefix P fftBiplexEightResolved_stage_table_domain ins T x y rst H
  refine ⟨h.aWidth,h.bWidth,h.sWidth,h.eWidth,h.aFit,h.bFit,h.sFit,h.eFit,
    h.aPresent,h.bPresent,h.sPresent,?_⟩
  intro s hs ha
  cases ha

def fftBiplexEightResolvedStageData (x y : ℕ → ℕ) (rst : ℕ → Bool) (t port : ℕ) : ℕ :=
  fftBiplexEightResolvedButterflyData (fsdPackedA P x y rst) (fsdPackedB P x y rst)
    (fsdSync P rst) t port

/-- Physical data output of the actual source commutator and resolved butterfly,
including every real RAM/address/multiplier/converter startup interval. -/
theorem fftBiplexEightResolvedStage_data
    (ins : Array FSDStream) (T t port : ℕ) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (ht : t≤T) (hp : port<2) (H : FftStageNSyncDistPrefix P ins T x y rst) :
    ((fftBiplexEightResolvedStage.run ins T)[port]?.bind (·[t]?)).getD none=
      some ⟨{w:=36},fftBiplexEightResolvedStageData x y rst t port⟩ := by
  rw [fftBiplexEightResolvedStage_data_sample ins T t port hp]
  exact fftBiplexEightResolvedButterfly_data (fsdButterflyInputs P ins T) T t port
    (fsdPackedA P x y rst) (fsdPackedB P x y rst) (fsdSync P rst) ht hp
    (fftBiplexEightResolvedStage_input_prefix ins T x y rst H)

/-- The actual physical fourth output is the source sync recurrence. -/
theorem fftBiplexEightResolvedStage_sync
    (ins : Array FSDStream) (T t : ℕ) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (ht : t≤T) (H : FftStageNSyncDistPrefix P ins T x y rst) :
    ((fftBiplexEightResolvedStage.run ins T)[3]?.bind (·[t]?)).getD none=
      some (syncTV (fsnSync P rst t)) := by
  rw [fftBiplexEightResolvedStage_sync_sample]
  exact fftBiplexEightResolvedButterfly_sync (fsdButterflyInputs P ins T) T t
    (fsdPackedA P x y rst) (fsdPackedB P x y rst) (fsdSync P rst) ht
    (fftBiplexEightResolvedStage_input_prefix ins T x y rst H)

/-- Both physical data fields fit their 36-bit output word even during startup. -/
theorem fftBiplexEightResolvedStageData_fitted (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (t port : ℕ) (hp : port<2) :
    fftBiplexEightResolvedStageData x y rst t port < 2^36 := by
  unfold fftBiplexEightResolvedStageData fftBiplexEightResolvedButterflyData
  interval_cases port <;> exact Casper.field_lt [36,36] _ _
end Casper.FFT
