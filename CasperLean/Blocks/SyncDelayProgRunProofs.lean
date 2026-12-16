/- Actual original scheduler and physical stream for sync_delay_prog. -/
import CasperLean.Blocks.SyncDelayProgRunCycle
import CasperLean.Blocks.SyncDelayProgRunCommit

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- The original ordinary scans enter the exact residual replay, then finish
with every block computed. No evaluator-to-runner assumption is used. -/
theorem sdpSchedule (w : ℕ) (ins : Array SDRStream) (T : ℕ) :
    runSchedule (syncDelayProgDrawing w) ins T = sdpFinished w ins T := by
  have hc : ∀ i<(syncDelayProgDrawing w).blocks.length,
      ((sdpFinished w ins T)[i]!).isSome=true := by
    simpa [sdp_length] using sdpFinished_complete w ins T
  have hs : (sdpFinished w ins T).size=(syncDelayProgDrawing w).blocks.length := by
    simp [sdpFinished_size,sdp_length]
  have hf := runScan_complete (syncDelayProgDrawing w) ins T (sdpFinished w ins T) hc
  have hr := runResidual_complete (syncDelayProgDrawing w) ins T (sdpFinished w ins T) hs hc
  have hres := sdpResidual_start w ins T
  rw [sdpReplay_trace,sdpCommit_expected] at hres
  have hlist : List.range 11 = [0,1,2,3,4,5,6,7,8,9,10] := by decide
  unfold runSchedule
  simp only [List.size_toArray,sdp_length,hlist]
  simp [List.forIn_cons,sdp_scan0,sdp_scan1,hres,hf,hr,pure,bind,Id.run]

/-- Exact raw output for arbitrary optional, type-varying input streams and
all programmed counter widths, including width zero. -/
theorem syncDelayProgDrawing_run (w : ℕ) (ins : Array SDRStream) (T : ℕ) :
    (syncDelayProgDrawing w).run ins T =
      #[sdrComputed T (sdpRelTrace w (sdpStageSync ins T) (sdpStageDelay ins T))] := by
  rw [run_eq_schedule,sdpSchedule,sdpCollect]
  simp [sdpFinished]

/-- Full stream semantics of the actual source initializer. -/
theorem syncDelayProg_sem (w fuel : ℕ) (ins : Array SDRStream) (T : ℕ) :
    Netlist.sem fuel (syncDelay "sync_delay_prog" w) ins T =
      #[sdrComputed T (sdpRelTrace w (sdpStageSync ins T) (sdpStageDelay ins T))] := by
  rw [syncDelayProg_eq]
  exact syncDelayProgDrawing_run w ins T

/-- The actual source runner's sample, retaining reload, optional-control
poisoning, and the source's lack of a zero-program bypass. -/
theorem syncDelayProg_sem_sample (w fuel T t : ℕ) (ins : Array SDRStream) (ht : t≤T) :
    ((Netlist.sem fuel (syncDelay "sync_delay_prog" w) ins T)[0]?.bind (·[t]?)).getD none =
      sdpRelTrace w (sdpStageSync ins T) (sdpStageDelay ins T) t := by
  rw [syncDelayProg_sem]
  simpa using sdrComputed_get T t (sdpRelTrace w (sdpStageSync ins T) (sdpStageDelay ins T)) ht

end Casper.Blocks
