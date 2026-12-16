/- Actual source-order execution of every supported edge detector mask. -/
import CasperLean.Blocks.EdgeDetectRunStreams
import CasperLean.Core.RunScheduleLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

private def edState (kind : EdgeKind) (high : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) : RunState :=
  #[some #[edgeDetectRunInput ins T],some #[edgeDetectRunDelay ins T],
    some #[edgeDetectRunInvert ins T],some #[edgeDetectRunStream kind high ins T],
    some #[edgeDetectRunStream kind high ins T]]

private theorem ed_scan (kind : EdgeKind) (high : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    runScan (edgeDetectRaw kind high) ins T (Array.replicate 5 none) =
      (edState kind high ins T,true) := by
  rw [runScan_eq_foldl]
  simp [edgeDetectRaw,runStep,runInputs,runPrim,runDrivers,Netlist.driver,
    Prim.arity,List.findIdx?_cons,List.range_succ,runBlockStreams,
    Prim.stateful,Prim.latency,edgeDetectRunInput,edgeDetectRunDelay,
    edgeDetectRunInvert,edgeDetectRunStream,edState,
    show (Array.replicate 5 none : RunState) = #[none,none,none,none,none] from rfl]

private theorem ed_schedule (kind : EdgeKind) (high : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    runSchedule (edgeDetectRaw kind high) ins T = edState kind high ins T := by
  let states := fun k => if k = 0 then Array.replicate 5 none else edState kind high ins T
  have h := runSchedule_of_scans (edgeDetectRaw kind high) ins T 1 states
    (by simp [edgeDetectRaw]) (by simp [states,edgeDetectRaw]) (by
      intro i hi
      have hi0 : i = 0 := by omega
      subst i
      simpa [states] using ed_scan kind high ins T)
    (by simp [states,edState,edgeDetectRaw]) (by
      intro i hi
      change i < 5 at hi
      interval_cases i <;> simp [states,edState])
  simpa [states] using h

/-- Full generated drawing execution for arbitrary optional and type-varying
input traces. The original scheduler fills the graph in one forward scan. -/
theorem edgeDetectRaw_run (kind : EdgeKind) (activeHigh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (edgeDetectRaw kind activeHigh).run ins T = #[edgeDetectRunStream kind activeHigh ins T] := by
  rw [run_eq_schedule,ed_schedule]
  simp [runCollect,edgeDetectRaw,edState,List.findIdx?_cons,List.range_succ]

/-- Actual library semantics of all six supported source mask selections. -/
theorem edgeDetect_sem (kind : EdgeKind) (activeHigh : Bool) (fuel : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.sem fuel (edgeDetect kind.mask (edgePolarity activeHigh)) ins T =
      #[edgeDetectRunStream kind activeHigh ins T] := by
  rw [edgeDetect_generate]
  exact edgeDetectRaw_run kind activeHigh ins T

end Casper.Blocks
