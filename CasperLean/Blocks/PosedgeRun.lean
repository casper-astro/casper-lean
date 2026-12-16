/- Exact child composition through the actual optimized Netlist.run scheduler. -/
import CasperLean.Blocks.PosedgeRunStructure
import CasperLean.Core.RunScheduleLemmas
import CasperLean.Core.RunRegisteredCombLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def posedgeRunInput (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (runBlockStreams ins T (.inport 1) [])[0]?.getD (Array.replicate (T+1) none)

def posedgeRunDelay (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (runBlockStreams ins T (.delay 1 false) [posedgeRunInput ins T])[0]?.getD
    (Array.replicate (T+1) none)

def posedgeRunInvert (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (runBlockStreams ins T (.inverter 0) [posedgeRunDelay ins T])[0]?.getD
    (Array.replicate (T+1) none)

def posedgeRunStream (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (runBlockStreams ins T (.logical .and 2 0)
    [posedgeRunInvert ins T, posedgeRunInput ins T])[0]?.getD
      (Array.replicate (T+1) none)

private def posedgeState (ins : Array (Array (Option TV))) (T : ℕ) : RunState :=
  #[some #[posedgeRunInput ins T], some #[posedgeRunDelay ins T],
    some #[posedgeRunInvert ins T], some #[posedgeRunStream ins T],
    some #[posedgeRunStream ins T]]

private theorem posedge_scan (ins : Array (Array (Option TV))) (T : ℕ) :
    runScan posedge ins T (Array.replicate 5 none) = (posedgeState ins T, true) := by
  rw [runScan_eq_foldl]
  simp [posedge,runStep,runInputs,runPrim,runDrivers,Netlist.driver,
    Prim.arity,List.findIdx?_cons,List.range_succ,runBlockStreams,
    Prim.stateful,Prim.latency,posedgeRunInput,posedgeRunDelay,
    posedgeRunInvert,posedgeRunStream,posedgeState,
    show (Array.replicate 5 none : RunState) = #[none,none,none,none,none] from rfl]

private theorem posedge_schedule (ins : Array (Array (Option TV))) (T : ℕ) :
    runSchedule posedge ins T = posedgeState ins T := by
  let states := fun k => if k = 0 then Array.replicate 5 none else posedgeState ins T
  have h := runSchedule_of_scans posedge ins T 1 states
    (by simp [posedge]) (by simp [states,posedge]) (by
      intro i hi
      have hi0 : i = 0 := by omega
      subst i
      simpa [states] using posedge_scan ins T)
    (by simp [states,posedgeState,posedge]) (by
      intro i hi
      change i < 5 at hi
      interval_cases i <;> simp [states,posedgeState])
  simpa [states] using h

/-- The actual source-order runner computes every child in one scan. No child
correctness hypothesis or reference-evaluator substitution occurs. -/
theorem posedge_run (ins : Array (Array (Option TV))) (T : ℕ) :
    posedge.run ins T = #[posedgeRunStream ins T] := by
  rw [run_eq_schedule,posedge_schedule]
  simp [runCollect,posedge,posedgeState,List.findIdx?_cons,List.range_succ]

theorem posedgeRunInput_sample (ins : Array (Array (Option TV))) (T t : ℕ)
    (ht : t ≤ T) :
    (posedgeRunInput ins T)[t]?.getD none = (ins[0]?.bind (·[t]?)).getD none := by
  simp [posedgeRunInput,runBlockStreams,show t<T+1 by omega]

/-- Complete delay-state observation, for arbitrary optional, type-varying
inputs and every finite horizon. -/
theorem posedge_memory_complete (ins : Array (Array (Option TV))) (T t : ℕ)
    (ht : t ≤ T) :
    (posedgeRunDelay ins T)[t]?.getD none =
      PosedgeMemory (fun u => (ins[0]?.bind (·[u]?)).getD none) t := by
  have hi := posedgeRunInput_sample ins T t ht
  have hp := posedgeRunInput_sample ins T (t-1) (by omega)
  by_cases hz : t = 0
  · subst t
    simp [posedgeRunDelay,runBlockStreams,hi,PosedgeMemory]
  · have hl : 1 ≤ t := by omega
    simp [posedgeRunDelay,runBlockStreams,show t<T+1 by omega,hi,hp,PosedgeMemory,hz,hl]

end Casper.Blocks
