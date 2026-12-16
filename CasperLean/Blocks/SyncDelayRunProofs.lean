/- Exact execution of the original cyclic sync_delay scheduler. -/
import CasperLean.Blocks.SyncDelayRunCycle

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def sdrComputed (T : ℕ) (f : ℕ → Option TV) : SDRStream :=
  (sdrPast T (T+1) f).map (·.getD none)

def sdrFinished (D : ℕ) (ins : Array SDRStream) (T : ℕ) : RunState :=
  let p := sdrPrims D
  let x := sdrStageInput ins T
  #[some #[sdrInput ins T],
    some (runBlockStreams ins T ((p[1]?).getD (.inport 0)) []),
    some (runBlockStreams ins T ((p[2]?).getD (.inport 0)) []),
    some (runBlockStreams ins T ((p[3]?).getD (.inport 0)) []),
    some (runBlockStreams ins T ((p[4]?).getD (.inport 0)) []),
    some #[sdrComputed T (sdrCountTrace D x)],
    some #[sdrComputed T (sdrLogicalTrace D x)],
    some #[sdrComputed T (sdrMuxTrace D x)],
    some #[sdrComputed T (sdrRelTrace D x)],
    some #[sdrComputed T (sdrRel1Trace D x)],
    some #[sdrComputed T (sdrMuxTrace D x)],
    some (runBlockStreams ins T ((p[11]?).getD (.inport 0)) []),
    some (runBlockStreams ins T ((p[12]?).getD (.inport 0)) [])]

theorem sdrCommit_expected (D : ℕ) (ins : Array SDRStream) (T : ℕ) :
    sdrCommit 13 (runPrim (syncDelayDrawing D)) (runDrivers (syncDelayDrawing D)) T
      (sdrStart D ins T) sdrActive (sdrExpected D (sdrStageInput ins T) T (T+1)) =
      sdrFinished D ins T := by
  simp [sdrCommit,sdrActive,sdrExpected,sdrStart,sdrFinished,sdrComputed,
    sdr_prim,sdrPrims,List.range_succ]

theorem sdrFinished_size (D : ℕ) (ins : Array SDRStream) (T : ℕ) :
    (sdrFinished D ins T).size=13 := by simp [sdrFinished]

theorem sdrFinished_complete (D : ℕ) (ins : Array SDRStream) (T : ℕ) :
    ∀ i<13, ((sdrFinished D ins T)[i]!).isSome=true := by
  intro i hi
  interval_cases i <;> simp [sdrFinished]

theorem sdrSchedule (D : ℕ) (ins : Array SDRStream) (T : ℕ) :
    runSchedule (syncDelayDrawing D) ins T = sdrFinished D ins T := by
  have hc : ∀ i<(syncDelayDrawing D).blocks.length,
      ((sdrFinished D ins T)[i]!).isSome=true := by simpa [sdr_length] using sdrFinished_complete D ins T
  have hs : (sdrFinished D ins T).size=(syncDelayDrawing D).blocks.length := by simp [sdrFinished_size,sdr_length]
  have hf := runScan_complete (syncDelayDrawing D) ins T (sdrFinished D ins T) hc
  have hr := runResidual_complete (syncDelayDrawing D) ins T (sdrFinished D ins T) hs hc
  have hres := sdrResidual_start D ins T
  rw [sdrReplay_trace,sdrCommit_expected] at hres
  have hlist : List.range 15 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] := by decide
  unfold runSchedule
  simp only [List.size_toArray,sdr_length,hlist]
  simp [List.forIn_cons,sdr_scan0,sdr_scan1,hres,hf,hr,pure,bind,Id.run]

theorem sdrCollect (D T : ℕ) (st : RunState) :
    runCollect (syncDelayDrawing D) T st =
      #[((st[10]!).bind (·[0]?)).getD (Array.replicate (T+1) none)] := by
  simp [runCollect,syncDelayDrawing,List.range_succ,List.findIdx?_cons]

/-- The actual drawing's runner, for arbitrary optional samples and varying types. -/
theorem syncDelayDrawing_run (D : ℕ) (ins : Array SDRStream) (T : ℕ) :
    (syncDelayDrawing D).run ins T =
      #[sdrComputed T (sdrMuxTrace D (sdrStageInput ins T))] := by
  rw [run_eq_schedule,sdrSchedule,sdrCollect]
  simp [sdrFinished]

theorem sdrComputed_get (T t : ℕ) (f : ℕ → Option TV) (ht : t≤T) :
    ((sdrComputed T f)[t]?).getD none = f t := by
  simp [sdrComputed,sdrPast,show t<T+1 by omega,ht]

/-- Exact physical output at any in-range cycle, without input-presence assumptions. -/
theorem syncDelay_sem_sample (D fuel T t : ℕ) (ins : Array SDRStream) (ht : t≤T) :
    ((Netlist.sem fuel (syncDelay "sync_delay" D) ins T)[0]?.bind (·[t]?)).getD none =
      sdrMuxTrace D (sdrStageInput ins T) t := by
  rw [syncDelay_eq]
  simp only [Netlist.sem]
  rw [syncDelayDrawing_run]
  simpa using sdrComputed_get T t (sdrMuxTrace D (sdrStageInput ins T)) ht

end Casper.Blocks
