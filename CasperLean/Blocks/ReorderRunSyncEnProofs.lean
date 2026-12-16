/- Exact execution of the original cyclic enabled sync-delay scheduler. -/
import CasperLean.Blocks.ReorderRunSyncEnCycle

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Blocks.SyncEn

def rseComputed (T : ℕ) (f : ℕ → Option TV) : SDRStream :=
  (sdrPast T (T+1) f).map (·.getD none)

def rseFinished (D : ℕ) (ins : Array SDRStream) (T : ℕ) : RunState :=
  let p := rsePrims D
  let x := rseStageSync ins T
  let e := rseStageEnable ins T
  #[some #[rseInput ins T 0],
    some #[rseInput ins T 1],
    some (runBlockStreams ins T ((p[2]?).getD (.inport 0)) []),
    some (runBlockStreams ins T ((p[3]?).getD (.inport 0)) []),
    some (runBlockStreams ins T ((p[4]?).getD (.inport 0)) []),
    some (runBlockStreams ins T ((p[5]?).getD (.inport 0)) []),
    some #[rseComputed T (rseCountTrace D x e)],
    some #[rseComputed T (rseLogicalTrace D x e)],
    some #[rseComputed T (rseLogical1Trace D x e)],
    some #[rseComputed T (rseLogical2Trace D x e)],
    some #[rseComputed T (rseMuxTrace D x e)],
    some #[rseComputed T (rseRelTrace D x e)],
    some #[rseComputed T (rseRel1Trace D x e)],
    some #[rseComputed T (rseMuxTrace D x e)],
    some (runBlockStreams ins T ((p[14]?).getD (.inport 0)) []),
    some (runBlockStreams ins T ((p[15]?).getD (.inport 0)) []),
    some (runBlockStreams ins T ((p[16]?).getD (.inport 0)) [])]

theorem rseCommit_expected (D : ℕ) (ins : Array SDRStream) (T : ℕ) :
    sdrCommit 17 (runPrim (syncDelayEnDrawing D)) (runDrivers (syncDelayEnDrawing D)) T
      (rseStart D ins T) rseActive (rseExpected D (rseStageSync ins T) (rseStageEnable ins T) T (T+1)) =
      rseFinished D ins T := by
  simp [sdrCommit,rseActive,rseExpected,rseStart,rseFinished,rseComputed,
    rse_prim,rsePrims,List.range_succ]

theorem rseFinished_size (D : ℕ) (ins : Array SDRStream) (T : ℕ) :
    (rseFinished D ins T).size=17 := by simp [rseFinished]

theorem rseFinished_complete (D : ℕ) (ins : Array SDRStream) (T : ℕ) :
    ∀ i<17, ((rseFinished D ins T)[i]!).isSome=true := by
  intro i hi
  interval_cases i <;> simp [rseFinished]

theorem rseSchedule (D : ℕ) (ins : Array SDRStream) (T : ℕ) :
    runSchedule (syncDelayEnDrawing D) ins T = rseFinished D ins T := by
  have hc : ∀ i<(syncDelayEnDrawing D).blocks.length,
      ((rseFinished D ins T)[i]!).isSome=true := by simpa [rse_length] using rseFinished_complete D ins T
  have hs : (rseFinished D ins T).size=(syncDelayEnDrawing D).blocks.length := by simp [rseFinished_size,rse_length]
  have hf := runScan_complete (syncDelayEnDrawing D) ins T (rseFinished D ins T) hc
  have hr := runResidual_complete (syncDelayEnDrawing D) ins T (rseFinished D ins T) hs hc
  have hres := rseResidual_start D ins T
  rw [rseReplay_trace,rseCommit_expected] at hres
  have hlist : List.range 19 =
      [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] := by decide
  unfold runSchedule
  simp only [List.size_toArray,rse_length,hlist]
  simp [List.forIn_cons,rse_scan0,rse_scan1,hres,hf,hr,pure,bind,Id.run]

theorem rseCollect (D T : ℕ) (st : RunState) :
    runCollect (syncDelayEnDrawing D) T st =
      #[((st[13]!).bind (·[0]?)).getD (Array.replicate (T+1) none)] := by
  simp [runCollect,syncDelayEnDrawing,List.range_succ,List.findIdx?_cons]

/-- The actual drawing's runner, for arbitrary optional samples and varying types. -/
theorem syncDelayEnDrawing_run (D : ℕ) (ins : Array SDRStream) (T : ℕ) :
    (syncDelayEnDrawing D).run ins T =
      #[rseComputed T (rseMuxTrace D (rseStageSync ins T) (rseStageEnable ins T))] := by
  rw [run_eq_schedule,rseSchedule,rseCollect]
  simp [rseFinished]

theorem rseComputed_get (T t : ℕ) (f : ℕ → Option TV) (ht : t≤T) :
    ((rseComputed T f)[t]?).getD none = f t := by
  simp [rseComputed,sdrPast,show t<T+1 by omega,ht]

/-- Exact physical output at any in-range cycle, without input-presence assumptions. -/
theorem syncDelayEn_sem_sample (D fuel T t : ℕ) (ins : Array SDRStream) (ht : t≤T) :
    ((Netlist.sem fuel (syncDelay "sync_delay_en" D) ins T)[0]?.bind (·[t]?)).getD none =
      rseMuxTrace D (rseStageSync ins T) (rseStageEnable ins T) t := by
  rw [syncDelayEn_eq]
  simp only [Netlist.sem]
  rw [syncDelayEnDrawing_run]
  simpa using rseComputed_get T t (rseMuxTrace D (rseStageSync ins T) (rseStageEnable ins T)) ht

end Casper.Blocks
