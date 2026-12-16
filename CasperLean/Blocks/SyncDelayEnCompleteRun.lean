/- Exact execution of the original cyclic sync_delay scheduler. -/
import CasperLean.Blocks.SyncDelayEnCompleteCycle

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def sdeComputed (T : ℕ) (f : ℕ → Option TV) : SDRStream :=
  (sdrPast T (T+1) f).map (·.getD none)

def sdeFinished (D : ℕ) (ins : Array SDRStream) (T : ℕ) : RunState :=
  let p := sdePrims D
  let x := sdeStageInput ins T
  #[some #[sdeInput ins T 0],some #[sdeInput ins T 1],
    some (runBlockStreams ins T ((p[2]?).getD (.inport 0)) []),
    some (runBlockStreams ins T ((p[3]?).getD (.inport 0)) []),
    some (runBlockStreams ins T ((p[4]?).getD (.inport 0)) []),
    some (runBlockStreams ins T ((p[5]?).getD (.inport 0)) []),
    some #[sdeComputed T (sdeCountTrace D x)],
    some #[sdeComputed T (sdeLogicalTrace D x)],
    some #[sdeComputed T (sdeAndTrace D x)],
    some #[sdeComputed T (sdeEnableTrace D x)],
    some #[sdeComputed T (sdeMuxTrace D x)],
    some #[sdeComputed T (sdeRelTrace D x)],
    some #[sdeComputed T (sdeRel1Trace D x)],
    some #[sdeComputed T (sdeMuxTrace D x)],
    some (runBlockStreams ins T ((p[14]?).getD (.inport 0)) []),
    some (runBlockStreams ins T ((p[15]?).getD (.inport 0)) []),
    some (runBlockStreams ins T ((p[16]?).getD (.inport 0)) [])]

theorem sdeCommit_expected (D : ℕ) (ins : Array SDRStream) (T : ℕ) :
    sdrCommit 17 (runPrim (SyncEn.syncDelayEnDrawing D)) (runDrivers (SyncEn.syncDelayEnDrawing D)) T
      (sdeStart D ins T) sdeActive (sdeExpected D (sdeStageInput ins T) T (T+1)) =
      sdeFinished D ins T := by
  simp [sdrCommit,sdeActive,sdeExpected,sdeStart,sdeFinished,sdeComputed,
    sde_prim,sdePrims,List.range_succ]

theorem sdeFinished_size (D : ℕ) (ins : Array SDRStream) (T : ℕ) :
    (sdeFinished D ins T).size=17 := by simp [sdeFinished]

theorem sdeFinished_complete (D : ℕ) (ins : Array SDRStream) (T : ℕ) :
    ∀ i<17, ((sdeFinished D ins T)[i]!).isSome=true := by
  intro i hi
  interval_cases i <;> simp [sdeFinished]

theorem sdeSchedule (D : ℕ) (ins : Array SDRStream) (T : ℕ) :
    runSchedule (SyncEn.syncDelayEnDrawing D) ins T = sdeFinished D ins T := by
  have hc : ∀ i<(SyncEn.syncDelayEnDrawing D).blocks.length,
      ((sdeFinished D ins T)[i]!).isSome=true := by simpa [sde_length] using sdeFinished_complete D ins T
  have hs : (sdeFinished D ins T).size=(SyncEn.syncDelayEnDrawing D).blocks.length := by simp [sdeFinished_size,sde_length]
  have hf := runScan_complete (SyncEn.syncDelayEnDrawing D) ins T (sdeFinished D ins T) hc
  have hr := runResidual_complete (SyncEn.syncDelayEnDrawing D) ins T (sdeFinished D ins T) hs hc
  have hres := sdeResidual_start D ins T
  rw [sdeReplay_trace,sdeCommit_expected] at hres
  have hlist : List.range 19 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] := by decide
  unfold runSchedule
  simp only [List.size_toArray,sde_length,hlist]
  simp [List.forIn_cons,sde_scan0,sde_scan1,hres,hf,hr,pure,bind,Id.run]

theorem sdeCollect (D T : ℕ) (st : RunState) :
    runCollect (SyncEn.syncDelayEnDrawing D) T st =
      #[((st[13]!).bind (·[0]?)).getD (Array.replicate (T+1) none)] := by
  simp [runCollect,SyncEn.syncDelayEnDrawing,List.range_succ,List.findIdx?_cons]

/-- The actual drawing's runner, for arbitrary optional samples and varying types. -/
theorem syncDelayEnCompleteDrawing_run (D : ℕ) (ins : Array SDRStream) (T : ℕ) :
    (SyncEn.syncDelayEnDrawing D).run ins T =
      #[sdeComputed T (sdeMuxTrace D (sdeStageInput ins T))] := by
  rw [run_eq_schedule,sdeSchedule,sdeCollect]
  simp [sdeFinished]

theorem sdeComputed_get (T t : ℕ) (f : ℕ → Option TV) (ht : t≤T) :
    ((sdeComputed T f)[t]?).getD none = f t := by
  simp [sdeComputed,sdrPast,show t<T+1 by omega,ht]

/-- Exact physical output at any in-range cycle, without input-presence assumptions. -/
theorem syncDelayEnComplete_sem_sample (D fuel T t : ℕ) (ins : Array SDRStream) (ht : t≤T) :
    ((Netlist.sem fuel (syncDelay "sync_delay_en" D) ins T)[0]?.bind (·[t]?)).getD none =
      sdeMuxTrace D (sdeStageInput ins T) t := by
  rw [SyncEn.syncDelayEn_eq]
  simp only [Netlist.sem]
  rw [syncDelayEnCompleteDrawing_run]
  simpa using sdeComputed_get T t (sdeMuxTrace D (sdeStageInput ins T)) ht

end Casper.Blocks
