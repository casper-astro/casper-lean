/- Per-cycle visits of the original enabled sync-delay feedback scan. -/
import CasperLean.Blocks.ReorderRunSyncEnTrace
import CasperLean.Blocks.SyncDelayRunPass

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Blocks.SyncEn

private theorem rsePast_set_zero (T : ℕ) (f : ℕ → Option TV) :
    (Array.replicate (T+1) none).set! 0 (some (f 0))=sdrPast T 1 f := by
  simpa only [sdrPast_zero] using sdrPast_set T 0 f (by omega)

private theorem rsePast_setIf_zero (T : ℕ) (f : ℕ → Option TV) :
    (Array.replicate (T+1) none).setIfInBounds 0 (some (f 0))=sdrPast T 1 f := by
  exact rsePast_set_zero T f

private theorem rseHead_repeat {α : Type} (n : ℕ) (v : α) (xs : List α) :
    (List.replicate n v ++ v::xs)[0]'(by simp)=v := by
  cases n <;> simp

private theorem rseIndex_repeat {α : Type} (n k : ℕ) (v : α) (hk : k≤n) :
    (List.replicate n v ++ [v])[k]'(by simp; omega)=v := by
  by_cases h : k<n
  · rw [List.getElem_append_left (by simpa using h),List.getElem_replicate]
  · have hk' : k=n := by omega
    subst k
    simp [List.getElem_append_right]

private theorem rsePast_setIf (T t : ℕ) (f : ℕ → Option TV) (ht : t≤T) :
    (sdrPast T t f).setIfInBounds t (some (f t))=sdrPast T (t+1) f := by
  exact sdrPast_set T t f ht

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem rsePass_first_zero (D : ℕ) (ins : Array SDRStream) (T : ℕ) :
    sdrPass 17 (runPrim (syncDelayEnDrawing D)) (runDrivers (syncDelayEnDrawing D)) T
      (rseStart D ins T) rseActive 0
      (rseExpected D (rseStageSync ins T) (rseStageEnable ins T) T 0)=
      (rseIntermediate D (rseStageSync ins T) (rseStageEnable ins T) T 0,true) := by
  simp [sdrPass,sdrVisit,rse_prim,rse_drivers,rsePrims,rseActive,rseStart,
    rseExpected,rseIntermediate,sdrPast_zero,← rsePast_setIf_zero,rseHead_repeat,
    rseCountTrace,rseRelTrace,rseRel1Trace,rseRelation,rseConst,rseCounterPrim,
    Option.bind_assoc,Prim.arity,Prim.initNeeds,Prim.initState,
    Prim.outPorts,Prim.stateful,Prim.latency,pure,Id.run,bind,Bind.bind,runBlockStreams,
    List.range_succ,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem rsePass_first_succ (D : ℕ) (ins : Array SDRStream) (T u : ℕ) (hu : u+1≤T) :
    sdrPass 17 (runPrim (syncDelayEnDrawing D)) (runDrivers (syncDelayEnDrawing D)) T
      (rseStart D ins T) rseActive (u+1)
      (rseExpected D (rseStageSync ins T) (rseStageEnable ins T) T (u+1))=
      (rseIntermediate D (rseStageSync ins T) (rseStageEnable ins T) T (u+1),true) := by
  have huT : u≤T := by omega
  unfold rseIntermediate
  rw [← rsePast_setIf T (u+1) (rseCountTrace D (rseStageSync ins T)
      (rseStageEnable ins T)) hu,
    ← rsePast_setIf T (u+1) (rseRelTrace D (rseStageSync ins T)
      (rseStageEnable ins T)) hu,
    ← rsePast_setIf T (u+1) (rseRel1Trace D (rseStageSync ins T)
      (rseStageEnable ins T)) hu]
  simp [sdrPass,sdrVisit,rse_prim,rse_drivers,rsePrims,rseActive,rseStart,
    rseExpected,sdrPast,rseCountTrace,rseRelTrace,rseRel1Trace,rseLogical2Trace,
    rseFeedbackLogical2,rseLogical1Trace,rseLogicalTrace,rseRelation,rseConst,
    rseCounterPrim,rseStageSync,rseStageEnable,rseIndex_repeat,Option.bind_assoc,
    Prim.arity,Prim.outPorts,Prim.stateful,Prim.latency,pure,Id.run,bind,Bind.bind,
    runBlockStreams,List.range_succ,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    show u<T+1 by omega,show u+1<T+1 by omega,hu,huT]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem rsePass_second (D : ℕ) (ins : Array SDRStream) (T t : ℕ) (ht : t≤T) :
    sdrPass 17 (runPrim (syncDelayEnDrawing D)) (runDrivers (syncDelayEnDrawing D)) T
      (rseStart D ins T) rseActive t
      (rseIntermediate D (rseStageSync ins T) (rseStageEnable ins T) T t)=
      (rseExpected D (rseStageSync ins T) (rseStageEnable ins T) T (t+1),true) := by
  unfold rseExpected
  rw [← rsePast_setIf T t (rseLogicalTrace D (rseStageSync ins T)
      (rseStageEnable ins T)) ht,
    ← rsePast_setIf T t (rseLogical1Trace D (rseStageSync ins T)
      (rseStageEnable ins T)) ht,
    ← rsePast_setIf T t (rseLogical2Trace D (rseStageSync ins T)
      (rseStageEnable ins T)) ht,
    ← rsePast_setIf T t (rseMuxTrace D (rseStageSync ins T)
      (rseStageEnable ins T)) ht]
  simp [sdrPass,sdrVisit,rse_prim,rse_drivers,rsePrims,rseActive,rseStart,
    rseIntermediate,sdrPast,rseLogicalTrace,rseLogical1Trace,rseLogical2Trace,
    rseMuxTrace,rseRelTrace,rseRel1Trace,rseRelation,rseConst,
    rseStageSync,rseStageEnable,rseIndex_repeat,Option.bind_assoc,
    Prim.arity,Prim.outPorts,Prim.stateful,Prim.latency,pure,Id.run,bind,Bind.bind,
    runBlockStreams,List.range_succ,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    show t<T+1 by omega,ht]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem rsePass_third (D : ℕ) (ins : Array SDRStream) (T t : ℕ) (ht : t≤T) :
    sdrPass 17 (runPrim (syncDelayEnDrawing D)) (runDrivers (syncDelayEnDrawing D)) T
      (rseStart D ins T) rseActive t
      (rseExpected D (rseStageSync ins T) (rseStageEnable ins T) T (t+1))=
      (rseExpected D (rseStageSync ins T) (rseStageEnable ins T) T (t+1),false) := by
  simp [sdrPass,sdrVisit,rseActive,rseExpected,sdrPast,show t<T+1 by omega,
    pure,Id.run,bind,Bind.bind,List.range_succ,
    Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]

theorem rsePass_first (D : ℕ) (ins : Array SDRStream) (T t : ℕ) (ht : t≤T) :
    sdrPass 17 (runPrim (syncDelayEnDrawing D)) (runDrivers (syncDelayEnDrawing D)) T
      (rseStart D ins T) rseActive t
      (rseExpected D (rseStageSync ins T) (rseStageEnable ins T) T t)=
      (rseIntermediate D (rseStageSync ins T) (rseStageEnable ins T) T t,true) := by
  cases t with
  | zero => exact rsePass_first_zero D ins T
  | succ u => exact rsePass_first_succ D ins T u ht

end Casper.Blocks
