/- Per-cycle visits of the actual sync-delay residual scan. -/
import CasperLean.Blocks.SyncDelayEnCompleteTrace
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def sdeStageInput (ins : Array SDRStream) (T : ℕ) (t : ℕ) : Option TV × Option TV :=
  ((sdeInput ins T 0)[t]?.getD none,(sdeInput ins T 1)[t]?.getD none)

def sdeIntermediate (D : ℕ) (x : ℕ → Option TV × Option TV) (T t : ℕ) : SDRTrace :=
  let z : Array (Option (Option TV)) := Array.replicate (T+1) none
  #[#[z],#[z],#[z],#[z],#[z],#[z],#[sdrPast T (t+1) (sdeCountTrace D x)],
    #[sdrPast T t (sdeLogicalTrace D x)],#[sdrPast T t (sdeAndTrace D x)],
    #[sdrPast T t (sdeEnableTrace D x)],#[sdrPast T t (sdeMuxTrace D x)],
    #[sdrPast T (t+1) (sdeRelTrace D x)],#[sdrPast T (t+1) (sdeRel1Trace D x)],
    #[sdrPast T t (sdeMuxTrace D x)],#[z],#[z],#[z]]

private theorem sdrPast_set_zero (T : ℕ) (f : ℕ → Option TV) :
    (Array.replicate (T+1) none).set! 0 (some (f 0)) = sdrPast T 1 f := by
  simpa only [sdrPast_zero] using sdrPast_set T 0 f (by omega)

private theorem sdrPast_setIf_zero (T : ℕ) (f : ℕ → Option TV) :
    (Array.replicate (T+1) none).setIfInBounds 0 (some (f 0)) = sdrPast T 1 f := by
  exact sdrPast_set_zero T f

private theorem sdrHead_repeat {α : Type} (n : ℕ) (v : α) (xs : List α) :
    (List.replicate n v ++ v::xs)[0]'(by simp) = v := by
  cases n <;> simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
/-- First feedback scan at cycle zero. -/
theorem sdePass_first_zero (D : ℕ) (ins : Array SDRStream) (T : ℕ) :
    sdrPass 17 (runPrim (SyncEn.syncDelayEnDrawing D)) (runDrivers (SyncEn.syncDelayEnDrawing D)) T
      (sdeStart D ins T) sdeActive 0 (sdeExpected D (sdeStageInput ins T) T 0) =
      (sdeIntermediate D (sdeStageInput ins T) T 0,true) := by
  simp [sdrPass,sdrVisit,sde_prim,sde_drivers,sdePrims,sdeActive,sdeStart,sdeExpected,sdeIntermediate,
    sdrPast_zero,← sdrPast_setIf_zero,sdrHead_repeat,sdeCountTrace,sdeAndTrace,sdeEnableTrace,sdeAndLogical,sdeEnableLogical,sdeRelTrace,sdeRel1Trace,sdeRelation,
    sdeConst,sdeCounterPrim,Option.bind_assoc,Prim.arity,Prim.initNeeds,Prim.initState,Prim.outPorts,Prim.stateful,Prim.latency,
    pure,Id.run,bind,Bind.bind,runBlockStreams,
    List.range_succ,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]

private theorem sdrIndex_repeat {α : Type} (n k : ℕ) (v : α) (hk : k≤n) :
    (List.replicate n v ++ [v])[k]'(by simp; omega) = v := by
  by_cases h : k<n
  · rw [List.getElem_append_left (by simpa using h),List.getElem_replicate]
  · have hk' : k=n := by omega
    subst k
    simp [List.getElem_append_right]

private theorem sdrPast_setIf (T t : ℕ) (f : ℕ → Option TV) (ht : t≤T) :
    (sdrPast T t f).setIfInBounds t (some (f t)) = sdrPast T (t+1) f := by
  exact sdrPast_set T t f ht

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
/-- First feedback scan on a successor cycle. -/
theorem sdePass_first_succ (D : ℕ) (ins : Array SDRStream) (T u : ℕ) (hu : u+1≤T) :
    sdrPass 17 (runPrim (SyncEn.syncDelayEnDrawing D)) (runDrivers (SyncEn.syncDelayEnDrawing D)) T
      (sdeStart D ins T) sdeActive (u+1) (sdeExpected D (sdeStageInput ins T) T (u+1)) =
      (sdeIntermediate D (sdeStageInput ins T) T (u+1),true) := by
  have huT : u≤T := by omega
  unfold sdeIntermediate
  rw [← sdrPast_setIf T (u+1) (sdeCountTrace D (sdeStageInput ins T)) hu,
    ← sdrPast_setIf T (u+1) (sdeRelTrace D (sdeStageInput ins T)) hu,
    ← sdrPast_setIf T (u+1) (sdeRel1Trace D (sdeStageInput ins T)) hu]
  simp [sdrPass,sdrVisit,sde_prim,sde_drivers,sdePrims,sdeActive,sdeStart,sdeExpected,
    sdrPast,sdeCountTrace,sdeAndTrace,sdeEnableTrace,sdeAndLogical,sdeEnableLogical,sdeRelTrace,sdeRel1Trace,sdeLogicalTrace,
    sdeFeedbackLogical,sdeAndLogical,sdeEnableLogical,sdeAndTrace,sdeEnableTrace,sdeRelation,sdeConst,sdeCounterPrim,sdeStageInput,sdrIndex_repeat,Option.bind_assoc,
    Prim.arity,Prim.outPorts,Prim.stateful,Prim.latency,pure,Id.run,bind,Bind.bind,
    runBlockStreams,List.range_succ,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    show u<T+1 by omega,show u+1<T+1 by omega,hu,huT]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
/-- Second feedback scan computes the logical control, mux and physical output. -/
theorem sdePass_second (D : ℕ) (ins : Array SDRStream) (T t : ℕ) (ht : t≤T) :
    sdrPass 17 (runPrim (SyncEn.syncDelayEnDrawing D)) (runDrivers (SyncEn.syncDelayEnDrawing D)) T
      (sdeStart D ins T) sdeActive t (sdeIntermediate D (sdeStageInput ins T) T t) =
      (sdeExpected D (sdeStageInput ins T) T (t+1),true) := by
  unfold sdeExpected
  rw [← sdrPast_setIf T t (sdeLogicalTrace D (sdeStageInput ins T)) ht,
    ← sdrPast_setIf T t (sdeAndTrace D (sdeStageInput ins T)) ht,
    ← sdrPast_setIf T t (sdeEnableTrace D (sdeStageInput ins T)) ht,
    ← sdrPast_setIf T t (sdeMuxTrace D (sdeStageInput ins T)) ht]
  simp [sdrPass,sdrVisit,sde_prim,sde_drivers,sdePrims,sdeActive,sdeStart,sdeIntermediate,
    sdrPast,sdeLogicalTrace,sdeMuxTrace,sdeRelTrace,sdeRel1Trace,sdeFeedbackLogical,sdeAndLogical,sdeEnableLogical,sdeAndTrace,sdeEnableTrace,sdeRelation,sdeConst,
    sdeStageInput,sdrIndex_repeat,Option.bind_assoc,Prim.arity,Prim.outPorts,Prim.stateful,
    Prim.latency,pure,Id.run,bind,Bind.bind,runBlockStreams,List.range_succ,
    Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,show t<T+1 by omega,ht]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
/-- Third scan is inert once all six feedback values for this cycle are present. -/
theorem sdePass_third (D : ℕ) (ins : Array SDRStream) (T t : ℕ) (ht : t≤T) :
    sdrPass 17 (runPrim (SyncEn.syncDelayEnDrawing D)) (runDrivers (SyncEn.syncDelayEnDrawing D)) T
      (sdeStart D ins T) sdeActive t (sdeExpected D (sdeStageInput ins T) T (t+1)) =
      (sdeExpected D (sdeStageInput ins T) T (t+1),false) := by
  simp [sdrPass,sdrVisit,sdeActive,sdeExpected,sdrPast,show t<T+1 by omega,
    pure,Id.run,bind,Bind.bind,List.range_succ,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]

/-- First scan holds for every present cycle, including initialization at zero. -/
theorem sdePass_first (D : ℕ) (ins : Array SDRStream) (T t : ℕ) (ht : t≤T) :
    sdrPass 17 (runPrim (SyncEn.syncDelayEnDrawing D)) (runDrivers (SyncEn.syncDelayEnDrawing D)) T
      (sdeStart D ins T) sdeActive t (sdeExpected D (sdeStageInput ins T) T t) =
      (sdeIntermediate D (sdeStageInput ins T) T t,true) := by
  cases t with
  | zero => exact sdePass_first_zero D ins T
  | succ u => exact sdePass_first_succ D ins T u ht

end Casper.Blocks
