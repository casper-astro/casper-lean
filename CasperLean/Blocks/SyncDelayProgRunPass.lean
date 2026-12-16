/- Per-cycle visits of the actual sync-delay residual scan. -/
import CasperLean.Blocks.SyncDelayProgRunTrace
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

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
theorem sdpPass_first_zero (D : ℕ) (ins : Array SDRStream) (T : ℕ) :
    sdrPass 9 (runPrim (syncDelayProgDrawing D)) (runDrivers (syncDelayProgDrawing D)) T
      (sdpStart D ins T) sdpActive 0 (sdpExpected D (sdpStageSync ins T) (sdpStageDelay ins T) T 0) =
      (sdpIntermediate D (sdpStageSync ins T) (sdpStageDelay ins T) T 0,true) := by
  simp [sdrPass,sdrVisit,sdp_prim,sdp_drivers,sdpPrims,sdpActive,sdpStart,sdpExpected,sdpIntermediate,
    sdrPast_zero,← sdrPast_setIf_zero,sdrHead_repeat,sdpCountTrace,sdpRelTrace,sdpRel1Trace,sdpRelation,
    sdpConst,sdpCounterPrim,Option.bind_assoc,Prim.arity,Prim.initNeeds,Prim.initState,Prim.outPorts,Prim.stateful,Prim.latency,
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
theorem sdpPass_first_succ (D : ℕ) (ins : Array SDRStream) (T u : ℕ) (hu : u+1≤T) :
    sdrPass 9 (runPrim (syncDelayProgDrawing D)) (runDrivers (syncDelayProgDrawing D)) T
      (sdpStart D ins T) sdpActive (u+1) (sdpExpected D (sdpStageSync ins T) (sdpStageDelay ins T) T (u+1)) =
      (sdpIntermediate D (sdpStageSync ins T) (sdpStageDelay ins T) T (u+1),true) := by
  unfold sdpIntermediate
  rw [← sdrPast_setIf T (u+1) (sdpCountTrace D (sdpStageSync ins T) (sdpStageDelay ins T)) hu,
    ← sdrPast_setIf T (u+1) (sdpRelTrace D (sdpStageSync ins T) (sdpStageDelay ins T)) hu,
    ← sdrPast_setIf T (u+1) (sdpRel1Trace D (sdpStageSync ins T) (sdpStageDelay ins T)) hu]
  simp [sdrPass,sdrVisit,sdp_prim,sdp_drivers,sdpPrims,sdpActive,sdpStart,sdpExpected,
    sdrPast,sdpCountTrace,sdpRelTrace,sdpRel1Trace,sdpLogicalTrace,
    sdpFeedbackLogical,sdpRelation,sdpConst,sdpCounterPrim,sdpStageSync,sdpStageDelay,sdrIndex_repeat,Option.bind_assoc,
    Prim.arity,Prim.outPorts,Prim.stateful,Prim.latency,pure,Id.run,bind,Bind.bind,
    runBlockStreams,List.range_succ,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    show u<T+1 by omega,show u+1<T+1 by omega,hu]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
/-- Second feedback scan computes the logical control for the next counter step. -/
theorem sdpPass_second (D : ℕ) (ins : Array SDRStream) (T t : ℕ) (ht : t≤T) :
    sdrPass 9 (runPrim (syncDelayProgDrawing D)) (runDrivers (syncDelayProgDrawing D)) T
      (sdpStart D ins T) sdpActive t (sdpIntermediate D (sdpStageSync ins T) (sdpStageDelay ins T) T t) =
      (sdpExpected D (sdpStageSync ins T) (sdpStageDelay ins T) T (t+1),true) := by
  unfold sdpExpected
  rw [← sdrPast_setIf T t (sdpLogicalTrace D (sdpStageSync ins T) (sdpStageDelay ins T)) ht]
  simp [sdrPass,sdrVisit,sdp_prim,sdp_drivers,sdpPrims,sdpActive,sdpStart,sdpIntermediate,
    sdrPast,sdpLogicalTrace,sdpRelTrace,sdpRel1Trace,sdpFeedbackLogical,sdpRelation,sdpConst,
    sdpStageSync,Option.bind_assoc,Prim.arity,Prim.outPorts,Prim.stateful,
    Prim.latency,pure,Id.run,bind,Bind.bind,runBlockStreams,List.range_succ,
    Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,show t<T+1 by omega]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
/-- Third scan is inert once all five feedback values for this cycle are present. -/
theorem sdpPass_third (D : ℕ) (ins : Array SDRStream) (T t : ℕ) (ht : t≤T) :
    sdrPass 9 (runPrim (syncDelayProgDrawing D)) (runDrivers (syncDelayProgDrawing D)) T
      (sdpStart D ins T) sdpActive t (sdpExpected D (sdpStageSync ins T) (sdpStageDelay ins T) T (t+1)) =
      (sdpExpected D (sdpStageSync ins T) (sdpStageDelay ins T) T (t+1),false) := by
  simp [sdrPass,sdrVisit,sdpActive,sdpExpected,sdrPast,show t<T+1 by omega,
    pure,Id.run,bind,Bind.bind,List.range_succ,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]

/-- First scan holds for every present cycle, including initialization at zero. -/
theorem sdpPass_first (D : ℕ) (ins : Array SDRStream) (T t : ℕ) (ht : t≤T) :
    sdrPass 9 (runPrim (syncDelayProgDrawing D)) (runDrivers (syncDelayProgDrawing D)) T
      (sdpStart D ins T) sdpActive t (sdpExpected D (sdpStageSync ins T) (sdpStageDelay ins T) T t) =
      (sdpIntermediate D (sdpStageSync ins T) (sdpStageDelay ins T) T t,true) := by
  cases t with
  | zero => exact sdpPass_first_zero D ins T
  | succ u => exact sdpPass_first_succ D ins T u ht

end Casper.Blocks
