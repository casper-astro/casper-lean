/- Per-cycle visits of the actual sync-delay residual scan. -/
import CasperLean.Blocks.SyncDelayRunTrace
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def sdrStageInput (ins : Array SDRStream) (T : ℕ) (t : ℕ) : Option TV :=
  (sdrInput ins T)[t]?.getD none

def sdrIntermediate (D : ℕ) (x : ℕ → Option TV) (T t : ℕ) : SDRTrace :=
  let z : Array (Option (Option TV)) := Array.replicate (T+1) none
  #[#[z],#[z],#[z],#[z],#[z],#[sdrPast T (t+1) (sdrCountTrace D x)],
    #[sdrPast T t (sdrLogicalTrace D x)],#[sdrPast T t (sdrMuxTrace D x)],
    #[sdrPast T (t+1) (sdrRelTrace D x)],#[sdrPast T (t+1) (sdrRel1Trace D x)],
    #[sdrPast T t (sdrMuxTrace D x)],#[z],#[z]]

/-- Values of the actual source input and constants at a present horizon cycle. -/
theorem sdrStart_sample (D : ℕ) (ins : Array SDRStream) (T t : ℕ) (ht : t≤T)
    (k : ℕ) (hk : k<5) :
    ((((sdrStart D ins T)[k]!).bind (·[0]?)).getD (Array.replicate (T+1) none)).getD t none =
      if k=0 then sdrStageInput ins T t else sdrConst D k := by
  interval_cases k <;>
    simp [sdrStart,sdrPrims,sdrStageInput,sdrInput,sdrConst,runBlockStreams,Prim.stateful,Prim.latency,
      show t<T+1 by omega]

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
theorem sdrPass_first_zero (D : ℕ) (ins : Array SDRStream) (T : ℕ) :
    sdrPass 13 (runPrim (syncDelayDrawing D)) (runDrivers (syncDelayDrawing D)) T
      (sdrStart D ins T) sdrActive 0 (sdrExpected D (sdrStageInput ins T) T 0) =
      (sdrIntermediate D (sdrStageInput ins T) T 0,true) := by
  simp [sdrPass,sdrVisit,sdr_prim,sdr_drivers,sdrPrims,sdrActive,sdrStart,sdrExpected,sdrIntermediate,
    sdrPast_zero,← sdrPast_setIf_zero,sdrHead_repeat,sdrCountTrace,sdrRelTrace,sdrRel1Trace,sdrRelation,
    sdrConst,sdrCounterPrim,Option.bind_assoc,Prim.arity,Prim.initNeeds,Prim.initState,Prim.outPorts,Prim.stateful,Prim.latency,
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
theorem sdrPass_first_succ (D : ℕ) (ins : Array SDRStream) (T u : ℕ) (hu : u+1≤T) :
    sdrPass 13 (runPrim (syncDelayDrawing D)) (runDrivers (syncDelayDrawing D)) T
      (sdrStart D ins T) sdrActive (u+1) (sdrExpected D (sdrStageInput ins T) T (u+1)) =
      (sdrIntermediate D (sdrStageInput ins T) T (u+1),true) := by
  have huT : u≤T := by omega
  unfold sdrIntermediate
  rw [← sdrPast_setIf T (u+1) (sdrCountTrace D (sdrStageInput ins T)) hu,
    ← sdrPast_setIf T (u+1) (sdrRelTrace D (sdrStageInput ins T)) hu,
    ← sdrPast_setIf T (u+1) (sdrRel1Trace D (sdrStageInput ins T)) hu]
  simp [sdrPass,sdrVisit,sdr_prim,sdr_drivers,sdrPrims,sdrActive,sdrStart,sdrExpected,
    sdrPast,sdrCountTrace,sdrRelTrace,sdrRel1Trace,sdrLogicalTrace,
    sdrFeedbackLogical,sdrRelation,sdrConst,sdrCounterPrim,sdrStageInput,sdrIndex_repeat,Option.bind_assoc,
    Prim.arity,Prim.outPorts,Prim.stateful,Prim.latency,pure,Id.run,bind,Bind.bind,
    runBlockStreams,List.range_succ,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    show u<T+1 by omega,show u+1<T+1 by omega,hu,huT]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
/-- Second feedback scan computes the logical control, mux and physical output. -/
theorem sdrPass_second (D : ℕ) (ins : Array SDRStream) (T t : ℕ) (ht : t≤T) :
    sdrPass 13 (runPrim (syncDelayDrawing D)) (runDrivers (syncDelayDrawing D)) T
      (sdrStart D ins T) sdrActive t (sdrIntermediate D (sdrStageInput ins T) T t) =
      (sdrExpected D (sdrStageInput ins T) T (t+1),true) := by
  unfold sdrExpected
  rw [← sdrPast_setIf T t (sdrLogicalTrace D (sdrStageInput ins T)) ht,
    ← sdrPast_setIf T t (sdrMuxTrace D (sdrStageInput ins T)) ht]
  simp [sdrPass,sdrVisit,sdr_prim,sdr_drivers,sdrPrims,sdrActive,sdrStart,sdrIntermediate,
    sdrPast,sdrLogicalTrace,sdrMuxTrace,sdrRelTrace,sdrRel1Trace,sdrFeedbackLogical,sdrRelation,sdrConst,
    sdrStageInput,sdrIndex_repeat,Option.bind_assoc,Prim.arity,Prim.outPorts,Prim.stateful,
    Prim.latency,pure,Id.run,bind,Bind.bind,runBlockStreams,List.range_succ,
    Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,show t<T+1 by omega,ht]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
/-- Third scan is inert once all six feedback values for this cycle are present. -/
theorem sdrPass_third (D : ℕ) (ins : Array SDRStream) (T t : ℕ) (ht : t≤T) :
    sdrPass 13 (runPrim (syncDelayDrawing D)) (runDrivers (syncDelayDrawing D)) T
      (sdrStart D ins T) sdrActive t (sdrExpected D (sdrStageInput ins T) T (t+1)) =
      (sdrExpected D (sdrStageInput ins T) T (t+1),false) := by
  simp [sdrPass,sdrVisit,sdrActive,sdrExpected,sdrPast,show t<T+1 by omega,
    pure,Id.run,bind,Bind.bind,List.range_succ,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]

/-- First scan holds for every present cycle, including initialization at zero. -/
theorem sdrPass_first (D : ℕ) (ins : Array SDRStream) (T t : ℕ) (ht : t≤T) :
    sdrPass 13 (runPrim (syncDelayDrawing D)) (runDrivers (syncDelayDrawing D)) T
      (sdrStart D ins T) sdrActive t (sdrExpected D (sdrStageInput ins T) T t) =
      (sdrIntermediate D (sdrStageInput ins T) T t,true) := by
  cases t with
  | zero => exact sdrPass_first_zero D ins T
  | succ u => exact sdrPass_first_succ D ins T u ht

end Casper.Blocks
