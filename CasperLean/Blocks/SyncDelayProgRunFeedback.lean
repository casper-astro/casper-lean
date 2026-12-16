/- The original feedback residual and its active five-node cycle. -/
import CasperLean.Blocks.SyncDelayProgRunStructure

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def sdpActive : Array Bool := #[false,false,false,false,true,true,true,true,true]

private theorem sdp_forIn_fixed {α β : Type} (xs : List α) (s : β)
    (f : α → β → Id (ForInStep β)) (hf : ∀ x∈xs, f x s=.yield s) :
    forIn xs s f = (pure s : Id β) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons,hf x (by simp)]
    exact ih (fun y hy => hf y (by simp [hy]))

/-- After the two forward scans, pruning retains exactly the feedback and its output. -/
theorem sdpPrune_start (D : ℕ) (ins : Array SDRStream) (T : ℕ) :
    sdrPrune 9 (runDrivers (syncDelayProgDrawing D)) (sdpStart D ins T) = sdpActive := by
  let st := sdpStart D ins T
  let drv := runDrivers (syncDelayProgDrawing D)
  have hzero : (List.range 9).toArray.map (fun i => (st[i]!).isNone)=sdpActive := by
    apply Array.ext
    · simp [sdpActive]
    · intro i hi hj
      have hi9 : i<9 := by simpa using hi
      interval_cases i <;> simp [st,sdpStart,sdpActive,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]
  let scan := fun R : Array Bool =>
    forIn (List.range 9) (R,false) fun (i : ℕ) (acc : Array Bool × Bool) =>
      if acc.1[i]! then
        if !((drv[i]!).all (fun d => match d with
          | some (s,_) => (st[s]!).isSome || acc.1[s]!
          | none => true)) then
          (pure (.yield (acc.1.set! i false,true)) : Id (ForInStep (Array Bool × Bool)))
        else pure (.yield acc)
      else pure (.yield acc)
  have hscan : scan sdpActive = (pure (sdpActive,false) : Id (Array Bool × Bool)) := by
    apply sdp_forIn_fixed
    intro i hi
    have hi9 : i<9 := List.mem_range.mp hi
    interval_cases i <;> simp [drv,st,sdpActive,sdpStart,sdp_drivers,pure]
  let step := fun (_ : ℕ) (R : Array Bool) => do
    let acc ← scan R
    if !acc.2 then (pure (.done acc.1) : Id (ForInStep (Array Bool))) else pure (.yield acc.1)
  have htrim : forIn (List.range 10) sdpActive step = (pure sdpActive : Id (Array Bool)) := by
    rw [List.range_succ_eq_map,List.forIn_cons]
    simp [step,hscan]
  change (forIn (List.range 10) ((List.range 9).toArray.map (fun i => (st[i]!).isNone)) step : Id (Array Bool)) = _
  rw [hzero,htrim]
  rfl

/-- Exact original residual replay, without an evaluator/runner assumption. -/
theorem sdpResidual_start (D : ℕ) (ins : Array SDRStream) (T : ℕ) :
    runResidual (syncDelayProgDrawing D) ins T (sdpStart D ins T) =
      .yield (sdrCommit 9 (runPrim (syncDelayProgDrawing D)) (runDrivers (syncDelayProgDrawing D)) T
        (sdpStart D ins T) sdpActive
        (sdrReplay 9 (runPrim (syncDelayProgDrawing D)) (runDrivers (syncDelayProgDrawing D)) T
          (sdpStart D ins T) sdpActive)) := by
  rw [sdrResidualFactor_eq]
  unfold sdrResidualFactor
  simp only [show (syncDelayProgDrawing D).blocks.toArray.size=9 by simp [sdp_length],sdpPrune_start]
  simp [sdpActive]

end Casper.Blocks
