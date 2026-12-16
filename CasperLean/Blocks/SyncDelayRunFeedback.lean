/- The original feedback residual and its active six-node cycle. -/
import CasperLean.Blocks.SyncDelayRunEngine

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def sdrActive : Array Bool := #[false,false,false,false,false,true,true,true,true,true,true,false,false]

private theorem sdr_forIn_fixed {α β : Type} (xs : List α) (s : β)
    (f : α → β → Id (ForInStep β)) (hf : ∀ x∈xs, f x s=.yield s) :
    forIn xs s f = (pure s : Id β) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons,hf x (by simp)]
    exact ih (fun y hy => hf y (by simp [hy]))

/-- After the two forward scans, pruning retains exactly the feedback and its output. -/
theorem sdrPrune_start (D : ℕ) (ins : Array SDRStream) (T : ℕ) :
    sdrPrune 13 (runDrivers (syncDelayDrawing D)) (sdrStart D ins T) = sdrActive := by
  let st := sdrStart D ins T
  let drv := runDrivers (syncDelayDrawing D)
  have hzero : (List.range 13).toArray.map (fun i => (st[i]!).isNone)=sdrActive := by
    apply Array.ext
    · simp [sdrActive]
    · intro i hi hj
      have hi13 : i<13 := by simpa using hi
      interval_cases i <;> simp [st,sdrStart,sdrActive,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]
  let scan := fun R : Array Bool =>
    forIn (List.range 13) (R,false) fun (i : ℕ) (acc : Array Bool × Bool) =>
      if acc.1[i]! then
        if !((drv[i]!).all (fun d => match d with
          | some (s,_) => (st[s]!).isSome || acc.1[s]!
          | none => true)) then
          (pure (.yield (acc.1.set! i false,true)) : Id (ForInStep (Array Bool × Bool)))
        else pure (.yield acc)
      else pure (.yield acc)
  have hscan : scan sdrActive = (pure (sdrActive,false) : Id (Array Bool × Bool)) := by
    apply sdr_forIn_fixed
    intro i hi
    have hi13 : i<13 := List.mem_range.mp hi
    interval_cases i <;> simp [drv,st,sdrActive,sdrStart,sdr_drivers,pure]
  let step := fun (_ : ℕ) (R : Array Bool) => do
    let acc ← scan R
    if !acc.2 then (pure (.done acc.1) : Id (ForInStep (Array Bool))) else pure (.yield acc.1)
  have htrim : forIn (List.range 14) sdrActive step = (pure sdrActive : Id (Array Bool)) := by
    rw [List.range_succ_eq_map,List.forIn_cons]
    simp [step,hscan]
  change (forIn (List.range 14) ((List.range 13).toArray.map (fun i => (st[i]!).isNone)) step : Id (Array Bool)) = _
  rw [hzero,htrim]
  rfl

/-- Exact original residual replay, without an evaluator/runner assumption. -/
theorem sdrResidual_start (D : ℕ) (ins : Array SDRStream) (T : ℕ) :
    runResidual (syncDelayDrawing D) ins T (sdrStart D ins T) =
      .yield (sdrCommit 13 (runPrim (syncDelayDrawing D)) (runDrivers (syncDelayDrawing D)) T
        (sdrStart D ins T) sdrActive
        (sdrReplay 13 (runPrim (syncDelayDrawing D)) (runDrivers (syncDelayDrawing D)) T
          (sdrStart D ins T) sdrActive)) := by
  rw [sdrResidualFactor_eq]
  unfold sdrResidualFactor
  simp only [show (syncDelayDrawing D).blocks.toArray.size=13 by simp [sdr_length],sdrPrune_start]
  simp [sdrActive]

end Casper.Blocks
