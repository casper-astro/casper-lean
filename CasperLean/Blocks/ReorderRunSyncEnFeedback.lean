/- The real enabled sync-delay feedback residual survives pruning. -/
import CasperLean.Blocks.ReorderRunSyncEnStructure

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Blocks.SyncEn

def rseActive : Array Bool :=
  #[false,false,false,false,false,false,true,true,true,true,true,true,true,true,
    false,false,false]

private theorem rse_forIn_fixed {α β : Type} (xs : List α) (s : β)
    (f : α → β → Id (ForInStep β)) (hf : ∀ x∈xs, f x s=.yield s) :
    forIn xs s f=(pure s : Id β) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons,hf x (by simp)]
    exact ih (fun y hy => hf y (by simp [hy]))

theorem rsePrune_start (D : ℕ) (ins : Array SDRStream) (T : ℕ) :
    sdrPrune 17 (runDrivers (syncDelayEnDrawing D)) (rseStart D ins T)=rseActive := by
  let st := rseStart D ins T
  let drv := runDrivers (syncDelayEnDrawing D)
  have hzero : (List.range 17).toArray.map (fun i => (st[i]!).isNone)=rseActive := by
    apply Array.ext
    · simp [rseActive]
    · intro i hi hj
      have hi17 : i<17 := by simpa using hi
      interval_cases i <;> simp [st,rseStart,rseActive,
        Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]
  let scan := fun R : Array Bool =>
    forIn (List.range 17) (R,false) fun (i : ℕ) (acc : Array Bool × Bool) =>
      if acc.1[i]! then
        if !((drv[i]!).all (fun d => match d with
          | some (s,_) => (st[s]!).isSome || acc.1[s]!
          | none => true)) then
          (pure (.yield (acc.1.set! i false,true)) : Id (ForInStep (Array Bool × Bool)))
        else pure (.yield acc)
      else pure (.yield acc)
  have hscan : scan rseActive=(pure (rseActive,false) : Id (Array Bool × Bool)) := by
    apply rse_forIn_fixed
    intro i hi
    have hi17 : i<17 := List.mem_range.mp hi
    interval_cases i <;> simp [drv,st,rseActive,rseStart,rse_drivers,pure]
  let step := fun (_ : ℕ) (R : Array Bool) => do
    let acc ← scan R
    if !acc.2 then (pure (.done acc.1) : Id (ForInStep (Array Bool)))
      else pure (.yield acc.1)
  have htrim : forIn (List.range 18) rseActive step=(pure rseActive : Id (Array Bool)) := by
    rw [List.range_succ_eq_map,List.forIn_cons]
    simp [step,hscan]
  change (forIn (List.range 18)
    ((List.range 17).toArray.map (fun i => (st[i]!).isNone)) step : Id (Array Bool))=_
  rw [hzero,htrim]
  rfl

theorem rseResidual_start (D : ℕ) (ins : Array SDRStream) (T : ℕ) :
    runResidual (syncDelayEnDrawing D) ins T (rseStart D ins T)=
      .yield (sdrCommit 17 (runPrim (syncDelayEnDrawing D))
        (runDrivers (syncDelayEnDrawing D)) T (rseStart D ins T) rseActive
        (sdrReplay 17 (runPrim (syncDelayEnDrawing D))
          (runDrivers (syncDelayEnDrawing D)) T (rseStart D ins T) rseActive)) := by
  rw [sdrResidualFactor_eq]
  unfold sdrResidualFactor
  simp only [show (syncDelayEnDrawing D).blocks.toArray.size=17 by simp [rse_length],
    rsePrune_start]
  simp [rseActive]

end Casper.Blocks
