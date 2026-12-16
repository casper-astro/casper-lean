/- Exact residual-pruning certificate for the in-place source scheduler. -/
import CasperLean.Blocks.ReorderRunInPlaceStart

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

private theorem rip_forIn_fixed {α β : Type} (xs : List α) (s : β)
    (f : α → β → Id (ForInStep β)) (hf : ∀ x∈xs, f x s=.yield s) :
    forIn xs s f=(pure s : Id β) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons,hf x (by simp)]
    exact ih (fun y hy => hf y (by simp [hy]))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
/-- A source-order scan leaves exactly the residual set active. -/
theorem reorderInPlace_active_initial (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (List.range (34+reorderInPlaceExtra bramMap)).toArray.map
      (fun i => ((reorderInPlaceStart map ml bl fl bramMap ins T)[i]!).isNone) =
        reorderInPlaceActive bramMap := by
  cases bramMap <;> simp [reorderInPlaceStart,reorderInPlaceExtra,reorderInPlaceActive,
    List.range_succ,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]

private theorem rip_cover (n : ℕ) (st : RunState) (r : Array Bool)
    (hzero : (List.range n).toArray.map (fun i => (st[i]!).isNone) = r)
    (s : ℕ) (hs : s<n) : ((st[s]!).isSome || r[s]!) = true := by
  have hr : s<r.size := by
    have h := congrArg Array.size hzero
    simp at h
    omega
  have h := congrArg (fun a : Array Bool => a[s]?) hzero
  simp [hs,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem hr] at h
  have hv : (st[s]!).isNone = r[s]! := by
    simpa [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hr] using h
  rw [←hv]
  cases st[s]! <;> rfl

/-- The source dependency closure retains every unresolved node, with neither
invented inputs nor a changed source ordering. -/
theorem reorderInPlace_prune_start (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    sdrPrune (34+reorderInPlaceExtra bramMap)
      (runDrivers (reorderSyncInPlaceRaw map ml bl fl bramMap))
      (reorderInPlaceStart map ml bl fl bramMap ins T) = reorderInPlaceActive bramMap := by
  let n := 34+reorderInPlaceExtra bramMap
  let st := reorderInPlaceStart map ml bl fl bramMap ins T
  let drv := runDrivers (reorderSyncInPlaceRaw map ml bl fl bramMap)
  let active := reorderInPlaceActive bramMap
  have hzero : (List.range n).toArray.map (fun i => (st[i]!).isNone)=active :=
    reorderInPlace_active_initial map ml bl fl bramMap ins T
  let scan := fun R : Array Bool =>
    forIn (List.range n) (R,false) fun (i : ℕ) (acc : Array Bool × Bool) =>
      if acc.1[i]! then
        if !((drv[i]!).all (fun d => match d with
          | some (s,_) => (st[s]!).isSome || acc.1[s]!
          | none => true)) then
          (pure (.yield (acc.1.set! i false,true)) : Id (ForInStep (Array Bool × Bool)))
        else pure (.yield acc)
      else pure (.yield acc)
  have hc (s : ℕ) (hs : s<n) : (st[s]!).isSome = true ∨ active[s]! = true := by
    simpa using rip_cover n st active hzero s hs
  have hd (i : ℕ) (hi : i<n) :
      (drv[i]!).all (fun d => match d with
        | some (s,_) => (st[s]!).isSome || active[s]!
        | none => true) = true := by
    cases hb : bramMap
    · have hi34 : i<34 := by simpa [n,reorderInPlaceExtra,hb] using hi
      interval_cases i <;> simp [drv,hb,reorderSyncInPlaceRaw_drivers,
        reorderInPlaceDrivers,reorderInPlaceExtra] <;>
        repeat' first
          | apply hc; simp [n,hb,reorderInPlaceExtra]
          | constructor
    · have hi36 : i<36 := by simpa [n,reorderInPlaceExtra,hb] using hi
      interval_cases i <;> simp [drv,hb,reorderSyncInPlaceRaw_drivers,
        reorderInPlaceDrivers,reorderInPlaceExtra] <;>
        repeat' first
          | apply hc; simp [n,hb,reorderInPlaceExtra]
          | constructor
  have hscan : scan active=(pure (active,false) : Id (Array Bool × Bool)) := by
    apply rip_forIn_fixed
    intro i hi
    have hin : i<n := List.mem_range.mp hi
    simp [hd i hin,pure]
  let step := fun (_ : ℕ) (R : Array Bool) => do
    let acc ← scan R
    if !acc.2 then (pure (.done acc.1) : Id (ForInStep (Array Bool)))
      else pure (.yield acc.1)
  have htrim : forIn (List.range (n+1)) active step=(pure active : Id (Array Bool)) := by
    rw [List.range_succ_eq_map,List.forIn_cons]
    simp [step,hscan]
  change (forIn (List.range (n+1))
    ((List.range n).toArray.map (fun i => (st[i]!).isNone)) step : Id (Array Bool))=_
  rw [hzero,htrim]
  rfl

/-- Residual execution is exactly the source pruning/replay/commit machinery. -/
theorem reorderInPlace_residual_start (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    runResidual (reorderSyncInPlaceRaw map ml bl fl bramMap) ins T
      (reorderInPlaceStart map ml bl fl bramMap ins T) =
      .yield (sdrCommit (34+reorderInPlaceExtra bramMap)
        (runPrim (reorderSyncInPlaceRaw map ml bl fl bramMap))
        (runDrivers (reorderSyncInPlaceRaw map ml bl fl bramMap)) T
        (reorderInPlaceStart map ml bl fl bramMap ins T) (reorderInPlaceActive bramMap)
        (sdrReplay (34+reorderInPlaceExtra bramMap)
          (runPrim (reorderSyncInPlaceRaw map ml bl fl bramMap))
          (runDrivers (reorderSyncInPlaceRaw map ml bl fl bramMap)) T
          (reorderInPlaceStart map ml bl fl bramMap ins T) (reorderInPlaceActive bramMap))) := by
  rw [sdrResidualFactor_eq]
  unfold sdrResidualFactor
  simp only [show (reorderSyncInPlaceRaw map ml bl fl bramMap).blocks.toArray.size =
      34+reorderInPlaceExtra bramMap by simp [reorderSyncInPlaceRaw_length],
    reorderInPlace_prune_start]
  cases bramMap <;> simp [reorderInPlaceActive]

end Casper.Blocks
