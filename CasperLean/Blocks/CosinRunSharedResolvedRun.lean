/- The actual two-scan scheduler for the resolved shared-cosine drawing. -/
import CasperLean.Blocks.CosinRunSharedResolvedStreams
import CasperLean.Blocks.CosinRunSharedCore

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Convert

variable (p : CosinP) (dist : Bool) (words : Array ℕ)

private theorem crs_mapM_some {α β : Type} (xs : List α) (f : α → Option β) (g : α → β)
    (h : ∀ x ∈ xs, f x = some (g x)) : xs.mapM f = some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [h x (by simp),ih (fun y hy => h y (by simp [hy]))]

private theorem crs_mapM_congr_mem {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ a ∈ xs, f a = g a) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.mapM_cons,List.mapM_cons,h a (by simp),
      ih (fun x hx => h x (by simp [hx]))]

private theorem crs_mapM_none {α β : Type} (xs : List α) (f : α → Option β)
    (x : α) (hx : x ∈ xs) (hf : f x = none) : xs.mapM f = none := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [hf]
    · simp [ih hx]

private theorem crs_range_get (xs : List (CS × ℕ)) :
    (List.range xs.length).map (fun j => xs.getD j (.theta,1)) = xs := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp [List.getD,List.getElem?_eq_getElem hj']

theorem cosinRunSharedResolvedRaw_inputs (T : ℕ) (st : RunState) (key : CS)
    (hk : key ∈ cosinRunSharedNodes dist) :
    runInputs (cosinRunSharedResolvedRaw p dist words) T st
      (cosinRunSharedIndex dist key) =
      (cosinRunSharedDeps dist key).mapM (fun v =>
        (st[cosinRunSharedIndex dist v.1]!).map
          fun o => cosinRunAt o T (v.2-1)) := by
  unfold runInputs
  rw [cosinRunSharedResolvedRaw_runPrim p dist words key hk,
    ← cosinRunSharedResolvedDeps_length p dist words key hk]
  conv_rhs => rw [← crs_range_get (cosinRunSharedDeps dist key)]
  simp only [List.mapM_map]
  apply crs_mapM_congr_mem
  intro j hj
  have hj' : j<(cosinRunSharedDeps dist key).length := by
    simpa using List.mem_range.mp hj
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    cosinRunSharedResolvedRaw_runDrivers p dist words key hk,List.getD,
    List.getElem?_eq_getElem hj',cosinRunAt]

def cosinRunSharedResolvedTable (ins : Array (Array (Option TV))) (T : ℕ) : CORTable :=
  (cosinRunSharedNodes dist).toArray.map
    (cosinRunSharedResolvedValue p dist words ins T)

@[simp] theorem cosinRunSharedResolvedTable_size
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (cosinRunSharedResolvedTable p dist words ins T).size =
      20+(if dist then 0 else 2) := by
  simp [cosinRunSharedResolvedTable]

theorem cosinRunSharedResolvedTable_get (ins : Array (Array (Option TV))) (T : ℕ)
    (key : CS) (hk : key ∈ cosinRunSharedNodes dist) :
    (cosinRunSharedResolvedTable p dist words ins T)[cosinRunSharedIndex dist key]? =
      some (cosinRunSharedResolvedValue p dist words ins T key) := by
  simp [cosinRunSharedResolvedTable,cosinRunSharedIndex_node dist key hk]

theorem cosinRunSharedResolvedEquations (ins : Array (Array (Option TV))) (T : ℕ) :
    RunEquations (cosinRunSharedResolvedRaw p dist words) ins T
      (cosinRunSharedResolvedTable p dist words ins T) := by
  intro i hi
  have hiN : i<(cosinRunSharedNodes dist).length := by
    simpa [cosinRunSharedResolvedTable] using hi
  let key := (cosinRunSharedNodes dist)[i]
  have hk : key ∈ cosinRunSharedNodes dist := List.getElem_mem hiN
  have hidx : cosinRunSharedIndex dist key = i :=
    cosinRunSharedNode_index dist i hiN
  have hin : runInputs (cosinRunSharedResolvedRaw p dist words) T
      ((cosinRunSharedResolvedTable p dist words ins T).map some) i =
      some ((cosinRunSharedDeps dist key).map fun v =>
        cosinRunAt (cosinRunSharedResolvedValue p dist words ins T v.1) T (v.2-1)) := by
    rw [← hidx,cosinRunSharedResolvedRaw_inputs p dist words T _ key hk]
    apply crs_mapM_some
    intro v hv
    have hs := cosinRunSharedDeps_mem dist key hk v hv
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
      cosinRunSharedResolvedTable_get p dist words ins T _ hs]
  refine ⟨_,hin,?_⟩
  have hval : (cosinRunSharedResolvedTable p dist words ins T)[i] =
      cosinRunSharedResolvedValue p dist words ins T key := by
    simp [cosinRunSharedResolvedTable,key]
  rw [hval,← hidx,cosinRunSharedResolvedRaw_runPrim p dist words key hk]
  exact cosinRunSharedResolvedValue_equation p dist words ins T key hk

theorem cosinRunSharedResolved_ready (ins : Array (Array (Option TV)))
    (T pass i : ℕ) (hi : i<(cosinRunSharedResolvedTable p dist words ins T).size)
    (hr : cosinRunSharedRankAt p dist i=pass) :
    runInputs (cosinRunSharedResolvedRaw p dist words) T
      (corMask (cosinRunSharedResolvedTable p dist words ins T)
        (cosinRunSharedRankAt p dist) pass i) i =
    runInputs (cosinRunSharedResolvedRaw p dist words) T
      ((cosinRunSharedResolvedTable p dist words ins T).map some) i := by
  have hiN : i<(cosinRunSharedNodes dist).length := by
    simpa [cosinRunSharedResolvedTable] using hi
  let key := (cosinRunSharedNodes dist)[i]
  have hk : key ∈ cosinRunSharedNodes dist := List.getElem_mem hiN
  have hidx : cosinRunSharedIndex dist key = i :=
    cosinRunSharedNode_index dist i hiN
  rw [← hidx,cosinRunSharedRankAt_index p dist key hk] at hr
  rw [← hidx,cosinRunSharedResolvedRaw_inputs p dist words T _ key hk,
    cosinRunSharedResolvedRaw_inputs p dist words T _ key hk]
  apply crs_mapM_congr_mem
  intro v hv
  have hs := cosinRunSharedDeps_mem dist key hk v hv
  have hready : corReady (cosinRunSharedRankAt p dist) pass
      (cosinRunSharedIndex dist key) (cosinRunSharedIndex dist v.1) := by
    simpa [corReady,cosinRunSharedRankAt_index p dist v.1 hs,← hr] using
      cosinRunSharedDeps_ready p dist key hk v hv
  rw [corMask_get]
  simp [hready,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    cosinRunSharedResolvedTable_get p dist words ins T _ hs]

theorem cosinRunSharedResolved_blocked (ins : Array (Array (Option TV)))
    (T pass i : ℕ) (hi : i<(cosinRunSharedResolvedTable p dist words ins T).size)
    (hr : pass<cosinRunSharedRankAt p dist i) :
    runInputs (cosinRunSharedResolvedRaw p dist words) T
      (corMask (cosinRunSharedResolvedTable p dist words ins T)
        (cosinRunSharedRankAt p dist) pass i) i = none := by
  have hiN : i<(cosinRunSharedNodes dist).length := by
    simpa [cosinRunSharedResolvedTable] using hi
  let key := (cosinRunSharedNodes dist)[i]
  have hk : key ∈ cosinRunSharedNodes dist := List.getElem_mem hiN
  have hidx : cosinRunSharedIndex dist key = i :=
    cosinRunSharedNode_index dist i hiN
  rw [← hidx,cosinRunSharedRankAt_index p dist key hk] at hr
  rw [← hidx,cosinRunSharedResolvedRaw_inputs p dist words T _ key hk]
  have hspec := cosinRunSharedBlocker_spec p dist key hk pass hr
  have hs := cosinRunSharedDeps_mem dist key hk _ hspec.1
  apply crs_mapM_none _ _ (cosinRunSharedBlocker p dist key) hspec.1
  have hn : ¬corReady (cosinRunSharedRankAt p dist) pass
      (cosinRunSharedIndex dist key)
      (cosinRunSharedIndex dist (cosinRunSharedBlocker p dist key).1) := by
    simpa [corReady,cosinRunSharedRankAt_index p dist _ hs] using hspec.2
  simp [corMask_get,hn]

theorem cosinRunSharedResolved_complete (ins : Array (Array (Option TV))) (T : ℕ) :
    corMask (cosinRunSharedResolvedTable p dist words ins T)
      (cosinRunSharedRankAt p dist) 2 0 =
    (cosinRunSharedResolvedTable p dist words ins T).map some := by
  apply Array.ext
  · simp
  · intro i hi hj
    have hr : cosinRunSharedRankAt p dist i<2 := cosinRunSharedRank_bound p dist _
    simp only [corMask,Array.getElem_map,Array.getElem_mapIdx,corReady,hr,true_or,ite_true]

theorem cosinRunSharedResolved_changed (ins : Array (Array (Option TV)))
    (T pass : ℕ) (hp : pass<2) :
    corChanged (cosinRunSharedRankAt p dist) pass
      (cosinRunSharedResolvedTable p dist words ins T).size = true := by
  simpa using cosinRunShared_changed p dist ins T pass hp

theorem cosinRunSharedResolvedSchedule (ins : Array (Array (Option TV))) (T : ℕ) :
    runSchedule (cosinRunSharedResolvedRaw p dist words) ins T =
      (cosinRunSharedResolvedTable p dist words ins T).map some := by
  let table := cosinRunSharedResolvedTable p dist words ins T
  let states := fun pass => corMask table (cosinRunSharedRankAt p dist) pass 0
  have hs : table.size = (cosinRunSharedResolvedRaw p dist words).blocks.length := by
    simp [table,cosinRunSharedResolvedRaw]
  have hl : (cosinRunSharedResolvedRaw p dist words).blocks.length =
      20+(if dist then 0 else 2) := by simp [cosinRunSharedResolvedRaw]
  have h := runSchedule_of_scans (cosinRunSharedResolvedRaw p dist words) ins T
    2 states (by omega)
    (by simp [states,corMask_zero,hs])
    (by
      intro pass hp
      have h := corScan (cosinRunSharedResolvedRaw p dist words) ins T table
        (cosinRunSharedRankAt p dist) pass hs
        (cosinRunSharedResolvedEquations p dist words ins T)
        (cosinRunSharedResolved_ready p dist words ins T pass)
        (cosinRunSharedResolved_blocked p dist words ins T pass)
      rw [cosinRunSharedResolved_changed p dist words ins T pass hp] at h
      exact h)
    (by simp [states,hs])
    (by
      intro i hi
      have hit : i<table.size := by omega
      change ((corMask table (cosinRunSharedRankAt p dist) 2 0)[i]!).isSome=true
      rw [cosinRunSharedResolved_complete]
      change ((table.map some)[i]!).isSome=true
      rw [getElem!_pos _ i (by simpa using hit)]
      simp)
  simpa [states,table,cosinRunSharedResolved_complete] using h

end Casper.Blocks
