/- Scheduler certificates in the original cosinRunShared block order. -/
import CasperLean.Blocks.CosinRunSharedStreams
import CasperLean.Blocks.ConvertOfRunLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Convert

variable (p : CosinP) (dist : Bool)

private theorem css_mapM_some {α β : Type} (xs : List α) (f : α → Option β) (g : α → β)
    (h : ∀ x ∈ xs, f x = some (g x)) : xs.mapM f = some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [h x (by simp),ih (fun y hy => h y (by simp [hy]))]

private theorem css_mapM_congr_mem {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ a ∈ xs, f a = g a) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.mapM_cons, List.mapM_cons, h a (by simp),
      ih (fun x hx => h x (by simp [hx]))]

private theorem css_range_get (xs : List (CS × ℕ)) :
    (List.range xs.length).map (fun j => xs.getD j (.theta,1)) = xs := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp [List.getD,List.getElem?_eq_getElem hj']

theorem cosinRunSharedRaw_inputs (T : ℕ) (st : RunState) (key : CS) (hk : key ∈ cosinRunSharedNodes dist) :
    runInputs (cosinRunSharedRaw p dist) T st (cosinRunSharedIndex dist key) =
      (cosinRunSharedDeps dist key).mapM (fun v => (st[cosinRunSharedIndex dist v.1]!).map
        fun o => cosinRunAt o T (v.2-1)) := by
  unfold runInputs
  rw [cosinRunSharedRaw_runPrim p dist key hk,← cosinRunSharedDeps_length p dist key hk]
  conv_rhs => rw [← css_range_get (cosinRunSharedDeps dist key)]
  simp only [List.mapM_map]
  apply css_mapM_congr_mem
  intro j hj
  have hj' : j<(cosinRunSharedDeps dist key).length := by simpa using List.mem_range.mp hj
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    cosinRunSharedRaw_runDrivers p dist key hk,List.getD,List.getElem?_eq_getElem hj',
    cosinRunAt]

def cosinRunSharedTable (ins : Array (Array (Option TV))) (T : ℕ) : CORTable :=
  (cosinRunSharedNodes dist).toArray.map (cosinRunSharedValue p dist ins T)

@[simp] theorem cosinRunSharedTable_size (ins : Array (Array (Option TV))) (T : ℕ) :
    (cosinRunSharedTable p dist ins T).size = 20+(if dist then 0 else 2) := by
  simp [cosinRunSharedTable]

theorem cosinRunSharedTable_get (ins : Array (Array (Option TV))) (T : ℕ)
    (key : CS) (hk : key ∈ cosinRunSharedNodes dist) :
    (cosinRunSharedTable p dist ins T)[cosinRunSharedIndex dist key]? =
      some (cosinRunSharedValue p dist ins T key) := by
  simp [cosinRunSharedTable,cosinRunSharedIndex_node dist key hk]

theorem cosinRunSharedIndex_bound (key : CS) (hk : key ∈ cosinRunSharedNodes dist) :
    cosinRunSharedIndex dist key < 20+(if dist then 0 else 2) := by
  have h := List.getElem?_eq_some_iff.mp (cosinRunSharedIndex_node dist key hk)
  simpa using h.1

theorem cosinRunSharedNode_index (i : ℕ) (hi : i<(cosinRunSharedNodes dist).length) :
    cosinRunSharedIndex dist (cosinRunSharedNodes dist)[i] = i := by
  have h := congrArg (fun xs : List ℕ => xs[i]?) (cosinRunSharedIndex_get dist)
  simpa [List.getElem?_eq_getElem hi,show i<20+(if dist then 0 else 2) by simpa using hi] using h

theorem cosinRunSharedEquations (ins : Array (Array (Option TV))) (T : ℕ) :
    RunEquations (cosinRunSharedRaw p dist) ins T (cosinRunSharedTable p dist ins T) := by
  intro i hi
  have hiN : i<(cosinRunSharedNodes dist).length := by simpa [cosinRunSharedTable] using hi
  let key := (cosinRunSharedNodes dist)[i]
  have hk : key ∈ cosinRunSharedNodes dist := List.getElem_mem hiN
  have hidx : cosinRunSharedIndex dist key = i := cosinRunSharedNode_index dist i hiN
  have hin : runInputs (cosinRunSharedRaw p dist) T
      ((cosinRunSharedTable p dist ins T).map some) i =
      some ((cosinRunSharedDeps dist key).map fun v =>
        cosinRunAt (cosinRunSharedValue p dist ins T v.1) T (v.2-1)) := by
    rw [← hidx,cosinRunSharedRaw_inputs p dist T _ key hk]
    apply css_mapM_some
    intro v hv
    have hs := cosinRunSharedDeps_mem dist key hk v hv
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,cosinRunSharedTable_get p dist ins T _ hs]
  refine ⟨_,hin,?_⟩
  have hval : (cosinRunSharedTable p dist ins T)[i] = cosinRunSharedValue p dist ins T key := by
    simp [cosinRunSharedTable,key]
  rw [hval,← hidx,cosinRunSharedRaw_runPrim p dist key hk]
  exact cosinRunSharedValue_equation p dist ins T key hk

/-- RAM waits for later write-disable constants; its consumers follow on the second scan. -/
def cosinRunSharedRank (_p : CosinP) (_dist : Bool) : CS → ℕ
  | .lookup | .invert0 | .invert1 | .terminator1 | .out0 | .out1 | .misco => 1 | _ => 0

def cosinRunSharedRankAt (p : CosinP) (dist : Bool) (i : ℕ) : ℕ :=
  cosinRunSharedRank p dist ((cosinRunSharedNodes dist)[i]?.getD .theta)

@[simp] theorem cosinRunSharedRankAt_index (key : CS) (hk : key ∈ cosinRunSharedNodes dist) :
    cosinRunSharedRankAt p dist (cosinRunSharedIndex dist key) = cosinRunSharedRank p dist key := by
  simp [cosinRunSharedRankAt,cosinRunSharedIndex_node dist key hk]

set_option maxHeartbeats 1000000 in
theorem cosinRunSharedDeps_ready (key : CS) (hk : key ∈ cosinRunSharedNodes dist)
    (v : CS × ℕ) (hv : v ∈ cosinRunSharedDeps dist key) :
    cosinRunSharedRank p dist v.1 < cosinRunSharedRank p dist key ∨
      (cosinRunSharedRank p dist v.1 = cosinRunSharedRank p dist key ∧ cosinRunSharedIndex dist v.1 < cosinRunSharedIndex dist key) := by
  cases dist <;> cases key <;> simp [cosinRunSharedNodes,cosinRunSharedDeps] at hk hv
  all_goals rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [cosinRunSharedRank,cosinRunSharedIndex]

def cosinRunSharedBlocker (_p : CosinP) (_dist : Bool) : CS → CS × ℕ
  | .lookup => (.const,1) | .invert0 => (.lookup,1) | .invert1 => (.lookup,2)
  | .out0 => (.invert0,1) | .terminator1 => (.invert0,2)
  | .out1 => (.invert1,1) | .misco => (.invert1,2) | _ => (.theta,1)

theorem cosinRunSharedBlocker_spec (key : CS) (hk : key ∈ cosinRunSharedNodes dist)
    (pass : ℕ) (hr : pass<cosinRunSharedRank p dist key) :
    cosinRunSharedBlocker p dist key ∈ cosinRunSharedDeps dist key ∧
      ¬(cosinRunSharedRank p dist (cosinRunSharedBlocker p dist key).1 < pass ∨
        (cosinRunSharedRank p dist (cosinRunSharedBlocker p dist key).1 = pass ∧
          cosinRunSharedIndex dist (cosinRunSharedBlocker p dist key).1 < cosinRunSharedIndex dist key)) := by
  cases dist <;> cases key <;> simp [cosinRunSharedNodes,cosinRunSharedRank] at hk hr
  all_goals have hp : pass=0 := by omega
  all_goals subst pass
  all_goals simp_all [cosinRunSharedBlocker,cosinRunSharedDeps,cosinRunSharedRank,cosinRunSharedIndex]

private theorem css_mapM_none {α β : Type} (xs : List α) (f : α → Option β)
    (x : α) (hx : x ∈ xs) (hf : f x = none) : xs.mapM f = none := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [hf]
    · simp [ih hx]

theorem cosinRunShared_ready (ins : Array (Array (Option TV))) (T pass i : ℕ)
    (hi : i<(cosinRunSharedTable p dist ins T).size)
    (hr : cosinRunSharedRankAt p dist i=pass) :
    runInputs (cosinRunSharedRaw p dist) T
      (corMask (cosinRunSharedTable p dist ins T) (cosinRunSharedRankAt p dist) pass i) i =
    runInputs (cosinRunSharedRaw p dist) T ((cosinRunSharedTable p dist ins T).map some) i := by
  have hiN : i<(cosinRunSharedNodes dist).length := by simpa [cosinRunSharedTable] using hi
  let key := (cosinRunSharedNodes dist)[i]
  have hk : key ∈ cosinRunSharedNodes dist := List.getElem_mem hiN
  have hidx : cosinRunSharedIndex dist key = i := cosinRunSharedNode_index dist i hiN
  rw [← hidx,cosinRunSharedRankAt_index p dist key hk] at hr
  rw [← hidx,cosinRunSharedRaw_inputs p dist T _ key hk,
    cosinRunSharedRaw_inputs p dist T _ key hk]
  apply css_mapM_congr_mem
  intro v hv
  have hs := cosinRunSharedDeps_mem dist key hk v hv
  have hready : corReady (cosinRunSharedRankAt p dist) pass (cosinRunSharedIndex dist key) (cosinRunSharedIndex dist v.1) := by
    simpa [corReady,cosinRunSharedRankAt_index p dist v.1 hs,← hr] using cosinRunSharedDeps_ready p dist key hk v hv
  rw [corMask_get]
  simp [hready,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    cosinRunSharedTable_get p dist ins T _ hs]

theorem cosinRunShared_blocked (ins : Array (Array (Option TV))) (T pass i : ℕ)
    (hi : i<(cosinRunSharedTable p dist ins T).size)
    (hr : pass<cosinRunSharedRankAt p dist i) :
    runInputs (cosinRunSharedRaw p dist) T
      (corMask (cosinRunSharedTable p dist ins T) (cosinRunSharedRankAt p dist) pass i) i = none := by
  have hiN : i<(cosinRunSharedNodes dist).length := by simpa [cosinRunSharedTable] using hi
  let key := (cosinRunSharedNodes dist)[i]
  have hk : key ∈ cosinRunSharedNodes dist := List.getElem_mem hiN
  have hidx : cosinRunSharedIndex dist key = i := cosinRunSharedNode_index dist i hiN
  rw [← hidx,cosinRunSharedRankAt_index p dist key hk] at hr
  rw [← hidx,cosinRunSharedRaw_inputs p dist T _ key hk]
  have hspec := cosinRunSharedBlocker_spec p dist key hk pass hr
  have hs := cosinRunSharedDeps_mem dist key hk _ hspec.1
  apply css_mapM_none _ _ (cosinRunSharedBlocker p dist key) hspec.1
  have hn : ¬corReady (cosinRunSharedRankAt p dist) pass (cosinRunSharedIndex dist key)
      (cosinRunSharedIndex dist (cosinRunSharedBlocker p dist key).1) := by
    simpa [corReady,cosinRunSharedRankAt_index p dist _ hs] using hspec.2
  simp [corMask_get,hn]

theorem cosinRunSharedRank_bound (key : CS) :
    cosinRunSharedRank p dist key < 2 := by
  unfold cosinRunSharedRank
  split <;> omega

theorem cosinRunShared_complete (ins : Array (Array (Option TV))) (T : ℕ) :
    corMask (cosinRunSharedTable p dist ins T) (cosinRunSharedRankAt p dist)
      (2) 0 = (cosinRunSharedTable p dist ins T).map some := by
  apply Array.ext
  · simp
  · intro i hi hj
    have hr : cosinRunSharedRankAt p dist i<2 := cosinRunSharedRank_bound p dist _
    simp only [corMask,Array.getElem_map,Array.getElem_mapIdx,corReady,hr, true_or,ite_true]

theorem cosinRunShared_changed (ins : Array (Array (Option TV))) (T pass : ℕ)
    (hp : pass<2) :
    corChanged (cosinRunSharedRankAt p dist) pass (cosinRunSharedTable p dist ins T).size = true := by
  apply decide_eq_true
  interval_cases pass
  · exact ⟨0,by simp,by cases dist <;> rfl⟩
  · exact ⟨8,by simp; omega,by cases dist <;> rfl⟩

theorem cosinRunSharedSchedule (ins : Array (Array (Option TV))) (T : ℕ) :
    runSchedule (cosinRunSharedRaw p dist) ins T = (cosinRunSharedTable p dist ins T).map some := by
  let table := cosinRunSharedTable p dist ins T
  let states := fun pass => corMask table (cosinRunSharedRankAt p dist) pass 0
  have hs : table.size = (cosinRunSharedRaw p dist).blocks.length := by
    simp [table,cosinRunSharedRaw]
  have hl : (cosinRunSharedRaw p dist).blocks.length = 20+(if dist then 0 else 2) := by simp [cosinRunSharedRaw]
  have h := runSchedule_of_scans (cosinRunSharedRaw p dist) ins T
    (2) states (by omega)
    (by simp [states,corMask_zero,hs])
    (by
      intro pass hp
      have h := corScan (cosinRunSharedRaw p dist) ins T table (cosinRunSharedRankAt p dist) pass hs
        (cosinRunSharedEquations p dist ins T)
        (cosinRunShared_ready p dist ins T pass)
        (cosinRunShared_blocked p dist ins T pass)
      rw [cosinRunShared_changed p dist ins T pass hp] at h
      exact h)
    (by simp [states,hs])
    (by
      intro i hi
      have hit : i<table.size := by omega
      change ((corMask table (cosinRunSharedRankAt p dist) (2) 0)[i]!).isSome=true
      rw [cosinRunShared_complete]
      change ((table.map some)[i]!).isSome=true
      rw [getElem!_pos _ i (by simpa using hit)]
      simp)
  simpa [states,table,cosinRunShared_complete] using h

end Casper.Blocks
