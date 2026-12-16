/- Scheduler certificates in the original cosinRunQuarterShared block order. -/
import CasperLean.Blocks.CosinRunQuarterSharedStreams
import CasperLean.Blocks.ConvertOfRunLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Convert

variable (p : CosinP) (dist : Bool)

private theorem csqs_mapM_some {α β : Type} (xs : List α) (f : α → Option β) (g : α → β)
    (h : ∀ x ∈ xs, f x = some (g x)) : xs.mapM f = some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [h x (by simp),ih (fun y hy => h y (by simp [hy]))]

private theorem csqs_mapM_congr_mem {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ a ∈ xs, f a = g a) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.mapM_cons, List.mapM_cons, h a (by simp),
      ih (fun x hx => h x (by simp [hx]))]

private theorem csqs_range_get (xs : List (CS × ℕ)) :
    (List.range xs.length).map (fun j => xs.getD j (.theta,1)) = xs := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp [List.getD,List.getElem?_eq_getElem hj']

theorem cosinRunQuarterSharedRaw_inputs (T : ℕ) (st : RunState) (key : CS) (hk : key ∈ cosinRunQuarterSharedNodes dist) :
    runInputs (cosinRunQuarterSharedRaw p dist) T st (cosinRunQuarterSharedIndex dist key) =
      (cosinRunQuarterSharedDeps dist key).mapM (fun v => (st[cosinRunQuarterSharedIndex dist v.1]!).map
        fun o => cosinRunAt o T (v.2-1)) := by
  unfold runInputs
  rw [cosinRunQuarterSharedRaw_runPrim p dist key hk,← cosinRunQuarterSharedDeps_length p dist key hk]
  conv_rhs => rw [← csqs_range_get (cosinRunQuarterSharedDeps dist key)]
  simp only [List.mapM_map]
  apply csqs_mapM_congr_mem
  intro j hj
  have hj' : j<(cosinRunQuarterSharedDeps dist key).length := by simpa using List.mem_range.mp hj
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    cosinRunQuarterSharedRaw_runDrivers p dist key hk,List.getD,List.getElem?_eq_getElem hj',
    cosinRunAt]

def cosinRunQuarterSharedTable (ins : Array (Array (Option TV))) (T : ℕ) : CORTable :=
  (cosinRunQuarterSharedNodes dist).toArray.map (cosinRunQuarterSharedValue p dist ins T)

@[simp] theorem cosinRunQuarterSharedTable_size (ins : Array (Array (Option TV))) (T : ℕ) :
    (cosinRunQuarterSharedTable p dist ins T).size = 20+(if dist then 0 else 2) := by
  simp [cosinRunQuarterSharedTable]

theorem cosinRunQuarterSharedTable_get (ins : Array (Array (Option TV))) (T : ℕ)
    (key : CS) (hk : key ∈ cosinRunQuarterSharedNodes dist) :
    (cosinRunQuarterSharedTable p dist ins T)[cosinRunQuarterSharedIndex dist key]? =
      some (cosinRunQuarterSharedValue p dist ins T key) := by
  simp [cosinRunQuarterSharedTable,cosinRunQuarterSharedIndex_node dist key hk]

theorem cosinRunQuarterSharedIndex_bound (key : CS) (hk : key ∈ cosinRunQuarterSharedNodes dist) :
    cosinRunQuarterSharedIndex dist key < 20+(if dist then 0 else 2) := by
  have h := List.getElem?_eq_some_iff.mp (cosinRunQuarterSharedIndex_node dist key hk)
  simpa using h.1

theorem cosinRunQuarterSharedNode_index (i : ℕ) (hi : i<(cosinRunQuarterSharedNodes dist).length) :
    cosinRunQuarterSharedIndex dist (cosinRunQuarterSharedNodes dist)[i] = i := by
  have h := congrArg (fun xs : List ℕ => xs[i]?) (cosinRunQuarterSharedIndex_get dist)
  simpa [List.getElem?_eq_getElem hi,show i<20+(if dist then 0 else 2) by simpa using hi] using h

theorem cosinRunQuarterSharedEquations (ins : Array (Array (Option TV))) (T : ℕ) :
    RunEquations (cosinRunQuarterSharedRaw p dist) ins T (cosinRunQuarterSharedTable p dist ins T) := by
  intro i hi
  have hiN : i<(cosinRunQuarterSharedNodes dist).length := by simpa [cosinRunQuarterSharedTable] using hi
  let key := (cosinRunQuarterSharedNodes dist)[i]
  have hk : key ∈ cosinRunQuarterSharedNodes dist := List.getElem_mem hiN
  have hidx : cosinRunQuarterSharedIndex dist key = i := cosinRunQuarterSharedNode_index dist i hiN
  have hin : runInputs (cosinRunQuarterSharedRaw p dist) T
      ((cosinRunQuarterSharedTable p dist ins T).map some) i =
      some ((cosinRunQuarterSharedDeps dist key).map fun v =>
        cosinRunAt (cosinRunQuarterSharedValue p dist ins T v.1) T (v.2-1)) := by
    rw [← hidx,cosinRunQuarterSharedRaw_inputs p dist T _ key hk]
    apply csqs_mapM_some
    intro v hv
    have hs := cosinRunQuarterSharedDeps_mem dist key hk v hv
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,cosinRunQuarterSharedTable_get p dist ins T _ hs]
  refine ⟨_,hin,?_⟩
  have hval : (cosinRunQuarterSharedTable p dist ins T)[i] = cosinRunQuarterSharedValue p dist ins T key := by
    simp [cosinRunQuarterSharedTable,key]
  rw [hval,← hidx,cosinRunQuarterSharedRaw_runPrim p dist key hk]
  exact cosinRunQuarterSharedValue_equation p dist ins T key hk

/-- RAM waits for later write-disable constants; its consumers follow on the second scan. -/
def cosinRunQuarterSharedRank (_p : CosinP) (_dist : Bool) : CS → ℕ
  | .lookup | .invert0 | .invert1 | .terminator1 | .out0 | .out1 | .misco => 1 | _ => 0

def cosinRunQuarterSharedRankAt (p : CosinP) (dist : Bool) (i : ℕ) : ℕ :=
  cosinRunQuarterSharedRank p dist ((cosinRunQuarterSharedNodes dist)[i]?.getD .theta)

@[simp] theorem cosinRunQuarterSharedRankAt_index (key : CS) (hk : key ∈ cosinRunQuarterSharedNodes dist) :
    cosinRunQuarterSharedRankAt p dist (cosinRunQuarterSharedIndex dist key) = cosinRunQuarterSharedRank p dist key := by
  simp [cosinRunQuarterSharedRankAt,cosinRunQuarterSharedIndex_node dist key hk]

set_option maxHeartbeats 1000000 in
theorem cosinRunQuarterSharedDeps_ready (key : CS) (hk : key ∈ cosinRunQuarterSharedNodes dist)
    (v : CS × ℕ) (hv : v ∈ cosinRunQuarterSharedDeps dist key) :
    cosinRunQuarterSharedRank p dist v.1 < cosinRunQuarterSharedRank p dist key ∨
      (cosinRunQuarterSharedRank p dist v.1 = cosinRunQuarterSharedRank p dist key ∧ cosinRunQuarterSharedIndex dist v.1 < cosinRunQuarterSharedIndex dist key) := by
  cases dist <;> cases key <;> simp [cosinRunQuarterSharedNodes,cosinRunQuarterSharedDeps] at hk hv
  all_goals rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [cosinRunQuarterSharedRank,cosinRunQuarterSharedIndex]

def cosinRunQuarterSharedBlocker (_p : CosinP) (_dist : Bool) : CS → CS × ℕ
  | .lookup => (.const,1) | .invert0 => (.lookup,1) | .invert1 => (.lookup,2)
  | .out0 => (.invert0,1) | .terminator1 => (.invert0,2)
  | .out1 => (.invert1,1) | .misco => (.invert1,2) | _ => (.theta,1)

theorem cosinRunQuarterSharedBlocker_spec (key : CS) (hk : key ∈ cosinRunQuarterSharedNodes dist)
    (pass : ℕ) (hr : pass<cosinRunQuarterSharedRank p dist key) :
    cosinRunQuarterSharedBlocker p dist key ∈ cosinRunQuarterSharedDeps dist key ∧
      ¬(cosinRunQuarterSharedRank p dist (cosinRunQuarterSharedBlocker p dist key).1 < pass ∨
        (cosinRunQuarterSharedRank p dist (cosinRunQuarterSharedBlocker p dist key).1 = pass ∧
          cosinRunQuarterSharedIndex dist (cosinRunQuarterSharedBlocker p dist key).1 < cosinRunQuarterSharedIndex dist key)) := by
  cases dist <;> cases key <;> simp [cosinRunQuarterSharedNodes,cosinRunQuarterSharedRank] at hk hr
  all_goals have hp : pass=0 := by omega
  all_goals subst pass
  all_goals simp_all [cosinRunQuarterSharedBlocker,cosinRunQuarterSharedDeps,cosinRunQuarterSharedRank,cosinRunQuarterSharedIndex]

private theorem csqs_mapM_none {α β : Type} (xs : List α) (f : α → Option β)
    (x : α) (hx : x ∈ xs) (hf : f x = none) : xs.mapM f = none := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [hf]
    · simp [ih hx]

theorem cosinRunQuarterShared_ready (ins : Array (Array (Option TV))) (T pass i : ℕ)
    (hi : i<(cosinRunQuarterSharedTable p dist ins T).size)
    (hr : cosinRunQuarterSharedRankAt p dist i=pass) :
    runInputs (cosinRunQuarterSharedRaw p dist) T
      (corMask (cosinRunQuarterSharedTable p dist ins T) (cosinRunQuarterSharedRankAt p dist) pass i) i =
    runInputs (cosinRunQuarterSharedRaw p dist) T ((cosinRunQuarterSharedTable p dist ins T).map some) i := by
  have hiN : i<(cosinRunQuarterSharedNodes dist).length := by simpa [cosinRunQuarterSharedTable] using hi
  let key := (cosinRunQuarterSharedNodes dist)[i]
  have hk : key ∈ cosinRunQuarterSharedNodes dist := List.getElem_mem hiN
  have hidx : cosinRunQuarterSharedIndex dist key = i := cosinRunQuarterSharedNode_index dist i hiN
  rw [← hidx,cosinRunQuarterSharedRankAt_index p dist key hk] at hr
  rw [← hidx,cosinRunQuarterSharedRaw_inputs p dist T _ key hk,
    cosinRunQuarterSharedRaw_inputs p dist T _ key hk]
  apply csqs_mapM_congr_mem
  intro v hv
  have hs := cosinRunQuarterSharedDeps_mem dist key hk v hv
  have hready : corReady (cosinRunQuarterSharedRankAt p dist) pass (cosinRunQuarterSharedIndex dist key) (cosinRunQuarterSharedIndex dist v.1) := by
    simpa [corReady,cosinRunQuarterSharedRankAt_index p dist v.1 hs,← hr] using cosinRunQuarterSharedDeps_ready p dist key hk v hv
  rw [corMask_get]
  simp [hready,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    cosinRunQuarterSharedTable_get p dist ins T _ hs]

theorem cosinRunQuarterShared_blocked (ins : Array (Array (Option TV))) (T pass i : ℕ)
    (hi : i<(cosinRunQuarterSharedTable p dist ins T).size)
    (hr : pass<cosinRunQuarterSharedRankAt p dist i) :
    runInputs (cosinRunQuarterSharedRaw p dist) T
      (corMask (cosinRunQuarterSharedTable p dist ins T) (cosinRunQuarterSharedRankAt p dist) pass i) i = none := by
  have hiN : i<(cosinRunQuarterSharedNodes dist).length := by simpa [cosinRunQuarterSharedTable] using hi
  let key := (cosinRunQuarterSharedNodes dist)[i]
  have hk : key ∈ cosinRunQuarterSharedNodes dist := List.getElem_mem hiN
  have hidx : cosinRunQuarterSharedIndex dist key = i := cosinRunQuarterSharedNode_index dist i hiN
  rw [← hidx,cosinRunQuarterSharedRankAt_index p dist key hk] at hr
  rw [← hidx,cosinRunQuarterSharedRaw_inputs p dist T _ key hk]
  have hspec := cosinRunQuarterSharedBlocker_spec p dist key hk pass hr
  have hs := cosinRunQuarterSharedDeps_mem dist key hk _ hspec.1
  apply csqs_mapM_none _ _ (cosinRunQuarterSharedBlocker p dist key) hspec.1
  have hn : ¬corReady (cosinRunQuarterSharedRankAt p dist) pass (cosinRunQuarterSharedIndex dist key)
      (cosinRunQuarterSharedIndex dist (cosinRunQuarterSharedBlocker p dist key).1) := by
    simpa [corReady,cosinRunQuarterSharedRankAt_index p dist _ hs] using hspec.2
  simp [corMask_get,hn]

theorem cosinRunQuarterSharedRank_bound (key : CS) :
    cosinRunQuarterSharedRank p dist key < 2 := by
  unfold cosinRunQuarterSharedRank
  split <;> omega

theorem cosinRunQuarterShared_complete (ins : Array (Array (Option TV))) (T : ℕ) :
    corMask (cosinRunQuarterSharedTable p dist ins T) (cosinRunQuarterSharedRankAt p dist)
      (2) 0 = (cosinRunQuarterSharedTable p dist ins T).map some := by
  apply Array.ext
  · simp
  · intro i hi hj
    have hr : cosinRunQuarterSharedRankAt p dist i<2 := cosinRunQuarterSharedRank_bound p dist _
    simp only [corMask,Array.getElem_map,Array.getElem_mapIdx,corReady,hr, true_or,ite_true]

theorem cosinRunQuarterShared_changed (ins : Array (Array (Option TV))) (T pass : ℕ)
    (hp : pass<2) :
    corChanged (cosinRunQuarterSharedRankAt p dist) pass (cosinRunQuarterSharedTable p dist ins T).size = true := by
  apply decide_eq_true
  interval_cases pass
  · exact ⟨0,by simp,by cases dist <;> rfl⟩
  · exact ⟨8,by simp; omega,by cases dist <;> rfl⟩

theorem cosinRunQuarterSharedSchedule (ins : Array (Array (Option TV))) (T : ℕ) :
    runSchedule (cosinRunQuarterSharedRaw p dist) ins T = (cosinRunQuarterSharedTable p dist ins T).map some := by
  let table := cosinRunQuarterSharedTable p dist ins T
  let states := fun pass => corMask table (cosinRunQuarterSharedRankAt p dist) pass 0
  have hs : table.size = (cosinRunQuarterSharedRaw p dist).blocks.length := by
    simp [table,cosinRunQuarterSharedRaw]
  have hl : (cosinRunQuarterSharedRaw p dist).blocks.length = 20+(if dist then 0 else 2) := by simp [cosinRunQuarterSharedRaw]
  have h := runSchedule_of_scans (cosinRunQuarterSharedRaw p dist) ins T
    (2) states (by omega)
    (by simp [states,corMask_zero,hs])
    (by
      intro pass hp
      have h := corScan (cosinRunQuarterSharedRaw p dist) ins T table (cosinRunQuarterSharedRankAt p dist) pass hs
        (cosinRunQuarterSharedEquations p dist ins T)
        (cosinRunQuarterShared_ready p dist ins T pass)
        (cosinRunQuarterShared_blocked p dist ins T pass)
      rw [cosinRunQuarterShared_changed p dist ins T pass hp] at h
      exact h)
    (by simp [states,hs])
    (by
      intro i hi
      have hit : i<table.size := by omega
      change ((corMask table (cosinRunQuarterSharedRankAt p dist) (2) 0)[i]!).isSome=true
      rw [cosinRunQuarterShared_complete]
      change ((table.map some)[i]!).isSome=true
      rw [getElem!_pos _ i (by simpa using hit)]
      simp)
  simpa [states,table,cosinRunQuarterShared_complete] using h

end Casper.Blocks
