/- Scheduler certificates in the original cosinRunPacked block order. -/
import CasperLean.Blocks.CosinRunPackedStreams
import CasperLean.Blocks.ConvertOfRunLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Convert

variable (p : CosinP)

private theorem csp_mapM_some {α β : Type} (xs : List α) (f : α → Option β) (g : α → β)
    (h : ∀ x ∈ xs, f x = some (g x)) : xs.mapM f = some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [h x (by simp),ih (fun y hy => h y (by simp [hy]))]

private theorem csp_mapM_congr_mem {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ a ∈ xs, f a = g a) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.mapM_cons, List.mapM_cons, h a (by simp),
      ih (fun x hx => h x (by simp [hx]))]

private theorem csp_range_get (xs : List (CS × ℕ)) :
    (List.range xs.length).map (fun j => xs.getD j (.theta,1)) = xs := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp [List.getD,List.getElem?_eq_getElem hj']

theorem cosinRunPackedRaw_inputs (T : ℕ) (st : RunState) (key : CS) (hk : key ∈ cosinRunPackedNodes) :
    runInputs (cosinRunPackedRaw p) T st (cosinRunPackedIndex key) =
      (cosinRunPackedDeps key).mapM (fun v => (st[cosinRunPackedIndex v.1]!).map
        fun o => cosinRunAt o T (v.2-1)) := by
  unfold runInputs
  rw [cosinRunPackedRaw_runPrim p key hk,← cosinRunPackedDeps_length p key hk]
  conv_rhs => rw [← csp_range_get (cosinRunPackedDeps key)]
  simp only [List.mapM_map]
  apply csp_mapM_congr_mem
  intro j hj
  have hj' : j<(cosinRunPackedDeps key).length := by simpa using List.mem_range.mp hj
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    cosinRunPackedRaw_runDrivers p key hk,List.getD,List.getElem?_eq_getElem hj',
    cosinRunAt]

def cosinRunPackedTable (ins : Array (Array (Option TV))) (T : ℕ) : CORTable :=
  (cosinRunPackedNodes).toArray.map (cosinRunPackedValue p ins T)

@[simp] theorem cosinRunPackedTable_size (ins : Array (Array (Option TV))) (T : ℕ) :
    (cosinRunPackedTable p ins T).size = 20 := by
  simp [cosinRunPackedTable]

theorem cosinRunPackedTable_get (ins : Array (Array (Option TV))) (T : ℕ)
    (key : CS) (hk : key ∈ cosinRunPackedNodes) :
    (cosinRunPackedTable p ins T)[cosinRunPackedIndex key]? =
      some (cosinRunPackedValue p ins T key) := by
  simp [cosinRunPackedTable,cosinRunPackedIndex_node key hk]

theorem cosinRunPackedIndex_bound (key : CS) (hk : key ∈ cosinRunPackedNodes) :
    cosinRunPackedIndex key < 20 := by
  have h := List.getElem?_eq_some_iff.mp (cosinRunPackedIndex_node key hk)
  simpa using h.1

theorem cosinRunPackedNode_index (i : ℕ) (hi : i<(cosinRunPackedNodes).length) :
    cosinRunPackedIndex (cosinRunPackedNodes)[i] = i := by
  have h := congrArg (fun xs : List ℕ => xs[i]?) (cosinRunPackedIndex_get)
  simpa [List.getElem?_eq_getElem hi,show i<20 by simpa using hi] using h

theorem cosinRunPackedEquations (ins : Array (Array (Option TV))) (T : ℕ) :
    RunEquations (cosinRunPackedRaw p) ins T (cosinRunPackedTable p ins T) := by
  intro i hi
  have hiN : i<(cosinRunPackedNodes).length := by simpa [cosinRunPackedTable] using hi
  let key := (cosinRunPackedNodes)[i]
  have hk : key ∈ cosinRunPackedNodes := List.getElem_mem hiN
  have hidx : cosinRunPackedIndex key = i := cosinRunPackedNode_index i hiN
  have hin : runInputs (cosinRunPackedRaw p) T
      ((cosinRunPackedTable p ins T).map some) i =
      some ((cosinRunPackedDeps key).map fun v =>
        cosinRunAt (cosinRunPackedValue p ins T v.1) T (v.2-1)) := by
    rw [← hidx,cosinRunPackedRaw_inputs p T _ key hk]
    apply csp_mapM_some
    intro v hv
    have hs := cosinRunPackedDeps_mem key hk v hv
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,cosinRunPackedTable_get p ins T _ hs]
  refine ⟨_,hin,?_⟩
  have hval : (cosinRunPackedTable p ins T)[i] = cosinRunPackedValue p ins T key := by
    simp [cosinRunPackedTable,key]
  rw [hval,← hidx,cosinRunPackedRaw_runPrim p key hk]
  exact cosinRunPackedValue_equation p ins T key hk

/-- Every node in the packed parent is drawn after its drivers. -/
def cosinRunPackedRank (_p : CosinP) (_key : CS) : ℕ := 0

def cosinRunPackedRankAt (p : CosinP) (i : ℕ) : ℕ :=
  cosinRunPackedRank p ((cosinRunPackedNodes)[i]?.getD .theta)

@[simp] theorem cosinRunPackedRankAt_index (key : CS) (hk : key ∈ cosinRunPackedNodes) :
    cosinRunPackedRankAt p (cosinRunPackedIndex key) = cosinRunPackedRank p key := by
  simp [cosinRunPackedRankAt,cosinRunPackedIndex_node key hk]

set_option maxHeartbeats 1000000 in
theorem cosinRunPackedDeps_ready (key : CS) (hk : key ∈ cosinRunPackedNodes)
    (v : CS × ℕ) (hv : v ∈ cosinRunPackedDeps key) :
    cosinRunPackedRank p v.1 < cosinRunPackedRank p key ∨
      (cosinRunPackedRank p v.1 = cosinRunPackedRank p key ∧ cosinRunPackedIndex v.1 < cosinRunPackedIndex key) := by
  cases key <;> simp [cosinRunPackedNodes,cosinRunPackedDeps] at hk hv
  all_goals rcases hv with rfl | rfl | rfl
  all_goals simp [cosinRunPackedRank,cosinRunPackedIndex]

theorem cosinRunPacked_ready (ins : Array (Array (Option TV))) (T pass i : ℕ)
    (hi : i<(cosinRunPackedTable p ins T).size)
    (hr : cosinRunPackedRankAt p i=pass) :
    runInputs (cosinRunPackedRaw p) T
      (corMask (cosinRunPackedTable p ins T) (cosinRunPackedRankAt p) pass i) i =
    runInputs (cosinRunPackedRaw p) T ((cosinRunPackedTable p ins T).map some) i := by
  have hiN : i<(cosinRunPackedNodes).length := by simpa [cosinRunPackedTable] using hi
  let key := (cosinRunPackedNodes)[i]
  have hk : key ∈ cosinRunPackedNodes := List.getElem_mem hiN
  have hidx : cosinRunPackedIndex key = i := cosinRunPackedNode_index i hiN
  rw [← hidx,cosinRunPackedRankAt_index p key hk] at hr
  rw [← hidx,cosinRunPackedRaw_inputs p T _ key hk,
    cosinRunPackedRaw_inputs p T _ key hk]
  apply csp_mapM_congr_mem
  intro v hv
  have hs := cosinRunPackedDeps_mem key hk v hv
  have hready : corReady (cosinRunPackedRankAt p) pass (cosinRunPackedIndex key) (cosinRunPackedIndex v.1) := by
    simpa [corReady,cosinRunPackedRankAt_index p v.1 hs,← hr] using cosinRunPackedDeps_ready p key hk v hv
  rw [corMask_get]
  simp [hready,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    cosinRunPackedTable_get p ins T _ hs]

theorem cosinRunPacked_blocked (ins : Array (Array (Option TV))) (T pass i : ℕ)
    (_hi : i<(cosinRunPackedTable p ins T).size)
    (hr : pass<cosinRunPackedRankAt p i) :
    runInputs (cosinRunPackedRaw p) T
      (corMask (cosinRunPackedTable p ins T) (cosinRunPackedRankAt p) pass i) i = none := by
  simp [cosinRunPackedRankAt,cosinRunPackedRank] at hr

theorem cosinRunPackedRank_bound (key : CS) : cosinRunPackedRank p key < 1 := by
  simp [cosinRunPackedRank]

theorem cosinRunPacked_complete (ins : Array (Array (Option TV))) (T : ℕ) :
    corMask (cosinRunPackedTable p ins T) (cosinRunPackedRankAt p)
      (1) 0 = (cosinRunPackedTable p ins T).map some := by
  apply Array.ext
  · simp
  · intro i hi hj
    have hr : cosinRunPackedRankAt p i<1 := cosinRunPackedRank_bound p _
    simp only [corMask,Array.getElem_map,Array.getElem_mapIdx,corReady,hr, true_or,ite_true]

theorem cosinRunPacked_changed (ins : Array (Array (Option TV))) (T pass : ℕ)
    (hp : pass<1) :
    corChanged (cosinRunPackedRankAt p) pass (cosinRunPackedTable p ins T).size = true := by
  have hz : pass=0 := by omega
  subst pass
  apply decide_eq_true
  exact ⟨0,by simp,by rfl⟩

theorem cosinRunPackedSchedule (ins : Array (Array (Option TV))) (T : ℕ) :
    runSchedule (cosinRunPackedRaw p) ins T = (cosinRunPackedTable p ins T).map some := by
  let table := cosinRunPackedTable p ins T
  let states := fun pass => corMask table (cosinRunPackedRankAt p) pass 0
  have hs : table.size = (cosinRunPackedRaw p).blocks.length := by
    simp [table,cosinRunPackedRaw]
  have hl : (cosinRunPackedRaw p).blocks.length = 20 := by simp [cosinRunPackedRaw]
  have h := runSchedule_of_scans (cosinRunPackedRaw p) ins T
    (1) states (by omega)
    (by simp [states,corMask_zero,hs])
    (by
      intro pass hp
      have h := corScan (cosinRunPackedRaw p) ins T table (cosinRunPackedRankAt p) pass hs
        (cosinRunPackedEquations p ins T)
        (cosinRunPacked_ready p ins T pass)
        (cosinRunPacked_blocked p ins T pass)
      rw [cosinRunPacked_changed p ins T pass hp] at h
      exact h)
    (by simp [states,hs])
    (by
      intro i hi
      have hit : i<table.size := by omega
      change ((corMask table (cosinRunPackedRankAt p) (1) 0)[i]!).isSome=true
      rw [cosinRunPacked_complete]
      change ((table.map some)[i]!).isSome=true
      rw [getElem!_pos _ i (by simpa using hit)]
      simp)
  simpa [states,table,cosinRunPacked_complete] using h

end Casper.Blocks
