/- Scheduler certificates in the original cosinRunDirect block order. -/
import CasperLean.Blocks.CosinRunDirectStreams
import CasperLean.Blocks.ConvertOfRunLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Convert

variable (p : CosinP)

private theorem csd_mapM_some {α β : Type} (xs : List α) (f : α → Option β) (g : α → β)
    (h : ∀ x ∈ xs, f x = some (g x)) : xs.mapM f = some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [h x (by simp),ih (fun y hy => h y (by simp [hy]))]

private theorem csd_mapM_congr_mem {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ a ∈ xs, f a = g a) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.mapM_cons, List.mapM_cons, h a (by simp),
      ih (fun x hx => h x (by simp [hx]))]

private theorem csd_range_get (xs : List (AC × ℕ)) :
    (List.range xs.length).map (fun j => xs.getD j (.theta,1)) = xs := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp [List.getD,List.getElem?_eq_getElem hj']

theorem cosinRunDirectRaw_inputs (T : ℕ) (st : RunState) (key : AC) (hk : key ∈ cosinRunDirectNodes) :
    runInputs (cosinRunDirectRaw p) T st (cosinRunDirectIndex key) =
      (cosinRunDirectDeps key).mapM (fun v => (st[cosinRunDirectIndex v.1]!).map
        fun o => cosinRunAt o T (v.2-1)) := by
  unfold runInputs
  rw [cosinRunDirectRaw_runPrim p key hk,← cosinRunDirectDeps_length p key hk]
  conv_rhs => rw [← csd_range_get (cosinRunDirectDeps key)]
  simp only [List.mapM_map]
  apply csd_mapM_congr_mem
  intro j hj
  have hj' : j<(cosinRunDirectDeps key).length := by simpa using List.mem_range.mp hj
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    cosinRunDirectRaw_runDrivers p key hk,List.getD,List.getElem?_eq_getElem hj',
    cosinRunAt]

def cosinRunDirectTable (ins : Array (Array (Option TV))) (T : ℕ) : CORTable :=
  (cosinRunDirectNodes).toArray.map (cosinRunDirectValue p ins T)

@[simp] theorem cosinRunDirectTable_size (ins : Array (Array (Option TV))) (T : ℕ) :
    (cosinRunDirectTable p ins T).size = 11 := by
  simp [cosinRunDirectTable]

theorem cosinRunDirectTable_get (ins : Array (Array (Option TV))) (T : ℕ)
    (key : AC) (hk : key ∈ cosinRunDirectNodes) :
    (cosinRunDirectTable p ins T)[cosinRunDirectIndex key]? =
      some (cosinRunDirectValue p ins T key) := by
  simp [cosinRunDirectTable,cosinRunDirectIndex_node key hk]

theorem cosinRunDirectIndex_bound (key : AC) (hk : key ∈ cosinRunDirectNodes) :
    cosinRunDirectIndex key < 11 := by
  have h := List.getElem?_eq_some_iff.mp (cosinRunDirectIndex_node key hk)
  simpa using h.1

theorem cosinRunDirectNode_index (i : ℕ) (hi : i<(cosinRunDirectNodes).length) :
    cosinRunDirectIndex (cosinRunDirectNodes)[i] = i := by
  have h := congrArg (fun xs : List ℕ => xs[i]?) (cosinRunDirectIndex_get)
  simpa [List.getElem?_eq_getElem hi,show i<11 by simpa using hi] using h

theorem cosinRunDirectEquations (ins : Array (Array (Option TV))) (T : ℕ) :
    RunEquations (cosinRunDirectRaw p) ins T (cosinRunDirectTable p ins T) := by
  intro i hi
  have hiN : i<(cosinRunDirectNodes).length := by simpa [cosinRunDirectTable] using hi
  let key := (cosinRunDirectNodes)[i]
  have hk : key ∈ cosinRunDirectNodes := List.getElem_mem hiN
  have hidx : cosinRunDirectIndex key = i := cosinRunDirectNode_index i hiN
  have hin : runInputs (cosinRunDirectRaw p) T
      ((cosinRunDirectTable p ins T).map some) i =
      some ((cosinRunDirectDeps key).map fun v =>
        cosinRunAt (cosinRunDirectValue p ins T v.1) T (v.2-1)) := by
    rw [← hidx,cosinRunDirectRaw_inputs p T _ key hk]
    apply csd_mapM_some
    intro v hv
    have hs := cosinRunDirectDeps_mem key hk v hv
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,cosinRunDirectTable_get p ins T _ hs]
  refine ⟨_,hin,?_⟩
  have hval : (cosinRunDirectTable p ins T)[i] = cosinRunDirectValue p ins T key := by
    simp [cosinRunDirectTable,key]
  rw [hval,← hidx,cosinRunDirectRaw_runPrim p key hk]
  exact cosinRunDirectValue_equation p ins T key hk

/-- Conversion waits for its later mux-delay node; the early address outport waits another scan. -/
def cosinRunDirectRank (_p : CosinP) : AC → ℕ
  | .add => 2 | .convert2 | .negate => 1 | _ => 0

def cosinRunDirectRankAt (p : CosinP) (i : ℕ) : ℕ :=
  cosinRunDirectRank p ((cosinRunDirectNodes)[i]?.getD .theta)

@[simp] theorem cosinRunDirectRankAt_index (key : AC) (hk : key ∈ cosinRunDirectNodes) :
    cosinRunDirectRankAt p (cosinRunDirectIndex key) = cosinRunDirectRank p key := by
  simp [cosinRunDirectRankAt,cosinRunDirectIndex_node key hk]

set_option maxHeartbeats 1000000 in
theorem cosinRunDirectDeps_ready (key : AC) (hk : key ∈ cosinRunDirectNodes)
    (v : AC × ℕ) (hv : v ∈ cosinRunDirectDeps key) :
    cosinRunDirectRank p v.1 < cosinRunDirectRank p key ∨
      (cosinRunDirectRank p v.1 = cosinRunDirectRank p key ∧ cosinRunDirectIndex v.1 < cosinRunDirectIndex key) := by
  cases key <;> simp [cosinRunDirectNodes,cosinRunDirectDeps] at hk hv
  all_goals subst v
  all_goals simp [cosinRunDirectRank,cosinRunDirectIndex]

def cosinRunDirectBlocker (_p : CosinP) : AC → AC × ℕ
  | .add => (.convert2,1) | .convert2 => (.delay13,1) | .negate => (.invert,1) | _ => (.theta,1)

theorem cosinRunDirectBlocker_spec (key : AC) (hk : key ∈ cosinRunDirectNodes)
    (pass : ℕ) (hr : pass<cosinRunDirectRank p key) :
    cosinRunDirectBlocker p key ∈ cosinRunDirectDeps key ∧
      ¬(cosinRunDirectRank p (cosinRunDirectBlocker p key).1 < pass ∨
        (cosinRunDirectRank p (cosinRunDirectBlocker p key).1 = pass ∧
          cosinRunDirectIndex (cosinRunDirectBlocker p key).1 < cosinRunDirectIndex key)) := by
  cases key <;> simp [cosinRunDirectNodes,cosinRunDirectRank] at hk hr
  all_goals have hp : pass≤1 := by omega
  all_goals interval_cases pass
  all_goals simp_all [cosinRunDirectBlocker,cosinRunDirectDeps,cosinRunDirectRank,cosinRunDirectIndex]

private theorem csd_mapM_none {α β : Type} (xs : List α) (f : α → Option β)
    (x : α) (hx : x ∈ xs) (hf : f x = none) : xs.mapM f = none := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [hf]
    · simp [ih hx]

theorem cosinRunDirect_ready (ins : Array (Array (Option TV))) (T pass i : ℕ)
    (hi : i<(cosinRunDirectTable p ins T).size)
    (hr : cosinRunDirectRankAt p i=pass) :
    runInputs (cosinRunDirectRaw p) T
      (corMask (cosinRunDirectTable p ins T) (cosinRunDirectRankAt p) pass i) i =
    runInputs (cosinRunDirectRaw p) T ((cosinRunDirectTable p ins T).map some) i := by
  have hiN : i<(cosinRunDirectNodes).length := by simpa [cosinRunDirectTable] using hi
  let key := (cosinRunDirectNodes)[i]
  have hk : key ∈ cosinRunDirectNodes := List.getElem_mem hiN
  have hidx : cosinRunDirectIndex key = i := cosinRunDirectNode_index i hiN
  rw [← hidx,cosinRunDirectRankAt_index p key hk] at hr
  rw [← hidx,cosinRunDirectRaw_inputs p T _ key hk,
    cosinRunDirectRaw_inputs p T _ key hk]
  apply csd_mapM_congr_mem
  intro v hv
  have hs := cosinRunDirectDeps_mem key hk v hv
  have hready : corReady (cosinRunDirectRankAt p) pass (cosinRunDirectIndex key) (cosinRunDirectIndex v.1) := by
    simpa [corReady,cosinRunDirectRankAt_index p v.1 hs,← hr] using cosinRunDirectDeps_ready p key hk v hv
  rw [corMask_get]
  simp [hready,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    cosinRunDirectTable_get p ins T _ hs]

theorem cosinRunDirect_blocked (ins : Array (Array (Option TV))) (T pass i : ℕ)
    (hi : i<(cosinRunDirectTable p ins T).size)
    (hr : pass<cosinRunDirectRankAt p i) :
    runInputs (cosinRunDirectRaw p) T
      (corMask (cosinRunDirectTable p ins T) (cosinRunDirectRankAt p) pass i) i = none := by
  have hiN : i<(cosinRunDirectNodes).length := by simpa [cosinRunDirectTable] using hi
  let key := (cosinRunDirectNodes)[i]
  have hk : key ∈ cosinRunDirectNodes := List.getElem_mem hiN
  have hidx : cosinRunDirectIndex key = i := cosinRunDirectNode_index i hiN
  rw [← hidx,cosinRunDirectRankAt_index p key hk] at hr
  rw [← hidx,cosinRunDirectRaw_inputs p T _ key hk]
  have hspec := cosinRunDirectBlocker_spec p key hk pass hr
  have hs := cosinRunDirectDeps_mem key hk _ hspec.1
  apply csd_mapM_none _ _ (cosinRunDirectBlocker p key) hspec.1
  have hn : ¬corReady (cosinRunDirectRankAt p) pass (cosinRunDirectIndex key)
      (cosinRunDirectIndex (cosinRunDirectBlocker p key).1) := by
    simpa [corReady,cosinRunDirectRankAt_index p _ hs] using hspec.2
  simp [corMask_get,hn]

theorem cosinRunDirectRank_bound (key : AC) :
    cosinRunDirectRank p key < 3 := by
  unfold cosinRunDirectRank
  split <;> omega

theorem cosinRunDirect_complete (ins : Array (Array (Option TV))) (T : ℕ) :
    corMask (cosinRunDirectTable p ins T) (cosinRunDirectRankAt p)
      (3) 0 = (cosinRunDirectTable p ins T).map some := by
  apply Array.ext
  · simp
  · intro i hi hj
    have hr : cosinRunDirectRankAt p i<3 := cosinRunDirectRank_bound p _
    simp only [corMask,Array.getElem_map,Array.getElem_mapIdx,corReady,hr, true_or,ite_true]

theorem cosinRunDirect_changed (ins : Array (Array (Option TV))) (T pass : ℕ)
    (hp : pass<3) :
    corChanged (cosinRunDirectRankAt p) pass (cosinRunDirectTable p ins T).size = true := by
  apply decide_eq_true
  interval_cases pass
  · exact ⟨0,by simp,by rfl⟩
  · exact ⟨4,by simp,by rfl⟩
  · exact ⟨1,by simp,by rfl⟩

theorem cosinRunDirectSchedule (ins : Array (Array (Option TV))) (T : ℕ) :
    runSchedule (cosinRunDirectRaw p) ins T = (cosinRunDirectTable p ins T).map some := by
  let table := cosinRunDirectTable p ins T
  let states := fun pass => corMask table (cosinRunDirectRankAt p) pass 0
  have hs : table.size = (cosinRunDirectRaw p).blocks.length := by
    simp [table,cosinRunDirectRaw]
  have hl : (cosinRunDirectRaw p).blocks.length = 11 := by simp [cosinRunDirectRaw]
  have h := runSchedule_of_scans (cosinRunDirectRaw p) ins T
    (3) states (by omega)
    (by simp [states,corMask_zero,hs])
    (by
      intro pass hp
      have h := corScan (cosinRunDirectRaw p) ins T table (cosinRunDirectRankAt p) pass hs
        (cosinRunDirectEquations p ins T)
        (cosinRunDirect_ready p ins T pass)
        (cosinRunDirect_blocked p ins T pass)
      rw [cosinRunDirect_changed p ins T pass hp] at h
      exact h)
    (by simp [states,hs])
    (by
      intro i hi
      have hit : i<table.size := by omega
      change ((corMask table (cosinRunDirectRankAt p) (3) 0)[i]!).isSome=true
      rw [cosinRunDirect_complete]
      change ((table.map some)[i]!).isSome=true
      rw [getElem!_pos _ i (by simpa using hit)]
      simp)
  simpa [states,table,cosinRunDirect_complete] using h

end Casper.Blocks
