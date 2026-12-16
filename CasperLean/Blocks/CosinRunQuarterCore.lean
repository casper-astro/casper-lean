/- Scheduler certificates in the original cosinRunQuarter block order. -/
import CasperLean.Blocks.CosinRunQuarterStreams
import CasperLean.Blocks.ConvertOfRunLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Convert

variable (p : CosinP) (q : Bool)

private theorem csq_mapM_some {α β : Type} (xs : List α) (f : α → Option β) (g : α → β)
    (h : ∀ x ∈ xs, f x = some (g x)) : xs.mapM f = some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [h x (by simp),ih (fun y hy => h y (by simp [hy]))]

private theorem csq_mapM_congr_mem {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ a ∈ xs, f a = g a) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.mapM_cons, List.mapM_cons, h a (by simp),
      ih (fun x hx => h x (by simp [hx]))]

private theorem csq_range_get (xs : List (AC × ℕ)) :
    (List.range xs.length).map (fun j => xs.getD j (.theta,1)) = xs := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp [List.getD,List.getElem?_eq_getElem hj']

theorem cosinRunQuarterRaw_inputs (T : ℕ) (st : RunState) (key : AC) (hk : key ∈ cosinRunQuarterNodes) :
    runInputs (cosinRunQuarterRaw p q) T st (cosinRunQuarterIndex key) =
      (cosinRunQuarterDeps key).mapM (fun v => (st[cosinRunQuarterIndex v.1]!).map
        fun o => cosinRunAt o T (v.2-1)) := by
  unfold runInputs
  rw [cosinRunQuarterRaw_runPrim p q key hk,← cosinRunQuarterDeps_length p q key hk]
  conv_rhs => rw [← csq_range_get (cosinRunQuarterDeps key)]
  simp only [List.mapM_map]
  apply csq_mapM_congr_mem
  intro j hj
  have hj' : j<(cosinRunQuarterDeps key).length := by simpa using List.mem_range.mp hj
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    cosinRunQuarterRaw_runDrivers p q key hk,List.getD,List.getElem?_eq_getElem hj',
    cosinRunAt]

def cosinRunQuarterTable (ins : Array (Array (Option TV))) (T : ℕ) : CORTable :=
  (cosinRunQuarterNodes).toArray.map (cosinRunQuarterValue p q ins T)

@[simp] theorem cosinRunQuarterTable_size (ins : Array (Array (Option TV))) (T : ℕ) :
    (cosinRunQuarterTable p q ins T).size = 23 := by
  simp [cosinRunQuarterTable]

theorem cosinRunQuarterTable_get (ins : Array (Array (Option TV))) (T : ℕ)
    (key : AC) (hk : key ∈ cosinRunQuarterNodes) :
    (cosinRunQuarterTable p q ins T)[cosinRunQuarterIndex key]? =
      some (cosinRunQuarterValue p q ins T key) := by
  simp [cosinRunQuarterTable,cosinRunQuarterIndex_node key hk]

theorem cosinRunQuarterIndex_bound (key : AC) (hk : key ∈ cosinRunQuarterNodes) :
    cosinRunQuarterIndex key < 23 := by
  have h := List.getElem?_eq_some_iff.mp (cosinRunQuarterIndex_node key hk)
  simpa using h.1

theorem cosinRunQuarterNode_index (i : ℕ) (hi : i<(cosinRunQuarterNodes).length) :
    cosinRunQuarterIndex (cosinRunQuarterNodes)[i] = i := by
  have h := congrArg (fun xs : List ℕ => xs[i]?) (cosinRunQuarterIndex_get)
  simpa [List.getElem?_eq_getElem hi,show i<23 by simpa using hi] using h

theorem cosinRunQuarterEquations (ins : Array (Array (Option TV))) (T : ℕ) :
    RunEquations (cosinRunQuarterRaw p q) ins T (cosinRunQuarterTable p q ins T) := by
  intro i hi
  have hiN : i<(cosinRunQuarterNodes).length := by simpa [cosinRunQuarterTable] using hi
  let key := (cosinRunQuarterNodes)[i]
  have hk : key ∈ cosinRunQuarterNodes := List.getElem_mem hiN
  have hidx : cosinRunQuarterIndex key = i := cosinRunQuarterNode_index i hiN
  have hin : runInputs (cosinRunQuarterRaw p q) T
      ((cosinRunQuarterTable p q ins T).map some) i =
      some ((cosinRunQuarterDeps key).map fun v =>
        cosinRunAt (cosinRunQuarterValue p q ins T v.1) T (v.2-1)) := by
    rw [← hidx,cosinRunQuarterRaw_inputs p q T _ key hk]
    apply csq_mapM_some
    intro v hv
    have hs := cosinRunQuarterDeps_mem key hk v hv
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,cosinRunQuarterTable_get p q ins T _ hs]
  refine ⟨_,hin,?_⟩
  have hval : (cosinRunQuarterTable p q ins T)[i] = cosinRunQuarterValue p q ins T key := by
    simp [cosinRunQuarterTable,key]
  rw [hval,← hidx,cosinRunQuarterRaw_runPrim p q key hk]
  exact cosinRunQuarterValue_equation p q ins T key hk

/-- Conversion waits for its later mux-delay node; the early address outport waits another scan. -/
def cosinRunQuarterRank (_p : CosinP) (_q : Bool) : AC → ℕ
  | .add => 3 | .convert2 => 2
  | .newAdd | .delay14 | .addSub | .mux | .negate => 1 | _ => 0

def cosinRunQuarterRankAt (p : CosinP) (q : Bool) (i : ℕ) : ℕ :=
  cosinRunQuarterRank p q ((cosinRunQuarterNodes)[i]?.getD .theta)

@[simp] theorem cosinRunQuarterRankAt_index (key : AC) (hk : key ∈ cosinRunQuarterNodes) :
    cosinRunQuarterRankAt p q (cosinRunQuarterIndex key) = cosinRunQuarterRank p q key := by
  simp [cosinRunQuarterRankAt,cosinRunQuarterIndex_node key hk]

set_option maxHeartbeats 1000000 in
theorem cosinRunQuarterDeps_ready (key : AC) (hk : key ∈ cosinRunQuarterNodes)
    (v : AC × ℕ) (hv : v ∈ cosinRunQuarterDeps key) :
    cosinRunQuarterRank p q v.1 < cosinRunQuarterRank p q key ∨
      (cosinRunQuarterRank p q v.1 = cosinRunQuarterRank p q key ∧ cosinRunQuarterIndex v.1 < cosinRunQuarterIndex key) := by
  cases key <;> simp [cosinRunQuarterNodes,cosinRunQuarterDeps] at hk hv
  all_goals rcases hv with rfl | rfl | rfl <;> simp [cosinRunQuarterRank,cosinRunQuarterIndex]

def cosinRunQuarterBlocker (_p : CosinP) (_q : Bool) : AC → AC × ℕ
  | .add => (.convert2,1) | .convert2 => (.mux,1) | .negate => (.delay2,1)
  | .newAdd => (.concat,1) | .delay14 => (.newAdd,1) | .addSub => (.newAdd,1) | .mux => (.delay14,1) | _ => (.theta,1)

theorem cosinRunQuarterBlocker_spec (key : AC) (hk : key ∈ cosinRunQuarterNodes)
    (pass : ℕ) (hr : pass<cosinRunQuarterRank p q key) :
    cosinRunQuarterBlocker p q key ∈ cosinRunQuarterDeps key ∧
      ¬(cosinRunQuarterRank p q (cosinRunQuarterBlocker p q key).1 < pass ∨
        (cosinRunQuarterRank p q (cosinRunQuarterBlocker p q key).1 = pass ∧
          cosinRunQuarterIndex (cosinRunQuarterBlocker p q key).1 < cosinRunQuarterIndex key)) := by
  cases key <;> simp [cosinRunQuarterNodes,cosinRunQuarterRank] at hk hr
  all_goals have hp : pass≤2 := by omega
  all_goals interval_cases pass
  all_goals simp_all [cosinRunQuarterBlocker,cosinRunQuarterDeps,cosinRunQuarterRank,cosinRunQuarterIndex]

private theorem csq_mapM_none {α β : Type} (xs : List α) (f : α → Option β)
    (x : α) (hx : x ∈ xs) (hf : f x = none) : xs.mapM f = none := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [hf]
    · simp [ih hx]

theorem cosinRunQuarter_ready (ins : Array (Array (Option TV))) (T pass i : ℕ)
    (hi : i<(cosinRunQuarterTable p q ins T).size)
    (hr : cosinRunQuarterRankAt p q i=pass) :
    runInputs (cosinRunQuarterRaw p q) T
      (corMask (cosinRunQuarterTable p q ins T) (cosinRunQuarterRankAt p q) pass i) i =
    runInputs (cosinRunQuarterRaw p q) T ((cosinRunQuarterTable p q ins T).map some) i := by
  have hiN : i<(cosinRunQuarterNodes).length := by simpa [cosinRunQuarterTable] using hi
  let key := (cosinRunQuarterNodes)[i]
  have hk : key ∈ cosinRunQuarterNodes := List.getElem_mem hiN
  have hidx : cosinRunQuarterIndex key = i := cosinRunQuarterNode_index i hiN
  rw [← hidx,cosinRunQuarterRankAt_index p q key hk] at hr
  rw [← hidx,cosinRunQuarterRaw_inputs p q T _ key hk,
    cosinRunQuarterRaw_inputs p q T _ key hk]
  apply csq_mapM_congr_mem
  intro v hv
  have hs := cosinRunQuarterDeps_mem key hk v hv
  have hready : corReady (cosinRunQuarterRankAt p q) pass (cosinRunQuarterIndex key) (cosinRunQuarterIndex v.1) := by
    simpa [corReady,cosinRunQuarterRankAt_index p q v.1 hs,← hr] using cosinRunQuarterDeps_ready p q key hk v hv
  rw [corMask_get]
  simp [hready,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    cosinRunQuarterTable_get p q ins T _ hs]

theorem cosinRunQuarter_blocked (ins : Array (Array (Option TV))) (T pass i : ℕ)
    (hi : i<(cosinRunQuarterTable p q ins T).size)
    (hr : pass<cosinRunQuarterRankAt p q i) :
    runInputs (cosinRunQuarterRaw p q) T
      (corMask (cosinRunQuarterTable p q ins T) (cosinRunQuarterRankAt p q) pass i) i = none := by
  have hiN : i<(cosinRunQuarterNodes).length := by simpa [cosinRunQuarterTable] using hi
  let key := (cosinRunQuarterNodes)[i]
  have hk : key ∈ cosinRunQuarterNodes := List.getElem_mem hiN
  have hidx : cosinRunQuarterIndex key = i := cosinRunQuarterNode_index i hiN
  rw [← hidx,cosinRunQuarterRankAt_index p q key hk] at hr
  rw [← hidx,cosinRunQuarterRaw_inputs p q T _ key hk]
  have hspec := cosinRunQuarterBlocker_spec p q key hk pass hr
  have hs := cosinRunQuarterDeps_mem key hk _ hspec.1
  apply csq_mapM_none _ _ (cosinRunQuarterBlocker p q key) hspec.1
  have hn : ¬corReady (cosinRunQuarterRankAt p q) pass (cosinRunQuarterIndex key)
      (cosinRunQuarterIndex (cosinRunQuarterBlocker p q key).1) := by
    simpa [corReady,cosinRunQuarterRankAt_index p q _ hs] using hspec.2
  simp [corMask_get,hn]

theorem cosinRunQuarterRank_bound (key : AC) :
    cosinRunQuarterRank p q key < 4 := by
  unfold cosinRunQuarterRank
  split <;> omega

theorem cosinRunQuarter_complete (ins : Array (Array (Option TV))) (T : ℕ) :
    corMask (cosinRunQuarterTable p q ins T) (cosinRunQuarterRankAt p q)
      (4) 0 = (cosinRunQuarterTable p q ins T).map some := by
  apply Array.ext
  · simp
  · intro i hi hj
    have hr : cosinRunQuarterRankAt p q i<4 := cosinRunQuarterRank_bound p q _
    simp only [corMask,Array.getElem_map,Array.getElem_mapIdx,corReady,hr, true_or,ite_true]

theorem cosinRunQuarter_changed (ins : Array (Array (Option TV))) (T pass : ℕ)
    (hp : pass<4) :
    corChanged (cosinRunQuarterRankAt p q) pass (cosinRunQuarterTable p q ins T).size = true := by
  apply decide_eq_true
  interval_cases pass
  · exact ⟨0,by simp,by rfl⟩
  · exact ⟨4,by simp,by rfl⟩
  · exact ⟨11,by simp,by rfl⟩
  · exact ⟨3,by simp,by rfl⟩

theorem cosinRunQuarterSchedule (ins : Array (Array (Option TV))) (T : ℕ) :
    runSchedule (cosinRunQuarterRaw p q) ins T = (cosinRunQuarterTable p q ins T).map some := by
  let table := cosinRunQuarterTable p q ins T
  let states := fun pass => corMask table (cosinRunQuarterRankAt p q) pass 0
  have hs : table.size = (cosinRunQuarterRaw p q).blocks.length := by
    simp [table,cosinRunQuarterRaw]
  have hl : (cosinRunQuarterRaw p q).blocks.length = 23 := by simp [cosinRunQuarterRaw]
  have h := runSchedule_of_scans (cosinRunQuarterRaw p q) ins T
    (4) states (by omega)
    (by simp [states,corMask_zero,hs])
    (by
      intro pass hp
      have h := corScan (cosinRunQuarterRaw p q) ins T table (cosinRunQuarterRankAt p q) pass hs
        (cosinRunQuarterEquations p q ins T)
        (cosinRunQuarter_ready p q ins T pass)
        (cosinRunQuarter_blocked p q ins T pass)
      rw [cosinRunQuarter_changed p q ins T pass hp] at h
      exact h)
    (by simp [states,hs])
    (by
      intro i hi
      have hit : i<table.size := by omega
      change ((corMask table (cosinRunQuarterRankAt p q) (4) 0)[i]!).isSome=true
      rw [cosinRunQuarter_complete]
      change ((table.map some)[i]!).isSome=true
      rw [getElem!_pos _ i (by simpa using hit)]
      simp)
  simpa [states,table,cosinRunQuarter_complete] using h

end Casper.Blocks
