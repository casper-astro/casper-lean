/- Scheduler certificates in the original cosinRunHalf block order. -/
import CasperLean.Blocks.CosinRunHalfStreams
import CasperLean.Blocks.ConvertOfRunLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Convert

variable (p : CosinP) (q : Bool)

private theorem csh_mapM_some {α β : Type} (xs : List α) (f : α → Option β) (g : α → β)
    (h : ∀ x ∈ xs, f x = some (g x)) : xs.mapM f = some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [h x (by simp),ih (fun y hy => h y (by simp [hy]))]

private theorem csh_mapM_congr_mem {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ a ∈ xs, f a = g a) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.mapM_cons, List.mapM_cons, h a (by simp),
      ih (fun x hx => h x (by simp [hx]))]

private theorem csh_range_get (xs : List (AC × ℕ)) :
    (List.range xs.length).map (fun j => xs.getD j (.theta,1)) = xs := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp [List.getD,List.getElem?_eq_getElem hj']

theorem cosinRunHalfRaw_inputs (T : ℕ) (st : RunState) (key : AC) (hk : key ∈ cosinRunHalfNodes) :
    runInputs (cosinRunHalfRaw p q) T st (cosinRunHalfIndex key) =
      (cosinRunHalfDeps key).mapM (fun v => (st[cosinRunHalfIndex v.1]!).map
        fun o => cosinRunAt o T (v.2-1)) := by
  unfold runInputs
  rw [cosinRunHalfRaw_runPrim p q key hk,← cosinRunHalfDeps_length p q key hk]
  conv_rhs => rw [← csh_range_get (cosinRunHalfDeps key)]
  simp only [List.mapM_map]
  apply csh_mapM_congr_mem
  intro j hj
  have hj' : j<(cosinRunHalfDeps key).length := by simpa using List.mem_range.mp hj
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    cosinRunHalfRaw_runDrivers p q key hk,List.getD,List.getElem?_eq_getElem hj',
    cosinRunAt]

def cosinRunHalfTable (ins : Array (Array (Option TV))) (T : ℕ) : CORTable :=
  (cosinRunHalfNodes).toArray.map (cosinRunHalfValue p q ins T)

@[simp] theorem cosinRunHalfTable_size (ins : Array (Array (Option TV))) (T : ℕ) :
    (cosinRunHalfTable p q ins T).size = 19 := by
  simp [cosinRunHalfTable]

theorem cosinRunHalfTable_get (ins : Array (Array (Option TV))) (T : ℕ)
    (key : AC) (hk : key ∈ cosinRunHalfNodes) :
    (cosinRunHalfTable p q ins T)[cosinRunHalfIndex key]? =
      some (cosinRunHalfValue p q ins T key) := by
  simp [cosinRunHalfTable,cosinRunHalfIndex_node key hk]

theorem cosinRunHalfIndex_bound (key : AC) (hk : key ∈ cosinRunHalfNodes) :
    cosinRunHalfIndex key < 19 := by
  have h := List.getElem?_eq_some_iff.mp (cosinRunHalfIndex_node key hk)
  simpa using h.1

theorem cosinRunHalfNode_index (i : ℕ) (hi : i<(cosinRunHalfNodes).length) :
    cosinRunHalfIndex (cosinRunHalfNodes)[i] = i := by
  have h := congrArg (fun xs : List ℕ => xs[i]?) (cosinRunHalfIndex_get)
  simpa [List.getElem?_eq_getElem hi,show i<19 by simpa using hi] using h

theorem cosinRunHalfEquations (ins : Array (Array (Option TV))) (T : ℕ) :
    RunEquations (cosinRunHalfRaw p q) ins T (cosinRunHalfTable p q ins T) := by
  intro i hi
  have hiN : i<(cosinRunHalfNodes).length := by simpa [cosinRunHalfTable] using hi
  let key := (cosinRunHalfNodes)[i]
  have hk : key ∈ cosinRunHalfNodes := List.getElem_mem hiN
  have hidx : cosinRunHalfIndex key = i := cosinRunHalfNode_index i hiN
  have hin : runInputs (cosinRunHalfRaw p q) T
      ((cosinRunHalfTable p q ins T).map some) i =
      some ((cosinRunHalfDeps key).map fun v =>
        cosinRunAt (cosinRunHalfValue p q ins T v.1) T (v.2-1)) := by
    rw [← hidx,cosinRunHalfRaw_inputs p q T _ key hk]
    apply csh_mapM_some
    intro v hv
    have hs := cosinRunHalfDeps_mem key hk v hv
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,cosinRunHalfTable_get p q ins T _ hs]
  refine ⟨_,hin,?_⟩
  have hval : (cosinRunHalfTable p q ins T)[i] = cosinRunHalfValue p q ins T key := by
    simp [cosinRunHalfTable,key]
  rw [hval,← hidx,cosinRunHalfRaw_runPrim p q key hk]
  exact cosinRunHalfValue_equation p q ins T key hk

/-- Conversion waits for its later mux-delay node; the early address outport waits another scan. -/
def cosinRunHalfRank (_p : CosinP) (_q : Bool) : AC → ℕ
  | .add => 3 | .convert2 => 2
  | .newAdd | .delay14 | .delay13 | .negate => 1 | _ => 0

def cosinRunHalfRankAt (p : CosinP) (q : Bool) (i : ℕ) : ℕ :=
  cosinRunHalfRank p q ((cosinRunHalfNodes)[i]?.getD .theta)

@[simp] theorem cosinRunHalfRankAt_index (key : AC) (hk : key ∈ cosinRunHalfNodes) :
    cosinRunHalfRankAt p q (cosinRunHalfIndex key) = cosinRunHalfRank p q key := by
  simp [cosinRunHalfRankAt,cosinRunHalfIndex_node key hk]

set_option maxHeartbeats 1000000 in
theorem cosinRunHalfDeps_ready (key : AC) (hk : key ∈ cosinRunHalfNodes)
    (v : AC × ℕ) (hv : v ∈ cosinRunHalfDeps key) :
    cosinRunHalfRank p q v.1 < cosinRunHalfRank p q key ∨
      (cosinRunHalfRank p q v.1 = cosinRunHalfRank p q key ∧ cosinRunHalfIndex v.1 < cosinRunHalfIndex key) := by
  cases key <;> simp [cosinRunHalfNodes,cosinRunHalfDeps] at hk hv
  all_goals rcases hv with rfl | rfl <;> simp [cosinRunHalfRank,cosinRunHalfIndex]

def cosinRunHalfBlocker (_p : CosinP) (_q : Bool) : AC → AC × ℕ
  | .add => (.convert2,1) | .convert2 => (.delay13,1) | .negate => (.delay2,1)
  | .newAdd => (.concat,1) | .delay14 => (.newAdd,1) | .delay13 => (.delay14,1) | _ => (.theta,1)

theorem cosinRunHalfBlocker_spec (key : AC) (hk : key ∈ cosinRunHalfNodes)
    (pass : ℕ) (hr : pass<cosinRunHalfRank p q key) :
    cosinRunHalfBlocker p q key ∈ cosinRunHalfDeps key ∧
      ¬(cosinRunHalfRank p q (cosinRunHalfBlocker p q key).1 < pass ∨
        (cosinRunHalfRank p q (cosinRunHalfBlocker p q key).1 = pass ∧
          cosinRunHalfIndex (cosinRunHalfBlocker p q key).1 < cosinRunHalfIndex key)) := by
  cases key <;> simp [cosinRunHalfNodes,cosinRunHalfRank] at hk hr
  all_goals have hp : pass≤2 := by omega
  all_goals interval_cases pass
  all_goals simp_all [cosinRunHalfBlocker,cosinRunHalfDeps,cosinRunHalfRank,cosinRunHalfIndex]

private theorem csh_mapM_none {α β : Type} (xs : List α) (f : α → Option β)
    (x : α) (hx : x ∈ xs) (hf : f x = none) : xs.mapM f = none := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [hf]
    · simp [ih hx]

theorem cosinRunHalf_ready (ins : Array (Array (Option TV))) (T pass i : ℕ)
    (hi : i<(cosinRunHalfTable p q ins T).size)
    (hr : cosinRunHalfRankAt p q i=pass) :
    runInputs (cosinRunHalfRaw p q) T
      (corMask (cosinRunHalfTable p q ins T) (cosinRunHalfRankAt p q) pass i) i =
    runInputs (cosinRunHalfRaw p q) T ((cosinRunHalfTable p q ins T).map some) i := by
  have hiN : i<(cosinRunHalfNodes).length := by simpa [cosinRunHalfTable] using hi
  let key := (cosinRunHalfNodes)[i]
  have hk : key ∈ cosinRunHalfNodes := List.getElem_mem hiN
  have hidx : cosinRunHalfIndex key = i := cosinRunHalfNode_index i hiN
  rw [← hidx,cosinRunHalfRankAt_index p q key hk] at hr
  rw [← hidx,cosinRunHalfRaw_inputs p q T _ key hk,
    cosinRunHalfRaw_inputs p q T _ key hk]
  apply csh_mapM_congr_mem
  intro v hv
  have hs := cosinRunHalfDeps_mem key hk v hv
  have hready : corReady (cosinRunHalfRankAt p q) pass (cosinRunHalfIndex key) (cosinRunHalfIndex v.1) := by
    simpa [corReady,cosinRunHalfRankAt_index p q v.1 hs,← hr] using cosinRunHalfDeps_ready p q key hk v hv
  rw [corMask_get]
  simp [hready,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    cosinRunHalfTable_get p q ins T _ hs]

theorem cosinRunHalf_blocked (ins : Array (Array (Option TV))) (T pass i : ℕ)
    (hi : i<(cosinRunHalfTable p q ins T).size)
    (hr : pass<cosinRunHalfRankAt p q i) :
    runInputs (cosinRunHalfRaw p q) T
      (corMask (cosinRunHalfTable p q ins T) (cosinRunHalfRankAt p q) pass i) i = none := by
  have hiN : i<(cosinRunHalfNodes).length := by simpa [cosinRunHalfTable] using hi
  let key := (cosinRunHalfNodes)[i]
  have hk : key ∈ cosinRunHalfNodes := List.getElem_mem hiN
  have hidx : cosinRunHalfIndex key = i := cosinRunHalfNode_index i hiN
  rw [← hidx,cosinRunHalfRankAt_index p q key hk] at hr
  rw [← hidx,cosinRunHalfRaw_inputs p q T _ key hk]
  have hspec := cosinRunHalfBlocker_spec p q key hk pass hr
  have hs := cosinRunHalfDeps_mem key hk _ hspec.1
  apply csh_mapM_none _ _ (cosinRunHalfBlocker p q key) hspec.1
  have hn : ¬corReady (cosinRunHalfRankAt p q) pass (cosinRunHalfIndex key)
      (cosinRunHalfIndex (cosinRunHalfBlocker p q key).1) := by
    simpa [corReady,cosinRunHalfRankAt_index p q _ hs] using hspec.2
  simp [corMask_get,hn]

theorem cosinRunHalfRank_bound (key : AC) :
    cosinRunHalfRank p q key < 4 := by
  unfold cosinRunHalfRank
  split <;> omega

theorem cosinRunHalf_complete (ins : Array (Array (Option TV))) (T : ℕ) :
    corMask (cosinRunHalfTable p q ins T) (cosinRunHalfRankAt p q)
      (4) 0 = (cosinRunHalfTable p q ins T).map some := by
  apply Array.ext
  · simp
  · intro i hi hj
    have hr : cosinRunHalfRankAt p q i<4 := cosinRunHalfRank_bound p q _
    simp only [corMask,Array.getElem_map,Array.getElem_mapIdx,corReady,hr, true_or,ite_true]

theorem cosinRunHalf_changed (ins : Array (Array (Option TV))) (T pass : ℕ)
    (hp : pass<4) :
    corChanged (cosinRunHalfRankAt p q) pass (cosinRunHalfTable p q ins T).size = true := by
  apply decide_eq_true
  interval_cases pass
  · exact ⟨0,by simp,by rfl⟩
  · exact ⟨4,by simp,by rfl⟩
  · exact ⟨11,by simp,by rfl⟩
  · exact ⟨3,by simp,by rfl⟩

theorem cosinRunHalfSchedule (ins : Array (Array (Option TV))) (T : ℕ) :
    runSchedule (cosinRunHalfRaw p q) ins T = (cosinRunHalfTable p q ins T).map some := by
  let table := cosinRunHalfTable p q ins T
  let states := fun pass => corMask table (cosinRunHalfRankAt p q) pass 0
  have hs : table.size = (cosinRunHalfRaw p q).blocks.length := by
    simp [table,cosinRunHalfRaw]
  have hl : (cosinRunHalfRaw p q).blocks.length = 19 := by simp [cosinRunHalfRaw]
  have h := runSchedule_of_scans (cosinRunHalfRaw p q) ins T
    (4) states (by omega)
    (by simp [states,corMask_zero,hs])
    (by
      intro pass hp
      have h := corScan (cosinRunHalfRaw p q) ins T table (cosinRunHalfRankAt p q) pass hs
        (cosinRunHalfEquations p q ins T)
        (cosinRunHalf_ready p q ins T pass)
        (cosinRunHalf_blocked p q ins T pass)
      rw [cosinRunHalf_changed p q ins T pass hp] at h
      exact h)
    (by simp [states,hs])
    (by
      intro i hi
      have hit : i<table.size := by omega
      change ((corMask table (cosinRunHalfRankAt p q) (4) 0)[i]!).isSome=true
      rw [cosinRunHalf_complete]
      change ((table.map some)[i]!).isSome=true
      rw [getElem!_pos _ i (by simpa using hit)]
      simp)
  simpa [states,table,cosinRunHalf_complete] using h

end Casper.Blocks
