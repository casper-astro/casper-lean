/- Scheduler certificates in the original cosinRunPackedHalf block order. -/
import CasperLean.Blocks.CosinRunPackedHalfStreams
import CasperLean.Blocks.ConvertOfRunLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Convert

variable (p : CosinP)

private theorem csph_mapM_some {α β : Type} (xs : List α) (f : α → Option β) (g : α → β)
    (h : ∀ x ∈ xs, f x = some (g x)) : xs.mapM f = some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [h x (by simp),ih (fun y hy => h y (by simp [hy]))]

private theorem csph_mapM_congr_mem {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ a ∈ xs, f a = g a) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.mapM_cons, List.mapM_cons, h a (by simp),
      ih (fun x hx => h x (by simp [hx]))]

private theorem csph_range_get (xs : List (CS × ℕ)) :
    (List.range xs.length).map (fun j => xs.getD j (.theta,1)) = xs := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp [List.getD,List.getElem?_eq_getElem hj']

theorem cosinRunPackedHalfRaw_inputs (T : ℕ) (st : RunState) (key : CS) (hk : key ∈ cosinRunPackedHalfNodes) :
    runInputs (cosinRunPackedHalfRaw p) T st (cosinRunPackedHalfIndex key) =
      (cosinRunPackedHalfDeps key).mapM (fun v => (st[cosinRunPackedHalfIndex v.1]!).map
        fun o => cosinRunAt o T (v.2-1)) := by
  unfold runInputs
  rw [cosinRunPackedHalfRaw_runPrim p key hk,← cosinRunPackedHalfDeps_length p key hk]
  conv_rhs => rw [← csph_range_get (cosinRunPackedHalfDeps key)]
  simp only [List.mapM_map]
  apply csph_mapM_congr_mem
  intro j hj
  have hj' : j<(cosinRunPackedHalfDeps key).length := by simpa using List.mem_range.mp hj
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    cosinRunPackedHalfRaw_runDrivers p key hk,List.getD,List.getElem?_eq_getElem hj',
    cosinRunAt]

def cosinRunPackedHalfTable (ins : Array (Array (Option TV))) (T : ℕ) : CORTable :=
  (cosinRunPackedHalfNodes).toArray.map (cosinRunPackedHalfValue p ins T)

@[simp] theorem cosinRunPackedHalfTable_size (ins : Array (Array (Option TV))) (T : ℕ) :
    (cosinRunPackedHalfTable p ins T).size = 20 := by
  simp [cosinRunPackedHalfTable]

theorem cosinRunPackedHalfTable_get (ins : Array (Array (Option TV))) (T : ℕ)
    (key : CS) (hk : key ∈ cosinRunPackedHalfNodes) :
    (cosinRunPackedHalfTable p ins T)[cosinRunPackedHalfIndex key]? =
      some (cosinRunPackedHalfValue p ins T key) := by
  simp [cosinRunPackedHalfTable,cosinRunPackedHalfIndex_node key hk]

theorem cosinRunPackedHalfIndex_bound (key : CS) (hk : key ∈ cosinRunPackedHalfNodes) :
    cosinRunPackedHalfIndex key < 20 := by
  have h := List.getElem?_eq_some_iff.mp (cosinRunPackedHalfIndex_node key hk)
  simpa using h.1

theorem cosinRunPackedHalfNode_index (i : ℕ) (hi : i<(cosinRunPackedHalfNodes).length) :
    cosinRunPackedHalfIndex (cosinRunPackedHalfNodes)[i] = i := by
  have h := congrArg (fun xs : List ℕ => xs[i]?) (cosinRunPackedHalfIndex_get)
  simpa [List.getElem?_eq_getElem hi,show i<20 by simpa using hi] using h

theorem cosinRunPackedHalfEquations (ins : Array (Array (Option TV))) (T : ℕ) :
    RunEquations (cosinRunPackedHalfRaw p) ins T (cosinRunPackedHalfTable p ins T) := by
  intro i hi
  have hiN : i<(cosinRunPackedHalfNodes).length := by simpa [cosinRunPackedHalfTable] using hi
  let key := (cosinRunPackedHalfNodes)[i]
  have hk : key ∈ cosinRunPackedHalfNodes := List.getElem_mem hiN
  have hidx : cosinRunPackedHalfIndex key = i := cosinRunPackedHalfNode_index i hiN
  have hin : runInputs (cosinRunPackedHalfRaw p) T
      ((cosinRunPackedHalfTable p ins T).map some) i =
      some ((cosinRunPackedHalfDeps key).map fun v =>
        cosinRunAt (cosinRunPackedHalfValue p ins T v.1) T (v.2-1)) := by
    rw [← hidx,cosinRunPackedHalfRaw_inputs p T _ key hk]
    apply csph_mapM_some
    intro v hv
    have hs := cosinRunPackedHalfDeps_mem key hk v hv
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,cosinRunPackedHalfTable_get p ins T _ hs]
  refine ⟨_,hin,?_⟩
  have hval : (cosinRunPackedHalfTable p ins T)[i] = cosinRunPackedHalfValue p ins T key := by
    simp [cosinRunPackedHalfTable,key]
  rw [hval,← hidx,cosinRunPackedHalfRaw_runPrim p key hk]
  exact cosinRunPackedHalfValue_equation p ins T key hk

/-- Every node in the packed parent is drawn after its drivers. -/
def cosinRunPackedHalfRank (_p : CosinP) (_key : CS) : ℕ := 0

def cosinRunPackedHalfRankAt (p : CosinP) (i : ℕ) : ℕ :=
  cosinRunPackedHalfRank p ((cosinRunPackedHalfNodes)[i]?.getD .theta)

@[simp] theorem cosinRunPackedHalfRankAt_index (key : CS) (hk : key ∈ cosinRunPackedHalfNodes) :
    cosinRunPackedHalfRankAt p (cosinRunPackedHalfIndex key) = cosinRunPackedHalfRank p key := by
  simp [cosinRunPackedHalfRankAt,cosinRunPackedHalfIndex_node key hk]

set_option maxHeartbeats 1000000 in
theorem cosinRunPackedHalfDeps_ready (key : CS) (hk : key ∈ cosinRunPackedHalfNodes)
    (v : CS × ℕ) (hv : v ∈ cosinRunPackedHalfDeps key) :
    cosinRunPackedHalfRank p v.1 < cosinRunPackedHalfRank p key ∨
      (cosinRunPackedHalfRank p v.1 = cosinRunPackedHalfRank p key ∧ cosinRunPackedHalfIndex v.1 < cosinRunPackedHalfIndex key) := by
  cases key <;> simp [cosinRunPackedHalfNodes,cosinRunPackedHalfDeps] at hk hv
  all_goals rcases hv with rfl | rfl | rfl
  all_goals simp [cosinRunPackedHalfRank,cosinRunPackedHalfIndex]

theorem cosinRunPackedHalf_ready (ins : Array (Array (Option TV))) (T pass i : ℕ)
    (hi : i<(cosinRunPackedHalfTable p ins T).size)
    (hr : cosinRunPackedHalfRankAt p i=pass) :
    runInputs (cosinRunPackedHalfRaw p) T
      (corMask (cosinRunPackedHalfTable p ins T) (cosinRunPackedHalfRankAt p) pass i) i =
    runInputs (cosinRunPackedHalfRaw p) T ((cosinRunPackedHalfTable p ins T).map some) i := by
  have hiN : i<(cosinRunPackedHalfNodes).length := by simpa [cosinRunPackedHalfTable] using hi
  let key := (cosinRunPackedHalfNodes)[i]
  have hk : key ∈ cosinRunPackedHalfNodes := List.getElem_mem hiN
  have hidx : cosinRunPackedHalfIndex key = i := cosinRunPackedHalfNode_index i hiN
  rw [← hidx,cosinRunPackedHalfRankAt_index p key hk] at hr
  rw [← hidx,cosinRunPackedHalfRaw_inputs p T _ key hk,
    cosinRunPackedHalfRaw_inputs p T _ key hk]
  apply csph_mapM_congr_mem
  intro v hv
  have hs := cosinRunPackedHalfDeps_mem key hk v hv
  have hready : corReady (cosinRunPackedHalfRankAt p) pass (cosinRunPackedHalfIndex key) (cosinRunPackedHalfIndex v.1) := by
    simpa [corReady,cosinRunPackedHalfRankAt_index p v.1 hs,← hr] using cosinRunPackedHalfDeps_ready p key hk v hv
  rw [corMask_get]
  simp [hready,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    cosinRunPackedHalfTable_get p ins T _ hs]

theorem cosinRunPackedHalf_blocked (ins : Array (Array (Option TV))) (T pass i : ℕ)
    (_hi : i<(cosinRunPackedHalfTable p ins T).size)
    (hr : pass<cosinRunPackedHalfRankAt p i) :
    runInputs (cosinRunPackedHalfRaw p) T
      (corMask (cosinRunPackedHalfTable p ins T) (cosinRunPackedHalfRankAt p) pass i) i = none := by
  simp [cosinRunPackedHalfRankAt,cosinRunPackedHalfRank] at hr

theorem cosinRunPackedHalfRank_bound (key : CS) : cosinRunPackedHalfRank p key < 1 := by
  simp [cosinRunPackedHalfRank]

theorem cosinRunPackedHalf_complete (ins : Array (Array (Option TV))) (T : ℕ) :
    corMask (cosinRunPackedHalfTable p ins T) (cosinRunPackedHalfRankAt p)
      (1) 0 = (cosinRunPackedHalfTable p ins T).map some := by
  apply Array.ext
  · simp
  · intro i hi hj
    have hr : cosinRunPackedHalfRankAt p i<1 := cosinRunPackedHalfRank_bound p _
    simp only [corMask,Array.getElem_map,Array.getElem_mapIdx,corReady,hr, true_or,ite_true]

theorem cosinRunPackedHalf_changed (ins : Array (Array (Option TV))) (T pass : ℕ)
    (hp : pass<1) :
    corChanged (cosinRunPackedHalfRankAt p) pass (cosinRunPackedHalfTable p ins T).size = true := by
  have hz : pass=0 := by omega
  subst pass
  apply decide_eq_true
  exact ⟨0,by simp,by rfl⟩

theorem cosinRunPackedHalfSchedule (ins : Array (Array (Option TV))) (T : ℕ) :
    runSchedule (cosinRunPackedHalfRaw p) ins T = (cosinRunPackedHalfTable p ins T).map some := by
  let table := cosinRunPackedHalfTable p ins T
  let states := fun pass => corMask table (cosinRunPackedHalfRankAt p) pass 0
  have hs : table.size = (cosinRunPackedHalfRaw p).blocks.length := by
    simp [table,cosinRunPackedHalfRaw]
  have hl : (cosinRunPackedHalfRaw p).blocks.length = 20 := by simp [cosinRunPackedHalfRaw]
  have h := runSchedule_of_scans (cosinRunPackedHalfRaw p) ins T
    (1) states (by omega)
    (by simp [states,corMask_zero,hs])
    (by
      intro pass hp
      have h := corScan (cosinRunPackedHalfRaw p) ins T table (cosinRunPackedHalfRankAt p) pass hs
        (cosinRunPackedHalfEquations p ins T)
        (cosinRunPackedHalf_ready p ins T pass)
        (cosinRunPackedHalf_blocked p ins T pass)
      rw [cosinRunPackedHalf_changed p ins T pass hp] at h
      exact h)
    (by simp [states,hs])
    (by
      intro i hi
      have hit : i<table.size := by omega
      change ((corMask table (cosinRunPackedHalfRankAt p) (1) 0)[i]!).isSome=true
      rw [cosinRunPackedHalf_complete]
      change ((table.map some)[i]!).isSome=true
      rw [getElem!_pos _ i (by simpa using hit)]
      simp)
  simpa [states,table,cosinRunPackedHalf_complete] using h

end Casper.Blocks
