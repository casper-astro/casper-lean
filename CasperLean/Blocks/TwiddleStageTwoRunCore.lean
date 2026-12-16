/- Scheduler certificates in the original twiddleStageTwo block order. -/
import CasperLean.Blocks.TwiddleStageTwoRunStreams
import CasperLean.Blocks.ConvertOfRunLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Convert

variable (p : TwiddleP)

private theorem ts2_mapM_some {α β : Type} (xs : List α) (f : α → Option β) (g : α → β)
    (h : ∀ x ∈ xs, f x = some (g x)) : xs.mapM f = some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [h x (by simp),ih (fun y hy => h y (by simp [hy]))]

private theorem ts2_mapM_congr_mem {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ a ∈ xs, f a = g a) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.mapM_cons, List.mapM_cons, h a (by simp),
      ih (fun x hx => h x (by simp [hx]))]

private theorem ts2_range_get (xs : List (TW × ℕ)) :
    (List.range xs.length).map (fun j => xs.getD j (.ai,1)) = xs := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp [List.getD,List.getElem?_eq_getElem hj']

theorem twiddleStageTwoRaw_inputs (T : ℕ) (st : RunState) (key : TW) (hk : key ∈ twiddleStageTwoNodes p) :
    runInputs (twiddleStageTwoRaw p) T st (twiddleStageTwoIndex key) =
      (twiddleStageTwoDeps p key).mapM (fun v => (st[twiddleStageTwoIndex v.1]!).map
        fun o => twiddleStageTwoRunAt o T (v.2-1)) := by
  unfold runInputs
  rw [twiddleStageTwoRaw_runPrim p key hk,← twiddleStageTwoDeps_length p key hk]
  conv_rhs => rw [← ts2_range_get (twiddleStageTwoDeps p key)]
  simp only [List.mapM_map]
  apply ts2_mapM_congr_mem
  intro j hj
  have hj' : j<(twiddleStageTwoDeps p key).length := by simpa using List.mem_range.mp hj
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    twiddleStageTwoRaw_runDrivers p key hk,List.getD,List.getElem?_eq_getElem hj',
    twiddleStageTwoRunAt]

def twiddleStageTwoRunTable (ins : Array (Array (Option TV))) (T : ℕ) : CORTable :=
  (twiddleStageTwoNodes p).toArray.map (twiddleStageTwoRunValue p ins T)

@[simp] theorem twiddleStageTwoRunTable_size (ins : Array (Array (Option TV))) (T : ℕ) :
    (twiddleStageTwoRunTable p ins T).size = (if p.async then 27 else 23) := by
  simp [twiddleStageTwoRunTable]

theorem twiddleStageTwoRunTable_get (ins : Array (Array (Option TV))) (T : ℕ)
    (key : TW) (hk : key ∈ twiddleStageTwoNodes p) :
    (twiddleStageTwoRunTable p ins T)[twiddleStageTwoIndex key]? =
      some (twiddleStageTwoRunValue p ins T key) := by
  simp [twiddleStageTwoRunTable,twiddleStageTwoIndex_node p key hk]

theorem twiddleStageTwoIndex_bound (key : TW) (hk : key ∈ twiddleStageTwoNodes p) :
    twiddleStageTwoIndex key < (if p.async then 27 else 23) := by
  have h := List.getElem?_eq_some_iff.mp (twiddleStageTwoIndex_node p key hk)
  simpa using h.1

theorem twiddleStageTwoRunNode_index (i : ℕ) (hi : i<(twiddleStageTwoNodes p).length) :
    twiddleStageTwoIndex (twiddleStageTwoNodes p)[i] = i := by
  have h := congrArg (fun xs : List ℕ => xs[i]?) (twiddleStageTwoIndex_get p)
  simpa [List.getElem?_eq_getElem hi,show i<(if p.async then 27 else 23) by simpa using hi] using h

theorem twiddleStageTwoRunEquations (ins : Array (Array (Option TV))) (T : ℕ) :
    RunEquations (twiddleStageTwoRaw p) ins T (twiddleStageTwoRunTable p ins T) := by
  intro i hi
  have hiN : i<(twiddleStageTwoNodes p).length := by simpa [twiddleStageTwoRunTable] using hi
  let key := (twiddleStageTwoNodes p)[i]
  have hk : key ∈ twiddleStageTwoNodes p := List.getElem_mem hiN
  have hidx : twiddleStageTwoIndex key = i := twiddleStageTwoRunNode_index p i hiN
  have hin : runInputs (twiddleStageTwoRaw p) T
      ((twiddleStageTwoRunTable p ins T).map some) i =
      some ((twiddleStageTwoDeps p key).map fun v =>
        twiddleStageTwoRunAt (twiddleStageTwoRunValue p ins T v.1) T (v.2-1)) := by
    rw [← hidx,twiddleStageTwoRaw_inputs p T _ key hk]
    apply ts2_mapM_some
    intro v hv
    have hs := twiddleStageTwoDeps_mem p key hk v hv
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,twiddleStageTwoRunTable_get p ins T _ hs]
  refine ⟨_,hin,?_⟩
  have hval : (twiddleStageTwoRunTable p ins T)[i] = twiddleStageTwoRunValue p ins T key := by
    simp [twiddleStageTwoRunTable,key]
  rw [hval,← hidx,twiddleStageTwoRaw_runPrim p key hk]
  exact twiddleStageTwoRunValue_equation p ins T key hk

/-- The second scan resolves the counter and its data-selection descendants. -/
def twiddleStageTwoRunRank (_p : TwiddleP) : TW → ℕ
  | .counter | .slice | .mux0 | .delay 2 | .mux1 | .busCreate | .mungeOut | .bwo => 1
  | _ => 0

def twiddleStageTwoRunRankAt (p : TwiddleP) (i : ℕ) : ℕ :=
  twiddleStageTwoRunRank p ((twiddleStageTwoNodes p)[i]?.getD .ai)

@[simp] theorem twiddleStageTwoRunRankAt_index (key : TW) (hk : key ∈ twiddleStageTwoNodes p) :
    twiddleStageTwoRunRankAt p (twiddleStageTwoIndex key) = twiddleStageTwoRunRank p key := by
  simp [twiddleStageTwoRunRankAt,twiddleStageTwoIndex_node p key hk]

set_option maxHeartbeats 1000000 in
theorem twiddleStageTwoDeps_ready (key : TW) (hk : key ∈ twiddleStageTwoNodes p)
    (v : TW × ℕ) (hv : v ∈ twiddleStageTwoDeps p key) :
    twiddleStageTwoRunRank p v.1 < twiddleStageTwoRunRank p key ∨
      (twiddleStageTwoRunRank p v.1 = twiddleStageTwoRunRank p key ∧ twiddleStageTwoIndex v.1 < twiddleStageTwoIndex key) := by
  cases ha : p.async <;> simp [twiddleStageTwoNodes,ha] at hk
  all_goals rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [twiddleStageTwoDeps,ha] at hv
  all_goals rcases hv with rfl | rfl | rfl
  all_goals simp [twiddleStageTwoRunRank,twiddleStageTwoIndex]

def twiddleStageTwoRunBlocker (_p : TwiddleP) : TW → TW × ℕ
  | .counter => (.delay 7,1) | .slice => (.counter,1) | .mux0 => (.slice,1)
  | .delay 2 => (.slice,1) | .mux1 => (.delay 2,1) | .busCreate => (.mux0,1)
  | .mungeOut => (.busCreate,1) | .bwo => (.mungeOut,1) | _ => (.ai,1)

set_option maxHeartbeats 1000000 in
theorem twiddleStageTwoRunBlocker_spec (key : TW) (hk : key ∈ twiddleStageTwoNodes p)
    (pass : ℕ) (hr : pass<twiddleStageTwoRunRank p key) :
    twiddleStageTwoRunBlocker p key ∈ twiddleStageTwoDeps p key ∧
      ¬(twiddleStageTwoRunRank p (twiddleStageTwoRunBlocker p key).1 < pass ∨
        (twiddleStageTwoRunRank p (twiddleStageTwoRunBlocker p key).1 = pass ∧
          twiddleStageTwoIndex (twiddleStageTwoRunBlocker p key).1 < twiddleStageTwoIndex key)) := by
  cases ha : p.async <;> simp [twiddleStageTwoNodes,ha] at hk
  all_goals rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [twiddleStageTwoRunRank] at hr
  all_goals subst pass
  all_goals simp [twiddleStageTwoRunBlocker,twiddleStageTwoDeps,twiddleStageTwoRunRank,
    twiddleStageTwoIndex,ha]

private theorem ts2_mapM_none {α β : Type} (xs : List α) (f : α → Option β)
    (x : α) (hx : x ∈ xs) (hf : f x = none) : xs.mapM f = none := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [hf]
    · simp [ih hx]

theorem twiddleStageTwoRun_ready (ins : Array (Array (Option TV))) (T pass i : ℕ)
    (hi : i<(twiddleStageTwoRunTable p ins T).size)
    (hr : twiddleStageTwoRunRankAt p i=pass) :
    runInputs (twiddleStageTwoRaw p) T
      (corMask (twiddleStageTwoRunTable p ins T) (twiddleStageTwoRunRankAt p) pass i) i =
    runInputs (twiddleStageTwoRaw p) T ((twiddleStageTwoRunTable p ins T).map some) i := by
  have hiN : i<(twiddleStageTwoNodes p).length := by simpa [twiddleStageTwoRunTable] using hi
  let key := (twiddleStageTwoNodes p)[i]
  have hk : key ∈ twiddleStageTwoNodes p := List.getElem_mem hiN
  have hidx : twiddleStageTwoIndex key = i := twiddleStageTwoRunNode_index p i hiN
  rw [← hidx,twiddleStageTwoRunRankAt_index p key hk] at hr
  rw [← hidx,twiddleStageTwoRaw_inputs p T _ key hk,
    twiddleStageTwoRaw_inputs p T _ key hk]
  apply ts2_mapM_congr_mem
  intro v hv
  have hs := twiddleStageTwoDeps_mem p key hk v hv
  have hready : corReady (twiddleStageTwoRunRankAt p) pass (twiddleStageTwoIndex key) (twiddleStageTwoIndex v.1) := by
    simpa [corReady,twiddleStageTwoRunRankAt_index p v.1 hs,← hr] using twiddleStageTwoDeps_ready p key hk v hv
  rw [corMask_get]
  simp [hready,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    twiddleStageTwoRunTable_get p ins T _ hs]

theorem twiddleStageTwoRun_blocked (ins : Array (Array (Option TV))) (T pass i : ℕ)
    (hi : i<(twiddleStageTwoRunTable p ins T).size)
    (hr : pass<twiddleStageTwoRunRankAt p i) :
    runInputs (twiddleStageTwoRaw p) T
      (corMask (twiddleStageTwoRunTable p ins T) (twiddleStageTwoRunRankAt p) pass i) i = none := by
  have hiN : i<(twiddleStageTwoNodes p).length := by simpa [twiddleStageTwoRunTable] using hi
  let key := (twiddleStageTwoNodes p)[i]
  have hk : key ∈ twiddleStageTwoNodes p := List.getElem_mem hiN
  have hidx : twiddleStageTwoIndex key = i := twiddleStageTwoRunNode_index p i hiN
  rw [← hidx,twiddleStageTwoRunRankAt_index p key hk] at hr
  rw [← hidx,twiddleStageTwoRaw_inputs p T _ key hk]
  have hspec := twiddleStageTwoRunBlocker_spec p key hk pass hr
  have hs := twiddleStageTwoDeps_mem p key hk _ hspec.1
  apply ts2_mapM_none _ _ (twiddleStageTwoRunBlocker p key) hspec.1
  have hn : ¬corReady (twiddleStageTwoRunRankAt p) pass (twiddleStageTwoIndex key)
      (twiddleStageTwoIndex (twiddleStageTwoRunBlocker p key).1) := by
    simpa [corReady,twiddleStageTwoRunRankAt_index p _ hs] using hspec.2
  simp [corMask_get,hn]

theorem twiddleStageTwoRunRank_bound (key : TW) :
    twiddleStageTwoRunRank p key < 2 := by
  unfold twiddleStageTwoRunRank
  split <;> omega

theorem twiddleStageTwoRun_complete (ins : Array (Array (Option TV))) (T : ℕ) :
    corMask (twiddleStageTwoRunTable p ins T) (twiddleStageTwoRunRankAt p)
      (2) 0 = (twiddleStageTwoRunTable p ins T).map some := by
  apply Array.ext
  · simp
  · intro i hi hj
    have hr : twiddleStageTwoRunRankAt p i<2 := twiddleStageTwoRunRank_bound p _
    simp [corMask,corReady]
    omega

theorem twiddleStageTwoRun_changed (ins : Array (Array (Option TV))) (T pass : ℕ)
    (hp : pass<2) :
    corChanged (twiddleStageTwoRunRankAt p) pass (twiddleStageTwoRunTable p ins T).size = true := by
  apply decide_eq_true
  interval_cases pass
  · refine ⟨0,by cases ha : p.async <;> simp [ha],?_⟩
    simp [twiddleStageTwoRunRankAt,twiddleStageTwoNodes,twiddleStageTwoRunRank]
  · refine ⟨8,by cases ha : p.async <;> simp [ha],?_⟩
    simp [twiddleStageTwoRunRankAt,twiddleStageTwoNodes,twiddleStageTwoRunRank]

theorem twiddleStageTwoRunSchedule (ins : Array (Array (Option TV))) (T : ℕ) :
    runSchedule (twiddleStageTwoRaw p) ins T = (twiddleStageTwoRunTable p ins T).map some := by
  let table := twiddleStageTwoRunTable p ins T
  let states := fun pass => corMask table (twiddleStageTwoRunRankAt p) pass 0
  have hs : table.size = (twiddleStageTwoRaw p).blocks.length := by
    simp [table,twiddleStageTwoRaw]
  have hl : (twiddleStageTwoRaw p).blocks.length = (if p.async then 27 else 23) := by simp [twiddleStageTwoRaw]
  have h := runSchedule_of_scans (twiddleStageTwoRaw p) ins T
    (2) states (by omega)
    (by simp [states,corMask_zero,hs])
    (by
      intro pass hp
      have h := corScan (twiddleStageTwoRaw p) ins T table (twiddleStageTwoRunRankAt p) pass hs
        (twiddleStageTwoRunEquations p ins T)
        (twiddleStageTwoRun_ready p ins T pass)
        (twiddleStageTwoRun_blocked p ins T pass)
      rw [twiddleStageTwoRun_changed p ins T pass hp] at h
      exact h)
    (by simp [states,hs])
    (by
      intro i hi
      have hit : i<table.size := by omega
      change ((corMask table (twiddleStageTwoRunRankAt p) (2) 0)[i]!).isSome=true
      rw [twiddleStageTwoRun_complete]
      change ((table.map some)[i]!).isSome=true
      rw [getElem!_pos _ i (by simpa using hit)]
      simp)
  simpa [states,table,twiddleStageTwoRun_complete] using h

end Casper.Blocks
