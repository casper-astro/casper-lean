/- Scheduler certificates in the original butterfly block order. -/
import CasperLean.Blocks.ButterflyRunStreams
import CasperLean.Blocks.ConvertOfRunLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Convert

variable (p : ButterflyP) (quant ofl : ℤ)
    (twSem : Array (Array (Option TV)) → ℕ → Array (Array (Option TV)))

private theorem bf_mapM_some {α β : Type} (xs : List α) (f : α → Option β) (g : α → β)
    (h : ∀ x ∈ xs, f x = some (g x)) : xs.mapM f = some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [h x (by simp),ih (fun y hy => h y (by simp [hy]))]

private theorem bf_mapM_congr_mem {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ a ∈ xs, f a = g a) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.mapM_cons, List.mapM_cons, h a (by simp),
      ih (fun x hx => h x (by simp [hx]))]

private theorem bf_range_get (xs : List (BF × ℕ)) :
    (List.range xs.length).map (fun j => xs.getD j (.a,1)) = xs := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp [List.getD,List.getElem?_eq_getElem hj']

theorem butterflyRaw_inputs (T : ℕ) (st : RunState) (key : BF) (hk : key ∈ butterflyRunNodes p) :
    runInputs (butterflyRaw p quant ofl twSem) T st (butterflyRunIndex p key) =
      (butterflyRunDeps p key).mapM (fun v => (st[butterflyRunIndex p v.1]!).map
        fun o => butterflyRunAt o T (v.2-1)) := by
  unfold runInputs
  rw [butterflyRaw_runPrim p quant ofl twSem key hk,butterflyRunPrims_arity]
  conv_rhs => rw [← bf_range_get (butterflyRunDeps p key)]
  simp only [List.mapM_map,butterflyRunDeps_length]
  apply bf_mapM_congr_mem
  intro j hj
  have hj' : j<(butterflyRunDeps p key).length := by simpa using List.mem_range.mp hj
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    butterflyRaw_runDrivers p quant ofl twSem key hk,List.getD,List.getElem?_eq_getElem hj',
    butterflyRunAt]

def butterflyRunTable (ins : Array (Array (Option TV))) (T : ℕ) : CORTable :=
  (butterflyRunNodes p).toArray.map (butterflyRunValue p quant ofl twSem ins T)

@[simp] theorem butterflyRunTable_size (ins : Array (Array (Option TV))) (T : ℕ) :
    (butterflyRunTable p quant ofl twSem ins T).size = butterflyRunTail p+5 := by
  simp [butterflyRunTable]

theorem butterflyRunTable_get (ins : Array (Array (Option TV))) (T : ℕ)
    (key : BF) (hk : key ∈ butterflyRunNodes p) :
    (butterflyRunTable p quant ofl twSem ins T)[butterflyRunIndex p key]? =
      some (butterflyRunValue p quant ofl twSem ins T key) := by
  simp [butterflyRunTable,butterflyRunIndex_node p key hk]

theorem butterflyRunIndex_bound (key : BF) (hk : key ∈ butterflyRunNodes p) :
    butterflyRunIndex p key < butterflyRunTail p+5 := by
  have h := List.getElem?_eq_some_iff.mp (butterflyRunIndex_node p key hk)
  simpa using h.1

theorem butterflyRunNode_index (i : ℕ) (hi : i<(butterflyRunNodes p).length) :
    butterflyRunIndex p (butterflyRunNodes p)[i] = i := by
  have h := congrArg (fun xs : List ℕ => xs[i]?) (butterflyRunIndex_get p)
  simpa [List.getElem?_eq_getElem hi,show i<butterflyRunTail p+5 by simpa using hi] using h

theorem butterflyRunEquations (ins : Array (Array (Option TV))) (T : ℕ) :
    RunEquations (butterflyRaw p quant ofl twSem) ins T (butterflyRunTable p quant ofl twSem ins T) := by
  intro i hi
  have hiN : i<(butterflyRunNodes p).length := by simpa [butterflyRunTable] using hi
  let key := (butterflyRunNodes p)[i]
  have hk : key ∈ butterflyRunNodes p := List.getElem_mem hiN
  have hidx : butterflyRunIndex p key = i := butterflyRunNode_index p i hiN
  have hin : runInputs (butterflyRaw p quant ofl twSem) T
      ((butterflyRunTable p quant ofl twSem ins T).map some) i =
      some ((butterflyRunDeps p key).map fun v =>
        butterflyRunAt (butterflyRunValue p quant ofl twSem ins T v.1) T (v.2-1)) := by
    rw [← hidx,butterflyRaw_inputs p quant ofl twSem T _ key hk]
    apply bf_mapM_some
    intro v hv
    have hs := butterflyRunDeps_mem p key hk v hv
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,butterflyRunTable_get p quant ofl twSem ins T _ hs]
  refine ⟨_,hin,?_⟩
  have hval : (butterflyRunTable p quant ofl twSem ins T)[i] = butterflyRunValue p quant ofl twSem ins T key := by
    simp [butterflyRunTable,key]
  rw [hval,← hidx,butterflyRaw_runPrim p quant ofl twSem key hk]
  exact butterflyRunValue_equation p quant ofl twSem ins T key

/-- The converter waits one scan exactly when its source is drawn after it. -/
def butterflyRunConvertRank (p : ButterflyP) : ℕ :=
  if ¬p.bitgrowth ∧ (¬p.hardcodeShifts ∨ p.downshift) then 1 else 0

def butterflyRunRank (p : ButterflyP) : BF → ℕ
  | .apbw | .ambw | .of => butterflyRunConvertRank p+1
  | .syncOut => 1
  | .busConvert | .busExpand | .munge | .busRelational => butterflyRunConvertRank p
  | _ => 0

def butterflyRunRankAt (p : ButterflyP) (i : ℕ) : ℕ :=
  butterflyRunRank p ((butterflyRunNodes p)[i]?.getD .a)

@[simp] theorem butterflyRunRankAt_index (key : BF) (hk : key ∈ butterflyRunNodes p) :
    butterflyRunRankAt p (butterflyRunIndex p key) = butterflyRunRank p key := by
  simp [butterflyRunRankAt,butterflyRunIndex_node p key hk]

set_option maxHeartbeats 1000000 in
theorem butterflyRunDeps_ready (key : BF) (hk : key ∈ butterflyRunNodes p)
    (v : BF × ℕ) (hv : v ∈ butterflyRunDeps p key) :
    butterflyRunRank p v.1 < butterflyRunRank p key ∨
      (butterflyRunRank p v.1 = butterflyRunRank p key ∧ butterflyRunIndex p v.1 < butterflyRunIndex p key) := by
  cases key <;> cases hb : p.bitgrowth <;> cases hh : p.hardcodeShifts <;> cases hd : p.downshift
  all_goals simp [butterflyRunNodes,hb,hh,hd] at hk
  all_goals simp [butterflyRunDeps,hb,hh,hd] at hv
  all_goals rcases hv with rfl | rfl | rfl
  all_goals simp [butterflyRunRank,butterflyRunConvertRank,butterflyRunIndex,butterflyRunTail,hb,hh,hd]

def butterflyRunBlocker (p : ButterflyP) : BF → BF × ℕ
  | .apbw => (.busExpand,1) | .ambw => (.busExpand,2) | .of => (.busRelational,1)
  | .syncOut => (.delay0,1)
  | .busConvert => if ¬p.bitgrowth ∧ ¬p.hardcodeShifts then (.mux,1)
      else if ¬p.bitgrowth ∧ p.downshift then (.busScale,1) else (.concat,1)
  | .busExpand => (.busConvert,1) | .munge => (.busConvert,2)
  | .busRelational => (.munge,1) | _ => (.a,1)

set_option maxHeartbeats 1000000 in
theorem butterflyRunBlocker_spec (key : BF) (pass : ℕ) (hr : pass<butterflyRunRank p key) :
    butterflyRunBlocker p key ∈ butterflyRunDeps p key ∧
      ¬(butterflyRunRank p (butterflyRunBlocker p key).1 < pass ∨
        (butterflyRunRank p (butterflyRunBlocker p key).1 = pass ∧
          butterflyRunIndex p (butterflyRunBlocker p key).1 < butterflyRunIndex p key)) := by
  cases key <;> cases hb : p.bitgrowth <;> cases hh : p.hardcodeShifts <;> cases hd : p.downshift
  all_goals simp [butterflyRunRank,butterflyRunConvertRank,hb,hh,hd] at hr
  all_goals have hp : pass≤1 := by omega
  all_goals interval_cases pass
  all_goals simp_all [butterflyRunBlocker,butterflyRunDeps,butterflyRunRank,butterflyRunConvertRank,
    butterflyRunIndex,butterflyRunTail]

private theorem bf_mapM_none {α β : Type} (xs : List α) (f : α → Option β)
    (x : α) (hx : x ∈ xs) (hf : f x = none) : xs.mapM f = none := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [hf]
    · simp [ih hx]

theorem butterflyRun_ready (ins : Array (Array (Option TV))) (T pass i : ℕ)
    (hi : i<(butterflyRunTable p quant ofl twSem ins T).size)
    (hr : butterflyRunRankAt p i=pass) :
    runInputs (butterflyRaw p quant ofl twSem) T
      (corMask (butterflyRunTable p quant ofl twSem ins T) (butterflyRunRankAt p) pass i) i =
    runInputs (butterflyRaw p quant ofl twSem) T ((butterflyRunTable p quant ofl twSem ins T).map some) i := by
  have hiN : i<(butterflyRunNodes p).length := by simpa [butterflyRunTable] using hi
  let key := (butterflyRunNodes p)[i]
  have hk : key ∈ butterflyRunNodes p := List.getElem_mem hiN
  have hidx : butterflyRunIndex p key = i := butterflyRunNode_index p i hiN
  rw [← hidx,butterflyRunRankAt_index p key hk] at hr
  rw [← hidx,butterflyRaw_inputs p quant ofl twSem T _ key hk,
    butterflyRaw_inputs p quant ofl twSem T _ key hk]
  apply bf_mapM_congr_mem
  intro v hv
  have hs := butterflyRunDeps_mem p key hk v hv
  have hready : corReady (butterflyRunRankAt p) pass (butterflyRunIndex p key) (butterflyRunIndex p v.1) := by
    simpa [corReady,butterflyRunRankAt_index p v.1 hs,← hr] using butterflyRunDeps_ready p key hk v hv
  rw [corMask_get]
  simp [hready,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    butterflyRunTable_get p quant ofl twSem ins T _ hs]

theorem butterflyRun_blocked (ins : Array (Array (Option TV))) (T pass i : ℕ)
    (hi : i<(butterflyRunTable p quant ofl twSem ins T).size)
    (hr : pass<butterflyRunRankAt p i) :
    runInputs (butterflyRaw p quant ofl twSem) T
      (corMask (butterflyRunTable p quant ofl twSem ins T) (butterflyRunRankAt p) pass i) i = none := by
  have hiN : i<(butterflyRunNodes p).length := by simpa [butterflyRunTable] using hi
  let key := (butterflyRunNodes p)[i]
  have hk : key ∈ butterflyRunNodes p := List.getElem_mem hiN
  have hidx : butterflyRunIndex p key = i := butterflyRunNode_index p i hiN
  rw [← hidx,butterflyRunRankAt_index p key hk] at hr
  rw [← hidx,butterflyRaw_inputs p quant ofl twSem T _ key hk]
  have hspec := butterflyRunBlocker_spec p key pass hr
  have hs := butterflyRunDeps_mem p key hk _ hspec.1
  apply bf_mapM_none _ _ (butterflyRunBlocker p key) hspec.1
  have hn : ¬corReady (butterflyRunRankAt p) pass (butterflyRunIndex p key)
      (butterflyRunIndex p (butterflyRunBlocker p key).1) := by
    simpa [corReady,butterflyRunRankAt_index p _ hs] using hspec.2
  simp [corMask_get,hn]

theorem butterflyRunRank_bound (key : BF) :
    butterflyRunRank p key < butterflyRunConvertRank p+2 := by
  cases key <;> simp [butterflyRunRank]

theorem butterflyRun_complete (ins : Array (Array (Option TV))) (T : ℕ) :
    corMask (butterflyRunTable p quant ofl twSem ins T) (butterflyRunRankAt p)
      (butterflyRunConvertRank p+2) 0 = (butterflyRunTable p quant ofl twSem ins T).map some := by
  apply Array.ext
  · simp
  · intro i hi hj
    have hr : butterflyRunRankAt p i<butterflyRunConvertRank p+2 := butterflyRunRank_bound p _
    simp [corMask,corReady,hr]

theorem butterflyRun_changed (ins : Array (Array (Option TV))) (T pass : ℕ)
    (hp : pass<butterflyRunConvertRank p+2) :
    corChanged (butterflyRunRankAt p) pass (butterflyRunTable p quant ofl twSem ins T).size = true := by
  have hc : butterflyRunConvertRank p≤1 := by unfold butterflyRunConvertRank; split_ifs <;> omega
  have ht : 14≤butterflyRunTail p := by unfold butterflyRunTail; split_ifs <;> omega
  have hb : pass≤2 := by omega
  apply decide_eq_true
  interval_cases pass
  · refine ⟨0,by simp only [butterflyRunTable_size]; omega,?_⟩
    simp [butterflyRunRankAt,butterflyRunNodes,butterflyRunRank]
  · refine ⟨7,by simp only [butterflyRunTable_size]; omega,?_⟩
    simp [butterflyRunRankAt,butterflyRunNodes,butterflyRunRank]
  · have h1 : butterflyRunConvertRank p=1 := by omega
    refine ⟨4,by simp only [butterflyRunTable_size]; omega,?_⟩
    simp [butterflyRunRankAt,butterflyRunNodes,butterflyRunRank,h1]

theorem butterflyRunSchedule (ins : Array (Array (Option TV))) (T : ℕ) :
    runSchedule (butterflyRaw p quant ofl twSem) ins T = (butterflyRunTable p quant ofl twSem ins T).map some := by
  let table := butterflyRunTable p quant ofl twSem ins T
  let states := fun pass => corMask table (butterflyRunRankAt p) pass 0
  have hs : table.size = (butterflyRaw p quant ofl twSem).blocks.length := by
    simp [table,butterflyRaw_blocks]
  have hc : butterflyRunConvertRank p≤1 := by unfold butterflyRunConvertRank; split_ifs <;> omega
  have hl : (butterflyRaw p quant ofl twSem).blocks.length = butterflyRunTail p+5 := by simp [butterflyRaw_blocks]
  have h := runSchedule_of_scans (butterflyRaw p quant ofl twSem) ins T
    (butterflyRunConvertRank p+2) states (by omega)
    (by simp [states,corMask_zero,hs])
    (by
      intro pass hp
      have h := corScan (butterflyRaw p quant ofl twSem) ins T table (butterflyRunRankAt p) pass hs
        (butterflyRunEquations p quant ofl twSem ins T)
        (butterflyRun_ready p quant ofl twSem ins T pass)
        (butterflyRun_blocked p quant ofl twSem ins T pass)
      rw [butterflyRun_changed p quant ofl twSem ins T pass hp] at h
      exact h)
    (by simp [states,hs])
    (by
      intro i hi
      have hit : i<table.size := by omega
      change ((corMask table (butterflyRunRankAt p) (butterflyRunConvertRank p+2) 0)[i]!).isSome=true
      rw [butterflyRun_complete]
      change ((table.map some)[i]!).isSome=true
      rw [getElem!_pos _ i (by simpa using hit)]
      simp)
  simpa [states,table,butterflyRun_complete] using h

end Casper.Blocks
