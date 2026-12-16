/- Four-pass certificate for the original order-two reorder runner. -/
import CasperLean.Blocks.ReorderRunOrder2Equations
import CasperLean.Core.RunScheduleLemmas
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def r2rank (j : ℕ) : ℕ :=
  if j=16 then 4 else if j ∈ [21,22,23] then 3 else if j ∈ [19,25] then 2 else 1

theorem r2rank_pos (j : ℕ) : 0 < r2rank j := by
  simp [r2rank]; split_ifs <;> omega

def r2state (tab : Array (Array (Array (Option TV)))) (k i : ℕ) : RunState :=
  (List.range 28).toArray.map fun j =>
    if r2rank j ≤ k ∨ (r2rank j = k + 1 ∧ j < i) then tab[j]? else none

theorem r2state_get (tab : Array (Array (Array (Option TV)))) (k i j : ℕ) (hj : j < 28) :
    (r2state tab k i)[j]! =
      if r2rank j ≤ k ∨ (r2rank j = k + 1 ∧ j < i) then tab[j]? else none := by
  simp [r2state,hj]

theorem r2state_zero (tab : Array (Array (Array (Option TV)))) :
    r2state tab 0 0 = Array.replicate 28 none := by
  apply Array.ext
  · simp [r2state]
  · intro j hj hj'
    have hj28 : j < 28 := by simpa [r2state] using hj
    simp [r2state]
    intro hz
    have hp := r2rank_pos j
    omega
def r2changed (k i : ℕ) : Bool := decide (∃ j, j < i ∧ r2rank j = k + 1)

theorem r2state_size (tab : Array (Array (Array (Option TV)))) (k i : ℕ) :
    (r2state tab k i).size = 28 := by simp [r2state]

theorem r2state_set (tab : Array (Array (Array (Option TV))))
    (hsize : tab.size = 28) (k i : ℕ) (hi : i < 28)
    (hrank : r2rank i = k + 1) :
    (r2state tab k i).set! i (some tab[i]!) = r2state tab k (i + 1) := by
  apply Array.ext_getElem?
  intro j
  by_cases hj : j < 28
  · rw [Array.getElem?_eq_some_getElem! _ j (by simpa [r2state_size] using hj),
      Array.getElem?_eq_some_getElem! _ j (by simpa [r2state_size] using hj)]
    apply congrArg some
    by_cases hji : j = i
    · subst j
      rw [Array.getElem!_set!_self _ _ _ (by simpa [r2state_size] using hi)]
      rw [r2state_get _ _ _ _ hi]
      simp [hrank, hsize, hi]
    · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hji)]
      rw [r2state_get _ _ _ _ hj, r2state_get _ _ _ _ hj]
      have hlt : j < i + 1 ↔ j < i := by omega
      simp only [hlt]
  · rw [Array.getElem?_eq_none (by simpa [r2state_size] using Nat.le_of_not_gt hj),
      Array.getElem?_eq_none (by simpa [r2state_size] using Nat.le_of_not_gt hj)]

example (map : List ℤ) (ml bl fl : ℕ) (bm : Bool) (T : ℕ)
    (tab : Array (Array (Array (Option TV)))) :
    runInputs (reorderSyncO2Raw map ml bl fl bm) T (r2state tab 0 16) 16 = none := by
  simp only [runInputs, reorderSyncO2Raw_drivers]
  simp [runPrim, reorderSyncO2Raw, Prim.arity, r2state_get, r2rank, reorderO2Drivers]

theorem r2Drivers_width (i : ℕ) (hi : i<28) : (reorderO2Drivers[i]!).size ≤ 3 := by
  interval_cases i <;> decide

theorem r2rank_edge (i j s q : ℕ) (hi : i < 28)
    (hd : (reorderO2Drivers[i]!)[j]?.getD none = some (s,q)) :
    s < 28 ∧ (r2rank s < r2rank i ∨ (r2rank s = r2rank i ∧ s < i)) := by
  have hj3 : j < 3 := by
    by_contra hn
    have hnone : (reorderO2Drivers[i]!)[j]? = none :=
      Array.getElem?_eq_none (by have hlen := r2Drivers_width i hi; omega)
    simp [hnone] at hd
  interval_cases i <;> interval_cases j <;>
    simp [reorderO2Drivers] at hd
  all_goals rcases hd with ⟨rfl,rfl⟩; decide

theorem r2Ready_inputs (map : List ℤ) (ml bl fl : ℕ) (bm : Bool)
    (T : ℕ) (tab : Array (Array (Array (Option TV)))) (hsize : tab.size = 28)
    (k i : ℕ) (hi : i < 28) (hrank : r2rank i = k + 1) :
    runInputs (reorderSyncO2Raw map ml bl fl bm) T (r2state tab k i) i =
      runInputs (reorderSyncO2Raw map ml bl fl bm) T (tab.map some) i := by
  apply runInputs_congr
  intro j hj s q hd
  have hd' : (reorderO2Drivers[i]!)[j]?.getD none = some (s,q) := by
    simpa [reorderSyncO2Raw_drivers] using hd
  obtain ⟨hs,hdep⟩ := r2rank_edge i j s q hi hd'
  have havail : r2rank s ≤ k ∨ (r2rank s = k + 1 ∧ s < i) := by omega
  rw [r2state_get tab k i s hs]
  simp [havail, hsize, hs]

theorem r2Step_ready (map : List ℤ) (ml bl fl : ℕ) (bm : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ)
    (tab : Array (Array (Array (Option TV)))) (hsize : tab.size=28)
    (heq : RunEquations (reorderSyncO2Raw map ml bl fl bm) ins T tab)
    (k i : ℕ) (hi : i<28) (hrank : r2rank i=k + 1) (changed : Bool) :
    runStep (reorderSyncO2Raw map ml bl fl bm) ins T (r2state tab k i,changed) i =
      (r2state tab k (i + 1),true) := by
  have htab : i<tab.size := by omega
  obtain ⟨srcs,hsrc,hval⟩ := heq i htab
  have hnone : (r2state tab k i)[i]! = none := by
    rw [r2state_get tab k i i hi]
    simp [hrank]
  rw [runStep, hnone, r2Ready_inputs map ml bl fl bm T tab hsize k i hi hrank, hsrc]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rw [← hval, ← getElem!_pos tab i htab]
  exact congrArg (fun st => (st,true)) (r2state_set tab hsize k i hi hrank)

theorem r2state_same (tab : Array (Array (Array (Option TV))))
    (k i : ℕ) (hrank : r2rank i ≠ k + 1) :
    r2state tab k i = r2state tab k (i + 1) := by
  apply Array.ext_getElem?
  intro j
  by_cases hj : j < 28
  · rw [Array.getElem?_eq_some_getElem! _ j (by simpa [r2state_size] using hj),
      Array.getElem?_eq_some_getElem! _ j (by simpa [r2state_size] using hj)]
    apply congrArg some
    rw [r2state_get _ _ _ _ hj, r2state_get _ _ _ _ hj]
    by_cases hji : j = i
    · subst j
      simp [hrank]
    · have hlt : j < i + 1 ↔ j < i := by omega
      simp only [hlt]
  · rw [Array.getElem?_eq_none (by simpa [r2state_size] using Nat.le_of_not_gt hj),
      Array.getElem?_eq_none (by simpa [r2state_size] using Nat.le_of_not_gt hj)]

theorem r2Future_inputs_none (map : List ℤ) (ml bl fl : ℕ) (bm : Bool)
    (T : ℕ) (tab : Array (Array (Array (Option TV))))
    (k i : ℕ) (hk : k < 4) (hi : i<28) (hfuture : k + 1<r2rank i) :
    runInputs (reorderSyncO2Raw map ml bl fl bm) T (r2state tab k i) i = none := by
  interval_cases k <;> interval_cases i
  all_goals simp [r2rank] at hfuture ⊢
  all_goals simp only [runInputs, reorderSyncO2Raw_drivers]
  all_goals simp [runPrim, reorderSyncO2Raw, Prim.arity, r2state_get, r2rank, reorderO2Drivers, List.range_succ]

theorem r2changed_ready (k i : ℕ) (hrank : r2rank i = k + 1) :
    r2changed k (i + 1)=true := by
  simp only [r2changed, decide_eq_true_eq]
  exact ⟨i,by omega,hrank⟩

theorem r2changed_same (k i : ℕ) (hrank : r2rank i ≠ k + 1) :
    r2changed k (i + 1) = r2changed k i := by
  unfold r2changed
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨j,hj,hr⟩
    have hji : j < i := by
      by_cases he : j = i
      · subst j; contradiction
      · omega
    exact ⟨j,hji,hr⟩
  · rintro ⟨j,hj,hr⟩
    exact ⟨j,by omega,hr⟩

theorem r2Step (map : List ℤ) (ml bl fl : ℕ) (bm : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ)
    (tab : Array (Array (Array (Option TV)))) (hsize : tab.size=28)
    (heq : RunEquations (reorderSyncO2Raw map ml bl fl bm) ins T tab)
    (k i : ℕ) (hk : k < 4) (hi : i<28) :
    runStep (reorderSyncO2Raw map ml bl fl bm) ins T
      (r2state tab k i,r2changed k i) i =
      (r2state tab k (i+1),r2changed k (i+1)) := by
  by_cases hold : r2rank i ≤ k
  · have hsome : (r2state tab k i)[i]! = some tab[i]! := by
      rw [r2state_get tab k i i hi]
      simp [hold, hsize, hi]
    have hneq : r2rank i ≠ k + 1 := by omega
    simp [runStep, hsome]
    rw [r2state_same tab k i hneq, r2changed_same k i hneq]
    simp
  · by_cases hnow : r2rank i = k + 1
    · rw [r2Step_ready map ml bl fl bm ins T tab hsize heq k i hi hnow]
      simp [r2changed_ready k i hnow]
    · have hfuture : k + 1<r2rank i := by omega
      have hnone : (r2state tab k i)[i]! = none := by
        rw [r2state_get tab k i i hi]
        simp [hold,hnow]
      have hin := r2Future_inputs_none map ml bl fl bm T tab k i hk hi hfuture
      simp [runStep,hnone,hin]
      rw [r2state_same tab k i hnow, r2changed_same k i hnow]
      simp

theorem r2changed_end (k : ℕ) (hk : k < 4) : r2changed k 28 = true := by
  interval_cases k <;> decide

theorem r2Scan (map : List ℤ) (ml bl fl : ℕ) (bm : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ)
    (tab : Array (Array (Array (Option TV)))) (hsize : tab.size=28)
    (heq : RunEquations (reorderSyncO2Raw map ml bl fl bm) ins T tab)
    (k : ℕ) (hk : k < 4) :
    runScan (reorderSyncO2Raw map ml bl fl bm) ins T (r2state tab k 0) =
      (r2state tab k 28,true) := by
  let states : ℕ → RunState × Bool := fun i => (r2state tab k i,r2changed k i)
  have h0 : states 0 = (r2state tab k 0,false) := by simp [states,r2changed]
  have hstep : ∀ i < (reorderSyncO2Raw map ml bl fl bm).blocks.length,
      runStep (reorderSyncO2Raw map ml bl fl bm) ins T (states i) i = states (i+1) := by
    intro i hi
    exact r2Step map ml bl fl bm ins T tab hsize heq k i hk
      (by simpa [reorderSyncO2Raw_blocks_length] using hi)
  have hr := runScan_of_steps (reorderSyncO2Raw map ml bl fl bm) ins T
    (r2state tab k 0) states h0 hstep
  simpa [states,reorderSyncO2Raw_blocks_length,r2changed_end k hk] using hr

theorem r2state_next (tab : Array (Array (Array (Option TV)))) (k : ℕ) :
    r2state tab k 28 = r2state tab (k + 1) 0 := by
  apply Array.ext_getElem?
  intro j
  by_cases hj : j < 28
  · rw [Array.getElem?_eq_some_getElem! _ j (by simpa [r2state_size] using hj),
      Array.getElem?_eq_some_getElem! _ j (by simpa [r2state_size] using hj)]
    apply congrArg some
    rw [r2state_get _ _ _ _ hj, r2state_get _ _ _ _ hj]
    have hcond : (r2rank j ≤ k ∨ (r2rank j = k + 1 ∧ j < 28)) ↔
        (r2rank j ≤ k + 1 ∨ (r2rank j = k + 2 ∧ j < 0)) := by omega
    simp [hcond]
  · rw [Array.getElem?_eq_none (by simpa [r2state_size] using Nat.le_of_not_gt hj),
      Array.getElem?_eq_none (by simpa [r2state_size] using Nat.le_of_not_gt hj)]

theorem r2rank_le4 (j : ℕ) : r2rank j ≤ 4 := by
  unfold r2rank
  split_ifs <;> omega

theorem r2state_full (tab : Array (Array (Array (Option TV)))) (hsize : tab.size=28) :
    r2state tab 4 0 = tab.map some := by
  apply Array.ext_getElem?
  intro j
  by_cases hj : j < 28
  · rw [Array.getElem?_eq_some_getElem! _ j (by simpa [r2state_size] using hj),
      Array.getElem?_eq_some_getElem! _ j (by simpa [hsize] using hj)]
    apply congrArg some
    rw [r2state_get _ _ _ _ hj]
    have h := r2rank_le4 j
    simp [h,hsize,hj]
  · rw [Array.getElem?_eq_none (by simpa [r2state_size] using Nat.le_of_not_gt hj),
      Array.getElem?_eq_none (by simpa [hsize] using Nat.le_of_not_gt hj)]

theorem reorderO2_schedule (map : List ℤ) (ml bl fl : ℕ) (bm : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    runSchedule (reorderSyncO2Raw map ml bl fl bm) ins T =
      (reorderO2Table map ml bl fl bm ins T).map some := by
  let tab := reorderO2Table map ml bl fl bm ins T
  have hsize : tab.size=28 := reorderO2Table_size map ml bl fl bm ins T
  have heq : RunEquations (reorderSyncO2Raw map ml bl fl bm) ins T tab :=
    reorderO2_equations map ml bl fl bm ins T
  let states : ℕ → RunState := fun k => r2state tab k 0
  have h0 : states 0 = Array.replicate (reorderSyncO2Raw map ml bl fl bm).blocks.length none := by
    simp [states,r2state_zero,reorderSyncO2Raw_blocks_length]
  have hsteps : ∀ k < 4, runScan (reorderSyncO2Raw map ml bl fl bm) ins T (states k) =
      (states (k + 1),true) := by
    intro k hk
    rw [show states k=r2state tab k 0 by rfl]
    rw [r2Scan map ml bl fl bm ins T tab hsize heq k hk,r2state_next]
  have hs : (states 4).size=(reorderSyncO2Raw map ml bl fl bm).blocks.length := by
    simp [states,r2state_size,reorderSyncO2Raw_blocks_length]
  have hc : ∀ i < (reorderSyncO2Raw map ml bl fl bm).blocks.length,
      ((states 4)[i]!).isSome=true := by
    intro i hi
    rw [show states 4=tab.map some by exact r2state_full tab hsize]
    have hitab : i<tab.size := by simpa [hsize,reorderSyncO2Raw_blocks_length] using hi
    simp [hitab]
  have h := runSchedule_of_scans (reorderSyncO2Raw map ml bl fl bm) ins T 4 states
    (by simp [reorderSyncO2Raw_blocks_length]) h0 hsteps hs hc
  simpa [states,r2state_full tab hsize,tab] using h

end Casper.Blocks
