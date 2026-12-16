/- Two-pass certificate for the original order-one reorder runner. -/
import CasperLean.Blocks.ReorderRunOrder1Equations
import CasperLean.Core.RunScheduleLemmas
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def r1rank (j : ℕ) : ℕ := if j=16 then 2 else 1

theorem r1rank_pos (j : ℕ) : 0 < r1rank j := by
  simp [r1rank]; split_ifs <;> omega

def r1state (tab : Array (Array (Array (Option TV)))) (k i : ℕ) : RunState :=
  (List.range 18).toArray.map fun j =>
    if r1rank j ≤ k ∨ (r1rank j = k + 1 ∧ j < i) then tab[j]? else none

theorem r1state_get (tab : Array (Array (Array (Option TV)))) (k i j : ℕ) (hj : j < 18) :
    (r1state tab k i)[j]! =
      if r1rank j ≤ k ∨ (r1rank j = k + 1 ∧ j < i) then tab[j]? else none := by
  simp [r1state,hj]

theorem r1state_zero (tab : Array (Array (Array (Option TV)))) :
    r1state tab 0 0 = Array.replicate 18 none := by
  apply Array.ext
  · simp [r1state]
  · intro j hj hj'
    have hj18 : j < 18 := by simpa [r1state] using hj
    simp [r1state]
    intro hz
    have hp := r1rank_pos j
    omega
def r1changed (k i : ℕ) : Bool := decide (∃ j, j < i ∧ r1rank j = k + 1)

theorem r1state_size (tab : Array (Array (Array (Option TV)))) (k i : ℕ) :
    (r1state tab k i).size = 18 := by simp [r1state]

theorem r1state_set (tab : Array (Array (Array (Option TV))))
    (hsize : tab.size = 18) (k i : ℕ) (hi : i < 18)
    (hrank : r1rank i = k + 1) :
    (r1state tab k i).set! i (some tab[i]!) = r1state tab k (i + 1) := by
  apply Array.ext_getElem?
  intro j
  by_cases hj : j < 18
  · rw [Array.getElem?_eq_some_getElem! _ j (by simpa [r1state_size] using hj),
      Array.getElem?_eq_some_getElem! _ j (by simpa [r1state_size] using hj)]
    apply congrArg some
    by_cases hji : j = i
    · subst j
      rw [Array.getElem!_set!_self _ _ _ (by simpa [r1state_size] using hi)]
      rw [r1state_get _ _ _ _ hi]
      simp [hrank, hsize, hi]
    · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hji)]
      rw [r1state_get _ _ _ _ hj, r1state_get _ _ _ _ hj]
      have hlt : j < i + 1 ↔ j < i := by omega
      simp only [hlt]
  · rw [Array.getElem?_eq_none (by simpa [r1state_size] using Nat.le_of_not_gt hj),
      Array.getElem?_eq_none (by simpa [r1state_size] using Nat.le_of_not_gt hj)]

theorem r1Drivers_width (i : ℕ) (hi : i<18) : (reorderO1Drivers[i]!).size ≤ 2 := by
  interval_cases i <;> decide

theorem r1rank_edge (i j s q : ℕ) (hi : i < 18)
    (hd : (reorderO1Drivers[i]!)[j]?.getD none = some (s,q)) :
    s < 18 ∧ (r1rank s < r1rank i ∨ (r1rank s = r1rank i ∧ s < i)) := by
  have hj3 : j < 2 := by
    by_contra hn
    have hnone : (reorderO1Drivers[i]!)[j]? = none :=
      Array.getElem?_eq_none (by have hlen := r1Drivers_width i hi; omega)
    simp [hnone] at hd
  interval_cases i <;> interval_cases j <;>
    simp [reorderO1Drivers] at hd
  all_goals rcases hd with ⟨rfl,rfl⟩; decide

theorem r1Ready_inputs (map : List ℤ) (ml bl fl : ℕ) 
    (T : ℕ) (tab : Array (Array (Array (Option TV)))) (hsize : tab.size = 18)
    (k i : ℕ) (hi : i < 18) (hrank : r1rank i = k + 1) :
    runInputs (reorderSyncO1Raw map ml bl fl) T (r1state tab k i) i =
      runInputs (reorderSyncO1Raw map ml bl fl) T (tab.map some) i := by
  apply runInputs_congr
  intro j hj s q hd
  have hd' : (reorderO1Drivers[i]!)[j]?.getD none = some (s,q) := by
    simpa [reorderSyncO1Raw_drivers] using hd
  obtain ⟨hs,hdep⟩ := r1rank_edge i j s q hi hd'
  have havail : r1rank s ≤ k ∨ (r1rank s = k + 1 ∧ s < i) := by omega
  rw [r1state_get tab k i s hs]
  simp [havail, hsize, hs]

theorem r1Step_ready (map : List ℤ) (ml bl fl : ℕ) 
    (ins : Array (Array (Option TV))) (T : ℕ)
    (tab : Array (Array (Array (Option TV)))) (hsize : tab.size=18)
    (heq : RunEquations (reorderSyncO1Raw map ml bl fl) ins T tab)
    (k i : ℕ) (hi : i<18) (hrank : r1rank i=k + 1) (changed : Bool) :
    runStep (reorderSyncO1Raw map ml bl fl) ins T (r1state tab k i,changed) i =
      (r1state tab k (i + 1),true) := by
  have htab : i<tab.size := by omega
  obtain ⟨srcs,hsrc,hval⟩ := heq i htab
  have hnone : (r1state tab k i)[i]! = none := by
    rw [r1state_get tab k i i hi]
    simp [hrank]
  rw [runStep, hnone, r1Ready_inputs map ml bl fl T tab hsize k i hi hrank, hsrc]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rw [← hval, ← getElem!_pos tab i htab]
  exact congrArg (fun st => (st,true)) (r1state_set tab hsize k i hi hrank)

theorem r1state_same (tab : Array (Array (Array (Option TV))))
    (k i : ℕ) (hrank : r1rank i ≠ k + 1) :
    r1state tab k i = r1state tab k (i + 1) := by
  apply Array.ext_getElem?
  intro j
  by_cases hj : j < 18
  · rw [Array.getElem?_eq_some_getElem! _ j (by simpa [r1state_size] using hj),
      Array.getElem?_eq_some_getElem! _ j (by simpa [r1state_size] using hj)]
    apply congrArg some
    rw [r1state_get _ _ _ _ hj, r1state_get _ _ _ _ hj]
    by_cases hji : j = i
    · subst j
      simp [hrank]
    · have hlt : j < i + 1 ↔ j < i := by omega
      simp only [hlt]
  · rw [Array.getElem?_eq_none (by simpa [r1state_size] using Nat.le_of_not_gt hj),
      Array.getElem?_eq_none (by simpa [r1state_size] using Nat.le_of_not_gt hj)]

theorem r1Future_inputs_none (map : List ℤ) (ml bl fl : ℕ) 
    (T : ℕ) (tab : Array (Array (Array (Option TV))))
    (k i : ℕ) (hk : k < 2) (hi : i<18) (hfuture : k + 1<r1rank i) :
    runInputs (reorderSyncO1Raw map ml bl fl) T (r1state tab k i) i = none := by
  interval_cases k <;> interval_cases i
  all_goals simp [r1rank] at hfuture ⊢
  all_goals simp only [runInputs, reorderSyncO1Raw_drivers]
  all_goals simp [runPrim, reorderSyncO1Raw, Prim.arity, r1state_get, r1rank, reorderO1Drivers, List.range_succ]

theorem r1changed_ready (k i : ℕ) (hrank : r1rank i = k + 1) :
    r1changed k (i + 1)=true := by
  simp only [r1changed, decide_eq_true_eq]
  exact ⟨i,by omega,hrank⟩

theorem r1changed_same (k i : ℕ) (hrank : r1rank i ≠ k + 1) :
    r1changed k (i + 1) = r1changed k i := by
  unfold r1changed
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

theorem r1Step (map : List ℤ) (ml bl fl : ℕ) 
    (ins : Array (Array (Option TV))) (T : ℕ)
    (tab : Array (Array (Array (Option TV)))) (hsize : tab.size=18)
    (heq : RunEquations (reorderSyncO1Raw map ml bl fl) ins T tab)
    (k i : ℕ) (hk : k < 2) (hi : i<18) :
    runStep (reorderSyncO1Raw map ml bl fl) ins T
      (r1state tab k i,r1changed k i) i =
      (r1state tab k (i+1),r1changed k (i+1)) := by
  by_cases hold : r1rank i ≤ k
  · have hsome : (r1state tab k i)[i]! = some tab[i]! := by
      rw [r1state_get tab k i i hi]
      simp [hold, hsize, hi]
    have hneq : r1rank i ≠ k + 1 := by omega
    simp [runStep, hsome]
    rw [r1state_same tab k i hneq, r1changed_same k i hneq]
    simp
  · by_cases hnow : r1rank i = k + 1
    · rw [r1Step_ready map ml bl fl ins T tab hsize heq k i hi hnow]
      simp [r1changed_ready k i hnow]
    · have hfuture : k + 1<r1rank i := by omega
      have hnone : (r1state tab k i)[i]! = none := by
        rw [r1state_get tab k i i hi]
        simp [hold,hnow]
      have hin := r1Future_inputs_none map ml bl fl T tab k i hk hi hfuture
      simp [runStep,hnone,hin]
      rw [r1state_same tab k i hnow, r1changed_same k i hnow]
      simp

theorem r1changed_end (k : ℕ) (hk : k < 2) : r1changed k 18 = true := by
  interval_cases k <;> decide

theorem r1Scan (map : List ℤ) (ml bl fl : ℕ) 
    (ins : Array (Array (Option TV))) (T : ℕ)
    (tab : Array (Array (Array (Option TV)))) (hsize : tab.size=18)
    (heq : RunEquations (reorderSyncO1Raw map ml bl fl) ins T tab)
    (k : ℕ) (hk : k < 2) :
    runScan (reorderSyncO1Raw map ml bl fl) ins T (r1state tab k 0) =
      (r1state tab k 18,true) := by
  let states : ℕ → RunState × Bool := fun i => (r1state tab k i,r1changed k i)
  have h0 : states 0 = (r1state tab k 0,false) := by simp [states,r1changed]
  have hstep : ∀ i < (reorderSyncO1Raw map ml bl fl).blocks.length,
      runStep (reorderSyncO1Raw map ml bl fl) ins T (states i) i = states (i+1) := by
    intro i hi
    exact r1Step map ml bl fl ins T tab hsize heq k i hk
      (by simpa [reorderSyncO1Raw_blocks_length] using hi)
  have hr := runScan_of_steps (reorderSyncO1Raw map ml bl fl) ins T
    (r1state tab k 0) states h0 hstep
  simpa [states,reorderSyncO1Raw_blocks_length,r1changed_end k hk] using hr

theorem r1state_next (tab : Array (Array (Array (Option TV)))) (k : ℕ) :
    r1state tab k 18 = r1state tab (k + 1) 0 := by
  apply Array.ext_getElem?
  intro j
  by_cases hj : j < 18
  · rw [Array.getElem?_eq_some_getElem! _ j (by simpa [r1state_size] using hj),
      Array.getElem?_eq_some_getElem! _ j (by simpa [r1state_size] using hj)]
    apply congrArg some
    rw [r1state_get _ _ _ _ hj, r1state_get _ _ _ _ hj]
    have hcond : (r1rank j ≤ k ∨ (r1rank j = k + 1 ∧ j < 18)) ↔
        (r1rank j ≤ k + 1 ∨ (r1rank j = k + 2 ∧ j < 0)) := by omega
    simp [hcond]
  · rw [Array.getElem?_eq_none (by simpa [r1state_size] using Nat.le_of_not_gt hj),
      Array.getElem?_eq_none (by simpa [r1state_size] using Nat.le_of_not_gt hj)]

theorem r1rank_le2 (j : ℕ) : r1rank j ≤ 2 := by
  unfold r1rank
  split_ifs <;> omega

theorem r1state_full (tab : Array (Array (Array (Option TV)))) (hsize : tab.size=18) :
    r1state tab 2 0 = tab.map some := by
  apply Array.ext_getElem?
  intro j
  by_cases hj : j < 18
  · rw [Array.getElem?_eq_some_getElem! _ j (by simpa [r1state_size] using hj),
      Array.getElem?_eq_some_getElem! _ j (by simpa [hsize] using hj)]
    apply congrArg some
    rw [r1state_get _ _ _ _ hj]
    have h := r1rank_le2 j
    simp [h,hsize,hj]
  · rw [Array.getElem?_eq_none (by simpa [r1state_size] using Nat.le_of_not_gt hj),
      Array.getElem?_eq_none (by simpa [hsize] using Nat.le_of_not_gt hj)]

theorem reorderO1_schedule (map : List ℤ) (ml bl fl : ℕ) 
    (ins : Array (Array (Option TV))) (T : ℕ) :
    runSchedule (reorderSyncO1Raw map ml bl fl) ins T =
      (reorderO1Table map ml bl fl ins T).map some := by
  let tab := reorderO1Table map ml bl fl ins T
  have hsize : tab.size=18 := reorderO1Table_size map ml bl fl ins T
  have heq : RunEquations (reorderSyncO1Raw map ml bl fl) ins T tab :=
    reorderO1_equations map ml bl fl ins T
  let states : ℕ → RunState := fun k => r1state tab k 0
  have h0 : states 0 = Array.replicate (reorderSyncO1Raw map ml bl fl).blocks.length none := by
    simp [states,r1state_zero,reorderSyncO1Raw_blocks_length]
  have hsteps : ∀ k < 2, runScan (reorderSyncO1Raw map ml bl fl) ins T (states k) =
      (states (k + 1),true) := by
    intro k hk
    rw [show states k=r1state tab k 0 by rfl]
    rw [r1Scan map ml bl fl ins T tab hsize heq k hk,r1state_next]
  have hs : (states 2).size=(reorderSyncO1Raw map ml bl fl).blocks.length := by
    simp [states,r1state_size,reorderSyncO1Raw_blocks_length]
  have hc : ∀ i < (reorderSyncO1Raw map ml bl fl).blocks.length,
      ((states 2)[i]!).isSome=true := by
    intro i hi
    rw [show states 2=tab.map some by exact r1state_full tab hsize]
    have hitab : i<tab.size := by simpa [hsize,reorderSyncO1Raw_blocks_length] using hi
    simp [hitab]
  have h := runSchedule_of_scans (reorderSyncO1Raw map ml bl fl) ins T 2 states
    (by simp [reorderSyncO1Raw_blocks_length]) h0 hsteps hs hc
  simpa [states,r1state_full tab hsize,tab] using h

end Casper.Blocks
