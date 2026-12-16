import CasperLean.Blocks.SyncDelayRunOutput

namespace Casper.Blocks
open Casper.HW

/-- Timestamp of the last admitted trigger, independent of countdown hardware. -/
def syncLast (s : ℕ → Bool) : ℕ → Option ℕ
  | 0 => none
  | t+1 => if s t then some t else syncLast s t

theorem syncLast_bound (s : ℕ → Bool) (t u : ℕ) (h : syncLast s t = some u) : u < t := by
  induction t with
  | zero => simp [syncLast] at h
  | succ t ih =>
    simp only [syncLast] at h
    split at h
    · cases h; omega
    · exact Nat.lt_succ_of_lt (ih h)

/-- Full arbitrary-history countdown is elapsed time since the last trigger;
new triggers overwrite the pending delivery, including adjacent triggers. -/
theorem syncCount_last (D : ℕ) (s : ℕ → Bool) (t : ℕ) :
    syncCount D s t = match syncLast s t with
      | none => 0
      | some u => D - (t-u-1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [syncCount,syncLast]
    cases hs : s t
    · simp only [Bool.false_eq_true,↓reduceIte,ih]
      cases hl : syncLast s t with
      | none => simp
      | some u =>
        have hu := syncLast_bound s t u hl
        simp only
        split_ifs <;> omega
    · simp

/-- Independent full visible contract: D0 is the live input; otherwise a pulse
is the due event of the latest trigger, with cancellation by newer triggers. -/
def SyncDelayContract (D : ℕ) (s : ℕ → Bool) (t : ℕ) : Bool :=
  if D = 0 then s t else match syncLast s t with
    | none => false
    | some u => decide (t = u+D)

theorem syncOutput_contract (D : ℕ) (s : ℕ → Bool) (t : ℕ) :
    syncOutput D s t = SyncDelayContract D s t := by
  unfold syncOutput SyncDelayContract
  split_ifs with hD
  · rfl
  · rw [syncCount_last]
    cases hl : syncLast s t with
    | none => simp
    | some u =>
      have hu := syncLast_bound s t u hl
      simp only
      apply Bool.decide_congr
      omega

theorem syncDelay_complete (D fuel T t : ℕ) (s : ℕ → Bool) (ht : t ≤ T) :
    (((Netlist.sem fuel (syncDelay "sync_delay" D)
      #[(List.range (T+1)).toArray.map (fun u => some (syncTV (s u)))] T)[0]?.bind
      (·[t]?)).getD none) = some (syncTV (SyncDelayContract D s t)) := by
  rw [syncDelay_sem_value D fuel T t _ s ht]
  · rw [syncOutput_contract]
  · intro u hu
    simp [show u < T+1 by omega]

/-- Explicit trigger/service assumption for progress: no retrigger occurs
between admission and its due date. Earlier history is unrestricted. -/
theorem syncLast_quiet (s : ℕ → Bool) (n k : ℕ) (hs : s n = true)
    (hq : ∀ j, n < j → j < n+k+1 → s j = false) :
    syncLast s (n+k+1) = some n := by
  induction k with
  | zero => simp [syncLast,hs]
  | succ k ih =>
    have hprev := ih (by intro j hj hj'; exact hq j hj (by omega))
    have hnow := hq (n+k+1) (by omega) (by omega)
    rw [show n+(k+1)+1 = (n+k+1)+1 by omega]
    rw [syncLast,hnow]
    exact hprev

theorem syncDelay_delivery (D fuel n : ℕ) (hD : 0 < D) (s : ℕ → Bool)
    (hs : s n = true) (hq : ∀ j, n < j → j < n+D → s j = false) :
    (syncDelayDrawing D).out (fun _ u => some (syncTV (s u))) fuel 1 (n+D) =
      some (syncTV true) := by
  rw [syncDelay_out_value D fuel (n+D) _ s (by intros; rfl),syncOutput_contract]
  have hl : syncLast s (n+D) = some n := by
    have he : n+(D-1)+1 = n+D := by omega
    rw [← he]
    exact syncLast_quiet s n (D-1) hs (by intro j hj hj'; apply hq j hj; omega)
  simp [SyncDelayContract,show D ≠ 0 by omega,hl]

/-- Restart priority and initial state remain explicit, independent of sparsity. -/
theorem syncDelay_restart (D : ℕ) (s : ℕ → Bool) (t : ℕ) (hs : s t = true) :
    syncCount D s 0 = 0 ∧ syncCount D s (t+1) = D := by
  simp [syncCount,hs]

/-- Every delay has a productive execution, including bypass. -/
theorem syncDelay_productive (D fuel : ℕ) :
    (syncDelayDrawing D).out (fun _ u => some (syncTV (syncImpulse 0 u)))
      fuel 1 D = some (syncTV true) := by
  rw [syncDelay_out_impulse D fuel D 0 _ (by intros; rfl)]
  simp

/-- Positive delay genuinely changes the live input while delivering its event. -/
theorem syncDelay_nonidentity (D : ℕ) (hD : 0 < D) :
    SyncDelayContract D (syncImpulse 0) 0 = false ∧
    SyncDelayContract D (syncImpulse 0) D = true := by
  rw [← syncOutput_contract,← syncOutput_contract,syncOutput_impulse,syncOutput_impulse]
  simp [show D ≠ 0 by omega,show ¬ 0 = D by omega]

end Casper.Blocks
