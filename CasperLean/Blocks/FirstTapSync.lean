import Std

/-!
# The retriggerable sync child of `casper_library_pfbs/first_tap`

The pinned `sync_delay` drawing loads `D` on a sync, decrements a nonzero
counter otherwise, and compares the pre-transition counter with one.  Its
zero-delay mux bypasses the counter.  This module gives that drawing an
executable state semantics and proves an independent event-window contract.
The public stream is an arbitrary function on all natural clock indices.
-/

namespace Casper.FirstTap

/-- Counter immediately before the input and output at clock `t`. -/
def syncCounter (delay : Nat) (sync : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => if sync t then delay else syncCounter delay sync t - 1

/-- The source mux bypasses the comparator exactly when the delay is zero. -/
def syncOutput (delay : Nat) (sync : Nat → Bool) (t : Nat) : Bool :=
  if delay = 0 then sync t else decide (syncCounter delay sync t = 1)

/-- Independent public contract: a positive-delay pulse is due exactly `delay`
clocks after a trigger, provided no strictly intervening trigger replaced it.
A trigger at the output clock itself does not cancel the due pulse. -/
def SyncPulse (delay : Nat) (sync : Nat → Bool) (t : Nat) : Prop :=
  if delay = 0 then sync t = true
  else delay ≤ t ∧ sync (t - delay) = true ∧
    ∀ k, t - delay < k → k < t → sync k = false

theorem syncCounter_initial (delay : Nat) (sync : Nat → Bool) :
    syncCounter delay sync 0 = 0 := rfl

theorem syncCounter_step (delay : Nat) (sync : Nat → Bool) (t : Nat) :
    syncCounter delay sync (t + 1) =
      if sync t then delay else syncCounter delay sync t - 1 := rfl

theorem syncCounter_bound (delay : Nat) (sync : Nat → Bool) (t : Nat) :
    syncCounter delay sync t ≤ delay := by
  induction t with
  | zero => simp [syncCounter]
  | succ t ih =>
    cases h : sync t with
    | false =>
      simp only [syncCounter, h, Bool.false_eq_true, ↓reduceIte]
      omega
    | true => simp [syncCounter, h]

/-- Finite unsigned counter microstep. The source enables the decrement only
when the old counter is nonzero, while sync has load priority. -/
def syncPrimitiveStep (capacity delay counter : Nat) (sync : Bool) : Nat :=
  if sync then delay % capacity
  else if counter = 0 then counter else (counter - 1) % capacity

def syncWordCounter (capacity delay : Nat) (sync : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => syncPrimitiveStep capacity delay
      (syncWordCounter capacity delay sync t) (sync t)

/-- All represented counter operations stay in range; no modular wrap can
change the countdown when the load value fits the unsigned register. -/
theorem syncCounter_primitive_refinement (capacity delay : Nat)
    (sync : Nat → Bool) (t : Nat) (hfit : delay < capacity) :
    syncPrimitiveStep capacity delay (syncCounter delay sync t) (sync t) =
      syncCounter delay sync (t + 1) := by
  have hb := syncCounter_bound delay sync t
  cases hs : sync t with
  | false =>
    by_cases hz : syncCounter delay sync t = 0
    · simp [syncPrimitiveStep, syncCounter, hs, hz]
    · have hr : syncCounter delay sync t - 1 < capacity := by omega
      simp [syncPrimitiveStep, syncCounter, hs, hz, Nat.mod_eq_of_lt hr]
  | true => simp [syncPrimitiveStep, syncCounter, hs, Nat.mod_eq_of_lt hfit]

theorem syncWordCounter_eq (capacity delay : Nat) (sync : Nat → Bool)
    (t : Nat) (hfit : delay < capacity) :
    syncWordCounter capacity delay sync t = syncCounter delay sync t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [syncWordCounter]
    rw [ih]
    exact syncCounter_primitive_refinement capacity delay sync t hfit

/-- A nonzero counter has an identifiable last trigger.  The arithmetic
equation also gives its exact remaining delay, independently of recurrence. -/
theorem syncCounter_origin (delay : Nat) (sync : Nat → Bool) (t n : Nat) :
    syncCounter delay sync t = n + 1 ↔
      ∃ k, k < t ∧ sync k = true ∧
        (∀ j, k < j → j < t → sync j = false) ∧ delay + k = t + n := by
  induction t generalizing n with
  | zero => simp [syncCounter]
  | succ t ih =>
    cases hs : sync t with
    | false =>
      have hstep : syncCounter delay sync (t + 1) =
          syncCounter delay sync t - 1 := by simp [syncCounter, hs]
      rw [hstep]
      constructor
      · intro hc
        have hc' : syncCounter delay sync t = (n + 1) + 1 := by omega
        obtain ⟨k, hkt, hk, hquiet, heq⟩ := (ih (n + 1)).mp hc'
        refine ⟨k, by omega, hk, ?_, by omega⟩
        intro j hkj hjt
        by_cases hlast : j = t
        · simpa [hlast] using hs
        · exact hquiet j hkj (by omega)
      · rintro ⟨k, hkt, hk, hquiet, heq⟩
        have hbefore : k < t := by
          rcases Nat.lt_or_ge k t with h | h
          · exact h
          · have he : k = t := by omega
            subst k
            simp [hs] at hk
        have hc : syncCounter delay sync t = (n + 1) + 1 :=
          (ih (n + 1)).mpr ⟨k, hbefore, hk,
            fun j hkj hjt => hquiet j hkj (by omega), by omega⟩
        omega
    | true =>
      have hstep : syncCounter delay sync (t + 1) = delay := by
        simp [syncCounter, hs]
      rw [hstep]
      constructor
      · intro hc
        refine ⟨t, by omega, hs, ?_, by omega⟩
        intro j htj hjt
        omega
      · rintro ⟨k, hkt, hk, hquiet, heq⟩
        have he : k = t := by
          rcases Nat.lt_or_ge k t with hbefore | hge
          · have hfalse := hquiet t hbefore (by omega)
            simp [hs] at hfalse
          · omega
        omega

/-- Complete executable-to-public-specification theorem for all delays and
all unbounded histories.  The contract does not call the executable counter. -/
theorem syncOutput_contract (delay : Nat) (sync : Nat → Bool) (t : Nat) :
    syncOutput delay sync t = true ↔ SyncPulse delay sync t := by
  by_cases hd : delay = 0
  · simp [syncOutput, SyncPulse, hd]
  · simp only [syncOutput, SyncPulse, hd, ↓reduceIte, decide_eq_true_eq]
    have ho := syncCounter_origin delay sync t 0
    simp only [Nat.zero_add, Nat.add_zero] at ho
    rw [ho]
    constructor
    · rintro ⟨k, hkt, hk, hquiet, heq⟩
      have he : k = t - delay := by omega
      refine ⟨by omega, ?_, ?_⟩
      · simpa [← he] using hk
      · simpa [← he] using hquiet
    · rintro ⟨hdt, hk, hquiet⟩
      exact ⟨t - delay, by omega, hk, hquiet, by omega⟩

theorem syncOutput_zero (sync : Nat → Bool) (t : Nat) :
    syncOutput 0 sync t = sync t := by simp [syncOutput]

theorem syncCounter_zero_delay (sync : Nat → Bool) (t : Nat) :
    syncCounter 0 sync t = 0 := by
  have h := syncCounter_bound 0 sync t
  omega

theorem syncOutput_exact_origin (delay : Nat) (sync : Nat → Bool) (t : Nat)
    (hd : 0 < delay) (hout : syncOutput delay sync t = true) :
    delay ≤ t ∧ sync (t - delay) = true ∧
      ∀ k, t - delay < k → k < t → sync k = false := by
  have h := (syncOutput_contract delay sync t).mp hout
  simpa [SyncPulse, Nat.ne_of_gt hd] using h

theorem syncOutput_startup (delay : Nat) (sync : Nat → Bool) (t : Nat)
    (ht : t < delay) : syncOutput delay sync t = false := by
  have hnot : syncOutput delay sync t ≠ true := by
    intro h
    have he := syncOutput_exact_origin delay sync t (by omega) h
    omega
  cases h : syncOutput delay sync t <;> simp_all

/-- A trigger is delivered after exactly `delay` clocks when the input provides
the necessary quiet interval. No output-side or circular service premise occurs. -/
theorem syncOutput_quiet_delivery (delay : Nat) (sync : Nat → Bool) (k : Nat)
    (hd : 0 < delay) (hk : sync k = true)
    (hquiet : ∀ j, k < j → j < k + delay → sync j = false) :
    syncOutput delay sync (k + delay) = true := by
  apply (syncOutput_contract delay sync (k + delay)).mpr
  have he : k + delay - delay = k := by omega
  simp only [SyncPulse, Nat.ne_of_gt hd, ↓reduceIte, he]
  exact ⟨by omega, hk, hquiet⟩

/-- Every legal trigger with its input-side quiet interval has a finite delivery
clock; this is useful progress, not an assumption about the produced output. -/
theorem syncOutput_progress (delay : Nat) (sync : Nat → Bool) (k : Nat)
    (hd : 0 < delay) (hk : sync k = true)
    (hquiet : ∀ j, k < j → j < k + delay → sync j = false) :
    ∃ t, k < t ∧ t = k + delay ∧ syncOutput delay sync t = true := by
  exact ⟨k + delay, by omega, rfl,
    syncOutput_quiet_delivery delay sync k hd hk hquiet⟩

/-- An intervening trigger cancels the earlier scheduled pulse.  This theorem
would be false for an ordinary shift-register model of this child. -/
theorem syncOutput_retrigger_suppresses (delay : Nat) (sync : Nat → Bool)
    (k j : Nat) (hkj : k < j) (hjd : j < k + delay) (hj : sync j = true) :
    syncOutput delay sync (k + delay) = false := by
  have hnot : syncOutput delay sync (k + delay) ≠ true := by
    intro hout
    have he := syncOutput_exact_origin delay sync (k + delay) (by omega) hout
    have hfalse := he.2.2 j (by omega) hjd
    simp [hj] at hfalse
  cases h : syncOutput delay sync (k + delay) <;> simp_all

/-- Output reads the old counter; a simultaneous trigger then reloads the next
state.  The pending pulse is emitted even when `sync` is high at that clock. -/
theorem syncOutput_due_reload (delay : Nat) (sync : Nat → Bool) (t : Nat)
    (hd : 0 < delay) (hc : syncCounter delay sync t = 1)
    (hs : sync t = true) :
    syncOutput delay sync t = true ∧ syncCounter delay sync (t + 1) = delay := by
  simp [syncOutput, Nat.ne_of_gt hd, hc, syncCounter, hs]

theorem syncCounter_all_false (delay t : Nat) :
    syncCounter delay (fun _ => false) t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [syncCounter, ih]

theorem syncOutput_all_false (delay t : Nat) :
    syncOutput delay (fun _ => false) t = false := by
  simp [syncOutput, syncCounter_all_false]

/-- Continual retriggering can prevent every pulse when `delay > 1`; the source
does not promise delivery without an input-side quiet/service condition. -/
theorem syncOutput_continuous_retrigger (delay t : Nat) (hd : 1 < delay) :
    syncOutput delay (fun _ => true) t = false := by
  by_cases ht : t < delay
  · exact syncOutput_startup delay (fun _ => true) t ht
  · have hnot : syncOutput delay (fun _ => true) t ≠ true := by
      intro hout
      have he := syncOutput_exact_origin delay (fun _ => true) t (by omega) hout
      have hf := he.2.2 (t - 1) (by omega) (by omega)
      simp at hf
    cases h : syncOutput delay (fun _ => true) t <;> simp_all

/-- Equal finite input prefixes induce equal counter states. -/
theorem syncCounter_causal (delay : Nat) (sync other : Nat → Bool) (t : Nat) :
    (∀ k, k < t → sync k = other k) →
      syncCounter delay sync t = syncCounter delay other t := by
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro h
    simp only [syncCounter]
    rw [h t (by omega), ih (fun k hk => h k (by omega))]

theorem syncOutput_causal (delay : Nat) (sync other : Nat → Bool) (t : Nat)
    (h : ∀ k, k ≤ t → sync k = other k) :
    syncOutput delay sync t = syncOutput delay other t := by
  simp only [syncOutput]
  rw [syncCounter_causal delay sync other t (fun k hk => h k (by omega)), h t (by omega)]

/-- For a positive delay the current trigger affects only future state. -/
theorem syncOutput_past_causal (delay : Nat) (sync other : Nat → Bool) (t : Nat)
    (hd : 0 < delay) (h : ∀ k, k < t → sync k = other k) :
    syncOutput delay sync t = syncOutput delay other t := by
  simp only [syncOutput, Nat.ne_of_gt hd, ↓reduceIte]
  rw [syncCounter_causal delay sync other t h]

/-- The identifiable input clock of two emitted pulses cannot be the same.
This uses clock identity, independent of Boolean/payload equality. -/
theorem syncOutput_origin_injective (delay : Nat) (sync : Nat → Bool) (a b : Nat)
    (hd : 0 < delay) (ha : syncOutput delay sync a = true)
    (hb : syncOutput delay sync b = true) (he : a - delay = b - delay) : a = b := by
  have hda := (syncOutput_exact_origin delay sync a hd ha).1
  have hdb := (syncOutput_exact_origin delay sync b hd hb).1
  omega

theorem syncOutput_origin_order (delay : Nat) (sync : Nat → Bool) (a b : Nat)
    (hd : 0 < delay) (ha : syncOutput delay sync a = true)
    (hb : syncOutput delay sync b = true) (hab : a < b) : a - delay < b - delay := by
  have hda := (syncOutput_exact_origin delay sync a hd ha).1
  have hdb := (syncOutput_exact_origin delay sync b hd hb).1
  omega

theorem sync_zero_witness : syncOutput 0 (fun t => t == 3) 3 = true := by decide

theorem sync_startup_witness : syncOutput 3 (fun t => t == 0) 2 = false := by decide

theorem sync_delivery_witness : syncOutput 3 (fun t => t == 0) 3 = true := by decide

theorem sync_retrigger_witness :
    syncOutput 3 (fun t => t == 0 || t == 2) 3 = false ∧
      syncOutput 3 (fun t => t == 0 || t == 2) 5 = true := by decide

theorem sync_due_reload_witness :
    syncOutput 3 (fun t => t == 0 || t == 3) 3 = true ∧
      syncCounter 3 (fun t => t == 0 || t == 3) 4 = 3 ∧
      syncOutput 3 (fun t => t == 0 || t == 3) 6 = true := by decide

theorem sync_unit_delay_witness :
    syncOutput 1 (fun _ => true) 0 = false ∧
      syncOutput 1 (fun _ => true) 1 = true ∧
      syncOutput 1 (fun _ => true) 2 = true := by decide

end Casper.FirstTap
