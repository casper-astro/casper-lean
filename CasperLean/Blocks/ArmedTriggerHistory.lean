/-
  History, control, progress, and event-identity consequences for armed_trigger.
  These proofs use the independent Boolean contract. The public family theorem
  bridges it to the actual recursive interpreter; no circuit behavior is
  assumed here. The initial entitlement and rearming are a single bit, not a FIFO.
-/
import CasperLean.Blocks.ArmedTrigger

namespace Casper.Blocks.ArmedTrigger

/-- The declarative availability condition has precisely the source's reset-first
transition. The rising edge at t supplies entitlement for t+1, even if t fires. -/
theorem available_succ (a x : Nat → Bool) (t : Nat) :
    Available a x (t + 1) ↔
      rise a t = true ∨ (Available a x t ∧ x t = false) := by
  constructor
  · intro h
    rcases h with h | ⟨r, hr, he, hn⟩
    · exact Or.inr ⟨Or.inl (fun k hk => h k (by omega)), h t (by omega)⟩
    · by_cases hrt : r = t
      · subst r
        exact Or.inl he
      · have hr' : r < t := by omega
        exact Or.inr ⟨Or.inr ⟨r, hr', he, fun k h1 h2 => hn k h1 (by omega)⟩,
          hn t hr' (by omega)⟩
  · intro h
    rcases h with he | ⟨h, hx⟩
    · exact Or.inr ⟨t, by omega, he, fun k h1 h2 => by omega⟩
    · rcases h with h | ⟨r, hr, he, hn⟩
      · apply Or.inl
        intro k hk
        by_cases hkt : k = t
        · subst k
          exact hx
        · exact h k (by omega)
      · apply Or.inr
        refine ⟨r, by omega, he, ?_⟩
        intro k h1 h2
        by_cases hkt : k = t
        · subst k
          exact hx
        · exact hn k h1 (by omega)

/-- Unbounded history characterization: every finite time is covered, with no
restriction on the arm or trigger history and no hypothesis about outputs. -/
theorem ready_iff_available (a x : Nat → Bool) (t : Nat) :
    ready a x t = true ↔ Available a x t := by
  induction t with
  | zero => simp [ready, Available]
  | succ t ih =>
      rw [available_succ]
      simpa only [ready, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
        Bool.not_true] using or_congr Iff.rfl (and_congr ih Iff.rfl)

/-- A high output identifies the current trigger sample, and exactly the initial
or rearmed first eligible high trigger samples are delivered. -/
theorem fires_iff_available (a x : Nat → Bool) (t : Nat) :
    fires a x t = true ↔ Available a x t ∧ x t = true := by
  simp only [fires, Bool.and_eq_true, ready_iff_available]

theorem initialization (a x : Nat → Bool) :
    ready a x 0 = true ∧ fires a x 0 = x 0 := by
  simp [ready, fires]

theorem output_low_of_trigger_low (a x : Nat → Bool) (t : Nat) (hx : x t = false) :
    fires a x t = false := by simp [fires, hx]

/-- Reset/rearming has priority over both a simultaneous firing and holding. -/
theorem rearm_priority (a x : Nat → Bool) (t : Nat) (he : rise a t = true) :
    ready a x (t + 1) = true := by simp [ready, he]

theorem hold_without_controls (a x : Nat → Bool) (t : Nat)
    (he : rise a t = false) (hx : x t = false) :
    ready a x (t + 1) = ready a x t := by simp [ready, he, hx]

/-- Firing consumes old entitlement. A concurrent arm edge independently supplies
new entitlement, so an unconditional one-cycle pulse claim would be false. -/
theorem state_after_firing (a x : Nat → Bool) (t : Nat) (hf : fires a x t = true) :
    ready a x (t + 1) = rise a t := by
  have hx := (fires_iff_available a x t).mp hf |>.2
  simp [ready, hx]

theorem next_output_after_rearm (a x : Nat → Bool) (t : Nat) (he : rise a t = true) :
    fires a x (t + 1) = x (t + 1) := by
  simp [fires, rearm_priority a x t he]

theorem next_output_after_unrearmed_firing (a x : Nat → Bool) (t : Nat)
    (hf : fires a x t = true) (he : rise a t = false) :
    fires a x (t + 1) = false := by
  simp [fires, state_after_firing a x t hf, he]

/-- A held-high arm cannot supply a second rising edge on the following clock. -/
theorem rise_no_consecutive (a : Nat → Bool) (t : Nat) (he : rise a t = true) :
    rise a (t + 1) = false := by
  have he' := he
  simp only [rise, Bool.and_eq_true] at he'
  have ha : a t = true := he'.1
  simp [rise, edgePrevious, ha]

/-- Two consecutive highs are possible, but three are impossible for any legal
Boolean history. This sharp bound retains the simultaneous-event behavior. -/
theorem no_three_consecutive (a x : Nat → Bool) (t : Nat)
    (h0 : fires a x t = true) (h1 : fires a x (t + 1) = true) :
    fires a x (t + 2) = false := by
  have h1' := h1
  simp only [fires, Bool.and_eq_true] at h1'
  have hq : ready a x (t + 1) = true := h1'.1
  have he : rise a t = true := (state_after_firing a x t h0).symm.trans hq
  exact next_output_after_unrearmed_firing a x (t + 1) h1 (rise_no_consecutive a t he)

/-- A rise has no same-cycle combinational bypass through the register. -/
theorem disarmed_rearm_timing (a x : Nat → Bool) (t : Nat)
    (hq : ready a x t = false) (he : rise a t = true) :
    fires a x t = false ∧ ready a x (t + 1) = true ∧
      fires a x (t + 1) = x (t + 1) := by
  exact ⟨by simp [fires, hq], rearm_priority a x t he, next_output_after_rearm a x t he⟩

/-- Initial entitlement guarantees delivery at the first high trigger, after any
finite idle startup. Arms may behave arbitrarily throughout this interval. -/
theorem initial_first_trigger (a x : Nat → Bool) (t : Nat)
    (quiet : ∀ k < t, x k = false) (service : x t = true) :
    fires a x t = true :=
  (fires_iff_available a x t).mpr ⟨Or.inl quiet, service⟩

/-- Any rearm guarantees delivery of the first later high trigger, without a
fairness or correctness premise on the output. Intervening arms may be arbitrary. -/
theorem rearm_first_trigger (a x : Nat → Bool) (r t : Nat)
    (edge : rise a r = true) (later : r < t)
    (quiet : ∀ k, r < k → k < t → x k = false) (service : x t = true) :
    fires a x t = true :=
  (fires_iff_available a x t).mpr ⟨Or.inr ⟨r, later, edge, quiet⟩, service⟩

private theorem first_high_in_interval (x : Nat → Bool) (lo bound : Nat)
    (lower : lo ≤ bound) (service : x bound = true) :
    ∃ t, lo ≤ t ∧ t ≤ bound ∧ x t = true ∧
      ∀ k, lo ≤ k → k < t → x k = false := by
  classical
  revert lower service
  induction bound using Nat.strongRecOn with
  | ind bound ih =>
      intro lower service
      by_cases earlier : ∃ k, lo ≤ k ∧ k < bound ∧ x k = true
      · obtain ⟨k, hl, hk, hx⟩ := earlier
        obtain ⟨t, htl, htk, ht, hn⟩ := ih k hk hl hx
        exact ⟨t, htl, by omega, ht, hn⟩
      · refine ⟨bound, lower, Nat.le_refl _, service, ?_⟩
        intro k hl hk
        cases hx : x k with
        | false => rfl
        | true => exact False.elim (earlier ⟨k, hl, hk, hx⟩)

/-- Input-side progress: a later high input is sufficient. The theorem produces
a delivery time no later than the supplied service bound. -/
theorem rearm_delivery_by (a x : Nat → Bool) (r bound : Nat)
    (edge : rise a r = true) (later : r < bound) (service : x bound = true) :
    ∃ t, r < t ∧ t ≤ bound ∧ fires a x t = true := by
  obtain ⟨t, ht, hb, hx, hn⟩ := first_high_in_interval x (r + 1) bound (by omega) service
  refine ⟨t, by omega, hb, rearm_first_trigger a x r t edge (by omega) ?_ hx⟩
  intro k hr hk
  exact hn k (by omega) hk

theorem initial_delivery_by (a x : Nat → Bool) (bound : Nat) (service : x bound = true) :
    ∃ t, t ≤ bound ∧ fires a x t = true := by
  obtain ⟨t, _, hb, hx, hn⟩ := first_high_in_interval x 0 bound (by omega) service
  exact ⟨t, hb, initial_first_trigger a x t (fun k hk => hn k (by omega) hk) hx⟩

theorem rearm_eventual_delivery (a x : Nat → Bool) (r : Nat)
    (edge : rise a r = true) (service : ∃ bound, r < bound ∧ x bound = true) :
    ∃ t, r < t ∧ fires a x t = true := by
  obtain ⟨bound, hb, hx⟩ := service
  obtain ⟨t, ht, _, hf⟩ := rearm_delivery_by a x r bound edge hb hx
  exact ⟨t, ht, hf⟩

/-- Distinct deliveries require a new arm edge at or after the earlier delivery.
This is the exact consume/rearm boundary: an edge simultaneous with the earlier
delivery is sufficient, and an earlier unused arm cannot produce a duplicate. -/
theorem two_fires_require_rearm (a x : Nat → Bool) (u v : Nat)
    (hu : fires a x u = true) (hv : fires a x v = true) (order : u < v) :
    ∃ r, u ≤ r ∧ r < v ∧ rise a r = true := by
  have xu := (fires_iff_available a x u).mp hu |>.2
  have av := (fires_iff_available a x v).mp hv |>.1
  rcases av with hn | ⟨r, hr, he, hn⟩
  · have hfalse := hn u order
    rw [xu] at hfalse
    cases hfalse
  · have hur : u ≤ r := by
      by_cases h : u ≤ r
      · exact h
      · have hfalse := hn u (by omega) order
        rw [xu] at hfalse
        cases hfalse
    exact ⟨r, hur, hr, he⟩

theorem no_second_without_rearm (a x : Nat → Bool) (u v : Nat)
    (hu : fires a x u = true) (order : u < v)
    (noRearm : ∀ r, u ≤ r → r < v → rise a r = false) :
    fires a x v = false := by
  cases hv : fires a x v with
  | false => rfl
  | true =>
      obtain ⟨r, hur, hrv, he⟩ := two_fires_require_rearm a x u v hu hv order
      have hfalse := noRearm r hur hrv
      rw [he] at hfalse
      cases hfalse

theorem rise_prefix (a b : Nat → Bool) (t : Nat)
    (same : ∀ k ≤ t, a k = b k) : rise a t = rise b t := by
  simp [rise, edgePrevious, same t (by omega), same (t - 1) (by omega)]

/-- Causality of state for arbitrary finite prefixes; later inputs are irrelevant. -/
theorem ready_prefix (a x b y : Nat → Bool) (t : Nat) :
    (∀ k < t, a k = b k) → (∀ k < t, x k = y k) →
      ready a x t = ready b y t := by
  induction t with
  | zero => intros; rfl
  | succ t ih =>
      intro ha hx
      have hr := rise_prefix a b t (fun k hk => ha k (by omega))
      have hq := ih (fun k hk => ha k (by omega)) (fun k hk => hx k (by omega))
      simp only [ready, hr, hq, hx t (by omega)]

/-- The current arm value cannot affect the current output; it can only affect
the next state. The current trigger value is observed without an extra delay. -/
theorem fires_prefix (a x b y : Nat → Bool) (t : Nat)
    (ha : ∀ k < t, a k = b k) (hx : ∀ k ≤ t, x k = y k) :
    fires a x t = fires b y t := by
  simp only [fires, ready_prefix a x b y t ha (fun k hk => hx k (by omega)), hx t (by omega)]

/-- Event identities are source clock indices, not Boolean payloads. -/
def eventTimes (a x : Nat → Bool) (T : Nat) : List Nat :=
  (List.range (T + 1)).filter (fires a x)

/-- Exact delivery/no-loss/no-spurious-event statement for the supported events. -/
theorem eventTimes_spec (a x : Nat → Bool) (T t : Nat) :
    t ∈ eventTimes a x T ↔ t ≤ T ∧ Available a x t ∧ x t = true := by
  simp only [eventTimes, List.mem_filter, List.mem_range, fires_iff_available]
  constructor
  · rintro ⟨ht, ha, hx⟩
    exact ⟨by omega, ha, hx⟩
  · rintro ⟨ht, ha, hx⟩
    exact ⟨by omega, ha, hx⟩

theorem eventTimes_nodup (a x : Nat → Bool) (T : Nat) :
    (eventTimes a x T).Nodup := List.nodup_range.filter _

theorem eventTimes_ordered (a x : Nat → Bool) (T : Nat) :
    (eventTimes a x T).Pairwise (fun u v => u < v) := by
  have hr : (List.range (T + 1)).Pairwise (fun u v => u < v) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simpa using hij
  exact List.Pairwise.filter (fires a x) hr

theorem eventTimes_prefix (a x : Nat → Bool) (T U : Nat) (h : T ≤ U) :
    (eventTimes a x T).IsPrefix (eventTimes a x U) := by
  apply List.IsPrefix.filter
  refine ⟨(List.range (U - T)).map (fun n => T + 1 + n), ?_⟩
  calc
    _ = List.range ((T + 1) + (U - T)) := List.range_add.symm
    _ = List.range (U + 1) := by congr 1; omega

/-- A productive witness with an arbitrary requested startup length. -/
theorem one_shot_witness (n : Nat) :
    fires (fun _ => false) (fun t => decide (t = n)) n = true := by
  apply initial_first_trigger
  · intro k hk
    simp [show k ≠ n by omega]
  · simp

def periodicArm (t : Nat) : Bool := decide (t % 2 = 0)

theorem periodic_rise_even (n : Nat) : rise periodicArm (2 * n) = true := by
  have hnow : (2 * n) % 2 = 0 := by omega
  by_cases ht : 1 ≤ 2 * n
  · have hprev : (2 * n - 1) % 2 ≠ 0 := by omega
    simp [rise, periodicArm, edgePrevious, ht, hnow, hprev]
  · simp [rise, periodicArm, edgePrevious, ht, hnow]

/-- Infinite repeated useful operation: an arbitrary odd cycle delivers a trigger. -/
theorem periodic_delivery (n : Nat) :
    fires periodicArm (fun _ => true) (2 * n + 1) = true := by
  exact (next_output_after_rearm periodicArm (fun _ => true) (2 * n) (periodic_rise_even n))

theorem unbounded_productive_witness (bound : Nat) :
    ∃ t, bound < t ∧ fires periodicArm (fun _ => true) t = true :=
  ⟨2 * bound + 1, by omega, periodic_delivery bound⟩

/-- The source mask's informal "one cycle" wording cannot be made unconditional:
the initial firing and a simultaneous rising arm produce two consecutive highs. -/
theorem consecutive_high_counterexample :
    fires (fun _ => true) (fun _ => true) 0 = true ∧
    fires (fun _ => true) (fun _ => true) 1 = true ∧
    fires (fun _ => true) (fun _ => true) 2 = false := by decide

/-- The trigger is level-sensitive: rearming a continuously high trigger produces
a later firing without a new trigger rising edge. -/
theorem held_trigger_rearm_counterexample :
    fires (fun t => decide (t = 1)) (fun _ => true) 1 = false ∧
    fires (fun t => decide (t = 1)) (fun _ => true) 2 = true ∧
    rise (fun _ => true) 2 = false := by decide

/-- Two arm edges before service coalesce. A per-arm queued-delivery contract
would incorrectly predict another output on cycle 5. -/
theorem coalescing_counterexample :
    rise (fun t => decide (t = 0 ∨ t = 2)) 0 = true ∧
    rise (fun t => decide (t = 0 ∨ t = 2)) 2 = true ∧
    fires (fun t => decide (t = 0 ∨ t = 2)) (fun t => decide (4 ≤ t)) 4 = true ∧
    fires (fun t => decide (t = 0 ∨ t = 2)) (fun t => decide (4 ≤ t)) 5 = false := by decide

end Casper.Blocks.ArmedTrigger
