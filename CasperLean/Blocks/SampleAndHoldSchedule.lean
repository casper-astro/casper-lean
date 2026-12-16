import Mathlib.Data.Nat.Basic
import Lean.Elab.Tactic.Omega

/-!
# Independent sample-and-hold event schedule

The specification uses the age of the most recent input sync and the greatest
eligible trigger index.  It does not call the executable counter or registers.
A trigger at clock `s` selects input data at `s + 1`, visible at `s + 2`.
Every theorem quantifies arbitrary histories and arbitrary natural clock indices.
-/

namespace Casper.SampleAndHold

/-- Clock immediately after the latest sync strictly before the queried clock,
or zero if the history has not yet supplied a sync. -/
def epoch (sync : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => if sync t then t + 1 else epoch sync t

/-- Independent period phase measured from the last input sync. -/
def phase (p : Nat) (sync : Nat → Bool) (t : Nat) : Nat :=
  (t - epoch sync t) % p

/-- Input-side capture request: a sync or the final phase of a period. -/
def trigger (p : Nat) (sync : Nat → Bool) (t : Nat) : Bool :=
  sync t || decide (phase p sync t = p - 1)

/-- Greatest true-event index strictly below the supplied horizon. -/
def latest (tr : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | n + 1 => if tr n then some n else latest tr n

/-- Identity of the trigger whose captured data is visible at clock `t`.
The subtraction accounts for both the enable register and data register. -/
def eventAt (p : Nat) (sync : Nat → Bool) (t : Nat) : Option Nat :=
  latest (trigger p sync) (t - 1)

/-- Public value specification, by the selected input event rather than a
recurrence over the executable register state. -/
def holdSpec {α : Type*} (initial : α) (data : Nat → α)
    (p : Nat) (sync : Nat → Bool) (t : Nat) : α :=
  match eventAt p sync t with
  | none => initial
  | some s => data (s + 1)

theorem epoch_zero (sync : Nat → Bool) : epoch sync 0 = 0 := rfl

theorem epoch_succ (sync : Nat → Bool) (t : Nat) :
    epoch sync (t + 1) = if sync t then t + 1 else epoch sync t := rfl

theorem epoch_le (sync : Nat → Bool) (t : Nat) : epoch sync t ≤ t := by
  induction t with
  | zero => simp [epoch]
  | succ t ih =>
    cases hs : sync t
    · simp only [epoch, hs, Bool.false_eq_true, ↓reduceIte]
      exact Nat.le_trans ih (Nat.le_succ t)
    · simp [epoch, hs]

theorem epoch_mono_step (sync : Nat → Bool) (t : Nat) :
    epoch sync t ≤ epoch sync (t + 1) := by
  have h := epoch_le sync t
  cases hs : sync t
  · simp [epoch, hs]
  · simp only [epoch, hs, ↓reduceIte]
    exact Nat.le_trans h (Nat.le_succ t)

theorem epoch_congr (a b : Nat → Bool) (t : Nat)
    (h : ∀ s, s < t → a s = b s) : epoch a t = epoch b t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hp : ∀ s, s < t → a s = b s := by
      intro s hs
      exact h s (by omega)
    simp only [epoch, h t (by omega), ih hp]

theorem phase_zero (p : Nat) (sync : Nat → Bool) : phase p sync 0 = 0 := by
  simp [phase, epoch]

theorem phase_lt (p : Nat) (hp : 0 < p) (sync : Nat → Bool) (t : Nat) :
    phase p sync t < p := Nat.mod_lt _ hp

theorem phase_succ (p : Nat) (sync : Nat → Bool) (t : Nat) :
    phase p sync (t + 1) =
      if sync t then 0 else (phase p sync t + 1) % p := by
  have he := epoch_le sync t
  cases hs : sync t
  · simp only [phase, epoch, hs, Bool.false_eq_true, ↓reduceIte]
    rw [show t + 1 - epoch sync t = (t - epoch sync t) + 1 by omega]
    exact (Nat.add_mod (t - epoch sync t) 1 p).trans
      (by rw [Nat.add_mod ((t - epoch sync t) % p) 1 p, Nat.mod_mod])
  · simp [phase, epoch, hs]

theorem phase_congr (p : Nat) (a b : Nat → Bool) (t : Nat)
    (h : ∀ s, s < t → a s = b s) : phase p a t = phase p b t := by
  rw [phase, phase, epoch_congr a b t h]

theorem trigger_iff (p : Nat) (sync : Nat → Bool) (t : Nat) :
    trigger p sync t = true ↔ sync t = true ∨ phase p sync t = p - 1 := by
  simp [trigger]

theorem trigger_false_iff (p : Nat) (sync : Nat → Bool) (t : Nat) :
    trigger p sync t = false ↔ sync t = false ∧ phase p sync t ≠ p - 1 := by
  simp [trigger]

theorem trigger_of_sync (p : Nat) (sync : Nat → Bool) (t : Nat)
    (h : sync t = true) : trigger p sync t = true := by
  simp [trigger, h]

theorem trigger_congr (p : Nat) (a b : Nat → Bool) (t : Nat)
    (h : ∀ s, s ≤ t → a s = b s) : trigger p a t = trigger p b t := by
  have hp : phase p a t = phase p b t :=
    phase_congr p a b t (fun s hs => h s (by omega))
  simp only [trigger, hp, h t (by omega)]

/-- With no capture request, the phase advances without wrapping. A wrap would
itself have supplied a capture request at the preceding clock. -/
theorem phase_succ_of_no_trigger (p : Nat) (hp : 0 < p)
    (sync : Nat → Bool) (t : Nat) (h : trigger p sync t = false) :
    phase p sync (t + 1) = phase p sync t + 1 := by
  obtain ⟨hs, hn⟩ := (trigger_false_iff p sync t).mp h
  have hb := phase_lt p hp sync t
  rw [phase_succ, hs]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact Nat.mod_eq_of_lt (by omega)

theorem phase_no_trigger_prefix (p : Nat) (hp : 0 < p)
    (sync : Nat → Bool) (n k : Nat) :
    (∀ j, j < k → trigger p sync (n + j) = false) →
      phase p sync (n + k) = phase p sync n + k := by
  induction k with
  | zero => intro h; simp
  | succ k ih =>
    intro h
    have hpre : phase p sync (n + k) = phase p sync n + k :=
      ih (fun j hj => h j (by omega))
    rw [Nat.add_succ, phase_succ_of_no_trigger p hp sync (n + k) (h k (by omega)), hpre]
    omega

/-- Input sync cannot postpone captures indefinitely: every interval of `p`
clocks contains a capture request, for every sync history and positive period. -/
theorem trigger_opportunity (p : Nat) (hp : 0 < p)
    (sync : Nat → Bool) (n : Nat) :
    ∃ s, n ≤ s ∧ s < n + p ∧ trigger p sync s = true := by
  by_contra h
  have hquiet : ∀ j, j < p → trigger p sync (n + j) = false := by
    intro j hj
    cases ht : trigger p sync (n + j)
    · rfl
    · exact False.elim (h ⟨n + j, by omega, by omega, ht⟩)
  have heq := phase_no_trigger_prefix p hp sync n p hquiet
  have hlt := phase_lt p hp sync (n + p)
  omega

theorem latest_zero (tr : Nat → Bool) : latest tr 0 = none := rfl

theorem latest_succ (tr : Nat → Bool) (n : Nat) :
    latest tr (n + 1) = if tr n then some n else latest tr n := rfl

/-- Exact greatest-event characterization; input event identity is independent
of equality or inequality between data payloads. -/
theorem latest_some_iff (tr : Nat → Bool) (n s : Nat) :
    latest tr n = some s ↔
      s < n ∧ tr s = true ∧ ∀ j, s < j → j < n → tr j = false := by
  induction n with
  | zero => simp [latest]
  | succ n ih =>
    cases ht : tr n
    · simp only [latest, ht, Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · rintro ⟨hs, htr, hlast⟩
        refine ⟨by omega, htr, ?_⟩
        intro j hsj hj
        by_cases hjn : j < n
        · exact hlast j hsj hjn
        · have hje : j = n := by omega
          simpa only [hje] using ht
      · rintro ⟨hs, htr, hlast⟩
        have hsn : s < n := by
          by_contra hh
          have he : s = n := by omega
          subst s
          simp [ht] at htr
        exact ⟨hsn, htr, fun j hsj hj => hlast j hsj (by omega)⟩
    · simp only [latest, ht, ↓reduceIte, Option.some.injEq]
      constructor
      · intro hns
        subst s
        exact ⟨by omega, ht, fun j hnj hj => False.elim (by omega)⟩
      · rintro ⟨hs, htr, hlast⟩
        by_contra hne
        have hsn : s < n := by omega
        have hf := hlast n hsn (by omega)
        simp [ht] at hf

theorem latest_none_iff (tr : Nat → Bool) (n : Nat) :
    latest tr n = none ↔ ∀ s, s < n → tr s = false := by
  induction n with
  | zero => simp [latest]
  | succ n ih =>
    cases ht : tr n
    · simp only [latest, ht, Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · intro h s hs
        by_cases hsn : s < n
        · exact h s hsn
        · have he : s = n := by omega
          simpa only [he] using ht
      · intro h s hs
        exact h s (by omega)
    · constructor
      · intro h
        simp [latest, ht] at h
      · intro h
        have hf := h n (by omega)
        simp [ht] at hf

theorem latest_mono (tr : Nat → Bool) (m n a b : Nat) (hmn : m ≤ n)
    (ha : latest tr m = some a) (hb : latest tr n = some b) : a ≤ b := by
  obtain ⟨ham, hat, _⟩ := (latest_some_iff tr m a).mp ha
  obtain ⟨_, _, hblast⟩ := (latest_some_iff tr n b).mp hb
  by_contra h
  have hfalse := hblast a (by omega) (by omega)
  simp [hat] at hfalse

theorem latest_congr (a b : Nat → Bool) (n : Nat)
    (h : ∀ s, s < n → a s = b s) : latest a n = latest b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp : ∀ s, s < n → a s = b s := fun s hs => h s (by omega)
    simp only [latest, h n (by omega), ih hp]

/-- The phase epoch is exactly the successor of the most recent sync, with
zero used only when no prior sync exists. -/
theorem epoch_latest (sync : Nat → Bool) (t : Nat) :
    epoch sync t = match latest sync t with
      | none => 0
      | some s => s + 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    cases hs : sync t <;> simp [epoch, latest, hs, ih]

theorem eventAt_zero (p : Nat) (sync : Nat → Bool) : eventAt p sync 0 = none := rfl

theorem eventAt_one (p : Nat) (sync : Nat → Bool) : eventAt p sync 1 = none := rfl

theorem eventAt_step (p : Nat) (sync : Nat → Bool) (t : Nat) :
    eventAt p sync (t + 2) =
      if trigger p sync t then some t else eventAt p sync (t + 1) := by
  simp [eventAt, show t + 2 - 1 = t + 1 by omega, latest]

theorem eventAt_some_iff (p : Nat) (sync : Nat → Bool) (t s : Nat) :
    eventAt p sync t = some s ↔
      s + 2 ≤ t ∧ trigger p sync s = true ∧
        ∀ j, s < j → j + 2 ≤ t → trigger p sync j = false := by
  rw [eventAt, latest_some_iff]
  constructor
  · rintro ⟨hs, ht, hlast⟩
    exact ⟨by omega, ht, fun j hsj hj => hlast j hsj (by omega)⟩
  · rintro ⟨hs, ht, hlast⟩
    exact ⟨by omega, ht, fun j hsj hj => hlast j hsj (by omega)⟩

theorem eventAt_none_iff (p : Nat) (sync : Nat → Bool) (t : Nat) :
    eventAt p sync t = none ↔ ∀ s, s + 2 ≤ t → trigger p sync s = false := by
  rw [eventAt, latest_none_iff]
  constructor <;> intro h s hs <;> exact h s (by omega)

theorem eventAt_delivery (p : Nat) (sync : Nat → Bool) (s : Nat)
    (h : trigger p sync s = true) : eventAt p sync (s + 2) = some s := by
  simp [eventAt_step, h]

theorem eventAt_mono (p : Nat) (sync : Nat → Bool) (m n a b : Nat)
    (hmn : m ≤ n) (ha : eventAt p sync m = some a)
    (hb : eventAt p sync n = some b) : a ≤ b :=
  latest_mono (trigger p sync) (m - 1) (n - 1) a b (by omega) ha hb

theorem eventAt_congr (p : Nat) (a b : Nat → Bool) (t : Nat)
    (h : ∀ s, s + 2 ≤ t → a s = b s) : eventAt p a t = eventAt p b t := by
  apply latest_congr
  intro s hs
  apply trigger_congr
  intro j hj
  exact h j (by omega)

theorem holdSpec_zero {α : Type*} (initial : α) (data : Nat → α)
    (p : Nat) (sync : Nat → Bool) : holdSpec initial data p sync 0 = initial := rfl

theorem holdSpec_one {α : Type*} (initial : α) (data : Nat → α)
    (p : Nat) (sync : Nat → Bool) : holdSpec initial data p sync 1 = initial := rfl

theorem holdSpec_step {α : Type*} (initial : α) (data : Nat → α)
    (p : Nat) (sync : Nat → Bool) (t : Nat) :
    holdSpec initial data p sync (t + 2) =
      if trigger p sync t then data (t + 1) else holdSpec initial data p sync (t + 1) := by
  unfold holdSpec
  rw [eventAt_step]
  cases ht : trigger p sync t <;> simp

theorem holdSpec_selected {α : Type*} (initial : α) (data : Nat → α)
    (p : Nat) (sync : Nat → Bool) (t s : Nat) (h : eventAt p sync t = some s) :
    holdSpec initial data p sync t = data (s + 1) := by
  simp [holdSpec, h]

theorem holdSpec_initial_of_no_event {α : Type*} (initial : α) (data : Nat → α)
    (p : Nat) (sync : Nat → Bool) (t : Nat) (h : eventAt p sync t = none) :
    holdSpec initial data p sync t = initial := by
  simp [holdSpec, h]

theorem holdSpec_delivery {α : Type*} (initial : α) (data : Nat → α)
    (p : Nat) (sync : Nat → Bool) (s : Nat) (h : trigger p sync s = true) :
    holdSpec initial data p sync (s + 2) = data (s + 1) := by
  exact holdSpec_selected initial data p sync (s + 2) s (eventAt_delivery p sync s h)

theorem holdSpec_hold {α : Type*} (initial : α) (data : Nat → α)
    (p : Nat) (sync : Nat → Bool) (t : Nat) (h : trigger p sync t = false) :
    holdSpec initial data p sync (t + 2) = holdSpec initial data p sync (t + 1) := by
  simp [holdSpec_step, h]

theorem holdSpec_sync_delivery {α : Type*} (initial : α) (data : Nat → α)
    (p : Nat) (sync : Nat → Bool) (t : Nat) (h : sync t = true) :
    holdSpec initial data p sync (t + 2) = data (t + 1) :=
  holdSpec_delivery initial data p sync t (trigger_of_sync p sync t h)

/-- Output at `t` depends only on controls through `t-2` and data through `t-1`.
This gives arbitrary-prefix consistency without selecting a fixed run length. -/
theorem holdSpec_congr {α : Type*} (initial : α) (a b : Nat → α)
    (p : Nat) (sa sb : Nat → Bool) (t : Nat)
    (hc : ∀ s, s + 2 ≤ t → sa s = sb s)
    (hd : ∀ s, s < t → a s = b s) :
    holdSpec initial a p sa t = holdSpec initial b p sb t := by
  have he := eventAt_congr p sa sb t hc
  unfold holdSpec
  rw [he]
  cases hs : eventAt p sb t with
  | none => rfl
  | some s =>
    have hst := ((eventAt_some_iff p sb t s).mp hs).1
    exact hd (s + 1) (by omega)

/-- Productive operation for every positive period and arbitrary sync history;
the witness identifies both the input event and the later sampled data clock. -/
theorem holdSpec_progress {α : Type*} (initial : α) (data : Nat → α)
    (p : Nat) (hp : 0 < p) (sync : Nat → Bool) (n : Nat) :
    ∃ s, n ≤ s ∧ s < n + p ∧ trigger p sync s = true ∧
      eventAt p sync (s + 2) = some s ∧
      holdSpec initial data p sync (s + 2) = data (s + 1) := by
  obtain ⟨s, hns, hsp, ht⟩ := trigger_opportunity p hp sync n
  exact ⟨s, hns, hsp, ht, eventAt_delivery p sync s ht,
    holdSpec_delivery initial data p sync s ht⟩

theorem epoch_no_sync (t : Nat) : epoch (fun _ => false) t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [epoch, ih]

theorem phase_no_sync (p t : Nat) : phase p (fun _ => false) t = t % p := by
  simp [phase, epoch_no_sync]

theorem trigger_no_sync (p t : Nat) :
    trigger p (fun _ => false) t = decide (t % p = p - 1) := by
  simp [trigger, phase_no_sync]

theorem trigger_no_sync_periodic (p : Nat) (hp : 0 < p) (k : Nat) :
    trigger p (fun _ => false) (k * p + (p - 1)) = true := by
  have hr : p - 1 < p := by omega
  simp [trigger_no_sync, Nat.add_mod, Nat.mod_eq_of_lt hr]

theorem eventAt_no_sync_startup (p : Nat) (hp : 0 < p) (t : Nat) (ht : t ≤ p) :
    eventAt p (fun _ => false) t = none := by
  apply (eventAt_none_iff p (fun _ => false) t).mpr
  intro s hs
  have hsp : s < p := by omega
  have hne : s ≠ p - 1 := by omega
  simp [trigger_no_sync, Nat.mod_eq_of_lt hsp, hne]

theorem eventAt_no_sync_first (p : Nat) (hp : 0 < p) :
    eventAt p (fun _ => false) (p + 1) = some (p - 1) := by
  have ht := trigger_no_sync_periodic p hp 0
  have hd := eventAt_delivery p (fun _ => false) (p - 1) (by simpa using ht)
  simpa [show p - 1 + 2 = p + 1 by omega] using hd

theorem holdSpec_no_sync_startup {α : Type*} (initial : α) (data : Nat → α)
    (p : Nat) (hp : 0 < p) (t : Nat) (ht : t ≤ p) :
    holdSpec initial data p (fun _ => false) t = initial :=
  holdSpec_initial_of_no_event initial data p (fun _ => false) t
    (eventAt_no_sync_startup p hp t ht)

theorem holdSpec_no_sync_periodic {α : Type*} (initial : α) (data : Nat → α)
    (p : Nat) (hp : 0 < p) (k : Nat) :
    holdSpec initial data p (fun _ => false) ((k + 1) * p + 1) = data ((k + 1) * p) := by
  have hd := holdSpec_delivery initial data p (fun _ => false)
    (k * p + (p - 1)) (trigger_no_sync_periodic p hp k)
  have he1 : k * p + (p - 1) + 1 = (k + 1) * p := by
    rw [Nat.add_mul]
    simp only [Nat.one_mul]
    omega
  have he2 : k * p + (p - 1) + 2 = (k + 1) * p + 1 := by omega
  simpa only [he1, he2] using hd

theorem trigger_all_sync (p t : Nat) : trigger p (fun _ => true) t = true := by
  simp [trigger]

theorem eventAt_all_sync (p t : Nat) : eventAt p (fun _ => true) (t + 2) = some t :=
  eventAt_delivery p (fun _ => true) t (trigger_all_sync p t)

theorem holdSpec_all_sync {α : Type*} (initial : α) (data : Nat → α) (p t : Nat) :
    holdSpec initial data p (fun _ => true) (t + 2) = data (t + 1) :=
  holdSpec_delivery initial data p (fun _ => true) t (trigger_all_sync p t)

theorem trigger_period_one (sync : Nat → Bool) (t : Nat) : trigger 1 sync t = true := by
  simp [trigger, phase, Nat.mod_one]

theorem holdSpec_period_one {α : Type*} (initial : α) (data : Nat → α)
    (sync : Nat → Bool) (t : Nat) :
    holdSpec initial data 1 sync (t + 2) = data (t + 1) :=
  holdSpec_delivery initial data 1 sync t (trigger_period_one sync t)

end Casper.SampleAndHold
