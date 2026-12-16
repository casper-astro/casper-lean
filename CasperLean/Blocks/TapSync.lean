import Std

/-!
# The static `sync_delay` child of `casper_library_pfbs/tap`

Pinned source: mlib_devel 6989d899ee09873333fdad1b6c182869bcfa027f,
casper_library_delays.slx, static subsystem SID 237.  Its loadable down-counter
starts at zero.  The enable is `sync OR counter != 0`; load has priority over
decrement.  The combinational output compares the *pre-edge* counter with one.
Delay zero selects the input directly.  This is a retriggerable timer, not a FIFO.

`count` is executable primitive composition. `LastEvent` and `Pulse` are
independent quantified history contracts, with no call to that implementation.
The event observation is proof-only provenance, not an invented public pin.
-/

namespace CasperLean.Tap.Sync

/-- The actual load/decrement/hold priority, including the enabled zero case. -/
def step (delay count : Nat) (sync : Bool) : Nat :=
  if sync then delay else if count = 0 then count else count - 1

theorem step_eq (delay count : Nat) (sync : Bool) :
    step delay count sync = if sync then delay else count - 1 := by
  cases sync
  · by_cases h : count = 0 <;> simp [step, h]
  · simp [step]

/-- State before clock `t`, after edges numbered `0` through `t-1`. -/
def count (delay : Nat) (sync : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => step delay (count delay sync t) (sync t)

/-- The most recent input trigger strictly before the observed clock. -/
def latest (sync : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | t + 1 => if sync t then some t else latest sync t

/-- A quantified event-history specification, independent of both state machines. -/
def LastEvent (sync : Nat → Bool) (t n : Nat) : Prop :=
  n < t ∧ sync n = true ∧ ∀ k, n < k → k < t → sync k = false

theorem latest_eq_some_iff (sync : Nat → Bool) (t n : Nat) :
    latest sync t = some n ↔ LastEvent sync t n := by
  induction t generalizing n with
  | zero => simp [latest, LastEvent]
  | succ t ih =>
    cases hs : sync t with
    | false =>
      simp only [latest, hs, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      constructor
      · rintro ⟨hn, hsn, hquiet⟩
        refine ⟨by omega, hsn, ?_⟩
        intro k hnk hkt
        by_cases h : k = t
        · simpa [h] using hs
        · exact hquiet k hnk (by omega)
      · rintro ⟨hn, hsn, hquiet⟩
        have hnt : n < t := by
          by_cases h : n < t
          · exact h
          · have he : n = t := by omega
            subst n
            simp [hs] at hsn
        exact ⟨hnt, hsn, fun k hnk hkt => hquiet k hnk (by omega)⟩
    | true =>
      simp only [latest, hs, ↓reduceIte, Option.some.injEq]
      constructor
      · intro h
        subst n
        exact ⟨by omega, hs, by intro k htk hkt; omega⟩
      · rintro ⟨hn, hsn, hquiet⟩
        by_cases h : t = n
        · exact h
        · have hnt : n < t := by omega
          have hfalse := hquiet t hnt (by omega)
          simp [hs] at hfalse

theorem latest_prefix (a b : Nat → Bool) (t : Nat)
    (h : ∀ k, k < t → a k = b k) : latest a t = latest b t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [latest, h t (by omega)]
    rw [ih (fun k hk => h k (by omega))]

/-- Direct clock-distance expression, including exhaustion of a pending trigger. -/
def remaining (delay t : Nat) : Option Nat → Nat
  | none => 0
  | some n => delay - (t - 1 - n)

theorem count_latest (delay : Nat) (sync : Nat → Bool) (t : Nat) :
    count delay sync t = remaining delay t (latest sync t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    cases hs : sync t with
    | true => simp [count, step, latest, hs, remaining]
    | false =>
      rw [count, step_eq]
      simp only [hs, Bool.false_eq_true, ↓reduceIte, latest]
      rw [ih]
      cases hl : latest sync t with
      | none => simp [remaining]
      | some n =>
        have hn := ((latest_eq_some_iff sync t n).mp hl).1
        simp only [remaining]
        omega

theorem count_bound (delay : Nat) (sync : Nat → Bool) (t : Nat) :
    count delay sync t ≤ delay := by
  rw [count_latest]
  cases latest sync t <;> simp [remaining]

/-- The natural model embeds exactly in every unsigned word able to hold DelayLen. -/
theorem counter_word_exact (delay width : Nat) (sync : Nat → Bool) (t : Nat)
    (hwidth : delay < 2 ^ width) :
    (BitVec.ofNat width (count delay sync t)).toNat = count delay sync t := by
  simp only [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (count_bound delay sync t) hwidth)

theorem load_priority (delay : Nat) (sync : Nat → Bool) (t : Nat)
    (h : sync t = true) : count delay sync (t + 1) = delay := by
  simp [count, step, h]

theorem quiet_decrement (delay : Nat) (sync : Nat → Bool) (t : Nat)
    (h : sync t = false) :
    count delay sync (t + 1) = count delay sync t - 1 := by
  rw [count, step_eq]
  simp [h]

theorem count_prefix (delay : Nat) (a b : Nat → Bool) (t : Nat)
    (h : ∀ k, k < t → a k = b k) : count delay a t = count delay b t := by
  rw [count_latest, count_latest, latest_prefix a b t h]

/-- Physical combinational output, with zero-delay mux selection explicit. -/
def output (delay : Nat) (sync : Nat → Bool) (t : Nat) : Bool :=
  if delay = 0 then sync t else decide (count delay sync t = 1)

/-- Ghost source event, defined from the actual state and last-trigger register. -/
def event (delay : Nat) (sync : Nat → Bool) (t : Nat) : Option Nat :=
  if delay = 0 then (if sync t then some t else none)
  else if count delay sync t = 1 then latest sync t else none

/-- The exact history condition for a delivered pulse: no intervening retrigger. -/
def Pulse (delay : Nat) (sync : Nat → Bool) (t n : Nat) : Prop :=
  sync n = true ∧ t = n + delay ∧ ∀ k, n < k → k < t → sync k = false

theorem event_iff (delay : Nat) (sync : Nat → Bool) (t n : Nat) :
    event delay sync t = some n ↔ Pulse delay sync t n := by
  by_cases hd : delay = 0
  · subst delay
    constructor
    · intro h
      cases hs : sync t with
      | false => simp [event, hs] at h
      | true =>
        simp only [event, ↓reduceIte, hs, Option.some.injEq] at h
        subst n
        exact ⟨hs, by omega, by intro k htk hkt; omega⟩
    · rintro ⟨hs, ht, hquiet⟩
      have he : t = n := by omega
      subst t
      simp [event, hs]
  · simp only [event, hd, ↓reduceIte]
    constructor
    · intro h
      have hc : count delay sync t = 1 := by
        by_cases hc : count delay sync t = 1
        · exact hc
        · simp [hc] at h
      simp only [hc, ↓reduceIte] at h
      obtain ⟨hnt, hsn, hquiet⟩ := (latest_eq_some_iff sync t n).mp h
      have hr := count_latest delay sync t
      rw [h] at hr
      simp only [remaining] at hr
      exact ⟨hsn, by omega, hquiet⟩
    · rintro ⟨hsn, ht, hquiet⟩
      have hnt : n < t := by omega
      have hl := (latest_eq_some_iff sync t n).mpr ⟨hnt, hsn, hquiet⟩
      have hc : count delay sync t = 1 := by
        rw [count_latest, hl]
        simp only [remaining]
        omega
      simp [hc, hl]

theorem event_isSome_iff (delay : Nat) (sync : Nat → Bool) (t : Nat) :
    (event delay sync t).isSome = true ↔ output delay sync t = true := by
  by_cases hd : delay = 0
  · cases hs : sync t <;> simp [event, output, hd, hs]
  · by_cases hc : count delay sync t = 1
    · have hr := count_latest delay sync t
      cases hl : latest sync t with
      | none => simp [hl, remaining, hc] at hr
      | some n => simp [event, output, hd, hc, hl]
    · simp [event, output, hd, hc]

/-- Principal physical-output theorem, for every delay, history and clock. -/
theorem output_iff (delay : Nat) (sync : Nat → Bool) (t : Nat) :
    output delay sync t = true ↔ ∃ n, Pulse delay sync t n := by
  rw [← event_isSome_iff]
  constructor
  · intro h
    cases he : event delay sync t with
    | none => simp [he] at h
    | some n => exact ⟨n, (event_iff delay sync t n).mp he⟩
  · rintro ⟨n, hn⟩
    rw [(event_iff delay sync t n).mpr hn]
    rfl

theorem zero_delay (sync : Nat → Bool) (t : Nat) : output 0 sync t = sync t := by
  simp [output]

theorem positive_startup (delay : Nat) (sync : Nat → Bool) (hd : 0 < delay) :
    output delay sync 0 = false := by
  simp [output, Nat.ne_of_gt hd, count]

theorem no_spurious (delay : Nat) (sync : Nat → Bool) (t n : Nat)
    (h : event delay sync t = some n) : sync n = true ∧ t = n + delay := by
  have hp := (event_iff delay sync t n).mp h
  exact ⟨hp.1, hp.2.1⟩

theorem no_duplication (delay : Nat) (sync : Nat → Bool) (t u n : Nat)
    (ht : event delay sync t = some n) (hu : event delay sync u = some n) : t = u := by
  have h₁ := (no_spurious delay sync t n ht).2
  have h₂ := (no_spurious delay sync u n hu).2
  omega

theorem no_reordering (delay : Nat) (sync : Nat → Bool) (t u n m : Nat)
    (ht : event delay sync t = some n) (hu : event delay sync u = some m) :
    t < u ↔ n < m := by
  have h₁ := (no_spurious delay sync t n ht).2
  have h₂ := (no_spurious delay sync u m hu).2
  omega

/-- Productive input-side service condition; no desired-output assumption occurs. -/
theorem isolated_delivery (delay : Nat) (sync : Nat → Bool) (n : Nat)
    (htrigger : sync n = true)
    (hquiet : ∀ k, n < k → k < n + delay → sync k = false) :
    event delay sync (n + delay) = some n ∧ output delay sync (n + delay) = true := by
  have he := (event_iff delay sync (n + delay) n).mpr ⟨htrigger, rfl, hquiet⟩
  exact ⟨he, (event_isSome_iff delay sync (n + delay)).mp (by rw [he]; rfl)⟩

/-- A later load before the deadline cancels the older pulse. -/
theorem retrigger_cancels (delay : Nat) (sync : Nat → Bool) (n m : Nat)
    (hnm : n < m) (hmt : m < n + delay) (hm : sync m = true) :
    event delay sync (n + delay) ≠ some n := by
  intro h
  have hp := (event_iff delay sync (n + delay) n).mp h
  have hf := hp.2.2 m hnm hmt
  simp [hm] at hf

theorem retrigger_no_output_at_old_deadline
    (delay : Nat) (sync : Nat → Bool) (n m : Nat)
    (hnm : n < m) (hmt : m < n + delay) (hm : sync m = true) :
    output delay sync (n + delay) = false := by
  cases ho : output delay sync (n + delay) with
  | false => rfl
  | true =>
    obtain ⟨j, hj⟩ := (output_iff delay sync (n + delay)).mp ho
    have hje : j = n := by have := hj.2.1; omega
    subst j
    have hf := hj.2.2 m hnm hmt
    simp [hm] at hf

/-- A load on the delivery clock does not hide the pre-edge pulse. -/
theorem simultaneous_delivery_and_load (delay : Nat) (sync : Nat → Bool) (n : Nat)
    (htrigger : sync n = true)
    (hquiet : ∀ k, n < k → k < n + delay → sync k = false)
    (hnew : sync (n + delay) = true) :
    output delay sync (n + delay) = true ∧
      count delay sync (n + delay + 1) = delay := by
  exact ⟨(isolated_delivery delay sync n htrigger hquiet).2,
    load_priority delay sync (n + delay) hnew⟩

theorem output_prefix (delay : Nat) (a b : Nat → Bool) (t : Nat)
    (h : ∀ k, k ≤ t → a k = b k) : output delay a t = output delay b t := by
  unfold output
  rw [count_prefix delay a b t (fun k hk => h k (by omega)), h t (by omega)]

/-- One legal isolated trigger at an arbitrary event number, for every delay. -/
def singlePulse (n : Nat) (t : Nat) : Bool := decide (t = n)

theorem productive_witness (delay n : Nat) :
    event delay (singlePulse n) (n + delay) = some n ∧
      output delay (singlePulse n) (n + delay) = true := by
  apply isolated_delivery
  · simp [singlePulse]
  · intro k hnk hkt
    simp [singlePulse, show k ≠ n by omega]

/-- Distinguishes the source's retrigger timer from a four-clock FIFO delay. -/
theorem not_fifo_witness :
    output 4 (fun t => decide (t = 0 ∨ t = 2)) 4 = false ∧
    output 4 (fun t => decide (t = 0 ∨ t = 2)) 6 = true := by decide

theorem load_at_deadline_witness :
    output 4 (fun t => decide (t = 0 ∨ t = 4)) 4 = true ∧
    count 4 (fun t => decide (t = 0 ∨ t = 4)) 5 = 4 ∧
    output 4 (fun t => decide (t = 0 ∨ t = 4)) 8 = true := by decide

theorem sustained_trigger_witness :
    output 4 (fun _ => true) 20 = false ∧
    output 1 (fun _ => true) 20 = true ∧
    output 0 (fun _ => true) 0 = true := by decide

end CasperLean.Tap.Sync
