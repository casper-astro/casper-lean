import CasperLean.Blocks.Dsp48eBramVaccBasic

/-!
# Exact source pulse extension

The embedded source uses a rising-edge detector followed by a resettable
counter and a sticky register, both initially zero. A rising edge arms the
output and resets the counter for the following clock.  `epoch` records input
event times independently of the executable counter state.
-/

namespace Casper.Dsp48eBramVacc

def previousInput (ns : Nat → Bool) : Nat → Bool
  | 0 => false
  | t + 1 => ns t

def rising (ns : Nat → Bool) (t : Nat) : Bool :=
  ns t && !previousInput ns t

def pulseRun (c : Config) (ns : Nat → Bool) : Nat → PulseState
  | 0 => pulseInitial
  | t + 1 => pulseStep c (pulseRun c ns t) (ns t)

/-- The first clock after the latest input rising edge, or startup clock zero. -/
def epoch (ns : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => if rising ns t then t + 1 else epoch ns t

/-- Independent event-time specification, without invoking `pulseRun`. -/
def specValid (c : Config) (ns : Nat → Bool) (t : Nat) : Bool :=
  decide (0 < epoch ns t ∧ t - epoch ns t < c.length)

theorem pulseRun_previous (c : Config) (ns : Nat → Bool) (t : Nat) :
    (pulseRun c ns t).previous = previousInput ns t := by
  cases t <;> rfl

theorem epoch_le_time (ns : Nat → Bool) (t : Nat) : epoch ns t ≤ t := by
  induction t with
  | zero => simp [epoch]
  | succ t ih =>
    simp only [epoch]
    split <;> omega

theorem epoch_nondecreasing (ns : Nat → Bool) (t : Nat) :
    epoch ns t ≤ epoch ns (t + 1) := by
  have ht := epoch_le_time ns t
  simp only [epoch]
  split <;> omega

theorem epoch_origin (ns : Nat → Bool) (t : Nat) :
    epoch ns t = 0 ∨
      ∃ s, s < t ∧ rising ns s = true ∧ epoch ns t = s + 1 := by
  induction t with
  | zero => simp [epoch]
  | succ t ih =>
    cases hr : rising ns t
    · simp only [epoch, hr, Bool.false_eq_true, ↓reduceIte]
      rcases ih with hz | ⟨s, hst, hrs, he⟩
      · exact Or.inl hz
      · exact Or.inr ⟨s, by omega, hrs, he⟩
    · right
      exact ⟨t, by omega, hr, by simp [epoch, hr]⟩

theorem rise_le_epoch (ns : Nat → Bool) (t s : Nat)
    (hst : s < t) (hs : rising ns s = true) : s + 1 ≤ epoch ns t := by
  induction t generalizing s with
  | zero => omega
  | succ t ih =>
    by_cases heq : s = t
    · subst s
      simp [epoch, hs]
    · have hslt : s < t := by omega
      have hprev := ih s hslt hs
      have hmono := epoch_nondecreasing ns t
      omega

theorem pulseRun_armed (c : Config) (ns : Nat → Bool) (t : Nat) :
    (pulseRun c ns t).armed = decide (0 < epoch ns t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [pulseRun, pulseStep, extenderStep, pulseRun_previous, ih, epoch, rising]
    by_cases h : (ns t && !previousInput ns t) = true <;> simp only [h, ↓reduceIte] <;> simp

/-- Counter3 holds zero before the first edge and stops at the configured length. -/
def countSpec (c : Config) (ns : Nat → Bool) (t : Nat) : Nat :=
  if epoch ns t = 0 then 0 else min c.length (t - epoch ns t)

theorem pulseRun_count (c : Config) (ns : Nat → Bool) (t : Nat) :
    (pulseRun c ns t).count = countSpec c ns t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have := epoch_le_time ns t
    simp only [pulseRun, pulseStep, extenderStep, pulseRun_previous, extenderValid,
      pulseRun_armed, ih, countSpec, epoch]
    by_cases hr : (ns t && !previousInput ns t) = true
    · simp [rising, hr]
    · have hn : rising ns t = false := Bool.eq_false_iff.mpr hr
      by_cases h : epoch ns t = 0
      · simp [hn, hr, h]
      · have hp : 0 < epoch ns t := by omega
        simp [hn, hr, h, hp]
        split <;> omega

theorem pulseRun_count_bound (c : Config) (ns : Nat → Bool) (t : Nat) :
    (pulseRun c ns t).count ≤ c.length := by
  rw [pulseRun_count, countSpec]
  split <;> omega

theorem pulseRun_valid (c : Config) (ns : Nat → Bool) (t : Nat) :
    pulseValid c (pulseRun c ns t) = specValid c ns t := by
  rw [pulseValid, extenderValid, pulseRun_armed, pulseRun_count, countSpec]
  by_cases h : epoch ns t = 0
  · simp [h, specValid]
  · have hp : 0 < epoch ns t := by omega
    have hm : (min c.length (t - epoch ns t) ≠ c.length) ↔ t - epoch ns t < c.length := by omega
    apply Bool.eq_iff_iff.mpr
    simp [specValid, h, hp, hm]

/-- Every edge contributes exactly its next length clocks, including overlaps. -/
theorem pulse_window (c : Config) (ns : Nat → Bool) (t : Nat) :
    specValid c ns t = true ↔
      ∃ s, s < t ∧ rising ns s = true ∧ t ≤ s + c.length := by
  rw [specValid, decide_eq_true_eq]
  constructor
  · intro h
    rcases epoch_origin ns t with hz | ⟨s, hst, hrs, hse⟩
    · omega
    · exact ⟨s, hst, hrs, by omega⟩
  · rintro ⟨s, hst, hrs, hlast⟩
    have := rise_le_epoch ns t s hst hrs
    omega

/-- Reset wins even when the counter's enable is false at its terminal count. -/
theorem pulse_reset_priority (c : Config) (s : PulseState) (newAcc : Bool)
    (hreset : (newAcc && !s.previous) = true) :
    (pulseStep c s newAcc).count = 0 := by
  simp [pulseStep, extenderStep, hreset]

theorem pulse_rising_resets_next (c : Config) (ns : Nat → Bool) (t : Nat)
    (hr : rising ns t = true) :
    (pulseRun c ns (t + 1)).count = 0 ∧
      pulseValid c (pulseRun c ns (t + 1)) = true := by
  have hc : (pulseRun c ns (t + 1)).count = 0 := by
    simp only [pulseRun]
    apply pulse_reset_priority
    simpa [rising, pulseRun_previous] using hr
  refine ⟨hc, ?_⟩
  rw [pulseRun_valid, pulse_window]
  have := c.length_ge
  exact ⟨t, by omega, hr, by omega⟩

theorem low_epoch (t : Nat) : epoch (fun _ => false) t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [epoch, rising, ih]

theorem low_history_quiet (c : Config) (t : Nat) :
    specValid c (fun _ => false) t = false := by
  simp [specValid, low_epoch]

theorem held_high_epoch (t : Nat) : epoch (fun _ => true) (t + 1) = 1 := by
  induction t with
  | zero => simp [epoch, rising, previousInput]
  | succ t ih => exact ih

/-- A high input forever still expires; only its initial rising edge is seen. -/
theorem held_high_valid (c : Config) (t : Nat) :
    specValid c (fun _ => true) t = true ↔ 0 < t ∧ t ≤ c.length := by
  cases t with
  | zero => simp [specValid, epoch]
  | succ t =>
    simp only [specValid, held_high_epoch]
    simp <;> omega

def singlePulse (eventTime : Nat) (t : Nat) : Bool := decide (t = eventTime)

theorem singlePulse_rising (eventTime t : Nat) :
    rising (singlePulse eventTime) t = decide (t = eventTime) := by
  cases t with
  | zero => simp [rising, previousInput, singlePulse]
  | succ t =>
    by_cases h : t + 1 = eventTime
    · have hn : t ≠ eventTime := by omega
      simp [rising, previousInput, singlePulse, h, hn]
    · simp [rising, previousInput, singlePulse, h]

theorem single_pulse_window (c : Config) (eventTime t : Nat) :
    specValid c (singlePulse eventTime) t = true ↔
      eventTime < t ∧ t ≤ eventTime + c.length := by
  simp only [pulse_window, singlePulse_rising, decide_eq_true_eq]
  constructor
  · rintro ⟨s, hs, rfl, hl⟩
    exact ⟨hs, hl⟩
  · exact fun h => ⟨eventTime, h.1, rfl, h.2⟩

/-- Useful-operation and boundary witness for every supported vector length:
a rising edge has no same-cycle validity, produces exactly
`length` subsequent valid clocks, then drains. -/
theorem delayed_pulse_witness (c : Config) (eventTime : Nat) :
    specValid c (singlePulse eventTime) eventTime = false ∧
    (∀ j, j < c.length → specValid c (singlePulse eventTime) (eventTime + 1 + j) = true) ∧
    specValid c (singlePulse eventTime) (eventTime + c.length + 1) = false := by
  constructor
  · cases hv : specValid c (singlePulse eventTime) eventTime with
    | false => rfl
    | true =>
      have hw := (single_pulse_window c eventTime eventTime).1 hv
      omega
  · constructor
    · intro j hj
      apply (single_pulse_window c eventTime (eventTime + 1 + j)).2
      constructor <;> omega
    · cases hv : specValid c (singlePulse eventTime) (eventTime + c.length + 1) with
      | false => rfl
      | true =>
        have hw := (single_pulse_window c eventTime (eventTime + c.length + 1)).1 hv
        omega

end Casper.Dsp48eBramVacc
