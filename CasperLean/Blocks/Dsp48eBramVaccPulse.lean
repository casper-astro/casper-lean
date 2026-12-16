import CasperLean.Blocks.Dsp48eBramVaccBasic

/-!
# Exact source pulse extension

The embedded source uses a rising-edge detector followed by a resettable
counter, initially zero.  In particular, the startup window is valid, and a
rising edge changes the counter on the following clock.  `epoch` records input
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
  decide (t - epoch ns t < c.length)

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

/-- Exact saturating count, for arbitrary finite prefixes of any input stream. -/
theorem pulseRun_count (c : Config) (ns : Nat → Bool) (t : Nat) :
    (pulseRun c ns t).count = min c.length (t - epoch ns t) := by
  induction t with
  | zero => simp [pulseRun, pulseInitial, epoch]
  | succ t ih =>
    have he := epoch_le_time ns t
    change (pulseStep c (pulseRun c ns t) (ns t)).count = _
    dsimp only [pulseStep, extenderStep]
    rw [pulseRun_previous]
    change (if rising ns t then 0
      else if pulseValid c (pulseRun c ns t)
        then (pulseRun c ns t).count + 1 else (pulseRun c ns t).count) =
      min c.length ((t + 1) - (if rising ns t then t + 1 else epoch ns t))
    cases hr : rising ns t
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have ha : t + 1 - epoch ns t = (t - epoch ns t) + 1 := by omega
      rw [ha]
      by_cases hlt : t - epoch ns t < c.length
      · have hmin : min c.length (t - epoch ns t) = t - epoch ns t :=
          Nat.min_eq_right (by omega)
        have hv : pulseValid c (pulseRun c ns t) = true := by
          simp [pulseValid, ih, hmin] <;> omega
        rw [hv]
        simp only [↓reduceIte, ih, hmin]
        exact (Nat.min_eq_right (by omega)).symm
      · have hmin : min c.length (t - epoch ns t) = c.length :=
          Nat.min_eq_left (by omega)
        have hv : pulseValid c (pulseRun c ns t) = false := by
          simp [pulseValid, ih, hmin]
        rw [hv]
        simp only [Bool.false_eq_true, ↓reduceIte, ih, hmin]
        exact (Nat.min_eq_left (by omega)).symm
    · simp

theorem pulseRun_count_bound (c : Config) (ns : Nat → Bool) (t : Nat) :
    (pulseRun c ns t).count ≤ c.length := by
  rw [pulseRun_count]
  exact Nat.min_le_left _ _

/-- Executable counter validity equals the independent event-time contract. -/
theorem pulseRun_valid (c : Config) (ns : Nat → Bool) (t : Nat) :
    pulseValid c (pulseRun c ns t) = specValid c ns t := by
  unfold pulseValid specValid
  rw [pulseRun_count]
  by_cases hlt : t - epoch ns t < c.length
  · have hmin : min c.length (t - epoch ns t) = t - epoch ns t :=
      Nat.min_eq_right (by omega)
    have hne : t - epoch ns t ≠ c.length := by omega
    simp [hmin, hlt, hne]
  · have hmin : min c.length (t - epoch ns t) = c.length :=
      Nat.min_eq_left (by omega)
    simp [hmin, hlt]

/-- A nonrecursive public characterization: initial fill, or an input rising
edge in the preceding `length` clocks.  A held high level creates no new edge. -/
theorem pulse_window (c : Config) (ns : Nat → Bool) (t : Nat) :
    specValid c ns t = true ↔
      t < c.length ∨ ∃ s, s < t ∧ rising ns s = true ∧ t ≤ s + c.length := by
  have he := epoch_le_time ns t
  constructor
  · intro hv
    have ha : t - epoch ns t < c.length := of_decide_eq_true hv
    rcases epoch_origin ns t with hz | ⟨s, hst, hrs, hse⟩
    · left
      omega
    · right
      exact ⟨s, hst, hrs, by omega⟩
  · intro hw
    apply decide_eq_true
    rcases hw with hinit | ⟨s, hst, hrs, hlast⟩
    · omega
    · have hs := rise_le_epoch ns t s hst hrs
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
  have hl := c.length_ge
  simp [pulseValid, hc] <;> omega

theorem low_epoch (t : Nat) : epoch (fun _ => false) t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [epoch, rising, ih]

theorem low_history_startup (c : Config) (t : Nat) :
    specValid c (fun _ => false) t = decide (t < c.length) := by
  simp [specValid, low_epoch]

theorem held_high_epoch (t : Nat) : epoch (fun _ => true) (t + 1) = 1 := by
  induction t with
  | zero => simp [epoch, rising, previousInput]
  | succ t ih => exact ih

/-- A high input forever still expires; only its initial rising edge is seen. -/
theorem held_high_valid (c : Config) (t : Nat) :
    specValid c (fun _ => true) t = true ↔ t ≤ c.length := by
  cases t with
  | zero =>
    have hl := c.length_ge
    simp [specValid, epoch] <;> omega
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

/-- Every isolated pulse, including arbitrary delay and overlap with startup. -/
theorem single_pulse_window (c : Config) (eventTime t : Nat) :
    specValid c (singlePulse eventTime) t = true ↔
      t < c.length ∨ (eventTime < t ∧ t ≤ eventTime + c.length) := by
  rw [pulse_window]
  constructor
  · intro h
    rcases h with hi | ⟨s, hst, hrs, hend⟩
    · exact Or.inl hi
    · rw [singlePulse_rising] at hrs
      have hs : s = eventTime := of_decide_eq_true hrs
      subst s
      exact Or.inr ⟨hst, hend⟩
  · intro h
    rcases h with hi | ⟨hst, hend⟩
    · exact Or.inl hi
    · exact Or.inr ⟨eventTime, hst, by simp [singlePulse_rising], hend⟩

/-- Useful-operation and boundary witness for every supported vector length:
a sufficiently late rising edge has no same-cycle validity, produces exactly
`length` subsequent valid clocks, then drains. -/
theorem delayed_pulse_witness (c : Config) (eventTime : Nat) (ha : c.length ≤ eventTime) :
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
      right
      constructor <;> omega
    · cases hv : specValid c (singlePulse eventTime) (eventTime + c.length + 1) with
      | false => rfl
      | true =>
        have hw := (single_pulse_window c eventTime (eventTime + c.length + 1)).1 hv
        omega

end Casper.Dsp48eBramVacc
