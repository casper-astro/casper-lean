import Std

/-!
Control circuit for the exact pinned `casper_library_accumulators/addr_bram_vacc`.

Clock `t` denotes register outputs before edge `t`.  The pulse-extender output
is gated by a sticky `Armed` register so cold start stays quiet before the first
rising edge of `new_acc`.  Both the pulse-extender counter and the count-limited
address counter (`cnt_to = vec_len - 1`) reset on rising edges of `new_acc`
(with the address reset delayed by one clock via `Delay4`).
-/

namespace Casper.AddrBramVacc

structure ControlState where
  previous : Bool
  armed : Bool
  count : Nat
  edgePrevious : Bool
  reset : Bool
  address : Nat
  we : Bool
  deriving DecidableEq, Repr

def controlInitial : ControlState :=
  ⟨false, false, 0, false, false, 0, false⟩

def pulseSelect (span : Nat) (s : ControlState) : Bool :=
  s.armed && decide (s.count ≠ span)

def controlStep (span period : Nat) (newAcc : Bool) (s : ControlState) : ControlState :=
  let pos := newAcc && !s.previous
  let edgeRise := newAcc && !s.edgePrevious
  let gate := pulseSelect span s
  { previous := newAcc
    armed := if pos then true else s.armed
    count := if pos then 0 else if gate then s.count + 1 else s.count
    edgePrevious := newAcc
    reset := edgeRise
    address := if s.reset then 0 else (s.address + 1) % period
    we := gate }

def controlRun (span period : Nat) (input : Nat → Bool) : Nat → ControlState
  | 0 => controlInitial
  | t + 1 => controlStep span period (input t) (controlRun span period input t)

/-- A count-limited counter wrapping at `period - 1` coincides with `(a + 1) % period`. -/
theorem countLimitedStep_eq_mod (period a : Nat) (ha : a < period) :
    (if a = period - 1 then 0 else a + 1) = (a + 1) % period := by
  by_cases h : a = period - 1
  · have he : a + 1 = period := by omega
    rw [ite_eq_left h, he, Nat.mod_self]
  · have hlt : a + 1 < period := by omega
    rw [ite_eq_right h, Nat.mod_eq_of_lt hlt]

/-- Input history immediately before the indicated clock, with explicit startup. -/
def previousInput (input : Nat → Bool) : Nat → Bool
  | 0 => false
  | t + 1 => input t

def risingInput (input : Nat → Bool) (t : Nat) : Bool :=
  input t && !(previousInput input t)

/-- Delayed rising-edge signal stored in `Delay4`. -/
def previousRise (input : Nat → Bool) : Nat → Bool
  | 0 => false
  | t + 1 => risingInput input t

/-- The successor of the last rising-input clock in the strict prefix `[0,t)`. -/
def lastRise (input : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => if risingInput input t then t + 1 else lastRise input t

/-- The last address-reset edge in the strict prefix; reset sees delayed rising edge. -/
def lastReset (input : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => if previousRise input t then t + 1 else lastReset input t

def controlCountSpec (span : Nat) (input : Nat → Bool) (t : Nat) : Nat :=
  if lastRise input t = 0 then 0 else min span (t - lastRise input t)

def controlPulseSpec (span : Nat) (input : Nat → Bool) (t : Nat) : Bool :=
  decide (0 < lastRise input t ∧ t - lastRise input t < span)

def controlWeSpec (span : Nat) (input : Nat → Bool) : Nat → Bool
  | 0 => false
  | t + 1 => controlPulseSpec span input t

theorem lastRise_le (input : Nat → Bool) (t : Nat) : lastRise input t ≤ t := by
  induction t with
  | zero => simp [lastRise]
  | succ t ih =>
    simp only [lastRise]
    split <;> omega

theorem lastReset_le (input : Nat → Bool) (t : Nat) : lastReset input t ≤ t := by
  induction t with
  | zero => simp [lastReset]
  | succ t ih =>
    simp only [lastReset]
    split <;> omega

/-- Delayed rising-edge resets lag rising-input epochs by exactly one clock once armed. -/
theorem lastReset_eq_lastRise_shift (input : Nat → Bool) (t : Nat) :
    lastReset input (t + 1) =
      if lastRise input t = 0 then 0 else lastRise input t + 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [lastReset, lastRise]
    dsimp [previousRise]
    by_cases hr : risingInput input t = true <;> simp [hr, ih]

/-- Nonzero epochs identify a real event, and no later event is omitted. -/
theorem lastRise_latest (input : Nat → Bool) (t : Nat) :
    0 < lastRise input t →
      risingInput input (lastRise input t - 1) = true ∧
      ∀ s, lastRise input t ≤ s → s < t → risingInput input s = false := by
  induction t with
  | zero => simp [lastRise]
  | succ t ih =>
    intro hp
    cases hr : risingInput input t with
    | false =>
      have he : lastRise input (t + 1) = lastRise input t := by simp [lastRise, hr]
      rw [he] at hp ⊢
      obtain ⟨event, latest⟩ := ih hp
      constructor
      · exact event
      · intro s hge hlt
        by_cases hs : s = t
        · simpa [hs] using hr
        · exact latest s hge (by omega)
    | true =>
      have he : lastRise input (t + 1) = t + 1 := by simp [lastRise, hr]
      rw [he] at hp ⊢
      constructor
      · simpa using hr
      · intro s hge hlt
        omega

theorem lastRise_eq_zero_of_prefix_low (input : Nat → Bool) (t : Nat)
    (quiet : ∀ s, s < t → input s = false) :
    lastRise input t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hlow : input t = false := quiet t (by omega)
    have hr : risingInput input t = false := by simp [risingInput, hlow]
    simp [lastRise, hr, ih (fun s hs => quiet s (by omega))]

theorem controlPrevious_exact (span period : Nat) (input : Nat → Bool) (t : Nat) :
    (controlRun span period input t).previous = previousInput input t := by
  cases t <;> rfl

theorem controlEdgePrevious_exact (span period : Nat) (input : Nat → Bool) (t : Nat) :
    (controlRun span period input t).edgePrevious = previousInput input t := by
  cases t <;> rfl

theorem controlReset_exact (span period : Nat) (input : Nat → Bool) (t : Nat) :
    (controlRun span period input t).reset = previousRise input t := by
  cases t with
  | zero => rfl
  | succ t =>
    simp [controlRun, controlStep, controlEdgePrevious_exact, previousRise, risingInput]

theorem controlArmed_exact (span period : Nat) (input : Nat → Bool) (t : Nat) :
    (controlRun span period input t).armed = decide (0 < lastRise input t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [controlRun, controlStep, lastRise]
    rw [controlPrevious_exact, ih]
    change (if risingInput input t then true else decide (0 < lastRise input t)) =
      decide (0 < if risingInput input t then t + 1 else lastRise input t)
    cases risingInput input t <;> simp

theorem control_min_increment (span elapsed : Nat) :
    (if min span elapsed ≠ span then min span elapsed + 1 else min span elapsed) =
      min span (elapsed + 1) := by
  by_cases h : span ≤ elapsed
  · have hs : span ≤ elapsed + 1 := by omega
    simp [Nat.min_eq_left h, Nat.min_eq_left hs]
  · have he : elapsed ≤ span := by omega
    have hs : elapsed + 1 ≤ span := by omega
    have hn : elapsed ≠ span := by omega
    simp [Nat.min_eq_right he, Nat.min_eq_right hs, hn]

theorem controlCount_exact (span period : Nat) (input : Nat → Bool) (t : Nat) :
    (controlRun span period input t).count = controlCountSpec span input t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have he := lastRise_le input t
    simp only [controlCountSpec] at ih
    simp only [controlRun, controlStep, pulseSelect, controlCountSpec,
      controlPrevious_exact, controlArmed_exact, ih]
    change (if risingInput input t then 0
      else if decide (0 < lastRise input t) &&
          decide ((if lastRise input t = 0 then 0 else min span (t - lastRise input t)) ≠ span) then
        (if lastRise input t = 0 then 0 else min span (t - lastRise input t)) + 1
      else if lastRise input t = 0 then 0 else min span (t - lastRise input t)) =
        if lastRise input (t + 1) = 0 then 0 else min span (t + 1 - lastRise input (t + 1))
    cases hr : risingInput input t with
    | false =>
      simp only [hr, Bool.false_eq_true, ↓reduceIte, lastRise]
      by_cases hz : lastRise input t = 0
      · simp [hz]
      · have hp : 0 < lastRise input t := by omega
        simp only [hz, hp, decide_true, Bool.true_and, ↓reduceIte]
        have ht : t + 1 - lastRise input t = (t - lastRise input t) + 1 := by omega
        rw [ht]
        simpa using control_min_increment span (t - lastRise input t)
    | true => simp [hr, lastRise]

theorem controlCount_bounded (span period : Nat) (input : Nat → Bool) (t : Nat) :
    (controlRun span period input t).count ≤ span := by
  rw [controlCount_exact]
  unfold controlCountSpec
  split
  · exact Nat.zero_le _
  · exact Nat.min_le_left _ _

theorem controlPulse_exact (span period : Nat) (input : Nat → Bool) (t : Nat) :
    pulseSelect span (controlRun span period input t) = controlPulseSpec span input t := by
  unfold pulseSelect controlPulseSpec
  rw [controlArmed_exact, controlCount_exact]
  unfold controlCountSpec
  by_cases hp : 0 < lastRise input t
  · have hz : lastRise input t ≠ 0 := by omega
    simp only [hp, hz, decide_true, Bool.true_and, ↓reduceIte]
    by_cases h : t - lastRise input t < span
    · have he : t - lastRise input t ≤ span := by omega
      have hn : t - lastRise input t ≠ span := by omega
      simp [Nat.min_eq_right he, hn, h]
    · have he : span ≤ t - lastRise input t := by omega
      simp [Nat.min_eq_left he, h]
  · have hz : lastRise input t = 0 := by omega
    simp [hz]

theorem controlAddress_exact (span period : Nat) (input : Nat → Bool) (t : Nat) :
    (controlRun span period input t).address = (t - lastReset input t) % period := by
  induction t with
  | zero => simp [controlRun, controlInitial, lastReset]
  | succ t ih =>
    have he := lastReset_le input t
    simp only [controlRun, controlStep]
    rw [controlReset_exact, ih]
    cases hr : previousRise input t with
    | false =>
      simp only [hr, Bool.false_eq_true, ↓reduceIte, lastReset]
      have ht : t + 1 - lastReset input t = (t - lastReset input t) + 1 := by omega
      rw [ht]
      simp [Nat.add_mod]
    | true => simp [hr, lastReset]

theorem controlAddress_bounded (span period : Nat) (hp : 0 < period)
    (input : Nat → Bool) (t : Nat) :
    (controlRun span period input t).address < period := by
  rw [controlAddress_exact]
  exact Nat.mod_lt _ hp

/-- The modulo transition implements the saved counter's terminal comparator
at every reachable state, with the reset pin driven by Delay4. -/
theorem control_count_limited (span : Nat) (hp : 0 < span)
    (input : Nat → Bool) (t : Nat) :
    (controlRun span span input (t + 1)).address =
      let a := (controlRun span span input t).address
      if previousRise input t then 0 else if a = span - 1 then 0 else a + 1 := by
  simp only [controlRun, controlStep, controlReset_exact,
    countLimitedStep_eq_mod span _ (controlAddress_bounded span span hp input t)]

theorem controlWe_delay (span period : Nat) (input : Nat → Bool) (t : Nat) :
    (controlRun span period input (t + 1)).we =
      pulseSelect span (controlRun span period input t) := rfl

/-- Retriggers take the union of complete windows, with no initial window. -/
theorem pulse_iff_recent_edge (span period : Nat) (input : Nat → Bool) (t : Nat) :
    pulseSelect span (controlRun span period input t) = true ↔
      ∃ r, r < t ∧ risingInput input r = true ∧ t ≤ r + span := by
  rw [controlPulse_exact, controlPulseSpec, decide_eq_true_eq]
  constructor
  · rintro ⟨hp, ht⟩
    have := lastRise_le input t
    exact ⟨lastRise input t - 1, by omega, (lastRise_latest input t hp).1, by omega⟩
  · rintro ⟨r, hr, he, ht⟩
    have h : r < lastRise input t := by
      clear ht
      induction t with
      | zero => omega
      | succ t ih =>
        rw [lastRise]
        split
        · omega
        · rename_i hn
          have hne : r ≠ t := by rintro rfl; contradiction
          exact ih (by omega)
    omega

theorem controlWe_exact (span period : Nat) (input : Nat → Bool) (t : Nat) :
    (controlRun span period input t).we = controlWeSpec span input t := by
  cases t with
  | zero => rfl
  | succ t => exact controlPulse_exact span period input t

/-- Complete unbounded control contract, including all internal control registers. -/
theorem controlRun_complete (span period : Nat) (input : Nat → Bool) (t : Nat) :
    (controlRun span period input t).previous = previousInput input t ∧
    (controlRun span period input t).armed = decide (0 < lastRise input t) ∧
    (controlRun span period input t).count = controlCountSpec span input t ∧
    (controlRun span period input t).edgePrevious = previousInput input t ∧
    (controlRun span period input t).reset = previousRise input t ∧
    (controlRun span period input t).address = (t - lastReset input t) % period ∧
    (controlRun span period input t).we = controlWeSpec span input t :=
  ⟨controlPrevious_exact span period input t, controlArmed_exact span period input t,
    controlCount_exact span period input t, controlEdgePrevious_exact span period input t,
    controlReset_exact span period input t, controlAddress_exact span period input t,
    controlWe_exact span period input t⟩

theorem control_initial_ports (span period : Nat) (input : Nat → Bool) :
    (controlRun span period input 0).address = 0 ∧
    (controlRun span period input 0).we = false ∧
    pulseSelect span (controlRun span period input 0) = false := by
  exact ⟨rfl, rfl, rfl⟩

theorem control_first_clock (span period : Nat) (input : Nat → Bool) :
    (controlRun span period input 1).address = 1 % period ∧
    (controlRun span period input 1).we = false := by
  exact ⟨rfl, rfl⟩

/-- Cold-start quietness: without a prior `new_acc` assertion, both `pulse_ext` and `we` stay low. -/
theorem control_cold_start_quiet (span period : Nat) (input : Nat → Bool) (t : Nat)
    (quiet : ∀ s, s < t → input s = false) :
    pulseSelect span (controlRun span period input t) = false ∧
    (controlRun span period input t).we = false := by
  have hz := lastRise_eq_zero_of_prefix_low input t quiet
  constructor
  · rw [controlPulse_exact]
    simp [controlPulseSpec, hz]
  · cases t with
    | zero => rfl
    | succ u =>
      have hzu := lastRise_eq_zero_of_prefix_low input u (fun s hs => quiet s (by omega))
      rw [controlWe_exact]
      simp [controlWeSpec, controlPulseSpec, hzu]

theorem control_reset_priority (span period : Nat) (input : Nat → Bool) (t : Nat)
    (h : risingInput input t = true) :
    (controlRun span period input (t + 2)).address = 0 := by
  rw [controlAddress_exact]
  simp [lastReset, previousRise, h]

theorem control_rise_priority (span period : Nat) (input : Nat → Bool) (t : Nat)
    (h : risingInput input t = true) :
    (controlRun span period input (t + 1)).count = 0 := by
  rw [controlCount_exact]
  simp [controlCountSpec, lastRise, h]

/-- Every rising input is delivered to write-enable exactly two clocks later. -/
theorem control_rise_delivery (span period : Nat) (hs : 0 < span)
    (input : Nat → Bool) (t : Nat) (h : risingInput input t = true) :
    (controlRun span period input (t + 2)).we = true := by
  rw [controlWe_exact]
  simp [controlWeSpec, controlPulseSpec, lastRise, h, hs]

/-- Universal active-write alignment: at every clock where `we = true`, the output
address equals the exact sample index `(t + 1) - lastRise input (t + 1) < span`. -/
theorem control_active_write_alignment (span period : Nat) (hp : span ≤ period)
    (input : Nat → Bool) (t : Nat)
    (hwe : (controlRun span period input (t + 2)).we = true) :
    (controlRun span period input (t + 2)).address = (t + 1) - lastRise input (t + 1) ∧
    (controlRun span period input (t + 2)).address < span := by
  rw [controlWe_exact] at hwe
  simp only [controlWeSpec, controlPulseSpec, decide_eq_true_eq] at hwe
  obtain ⟨hpos, hlt⟩ := hwe
  have hle := lastRise_le input (t + 1)
  have hshift := lastReset_eq_lastRise_shift input (t + 1)
  have hnz : lastRise input (t + 1) ≠ 0 := by omega
  simp only [hnz, ↓reduceIte] at hshift
  rw [controlAddress_exact, hshift]
  have hsub : t + 2 - (lastRise input (t + 1) + 1) = (t + 1) - lastRise input (t + 1) := by omega
  have hmod : ((t + 1) - lastRise input (t + 1)) % period = (t + 1) - lastRise input (t + 1) :=
    Nat.mod_eq_of_lt (by omega)
  rw [hsub, hmod]
  exact ⟨rfl, hlt⟩

theorem control_unbounded_progress (span period : Nat) (hs : 0 < span)
    (input : Nat → Bool)
    (service : ∀ k, ∃ t, k ≤ t ∧ risingInput input t = true) :
    ∀ k, ∃ t, k ≤ t ∧ (controlRun span period input t).we = true := by
  intro k
  obtain ⟨t, ht, hr⟩ := service k
  exact ⟨t + 2, by omega, control_rise_delivery span period hs input t hr⟩

theorem previousInput_low (t : Nat) : previousInput (fun _ => false) t = false := by
  cases t <;> rfl

theorem previousRise_low (t : Nat) : previousRise (fun _ => false) t = false := by
  cases t <;> rfl

theorem lastRise_low (t : Nat) : lastRise (fun _ => false) t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [lastRise, risingInput, ih]

theorem lastReset_low (t : Nat) : lastReset (fun _ => false) t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [lastReset, previousRise_low, ih]

theorem control_low_complete (span period t : Nat) :
    (controlRun span period (fun _ => false) t).armed = false ∧
    (controlRun span period (fun _ => false) t).count = 0 ∧
    (controlRun span period (fun _ => false) t).address = t % period ∧
    (controlRun span period (fun _ => false) t).we = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [controlArmed_exact, lastRise_low]
  · simp [controlCount_exact, controlCountSpec, lastRise_low]
  · simp [controlAddress_exact, lastReset_low]
  · exact (control_cold_start_quiet span period (fun _ => false) t (fun _ _ => rfl)).2

theorem lastRise_high_succ (t : Nat) : lastRise (fun _ => true) (t + 1) = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [lastRise]
    simp [risingInput, previousInput, ih]

theorem lastReset_high_add_two (t : Nat) : lastReset (fun _ => true) (t + 2) = 2 := by
  rw [lastReset_eq_lastRise_shift]
  simp [lastRise_high_succ]

/-- A new rising edge restarts the complete window and aligns the address sweep,
even during an active pulse or when `new_acc` remains high. -/
theorem control_restart_window (span period : Nat) (x : Nat → Bool) (t k : Nat)
    (rise : x t = true ∧ (t = 0 ∨ x (t - 1) = false))
    (quiet : ∀ j, t < j → j ≤ t + k → ¬(x j = true ∧ x (j - 1) = false)) :
    pulseSelect span (controlRun span period x (t + 1 + k)) = decide (k < span) ∧
    (controlRun span period x (t + 2 + k)).we = decide (k < span) ∧
    (controlRun span period x (t + 2 + k)).address = k % period := by
  have hr : risingInput x t = true := by
    cases t <;> simp [risingInput, previousInput] at rise ⊢ <;> exact rise
  have epoch : lastRise x (t + 1 + k) = t + 1 := by
    induction k with
    | zero => simp [lastRise, hr]
    | succ k ih =>
      have he : risingInput x (t + k + 1) = false := by
        have hj := quiet (t + k + 1) (by omega) (by omega)
        simp [risingInput, previousInput] at hj ⊢
        exact hj
      rw [← Nat.add_assoc, lastRise, show t + 1 + k = t + k + 1 by omega, he]
      simpa [show t + 1 + k = t + k + 1 by omega] using ih (fun j a b => quiet j a (by omega))
  have rstEpoch : lastReset x (t + 2 + k) = t + 2 := by
    rw [show t + 2 + k = (t + 1 + k) + 1 by omega, lastReset_eq_lastRise_shift, epoch]
    simp
  refine ⟨?_, ?_, ?_⟩
  · rw [controlPulse_exact, controlPulseSpec, epoch]
    simp
  · rw [show t + 2 + k = t + 1 + k + 1 by omega, controlWe_delay,
      controlPulse_exact, controlPulseSpec, epoch]
    simp
  · rw [controlAddress_exact, rstEpoch]
    have hsub : t + 2 + k - (t + 2) = k := by omega
    rw [hsub]

/-- Held high from an arbitrary rising edge, `new_acc` sweeps addresses `0..span-1`
in order rather than holding the address counter in reset at `0`. -/
theorem control_held_window (span period : Nat) (x : Nat → Bool) (t k : Nat)
    (before : t = 0 ∨ x (t - 1) = false)
    (high : ∀ j, t ≤ j → j ≤ t + k → x j = true) :
    pulseSelect span (controlRun span period x (t + 1 + k)) = decide (k < span) ∧
    (controlRun span period x (t + 2 + k)).we = decide (k < span) ∧
    (controlRun span period x (t + 2 + k)).address = k % period := by
  exact control_restart_window span period x t k
    ⟨high t (by omega) (by omega), before⟩ (by
      intro j hj hu h
      have := high (j - 1) (by omega) (by omega)
      simp [this] at h)

/-- Permanently held-high `new_acc` sweeps every vector bin `0..span-1` without overwrite. -/
theorem control_held_level_sweep (span period k : Nat) :
    (controlRun span period (fun _ => true) (k + 2)).address = k % period ∧
    (controlRun span period (fun _ => true) (k + 2)).we = decide (k < span) := by
  have hw := control_held_window span period (fun _ => true) 0 k (.inl rfl) (fun _ _ _ => rfl)
  simpa [Nat.zero_add, Nat.add_comm 2 k] using And.intro hw.2.2 hw.2.1

/-- Armed length-four pulse extender over ten clocks on held-high `new_acc`:
quiet at `t = 0`, then active for exactly four clocks `t = 1..4`. -/
theorem pulse_four_ten_clocks :
    (List.range 10).map (fun t => pulseSelect 4 (controlRun 4 4 (fun _ => true) t)) =
      [false, true, true, true, true, false, false, false, false, false] := by decide

def isolatedNewAcc : Nat → Bool
  | 0 => true
  | _ + 1 => false

theorem isolated_rising_zero : risingInput isolatedNewAcc 0 = true := rfl

theorem isolated_rising_succ (t : Nat) : risingInput isolatedNewAcc (t + 1) = false := by
  simp [risingInput, isolatedNewAcc]

theorem lastRise_isolated_succ (t : Nat) : lastRise isolatedNewAcc (t + 1) = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [lastRise]
    simp [isolated_rising_succ, ih]

theorem lastReset_isolated_add_two (t : Nat) : lastReset isolatedNewAcc (t + 2) = 2 := by
  rw [lastReset_eq_lastRise_shift]
  simp [lastRise_isolated_succ]

/-- All clocks of an isolated command: exact write window and exact address order. -/
theorem control_isolated_complete (span period t : Nat) :
    (controlRun span period isolatedNewAcc (t + 1)).count = min span t ∧
    (controlRun span period isolatedNewAcc (t + 2)).address = t % period ∧
    (controlRun span period isolatedNewAcc (t + 2)).we = decide (t < span) := by
  constructor
  · simp [controlCount_exact, controlCountSpec, lastRise_isolated_succ]
  constructor
  · simp [controlAddress_exact, lastReset_isolated_add_two]
  · simp [controlWe_exact, controlWeSpec, controlPulseSpec, lastRise_isolated_succ]

/-- Its aligned window writes every vector position once, in increasing order. -/
theorem control_isolated_useful (span period : Nat) (hp : span ≤ period)
    (t : Nat) (ht : t < span) :
    (controlRun span period isolatedNewAcc (t + 2)).we = true ∧
    (controlRun span period isolatedNewAcc (t + 2)).address = t := by
  have htp : t < period := by omega
  constructor
  · simpa [ht] using (control_isolated_complete span period t).2.2
  · simpa [Nat.mod_eq_of_lt htp] using (control_isolated_complete span period t).2.1

theorem control_isolated_address_injective (span period : Nat) (hp : span ≤ period)
    (i j : Nat) (hi : i < span) (hj : j < span)
    (same : (controlRun span period isolatedNewAcc (i + 2)).address =
      (controlRun span period isolatedNewAcc (j + 2)).address) : i = j := by
  rw [(control_isolated_useful span period hp i hi).2,
    (control_isolated_useful span period hp j hj).2] at same
  exact same

/-- A run prefix depends only on the input events strictly before its final edge. -/
theorem controlRun_prefix_consistent (span period : Nat) (input other : Nat → Bool)
    (t : Nat) :
    (∀ s, s < t → input s = other s) →
      controlRun span period input t = controlRun span period other t := by
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro h
    simp only [controlRun]
    rw [h t (by omega), ih (fun s hs => h s (by omega))]

def alternatingNewAcc (t : Nat) : Bool := decide (t % 2 = 0)

theorem control_alternating_rise (k : Nat) : risingInput alternatingNewAcc (2 * k) = true := by
  cases k with
  | zero => rfl
  | succ k =>
    have he : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    have hp : previousInput alternatingNewAcc (2 * (k + 1)) = false := by
      rw [he]
      simp [previousInput, alternatingNewAcc, Nat.add_mod]
    simp [risingInput, alternatingNewAcc, hp]

theorem control_service_satisfiable :
    ∀ k, ∃ t, k ≤ t ∧ risingInput alternatingNewAcc t = true := by
  intro k
  exact ⟨2 * k, by omega, control_alternating_rise k⟩

/-- A concrete legal infinite input witnesses the service premise at every size. -/
theorem control_parameterized_productive (span period : Nat) (hs : 0 < span) :
    ∀ k, ∃ t, k ≤ t ∧ (controlRun span period alternatingNewAcc t).we = true :=
  control_unbounded_progress span period hs alternatingNewAcc control_service_satisfiable

end Casper.AddrBramVacc
