import Std

/-!
Control circuit for the exact pinned `casper_library_accumulators/addr_bram_vacc`.

Clock `t` denotes register outputs before edge `t`.  The pulse-extender counter
resets on a rising edge, whereas the address counter resets on the raw input
delayed by one clock.  The specification below records event epochs, independently
of the executable register transition.  It therefore retains held-high and
startup behavior instead of assuming that `new_acc` is always a one-clock pulse.
-/

namespace Casper.AddrBramVacc

structure ControlState where
  previous : Bool
  count : Nat
  reset : Bool
  address : Nat
  we : Bool
  deriving DecidableEq, Repr

def controlInitial : ControlState :=
  ⟨false, 0, false, 0, false⟩

def pulseSelect (span : Nat) (s : ControlState) : Bool :=
  decide (s.count ≠ span)

def controlStep (span period : Nat) (newAcc : Bool) (s : ControlState) : ControlState :=
  { previous := newAcc
    count := if newAcc && !s.previous then 0
      else if s.count = span then s.count else s.count + 1
    reset := newAcc
    address := if s.reset then 0 else (s.address + 1) % period
    we := pulseSelect span s }

def controlRun (span period : Nat) (input : Nat → Bool) : Nat → ControlState
  | 0 => controlInitial
  | t + 1 => controlStep span period (input t) (controlRun span period input t)

/-- Input history immediately before the indicated clock, with explicit startup. -/
def previousInput (input : Nat → Bool) : Nat → Bool
  | 0 => false
  | t + 1 => input t

def risingInput (input : Nat → Bool) (t : Nat) : Bool :=
  input t && !(previousInput input t)

/-- The successor of the last rising-input clock in the strict prefix `[0,t)`. -/
def lastRise (input : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => if risingInput input t then t + 1 else lastRise input t

/-- The last address-reset edge in the strict prefix; reset sees delayed raw input. -/
def lastReset (input : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => if previousInput input t then t + 1 else lastReset input t

def controlPulseSpec (span : Nat) (input : Nat → Bool) (t : Nat) : Bool :=
  decide (t - lastRise input t < span)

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

theorem controlPrevious_exact (span period : Nat) (input : Nat → Bool) (t : Nat) :
    (controlRun span period input t).previous = previousInput input t := by
  cases t <;> rfl

theorem controlReset_exact (span period : Nat) (input : Nat → Bool) (t : Nat) :
    (controlRun span period input t).reset = previousInput input t := by
  cases t <;> rfl

theorem control_min_increment (span elapsed : Nat) :
    (if min span elapsed = span then min span elapsed else min span elapsed + 1) =
      min span (elapsed + 1) := by
  by_cases h : span ≤ elapsed
  · have hs : span ≤ elapsed + 1 := by omega
    simp [Nat.min_eq_left h, Nat.min_eq_left hs]
  · have he : elapsed ≤ span := by omega
    have hs : elapsed + 1 ≤ span := by omega
    have hn : elapsed ≠ span := by omega
    simp [Nat.min_eq_right he, Nat.min_eq_right hs, hn]

theorem controlCount_exact (span period : Nat) (input : Nat → Bool) (t : Nat) :
    (controlRun span period input t).count = min span (t - lastRise input t) := by
  induction t with
  | zero => simp [controlRun, controlInitial, lastRise]
  | succ t ih =>
    have he := lastRise_le input t
    simp only [controlRun, controlStep]
    rw [controlPrevious_exact, ih]
    change (if risingInput input t then 0
      else if min span (t - lastRise input t) = span then min span (t - lastRise input t)
      else min span (t - lastRise input t) + 1) =
        min span (t + 1 - lastRise input (t + 1))
    cases hr : risingInput input t with
    | false =>
      simp only [hr, Bool.false_eq_true, ↓reduceIte, lastRise]
      have ht : t + 1 - lastRise input t = (t - lastRise input t) + 1 := by omega
      rw [ht]
      exact control_min_increment span (t - lastRise input t)
    | true => simp [hr, lastRise]

theorem controlCount_bounded (span period : Nat) (input : Nat → Bool) (t : Nat) :
    (controlRun span period input t).count ≤ span := by
  rw [controlCount_exact]
  exact Nat.min_le_left _ _

theorem controlPulse_exact (span period : Nat) (input : Nat → Bool) (t : Nat) :
    pulseSelect span (controlRun span period input t) = controlPulseSpec span input t := by
  unfold pulseSelect controlPulseSpec
  rw [controlCount_exact]
  by_cases h : t - lastRise input t < span
  · have he : t - lastRise input t ≤ span := by omega
    have hn : t - lastRise input t ≠ span := by omega
    simp [Nat.min_eq_right he, hn, h]
  · have he : span ≤ t - lastRise input t := by omega
    simp [Nat.min_eq_left he, h]

theorem controlAddress_exact (span period : Nat) (input : Nat → Bool) (t : Nat) :
    (controlRun span period input t).address = (t - lastReset input t) % period := by
  induction t with
  | zero => simp [controlRun, controlInitial, lastReset]
  | succ t ih =>
    have he := lastReset_le input t
    simp only [controlRun, controlStep]
    rw [controlReset_exact, ih]
    cases hr : previousInput input t with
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

theorem controlWe_delay (span period : Nat) (input : Nat → Bool) (t : Nat) :
    (controlRun span period input (t + 1)).we =
      pulseSelect span (controlRun span period input t) := rfl

theorem controlWe_exact (span period : Nat) (input : Nat → Bool) (t : Nat) :
    (controlRun span period input t).we = controlWeSpec span input t := by
  cases t with
  | zero => rfl
  | succ t => exact controlPulse_exact span period input t

/-- Complete unbounded control contract, including all internal control registers. -/
theorem controlRun_complete (span period : Nat) (input : Nat → Bool) (t : Nat) :
    (controlRun span period input t).previous = previousInput input t ∧
    (controlRun span period input t).count = min span (t - lastRise input t) ∧
    (controlRun span period input t).reset = previousInput input t ∧
    (controlRun span period input t).address = (t - lastReset input t) % period ∧
    (controlRun span period input t).we = controlWeSpec span input t :=
  ⟨controlPrevious_exact span period input t, controlCount_exact span period input t,
    controlReset_exact span period input t, controlAddress_exact span period input t,
    controlWe_exact span period input t⟩

theorem control_initial_ports (span period : Nat) (input : Nat → Bool) :
    (controlRun span period input 0).address = 0 ∧
    (controlRun span period input 0).we = false ∧
    pulseSelect span (controlRun span period input 0) = decide (0 ≠ span) := by
  exact ⟨rfl, rfl, rfl⟩

/-- The first delayed write exists at startup even before a command's aligned window. -/
theorem control_first_clock (span period : Nat) (input : Nat → Bool) :
    (controlRun span period input 1).address = 1 % period ∧
    (controlRun span period input 1).we = decide (0 ≠ span) := by
  exact ⟨rfl, rfl⟩

theorem control_reset_priority (span period : Nat) (input : Nat → Bool) (t : Nat)
    (h : input t = true) :
    (controlRun span period input (t + 2)).address = 0 := by
  simp [controlRun, controlStep, h]

theorem control_rise_priority (span period : Nat) (input : Nat → Bool) (t : Nat)
    (h : risingInput input t = true) :
    (controlRun span period input (t + 1)).count = 0 := by
  rw [controlCount_exact]
  simp [lastRise, h]

/-- Every rising input is delivered to write-enable exactly two clocks later. -/
theorem control_rise_delivery (span period : Nat) (hs : 0 < span)
    (input : Nat → Bool) (t : Nat) (h : risingInput input t = true) :
    (controlRun span period input (t + 2)).we = true := by
  rw [controlWe_exact]
  simp [controlWeSpec, controlPulseSpec, lastRise, h, hs]

theorem control_unbounded_progress (span period : Nat) (hs : 0 < span)
    (input : Nat → Bool)
    (service : ∀ k, ∃ t, k ≤ t ∧ risingInput input t = true) :
    ∀ k, ∃ t, k ≤ t ∧ (controlRun span period input t).we = true := by
  intro k
  obtain ⟨t, ht, hr⟩ := service k
  exact ⟨t + 2, by omega, control_rise_delivery span period hs input t hr⟩

theorem previousInput_low (t : Nat) : previousInput (fun _ => false) t = false := by
  cases t <;> rfl

theorem lastRise_low (t : Nat) : lastRise (fun _ => false) t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [lastRise, risingInput, ih]

theorem lastReset_low (t : Nat) : lastReset (fun _ => false) t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [lastReset, previousInput_low, ih]

theorem control_low_complete (span period t : Nat) :
    (controlRun span period (fun _ => false) t).count = min span t ∧
    (controlRun span period (fun _ => false) t).address = t % period ∧
    (controlRun span period (fun _ => false) (t + 1)).we = decide (t < span) := by
  constructor
  · simp [controlCount_exact, lastRise_low]
  constructor
  · simp [controlAddress_exact, lastReset_low]
  · simp [controlWe_exact, controlWeSpec, controlPulseSpec, lastRise_low]

/-- Startup is active without any new-accumulation event; no hidden reset premise. -/
theorem control_startup_productive (span period t : Nat) (ht : t < span) :
    (controlRun span period (fun _ => false) (t + 1)).we = true := by
  simpa [ht] using (control_low_complete span period t).2.2

/-- At startup the final write can use address N, not N-1, when N is not the period. -/
theorem control_startup_address_defect (k period : Nat) (hp : k + 1 < period) :
    (controlRun (k + 1) period (fun _ => false) (k + 1)).we = true ∧
    (controlRun (k + 1) period (fun _ => false) (k + 1)).address = k + 1 := by
  constructor
  · exact control_startup_productive (k + 1) period k (by omega)
  · simpa [Nat.mod_eq_of_lt hp] using (control_low_complete (k + 1) period (k + 1)).2.1

theorem lastRise_high_succ (t : Nat) : lastRise (fun _ => true) (t + 1) = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [lastRise]
    simp [risingInput, previousInput, ih]

theorem lastReset_high_add_two (t : Nat) : lastReset (fun _ => true) (t + 2) = t + 2 := by
  simp [lastReset, previousInput]

theorem control_held_high_address (span period t : Nat) :
    (controlRun span period (fun _ => true) (t + 2)).address = 0 := by
  simp [controlAddress_exact, lastReset_high_add_two]

/-- A new rising edge restarts the complete window, even during an active pulse.
The prefix before t and the level after the last sample are unrestricted. -/
theorem control_restart_window (span period : Nat) (x : Nat → Bool) (t k : Nat)
    (rise : x t = true ∧ (t = 0 ∨ x (t - 1) = false))
    (quiet : ∀ j, t < j → j ≤ t + k → ¬(x j = true ∧ x (j - 1) = false)) :
    pulseSelect span (controlRun span period x (t + 1 + k)) = decide (k < span) ∧
    (controlRun span period x (t + 2 + k)).we = decide (k < span) := by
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
  rw [show t + 2 + k = t + 1 + k + 1 by omega, controlWe_delay,
    controlPulse_exact, controlPulseSpec, epoch]
  simp

/-- Held high from an arbitrary edge, the selector expires while the raw
level continues to reset the independent address path. -/
theorem control_held_window (span period : Nat) (x : Nat → Bool) (t k : Nat)
    (before : t = 0 ∨ x (t - 1) = false)
    (high : ∀ j, t ≤ j → j ≤ t + k → x j = true) :
    pulseSelect span (controlRun span period x (t + 1 + k)) = decide (k < span) ∧
    (controlRun span period x (t + 2 + k)).we = decide (k < span) ∧
    (controlRun span period x (t + 2 + k)).address = 0 := by
  have hw := control_restart_window span period x t k
    ⟨high t (by omega) (by omega), before⟩ (by
      intro j hj hu h
      have := high (j - 1) (by omega) (by omega)
      simp [this] at h)
  refine ⟨hw.1, hw.2, ?_⟩
  rw [show t + 2 + k = t + k + 2 by omega]
  exact control_reset_priority _ _ _ _ (high _ (by omega) (by omega))

/-- CASPER-110 remains visible for every repeated level, including after expiry. -/
theorem control_held_level_reset (span period k : Nat) :
    (controlRun span period (fun _ => true) (k + 2)).address = 0 ∧
    (controlRun span period (fun _ => true) (k + 2)).we = decide (k < span) := by
  exact ⟨control_held_high_address _ _ _, by
    simp [controlWe_exact, controlWeSpec, controlPulseSpec, lastRise_high_succ]⟩

/-- The documentation's length-four example is about the embedded child alone. -/
theorem pulse_four_ten_clocks :
    (List.range 10).map (fun t => pulseSelect 4 (controlRun 4 8 (fun _ => true) t)) =
      [true, true, true, true, true, false, false, false, false, false] := by decide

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
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [lastReset]
    simp [previousInput, isolatedNewAcc, ih]

/-- All clocks of an isolated command: exact write window and exact address order. -/
theorem control_isolated_complete (span period t : Nat) :
    (controlRun span period isolatedNewAcc (t + 1)).count = min span t ∧
    (controlRun span period isolatedNewAcc (t + 2)).address = t % period ∧
    (controlRun span period isolatedNewAcc (t + 2)).we = decide (t < span) := by
  constructor
  · simp [controlCount_exact, lastRise_isolated_succ]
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
