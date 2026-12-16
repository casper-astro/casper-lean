/-
  Input-history consequences of the independent sync_gen recurrence.
  This module does not import or assume the correctness of a circuit.
-/
import CasperLean.Blocks.SyncGenSpec
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.ByContra

namespace Casper.Blocks.SyncGen

/-- Number of high samples strictly before the supplied clock. -/
def countBefore (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => countBefore p t + if p t then 1 else 0

/-- Identity of the n-th pulse after a quiet, typed-zero startup. -/
def pulsePos (k n : Nat) : Nat := n * (k + 2) + k + 1

def quietRegs (k : Nat) (t : Nat) : Regs :=
  regs (fun _ => (k : Int)) (fun _ => false) t

def quietPulse (k : Nat) (t : Nat) : Bool :=
  pulse (fun _ => (k : Int)) (fun _ => false) t

theorem regs_ext {a b : Regs} (hq : a.q = b.q) (hb : a.bcmp = b.bcmp) : a = b := by
  cases a
  cases b
  cases hq
  cases hb
  rfl

theorem rise_no_consecutive (a : Nat → Bool) (t : Nat) (high : rise a t = true) :
    rise a (t + 1) = false := by
  cases current : a t with
  | false => simp [rise, current] at high
  | true => simp [rise, previous, current]

/-- Applying a second rising-edge observation to an edge stream does not
remove or invent events. -/
theorem rise_idempotent (a : Nat → Bool) (t : Nat) :
    rise (fun u => rise a u) t = rise a t := by
  cases t with
  | zero => simp
  | succ t =>
      cases h0 : a t <;> cases h1 : a (t + 1) <;>
        simp [rise, previous, h0, h1]

theorem manualEdges_no_consecutive (xs : Nat → Inputs) (t : Nat)
    (high : manualEdges xs t = true) : manualEdges xs (t + 1) = false :=
  rise_no_consecutive _ _ high

theorem regs_unique (threshold : Nat → Int) (manual : Nat → Bool)
    (other : Nat → Regs) (startup : other 0 = initialRegs)
    (transition : ∀ t, other (t + 1) = tick (threshold t) (manual t) (other t))
    (t : Nat) : other t = regs threshold manual t := by
  induction t with
  | zero => exact startup
  | succ t ih => simpa only [regs, ih] using transition t

theorem regs_prefix (threshold threshold' : Nat → Int) (manual manual' : Nat → Bool)
    (t : Nat) (ht : ∀ u < t, threshold u = threshold' u)
    (hm : ∀ u < t, manual u = manual' u) :
    regs threshold manual t = regs threshold' manual' t := by
  revert ht hm
  induction t with
  | zero => intros; rfl
  | succ t ih =>
      intro ht hm
      have hs := ih (fun u hu => ht u (by omega)) (fun u hu => hm u (by omega))
      simp only [regs, ht t (by omega), hm t (by omega), hs]

theorem rise_prefix (a b : Nat → Bool) (t : Nat)
    (same : ∀ u ≤ t, a u = b u) : rise a t = rise b t := by
  cases t with
  | zero => simpa using same 0 (by omega)
  | succ t => simp only [rise, previous, same (t + 1) (by omega), same t (by omega)]

theorem reset_prefix (threshold threshold' : Nat → Int) (manual manual' : Nat → Bool)
    (t : Nat) (ht : ∀ u < t, threshold u = threshold' u)
    (hm : ∀ u ≤ t, manual u = manual' u) :
    resetAt threshold manual t = resetAt threshold' manual' t := by
  have hs := regs_prefix threshold threshold' manual manual' t ht (fun u hu => hm u (by omega))
  simp only [resetAt, hs, hm t (by omega)]

/-- Current manual input may affect the current output.  The current threshold
cannot bypass the delayed comparator; only threshold clocks strictly before t
are needed to determine the output at t. -/
theorem pulse_prefix (threshold threshold' : Nat → Int) (manual manual' : Nat → Bool)
    (t : Nat) (ht : ∀ u < t, threshold u = threshold' u)
    (hm : ∀ u ≤ t, manual u = manual' u) :
    pulse threshold manual t = pulse threshold' manual' t := by
  apply rise_prefix
  intro u hu
  exact reset_prefix threshold threshold' manual manual' u
    (fun v hv => ht v (by omega)) (fun v hv => hm v (by omega))

theorem reset_cause (threshold : Nat → Int) (manual : Nat → Bool) (t : Nat) :
    resetAt threshold manual t = true ↔
      (regs threshold manual t).bcmp = true ∨ manual t = true := by
  simp [resetAt]

theorem comparison_cause (threshold : Nat → Int) (manual : Nat → Bool) (t : Nat) :
    (regs threshold manual (t + 1)).bcmp = true ↔
      ((regs threshold manual t).q : Int) = threshold t := by
  simp [bcmp_succ]

/-- Every successor-clock output has a named cause and a low preceding cause.
The automatic cause refers to the preceding counter/threshold sample. -/
theorem pulse_origin (threshold : Nat → Int) (manual : Nat → Bool) (t : Nat) :
    pulse threshold manual (t + 1) = true ↔
      ((((regs threshold manual t).q : Int) = threshold t) ∨ manual (t + 1) = true) ∧
      resetAt threshold manual t = false := by
  simp [pulse, rise, previous, resetAt, bcmp_succ]

theorem manual_delivery (threshold : Nat → Int) (manual : Nat → Bool) (t : Nat)
    (event : manual t = true) (separate : previous (resetAt threshold manual) t = false) :
    pulse threshold manual t = true := by
  apply (pulse_iff threshold manual t).mpr
  exact ⟨(reset_cause threshold manual t).mpr (Or.inr event), separate⟩

/-- Adjacent high causes merge at the final edge detector. -/
theorem merged_cause_not_duplicate (threshold : Nat → Int) (manual : Nat → Bool) (t : Nat)
    (earlier : resetAt threshold manual t = true) :
    pulse threshold manual (t + 1) = false := by
  simp [pulse, rise, previous, earlier]

theorem negative_comparison (threshold : Nat → Int) (manual : Nat → Bool)
    (negative : ∀ t, threshold t < 0) (t : Nat) :
    (regs threshold manual t).bcmp = false := by
  cases t with
  | zero => rfl
  | succ t =>
      rw [bcmp_succ]
      apply decide_eq_false_iff_not.mpr
      have nonnegative : 0 ≤ ((regs threshold manual t).q : Int) := Int.natCast_nonneg _
      have hn := negative t
      omega

theorem negative_reset (threshold : Nat → Int) (manual : Nat → Bool)
    (negative : ∀ t, threshold t < 0) (t : Nat) :
    resetAt threshold manual t = manual t := by
  simp [resetAt, negative_comparison threshold manual negative t]

theorem negative_pulse (threshold : Nat → Int) (manual : Nat → Bool)
    (negative : ∀ t, threshold t < 0) (t : Nat) :
    pulse threshold manual t = rise manual t := by
  have same : resetAt threshold manual = manual :=
    funext (negative_reset threshold manual negative)
  simp only [pulse, same]

theorem negative_no_automatic_pulse (threshold : Nat → Int)
    (negative : ∀ t, threshold t < 0) (t : Nat) :
    pulse threshold (fun _ => false) t = false := by
  rw [negative_pulse threshold (fun _ => false) negative t]
  simp [rise]

/-- Zero threshold plus an initial manual cause latches the delayed comparison
high.  Later manual controls may be arbitrary. -/
theorem zero_initial_manual_latched_regs (threshold : Nat → Int) (manual : Nat → Bool)
    (zero : ∀ t, threshold t = 0) (initialManual : manual 0 = true) (t : Nat) :
    regs threshold manual (t + 1) = ⟨0, true⟩ := by
  induction t with
  | zero => simp [regs, tick, initialRegs, initialManual, zero 0]
  | succ t ih =>
      rw [regs_succ, ih]
      simp [tick, zero (t + 1)]

theorem zero_initial_manual_reset (threshold : Nat → Int) (manual : Nat → Bool)
    (zero : ∀ t, threshold t = 0) (initialManual : manual 0 = true) (t : Nat) :
    resetAt threshold manual t = true := by
  cases t with
  | zero => simpa using initialManual
  | succ t => simp [resetAt, zero_initial_manual_latched_regs threshold manual zero initialManual t]

/-- This is the required counterexample to unconditional liveness at threshold
zero: exactly the startup output is high, despite indefinitely stable controls. -/
theorem zero_initial_manual_only_pulse (threshold : Nat → Int) (manual : Nat → Bool)
    (zero : ∀ t, threshold t = 0) (initialManual : manual 0 = true) (t : Nat) :
    pulse threshold manual t = decide (t = 0) := by
  have same : resetAt threshold manual = fun _ => true :=
    funext (zero_initial_manual_reset threshold manual zero initialManual)
  cases t <;> simp [pulse, same, rise, previous, initialManual]

/-- Legal delivered-input witness selecting the full variable word and keeping
the manual input low on every clock. -/
def variableQuiet (k : Word) : Nat → Inputs := fun _ =>
  { sync := ⟨0, modulus_pos⟩
    syncPeriodSel := ⟨1, modulus_gt_one⟩
    syncPeriodVar := k }

theorem variableQuiet_spec (raw : Int) (k : Word) (t : Nat) :
    specPulse raw (variableQuiet k) t = quietPulse k.val t := rfl

theorem quiet_one_first_pulse : quietPulse 1 2 = true := by decide

/-- Every raw constant configuration admits a legal productive input history. -/
theorem every_raw_constant_productive (raw : Int) :
    ∃ xs : Nat → Inputs, specPulse raw xs 2 = true := by
  refine ⟨variableQuiet ⟨1, modulus_gt_one⟩, ?_⟩
  rw [variableQuiet_spec]
  exact quiet_one_first_pulse

def phase (k t : Nat) : Nat := t % (k + 2)

def quietClosed (k t : Nat) : Regs :=
  ⟨phase k t % modulus, decide (phase k t = k + 1)⟩

theorem phase_bound (k t : Nat) : phase k t < k + 2 :=
  Nat.mod_lt _ (by omega)

theorem phase_succ (k t : Nat) :
    phase k (t + 1) = if phase k t = k + 1 then 0 else phase k t + 1 := by
  have step : phase k (t + 1) = (phase k t + 1) % (k + 2) := by
    unfold phase
    calc
      (t + 1) % (k + 2) = (t % (k + 2) + 1 % (k + 2)) % (k + 2) :=
        Nat.add_mod _ _ _
      _ = (t % (k + 2) + 1) % (k + 2) := by
        rw [Nat.mod_eq_of_lt (show 1 < k + 2 by omega)]
  by_cases last : phase k t = k + 1
  · rw [ite_eq_left last, step, last]
    have sum : k + 1 + 1 = k + 2 := by omega
    rw [sum, Nat.mod_self]
  · rw [ite_eq_right last, step]
    exact Nat.mod_eq_of_lt (by have bound := phase_bound k t; omega)

/-- The only possible modular wrap inside a period is its final count, at
k = 2^32-1.  That wrapped zero cannot spuriously equal the positive k. -/
theorem short_mod_eq (k p : Nat) (legal : k < modulus) (bound : p ≤ k + 1) :
    p % modulus = k ↔ p = k := by
  by_cases small : p < modulus
  · rw [Nat.mod_eq_of_lt small]
  · have atModulus : p = modulus := by omega
    have nontrivial := modulus_gt_one
    rw [atModulus, Nat.mod_self]
    constructor <;> intro h <;> omega

theorem quietClosed_step (k : Nat) (legal : k < modulus) (t : Nat) :
    tick (k : Int) false (quietClosed k t) = quietClosed k (t + 1) := by
  by_cases last : phase k t = k + 1
  · have next : phase k (t + 1) = 0 := by simp [phase_succ, last]
    have unequal : phase k t % modulus ≠ k := by
      intro h
      have eq := (short_mod_eq k (phase k t) legal (by omega)).mp h
      omega
    have unequalInt : ((phase k t % modulus : Nat) : Int) ≠ (k : Int) := by
      intro h
      apply unequal
      omega
    have unequalLast : (((k + 1) % modulus : Nat) : Int) ≠ (k : Int) := by
      simpa only [last] using unequalInt
    simp [quietClosed, tick, last, next]
    simpa only [Int.natCast_emod, Int.natCast_add, Int.natCast_one] using unequalLast
  · have bound := phase_bound k t
    have small : phase k t < modulus := by omega
    have current : phase k t % modulus = phase k t := Nat.mod_eq_of_lt small
    have next : phase k (t + 1) = phase k t + 1 := by simp [phase_succ, last]
    apply regs_ext
    · simp [quietClosed, tick, last, current, next]
    · have comparison :
          decide ((phase k t : Int) = (k : Int)) =
            decide (phase k t + 1 = k + 1) := by
        apply Bool.decide_congr
        constructor <;> intro h <;> omega
      simpa only [quietClosed, tick, current, next] using comparison

/-- Exact quiet-start state, including the maximum unsigned threshold's wrap.
Both k=0 and k=2^32-1 are covered. -/
theorem quiet_regs_closed (k : Nat) (legal : k < modulus) (t : Nat) :
    quietRegs k t = quietClosed k t := by
  induction t with
  | zero => simp [quietRegs, regs, initialRegs, quietClosed, phase]
  | succ t ih =>
      change tick (k : Int) false (quietRegs k t) = quietClosed k (t + 1)
      rw [ih]
      exact quietClosed_step k legal t

theorem quiet_reset_closed (k : Nat) (legal : k < modulus) (t : Nat) :
    resetAt (fun _ => (k : Int)) (fun _ => false) t =
      decide (phase k t = k + 1) := by
  change ((quietRegs k t).bcmp || false) = _
  rw [quiet_regs_closed k legal t]
  simp [quietClosed]

/-- Output identity for all legal unsigned thresholds under quiet startup.
The first pulse is at k+1, and the spacing is k+2. -/
theorem quiet_pulse_closed (k : Nat) (legal : k < modulus) (t : Nat) :
    quietPulse k t = decide (phase k t = k + 1) := by
  cases t with
  | zero => simp [quietPulse, phase]
  | succ t =>
      change (resetAt (fun _ => (k : Int)) (fun _ => false) (t + 1) &&
        !(resetAt (fun _ => (k : Int)) (fun _ => false) t)) = _
      rw [quiet_reset_closed k legal (t + 1), quiet_reset_closed k legal t]
      by_cases last : phase k t = k + 1 <;> simp [phase_succ, last]

theorem phase_last_iff_dvd (k t : Nat) :
    phase k t = k + 1 ↔ k + 2 ∣ t + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero]
  change phase k t = k + 1 ↔ phase k (t + 1) = 0
  rw [phase_succ]
  by_cases last : phase k t = k + 1 <;> simp [last]

theorem phase_pulsePos (k n : Nat) : phase k (pulsePos k n) = k + 1 := by
  have rem : (k + 1) % (k + 2) = k + 1 := Nat.mod_eq_of_lt (by omega)
  simp [phase, pulsePos, Nat.add_assoc, Nat.add_mod, rem]

theorem quiet_pulse_at_identity (k : Nat) (legal : k < modulus) (n : Nat) :
    quietPulse k (pulsePos k n) = true := by
  rw [quiet_pulse_closed k legal, phase_pulsePos]
  simp

theorem quiet_pulse_identity (k : Nat) (legal : k < modulus) (t : Nat) :
    quietPulse k t = true ↔ ∃ n, t = pulsePos k n := by
  rw [quiet_pulse_closed k legal, decide_eq_true_eq]
  constructor
  · intro last
    refine ⟨t / (k + 2), ?_⟩
    have division := Nat.mod_add_div' t (k + 2)
    unfold phase at last
    unfold pulsePos
    omega
  · rintro ⟨n, rfl⟩
    exact phase_pulsePos k n

theorem pulsePos_order (k n m : Nat) : pulsePos k n < pulsePos k m ↔ n < m := by
  unfold pulsePos
  have multiply := Nat.mul_lt_mul_right (show 0 < k + 2 by omega) (b := n) (c := m)
  omega

theorem pulsePos_injective (k : Nat) : Function.Injective (pulsePos k) := by
  intro n m same
  apply Nat.eq_of_mul_eq_mul_right (show 0 < k + 2 by omega)
  unfold pulsePos at same
  omega

/-- No invented, lost, duplicated, or reordered event identities occur in the
quiet periodic stream.  Identity is unique, not just existential. -/
theorem quiet_pulse_unique_identity (k : Nat) (legal : k < modulus) (t : Nat) :
    quietPulse k t = true ↔ ∃! n, t = pulsePos k n := by
  constructor
  · intro high
    obtain ⟨n, hn⟩ := (quiet_pulse_identity k legal t).mp high
    refine ⟨n, hn, ?_⟩
    intro m hm
    exact pulsePos_injective k (hm.symm.trans hn)
  · intro unique
    exact (quiet_pulse_identity k legal t).mpr unique.exists

theorem quiet_periodic (k : Nat) (legal : k < modulus) (t : Nat) :
    quietPulse k (t + (k + 2)) = quietPulse k t := by
  rw [quiet_pulse_closed k legal, quiet_pulse_closed k legal]
  exact congrArg (fun n : Nat => decide (n = k + 1)) (Nat.add_mod_right t (k + 2))

/-- Exact finite output count on [0,T). -/
theorem quiet_count (k : Nat) (legal : k < modulus) (T : Nat) :
    countBefore (quietPulse k) T = T / (k + 2) := by
  induction T with
  | zero => simp [countBefore]
  | succ T ih =>
      rw [countBefore, ih, quiet_pulse_closed k legal T, Nat.succ_div]
      by_cases last : phase k T = k + 1
      · have divides := (phase_last_iff_dvd k T).mp last
        simp [last, divides]
      · have divides : ¬ k + 2 ∣ T + 1 := fun h => last ((phase_last_iff_dvd k T).mpr h)
        simp [last, divides]

theorem quiet_count_through (k : Nat) (legal : k < modulus) (T : Nat) :
    countBefore (quietPulse k) (T + 1) = (T + 1) / (k + 2) :=
  quiet_count k legal (T + 1)

theorem quiet_count_before_identity (k : Nat) (legal : k < modulus) (n : Nat) :
    countBefore (quietPulse k) (pulsePos k n) = n := by
  rw [quiet_count k legal]
  apply Nat.div_eq_of_lt_le
  · unfold pulsePos
    omega
  · rw [Nat.add_mul]
    unfold pulsePos
    omega

theorem quiet_count_after_identity (k : Nat) (legal : k < modulus) (n : Nat) :
    countBefore (quietPulse k) (pulsePos k n + 1) = n + 1 := by
  rw [countBefore, quiet_count_before_identity k legal n, quiet_pulse_at_identity k legal n]
  rfl

/-- A high sample is guaranteed strictly after every supplied clock, within
one complete period.  The premise is entirely the quiet input contract. -/
theorem quiet_delivery_after (k : Nat) (legal : k < modulus) (start : Nat) :
    ∃ t, start < t ∧ t ≤ start + (k + 2) ∧ quietPulse k t = true := by
  let n := (start + 1) / (k + 2)
  refine ⟨pulsePos k n, ?_, ?_, quiet_pulse_at_identity k legal n⟩
  · have division := Nat.div_add_mod' (start + 1) (k + 2)
    have bound := Nat.mod_lt (start + 1) (show 0 < k + 2 by omega)
    dsimp [n, pulsePos]
    omega
  · have division := Nat.div_add_mod' (start + 1) (k + 2)
    dsimp [n, pulsePos]
    omega

theorem quiet_unbounded_delivery (k : Nat) (legal : k < modulus) :
    ∀ start, ∃ t, start < t ∧ quietPulse k t = true := by
  intro start
  obtain ⟨t, later, _, high⟩ := quiet_delivery_after k legal start
  exact ⟨t, later, high⟩

theorem reset_previous_of_no_pulse (threshold : Nat → Int) (manual : Nat → Bool) (t : Nat)
    (current : resetAt threshold manual (t + 1) = true)
    (noPulse : pulse threshold manual (t + 1) = false) :
    resetAt threshold manual t = true := by
  cases old : resetAt threshold manual t with
  | false => simp [pulse, rise, previous, current, old] at noPulse
  | true => rfl

theorem reset_stays_low (threshold : Nat → Int) (manual : Nat → Bool) (s n : Nat)
    (startup : resetAt threshold manual s = false)
    (noPulses : ∀ j < n, pulse threshold manual (s + j + 1) = false) :
    resetAt threshold manual (s + n) = false := by
  revert noPulses
  induction n with
  | zero => intros; simpa using startup
  | succ n ih =>
      intro noPulses
      have old := ih (fun j hj => noPulses j (by omega))
      have current := noPulses n (by omega)
      simpa [pulse, rise, previous, old, Nat.add_assoc] using current

/-- Exact counter history on an arbitrary finite segment with no reset. -/
theorem counter_free_segment (threshold : Nat → Int) (manual : Nat → Bool) (s n : Nat)
    (noReset : ∀ j < n, resetAt threshold manual (s + j) = false) :
    (regs threshold manual (s + n)).q =
      ((regs threshold manual s).q + n) % modulus := by
  revert noReset
  induction n with
  | zero =>
      intros
      simpa using (Nat.mod_eq_of_lt (q_bound threshold manual s)).symm
  | succ n ih =>
      intro noReset
      have old := ih (fun j hj => noReset j (by omega))
      have current := noReset n (by omega)
      have clock : s + (n + 1) = (s + n) + 1 := by omega
      rw [clock, q_succ, current]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [old]
      calc
        (((regs threshold manual s).q + n) % modulus + 1) % modulus =
            (((regs threshold manual s).q + n) % modulus + 1 % modulus) % modulus := by
          rw [Nat.mod_eq_of_lt modulus_gt_one]
        _ = ((regs threshold manual s).q + n + 1) % modulus :=
          (Nat.add_mod _ _ _).symm
        _ = ((regs threshold manual s).q + (n + 1)) % modulus := by
          rw [Nat.add_assoc]

theorem modular_hit (q k : Nat) (counterBound : q < modulus) (legal : k < modulus) :
    ∃ d, d < modulus ∧ (q + d) % modulus = k := by
  by_cases before : q ≤ k
  · refine ⟨k - q, by omega, ?_⟩
    have same : q + (k - q) = k := by omega
    rw [same, Nat.mod_eq_of_lt legal]
  · refine ⟨modulus - q + k, by omega, ?_⟩
    have same : q + (modulus - q + k) = modulus + k := by omega
    rw [same, Nat.add_mod_left, Nat.mod_eq_of_lt legal]

/-- Recovery is a finite input-side guarantee.  Earlier history is arbitrary.
Both stable threshold and quiet manual service are required throughout the
inclusive interval [s,s+2^32+2].  Strict positivity is essential: the zero
threshold/manual-start counterexample above would refute this theorem. -/
theorem positive_threshold_recovery (threshold : Nat → Int) (manual : Nat → Bool)
    (k s : Nat) (positive : 0 < k) (legal : k < modulus)
    (stable : ∀ t, s ≤ t → t ≤ s + modulus + 2 → threshold t = (k : Int))
    (quiet : ∀ t, s ≤ t → t ≤ s + modulus + 2 → manual t = false) :
    ∃ t, s < t ∧ t ≤ s + modulus + 2 ∧ pulse threshold manual t = true := by
  classical
  by_contra absent
  have noPulse : ∀ t, s < t → t ≤ s + modulus + 2 → pulse threshold manual t = false := by
    intro t lower upper
    cases value : pulse threshold manual t with
    | false => rfl
    | true => exact False.elim (absent ⟨t, lower, upper, value⟩)
  have low : resetAt threshold manual (s + 2) = false := by
    cases value : resetAt threshold manual (s + 2) with
    | false => rfl
    | true =>
        have atOne : resetAt threshold manual (s + 1) = true :=
          reset_previous_of_no_pulse threshold manual (s + 1)
            (by simpa [Nat.add_assoc] using value)
            (by simpa [Nat.add_assoc] using noPulse (s + 2) (by omega) (by omega))
        have atZero := reset_previous_of_no_pulse threshold manual s atOne
          (noPulse (s + 1) (by omega) (by omega))
        have zeroCount := reset_priority threshold manual s atZero
        have thresholdAtOne := stable (s + 1) (by omega) (by omega)
        have comparison : (regs threshold manual (s + 2)).bcmp = false := by
          simpa [Nat.add_assoc, zeroCount, thresholdAtOne,
            show (0 : Int) ≠ (k : Int) by omega] using bcmp_succ threshold manual (s + 1)
        have lowManual := quiet (s + 2) (by omega) (by omega)
        simp [resetAt, comparison, lowManual] at value
  have lowSegment : ∀ n, n ≤ modulus → resetAt threshold manual (s + 2 + n) = false := by
    intro n bound
    apply reset_stays_low threshold manual (s + 2) n low
    intro j hj
    exact noPulse (s + 2 + j + 1) (by omega) (by omega)
  obtain ⟨d, distance, hit⟩ :=
    modular_hit (regs threshold manual (s + 2)).q k
      (q_bound threshold manual (s + 2)) legal
  have countAtHit : (regs threshold manual (s + 2 + d)).q = k :=
    (counter_free_segment threshold manual (s + 2) d
      (fun j hj => lowSegment j (by omega))).trans hit
  have thresholdAtHit := stable (s + 2 + d) (by omega) (by omega)
  have comparison : (regs threshold manual (s + 2 + (d + 1))).bcmp = true := by
    rw [show s + 2 + (d + 1) = (s + 2 + d) + 1 by omega, bcmp_succ,
      countAtHit, thresholdAtHit]
    simp
  have high : resetAt threshold manual (s + 2 + (d + 1)) = true := by
    simp [resetAt, comparison]
  have lowAgain := lowSegment (d + 1) (by omega)
  rw [high] at lowAgain
  cases lowAgain

theorem spec_positive_recovery (raw : Int) (xs : Nat → Inputs) (k s : Nat)
    (positive : 0 < k) (legal : k < modulus)
    (stable : ∀ t, s ≤ t → t ≤ s + modulus + 2 → thresholds raw xs t = (k : Int))
    (quiet : ∀ t, s ≤ t → t ≤ s + modulus + 2 → lsb (xs t).sync = false) :
    ∃ t, s < t ∧ t ≤ s + modulus + 2 ∧ specPulse raw xs t = true := by
  apply positive_threshold_recovery (thresholds raw xs) (manualEdges xs) k s positive legal stable
  intro t lower upper
  simp [manualEdges, rise, quiet t lower upper]

/-- Arbitrary-Int fixed constants are included, with their unsigned saturation.
Only the input service interval is constrained; all earlier controls may vary. -/
theorem fixed_positive_recovery (raw : Int) (xs : Nat → Inputs) (s : Nat)
    (positive : 0 < saturate32 raw)
    (fixed : ∀ t, s ≤ t → t ≤ s + modulus + 2 → lsb (xs t).syncPeriodSel = false)
    (quiet : ∀ t, s ≤ t → t ≤ s + modulus + 2 → lsb (xs t).sync = false) :
    ∃ t, s < t ∧ t ≤ s + modulus + 2 ∧ specPulse raw xs t = true := by
  have convert : ((saturate32 raw).toNat : Int) = saturate32 raw :=
    Int.toNat_of_nonneg (le_of_lt positive)
  have positiveNat : 0 < (saturate32 raw).toNat := by omega
  have upper := saturate32_upper raw
  have cap : unsignedMax < (modulus : Int) := by decide
  have legal : (saturate32 raw).toNat < modulus :=
    (Int.toNat_lt (le_of_lt positive)).mpr (lt_of_le_of_lt upper cap)
  apply spec_positive_recovery raw xs (saturate32 raw).toNat s positiveNat legal _ quiet
  intro t lower upper
  rw [thresholds, threshold_fixed raw (xs t) (fixed t lower upper)]
  exact convert.symm

theorem variable_positive_recovery (raw : Int) (xs : Nat → Inputs) (k : Word) (s : Nat)
    (positive : 0 < k.val)
    (selected : ∀ t, s ≤ t → t ≤ s + modulus + 2 → lsb (xs t).syncPeriodSel = true)
    (stable : ∀ t, s ≤ t → t ≤ s + modulus + 2 → (xs t).syncPeriodVar = k)
    (quiet : ∀ t, s ≤ t → t ≤ s + modulus + 2 → lsb (xs t).sync = false) :
    ∃ t, s < t ∧ t ≤ s + modulus + 2 ∧ specPulse raw xs t = true := by
  apply spec_positive_recovery raw xs k.val s positive k.isLt _ quiet
  intro t lower upper
  rw [thresholds, threshold_variable raw (xs t) (selected t lower upper), stable t lower upper]

/-- Stable positive-threshold input service eventually gives unbounded output
progress.  The service hypothesis mentions inputs only. -/
theorem spec_eventually_stable_unbounded (raw : Int) (xs : Nat → Inputs) (k s : Nat)
    (positive : 0 < k) (legal : k < modulus)
    (stable : ∀ t, s ≤ t → thresholds raw xs t = (k : Int))
    (quiet : ∀ t, s ≤ t → lsb (xs t).sync = false) :
    ∀ start, ∃ t, start < t ∧ specPulse raw xs t = true := by
  intro start
  obtain ⟨t, later, _, high⟩ :=
    spec_positive_recovery raw xs k (max s start) positive legal
      (fun t lower _ => stable t (le_trans (le_max_left _ _) lower))
      (fun t lower _ => quiet t (le_trans (le_max_left _ _) lower))
  exact ⟨t, lt_of_le_of_lt (le_max_right s start) later, high⟩

theorem fixed_eventually_stable_unbounded (raw : Int) (xs : Nat → Inputs) (s : Nat)
    (positive : 0 < saturate32 raw)
    (fixed : ∀ t, s ≤ t → lsb (xs t).syncPeriodSel = false)
    (quiet : ∀ t, s ≤ t → lsb (xs t).sync = false) :
    ∀ start, ∃ t, start < t ∧ specPulse raw xs t = true := by
  intro start
  obtain ⟨t, later, _, high⟩ :=
    fixed_positive_recovery raw xs (max s start) positive
      (fun t lower _ => fixed t (le_trans (le_max_left _ _) lower))
      (fun t lower _ => quiet t (le_trans (le_max_left _ _) lower))
  exact ⟨t, lt_of_le_of_lt (le_max_right s start) later, high⟩

/-- A held-high sync word supplies exactly the startup manual edge. -/
def startupManual (t : Nat) : Bool := decide (t = 0)

def startupPulse (k t : Nat) : Bool :=
  pulse (fun _ => (k : Int)) startupManual t

theorem startup_regs_shift (k : Nat) (positive : 0 < k) (t : Nat) :
    regs (fun _ => (k : Int)) startupManual (t + 1) = quietRegs k t := by
  induction t with
  | zero =>
      change tick (k : Int) true initialRegs = initialRegs
      apply regs_ext
      · rfl
      · change decide ((0 : Int) = (k : Int)) = false
        apply decide_eq_false_iff_not.mpr
        omega
  | succ t ih =>
      change tick (k : Int) (startupManual (t + 1))
        (regs (fun _ => (k : Int)) startupManual (t + 1)) =
          tick (k : Int) false (quietRegs k t)
      rw [ih]
      simp [startupManual]

theorem startup_reset_shift (k : Nat) (positive : 0 < k) (t : Nat) :
    resetAt (fun _ => (k : Int)) startupManual (t + 1) =
      resetAt (fun _ => (k : Int)) (fun _ => false) t := by
  change ((regs (fun _ => (k : Int)) startupManual (t + 1)).bcmp || startupManual (t + 1)) = _
  rw [startup_regs_shift k positive t]
  simp [resetAt, quietRegs, startupManual]

@[simp] theorem startup_pulse_zero (k : Nat) : startupPulse k 0 = true := by
  simp [startupPulse, startupManual]

/-- The startup manual edge shifts the positive-threshold quiet recurrence by
one clock.  The zero case is excluded because it latches instead. -/
theorem startup_pulse_shift (k : Nat) (positive : 0 < k) (t : Nat) :
    startupPulse k (t + 1) = quietPulse k t := by
  cases t with
  | zero =>
      have current : resetAt (fun _ => (k : Int)) startupManual 1 = false := by
        simpa using startup_reset_shift k positive 0
      simp [startupPulse, pulse, rise, previous, current, quietPulse]
  | succ t =>
      change (resetAt (fun _ => (k : Int)) startupManual ((t + 1) + 1) &&
        !(resetAt (fun _ => (k : Int)) startupManual (t + 1))) =
          (resetAt (fun _ => (k : Int)) (fun _ => false) (t + 1) &&
            !(resetAt (fun _ => (k : Int)) (fun _ => false) t))
      rw [startup_reset_shift k positive (t + 1), startup_reset_shift k positive t]

/-- Under a startup manual edge, positive k produces pulses at every multiple
of k+2, including zero.  For the library k=8958 this is every 8960 clocks. -/
theorem startup_pulse_closed (k : Nat) (positive : 0 < k) (legal : k < modulus) (t : Nat) :
    startupPulse k t = decide (t % (k + 2) = 0) := by
  cases t with
  | zero => simp
  | succ t =>
      rw [startup_pulse_shift k positive t, quiet_pulse_closed k legal t]
      apply Bool.decide_congr
      exact (phase_last_iff_dvd k t).trans Nat.dvd_iff_mod_eq_zero

theorem startup_pulse_identity (k : Nat) (positive : 0 < k) (legal : k < modulus) (t : Nat) :
    startupPulse k t = true ↔ ∃ n, t = n * (k + 2) := by
  rw [startup_pulse_closed k positive legal, decide_eq_true_eq, ← Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, hn.trans (Nat.mul_comm _ _)⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, hn.trans (Nat.mul_comm _ _)⟩

theorem countBefore_head_tail (p : Nat → Bool) (T : Nat) :
    countBefore p (T + 1) = (if p 0 then 1 else 0) + countBefore (fun t => p (t + 1)) T := by
  induction T with
  | zero => simp [countBefore]
  | succ T ih =>
      rw [countBefore, ih, countBefore]
      simp only [Nat.add_assoc]

/-- Exact number of outputs through clock T under the startup-manual history. -/
theorem startup_count_through (k : Nat) (positive : 0 < k) (legal : k < modulus) (T : Nat) :
    countBefore (startupPulse k) (T + 1) = 1 + T / (k + 2) := by
  have tail : (fun t => startupPulse k (t + 1)) = quietPulse k :=
    funext (startup_pulse_shift k positive)
  simpa [tail, quiet_count k legal] using countBefore_head_tail (startupPulse k) T

end Casper.Blocks.SyncGen
