import CasperLean.Mathlib

/-!
# The represented `lo_osc` counter and its independent history specification

This module fixes the primitive interpretation used by the family model: a
free-running, fixed-step, unsigned modular counter, initially `start`, whose
synchronous reset has priority over increment.  At observation clock `t`, the
counter has processed reset samples strictly before `t`.  Reset at `t` affects
clock `t + 1`.  The pinned MATLAB initializer requests a resettable Counter but
does not supply its complete vendor semantics; that external bridge is not a
hypothesis of any theorem here.

The implementation carries a modular integer register.  The specification uses
only an independently defined age since reset and a single affine expression.
Every width, signed start/step, reset history, and natural observation clock is
quantified.  Width zero is total here (modulus one); the family adapter decides
whether it can construct a nonempty source drawing.
-/

namespace Casper.Blocks.LoOscFamily

/-- Number of states in the represented counter. -/
def modulus (width : Nat) : Int := 2 ^ width

/-- Executable state transition of the explicitly resolved Counter primitive. -/
def counter (width : Nat) (start step : Int) (reset : Nat → Bool) : Nat → Int
  | 0 => start % modulus width
  | t + 1 =>
      if reset t then start % modulus width
      else (counter width start step reset t + step) % modulus width

/-- Independent control history: elapsed increments since the latest reset.
This definition contains no counter state, arithmetic width, start, or step. -/
def age (reset : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => if reset t then 0 else age reset t + 1

/-- Independent closed arithmetic contract for a given control history. -/
def phaseSpec (width : Nat) (start step : Int) (reset : Nat → Bool) (t : Nat) : Int :=
  (start + (age reset t : Int) * step) % modulus width

theorem modulus_pos (width : Nat) : 0 < modulus width := by
  exact pow_pos (by decide : (0 : Int) < 2) width

theorem modulus_ne_zero (width : Nat) : modulus width ≠ 0 :=
  ne_of_gt (modulus_pos width)

theorem modulus_natCast (width : Nat) : modulus width = ((2 ^ width : Nat) : Int) := by
  simp [modulus]

/-- Reducing a register before an increment preserves the final residue. -/
theorem add_modulus_residue (a b m : Int) : ((a % m) + b) % m = (a + b) % m := by
  calc
    ((a % m) + b) % m = ((a % m) % m + b % m) % m := Int.add_emod _ _ _
    _ = (a % m + b % m) % m := by rw [Int.emod_emod]
    _ = (a + b) % m := (Int.add_emod _ _ _).symm

theorem counter_initial (width : Nat) (start step : Int) (reset : Nat → Bool) :
    counter width start step reset 0 = start % modulus width := rfl

theorem counter_transition (width : Nat) (start step : Int) (reset : Nat → Bool)
    (t : Nat) :
    counter width start step reset (t + 1) =
      if reset t then start % modulus width
      else (counter width start step reset t + step) % modulus width := rfl

theorem counter_reset (width : Nat) (start step : Int) (reset : Nat → Bool)
    (t : Nat) (h : reset t = true) :
    counter width start step reset (t + 1) = start % modulus width := by
  simp [counter, h]

theorem counter_increment (width : Nat) (start step : Int) (reset : Nat → Bool)
    (t : Nat) (h : reset t = false) :
    counter width start step reset (t + 1) =
      (counter width start step reset t + step) % modulus width := by
  simp [counter, h]

theorem age_initial (reset : Nat → Bool) : age reset 0 = 0 := rfl

theorem age_reset (reset : Nat → Bool) (t : Nat) (h : reset t = true) :
    age reset (t + 1) = 0 := by simp [age, h]

theorem age_increment (reset : Nat → Bool) (t : Nat) (h : reset t = false) :
    age reset (t + 1) = age reset t + 1 := by simp [age, h]

/-- Main refinement: no output behavior, child correctness, or state invariant
is assumed.  The affine history formula follows by induction from the actual
represented transition function. -/
theorem counter_eq_phaseSpec (width : Nat) (start step : Int) (reset : Nat → Bool)
    (t : Nat) :
    counter width start step reset t = phaseSpec width start step reset t := by
  induction t with
  | zero => simp [counter, phaseSpec, age]
  | succ t ih =>
    cases hr : reset t with
    | false =>
        rw [counter_increment width start step reset t hr, ih]
        unfold phaseSpec
        rw [age_increment reset t hr, add_modulus_residue]
        simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]
    | true =>
        rw [counter_reset width start step reset t hr]
        simp [phaseSpec, age, hr]

theorem phaseSpec_nonnegative (width : Nat) (start step : Int) (reset : Nat → Bool)
    (t : Nat) : 0 ≤ phaseSpec width start step reset t := by
  exact Int.emod_nonneg _ (modulus_ne_zero width)

theorem phaseSpec_lt_modulus (width : Nat) (start step : Int) (reset : Nat → Bool)
    (t : Nat) : phaseSpec width start step reset t < modulus width := by
  exact Int.emod_lt_of_pos _ (modulus_pos width)

theorem counter_nonnegative (width : Nat) (start step : Int) (reset : Nat → Bool)
    (t : Nat) : 0 ≤ counter width start step reset t := by
  rw [counter_eq_phaseSpec]
  exact phaseSpec_nonnegative width start step reset t

theorem counter_lt_modulus (width : Nat) (start step : Int) (reset : Nat → Bool)
    (t : Nat) : counter width start step reset t < modulus width := by
  rw [counter_eq_phaseSpec]
  exact phaseSpec_lt_modulus width start step reset t

theorem counter_range (width : Nat) (start step : Int) (reset : Nat → Bool)
    (t : Nat) :
    0 ≤ counter width start step reset t ∧ counter width start step reset t < modulus width :=
  ⟨counter_nonnegative width start step reset t,
    counter_lt_modulus width start step reset t⟩

theorem counter_toNat_lt (width : Nat) (start step : Int) (reset : Nat → Bool)
    (t : Nat) : (counter width start step reset t).toNat < 2 ^ width := by
  have hn := counter_nonnegative width start step reset t
  have hl := counter_lt_modulus width start step reset t
  rw [modulus_natCast] at hl
  omega

/-- Finite address consumed by the represented ROMs; there is no admission
premise, absent sample, or out-of-range address at any clock. -/
def counterAddress (width : Nat) (start step : Int) (reset : Nat → Bool)
    (t : Nat) : Fin (2 ^ width) :=
  ⟨(counter width start step reset t).toNat, counter_toNat_lt width start step reset t⟩

theorem phaseSpec_toNat_lt (width : Nat) (start step : Int) (reset : Nat → Bool)
    (t : Nat) : (phaseSpec width start step reset t).toNat < 2 ^ width := by
  have hn := phaseSpec_nonnegative width start step reset t
  have hl := phaseSpec_lt_modulus width start step reset t
  rw [modulus_natCast] at hl
  omega

/-- The finite public-specification address is constructed directly from the
history expression and its own arithmetic bounds, without using the counter. -/
def specAddress (width : Nat) (start step : Int) (reset : Nat → Bool)
    (t : Nat) : Fin (2 ^ width) :=
  ⟨(phaseSpec width start step reset t).toNat, phaseSpec_toNat_lt width start step reset t⟩

theorem counterAddress_val (width : Nat) (start step : Int) (reset : Nat → Bool)
    (t : Nat) :
    (counterAddress width start step reset t).val =
      (counter width start step reset t).toNat := rfl

theorem specAddress_val (width : Nat) (start step : Int) (reset : Nat → Bool)
    (t : Nat) :
    (specAddress width start step reset t).val =
      (phaseSpec width start step reset t).toNat := rfl

theorem counterAddress_eq_specAddress (width : Nat) (start step : Int)
    (reset : Nat → Bool) (t : Nat) :
    counterAddress width start step reset t = specAddress width start step reset t := by
  apply Fin.ext
  exact congrArg Int.toNat (counter_eq_phaseSpec width start step reset t)

theorem counterAddress_value (width : Nat) (start step : Int) (reset : Nat → Bool)
    (t : Nat) :
    (counterAddress width start step reset t).val =
      (phaseSpec width start step reset t).toNat := by
  simp only [counterAddress, counter_eq_phaseSpec]

theorem counterAddress_cast (width : Nat) (start step : Int) (reset : Nat → Bool)
    (t : Nat) :
    ((counterAddress width start step reset t).val : Int) =
      counter width start step reset t := by
  exact Int.toNat_of_nonneg (counter_nonnegative width start step reset t)

theorem age_le_time (reset : Nat → Bool) (t : Nat) : age reset t ≤ t := by
  induction t with
  | zero => simp [age]
  | succ t ih =>
      cases hr : reset t with
      | false =>
          rw [age_increment reset t hr]
          exact Nat.succ_le_succ ih
      | true =>
          rw [age_reset reset t hr]
          exact Nat.zero_le _

theorem age_prefix (reset other : Nat → Bool) (t : Nat) :
    (∀ k, k < t → reset k = other k) → age reset t = age other t := by
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
      intro h
      have hp : age reset t = age other t := ih (fun k hk => h k (by omega))
      have ht := h t (by omega)
      simp only [age, ht, hp]

/-- Causality with the strict edge convention: reset at the observation clock
does not change that clock's address. -/
theorem counter_prefix (width : Nat) (start step : Int) (reset other : Nat → Bool)
    (t : Nat) (h : ∀ k, k < t → reset k = other k) :
    counter width start step reset t = counter width start step other t := by
  rw [counter_eq_phaseSpec, counter_eq_phaseSpec]
  simp only [phaseSpec, age_prefix reset other t h]

theorem counterAddress_prefix (width : Nat) (start step : Int)
    (reset other : Nat → Bool) (t : Nat)
    (h : ∀ k, k < t → reset k = other k) :
    counterAddress width start step reset t = counterAddress width start step other t := by
  apply Fin.ext
  exact congrArg Int.toNat (counter_prefix width start step reset other t h)

theorem age_never_reset (t : Nat) : age (fun _ => false) t = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [age, ih]

theorem counter_never_reset (width : Nat) (start step : Int) (t : Nat) :
    counter width start step (fun _ => false) t =
      (start + (t : Int) * step) % modulus width := by
  rw [counter_eq_phaseSpec]
  simp only [phaseSpec, age_never_reset]

theorem age_always_reset (t : Nat) : age (fun _ => true) t = 0 := by
  cases t <;> simp [age]

theorem counter_always_reset (width : Nat) (start step : Int) (t : Nat) :
    counter width start step (fun _ => true) t = start % modulus width := by
  rw [counter_eq_phaseSpec]
  simp [phaseSpec, age_always_reset]

/-- No-reset suffix property for arbitrary preceding reset histories. -/
theorem age_no_reset_suffix (reset : Nat → Bool) (s n : Nat) :
    (∀ k, s ≤ k → k < s + n → reset k = false) →
    age reset (s + n) = age reset s + n := by
  induction n with
  | zero => intro _; simp
  | succ n ih =>
      intro h
      have hp := ih (fun k hsk hkn => h k hsk (by omega))
      have hr : reset (s + n) = false := h (s + n) (by omega) (by omega)
      change age reset ((s + n) + 1) = age reset s + (n + 1)
      rw [age_increment reset (s + n) hr, hp]
      omega

theorem counter_no_reset_suffix (width : Nat) (start step : Int)
    (reset : Nat → Bool) (s n : Nat)
    (h : ∀ k, s ≤ k → k < s + n → reset k = false) :
    counter width start step reset (s + n) =
      (counter width start step reset s + (n : Int) * step) % modulus width := by
  rw [counter_eq_phaseSpec, counter_eq_phaseSpec]
  unfold phaseSpec
  rw [age_no_reset_suffix reset s n h, add_modulus_residue]
  simp only [Nat.cast_add, add_mul, add_assoc]

/-- The first post-reset phase is the start phase even for a nonzero step. -/
theorem reset_then_quiet (width : Nat) (start step : Int) (reset : Nat → Bool)
    (s n : Nat) (hs : reset s = true)
    (h : ∀ k, s + 1 ≤ k → k < s + 1 + n → reset k = false) :
    counter width start step reset (s + 1 + n) =
      (start + (n : Int) * step) % modulus width := by
  rw [counter_no_reset_suffix width start step reset (s + 1) n h,
    counter_reset width start step reset s hs, add_modulus_residue]

theorem counter_zero_width (start step : Int) (reset : Nat → Bool) (t : Nat) :
    counter 0 start step reset t = 0 := by
  rw [counter_eq_phaseSpec]
  simp [phaseSpec, modulus]

theorem counter_zero_step (width : Nat) (start : Int) (reset : Nat → Bool) (t : Nat) :
    counter width start 0 reset t = start % modulus width := by
  rw [counter_eq_phaseSpec]
  simp [phaseSpec]

theorem modulus_widen_two (width : Nat) : modulus (width + 2) = 4 * modulus width := by
  simp only [modulus, pow_add]
  ring

/-- The source's low-width rewrite scales every phase by four, including all
reset histories, negative starts/steps, and modular wraps.  This covers width
zero as well; it does not assert that a vendor accepts a zero-bit counter. -/
theorem counter_widen_two (width : Nat) (start step : Int) (reset : Nat → Bool)
    (t : Nat) :
    counter (width + 2) (start * 4) (step * 4) reset t =
      4 * counter width start step reset t := by
  rw [counter_eq_phaseSpec, counter_eq_phaseSpec]
  unfold phaseSpec
  rw [modulus_widen_two]
  have ha : start * 4 + (age reset t : Int) * (step * 4) =
      4 * (start + (age reset t : Int) * step) := by ring
  rw [ha]
  exact Int.mul_emod_mul_of_pos _ _ (by decide : (0 : Int) < 4)

theorem counterAddress_widen_two (width : Nat) (start step : Int)
    (reset : Nat → Bool) (t : Nat) :
    (counterAddress (width + 2) (start * 4) (step * 4) reset t).val =
      4 * (counterAddress width start step reset t).val := by
  simp only [counterAddress_val, counter_widen_two]
  have hn := counter_nonnegative width start step reset t
  omega

/-- A legal positive-width productive counter exists in every size class, with
one phase address on every clock and a closed formula for its index. -/
theorem productive_counter_witness (width : Nat) :
    ∀ t, (counterAddress (width + 1) 0 1 (fun _ => false) t).val =
      ((t : Int) % modulus (width + 1)).toNat := by
  intro t
  simp [counterAddress, counter_never_reset]

/-- This witness separates reset priority from an increment-on-reset model. -/
theorem reset_priority_witness :
    counter 3 2 3 (fun _ => true) 1 = 2 ∧
    counter 3 2 3 (fun _ => false) 1 = 5 := by decide

/-- Negative steps are retained as integers and wrap in the represented word. -/
theorem negative_step_witness :
    counter 3 0 (-1) (fun _ => false) 1 = 7 ∧
    counter 3 0 (-1) (fun _ => false) 2 = 6 := by decide

theorem wrap_witness :
    counter 2 3 1 (fun _ => false) 1 = 0 ∧
    counter 2 3 1 (fun _ => false) 2 = 1 := by decide

theorem negative_start_witness :
    counter 3 (-1) 1 (fun _ => false) 0 = 7 ∧
    counter 3 (-1) 1 (fun _ => false) 1 = 0 := by decide

theorem one_bit_counter_witness :
    counter 1 0 1 (fun _ => false) 0 = 0 ∧
    counter 1 0 1 (fun _ => false) 1 = 1 ∧
    counter 1 0 1 (fun _ => false) 2 = 0 := by decide

end Casper.Blocks.LoOscFamily
