import CasperLean.Mathlib
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Mathematical meaning of the `sincos` initialization expressions

The source emits a MATLAB expression, not a specified fixed-point conversion
algorithm.  This module interprets the expression over the reals.  It does not
identify MATLAB floating-point evaluation or a vendor ROM image with that real
interpretation.  In particular, none of its results chooses a rounding or
overflow policy for the vendor ROM.
-/

namespace Casper.Blocks.SincosFamily

/-- The two analytic functions that the pinned initializer can request. -/
inductive Waveform where
  | sine
  | cosine
  deriving DecidableEq, Repr

/-- The non-format part of a requested `initVector` expression. -/
structure Expression where
  waveform : Waveform
  negative : Bool
  depthBits : Nat
  deriving DecidableEq, Repr

/-- The exact real phase grid in `2*pi*(0:2^double(depth_bits)-1)/2^double(depth_bits)`.
The caller separately restricts the address to the finite table. -/
noncomputable def phase (depthBits address : Nat) : ℝ :=
  2 * Real.pi * (address : ℝ) / (2 : ℝ) ^ depthBits

/-- Real interpretation of a selected elementary function. -/
noncomputable def waveValue : Waveform → ℝ → ℝ
  | .sine, x => Real.sin x
  | .cosine, x => Real.cos x

/-- Independent ideal coefficient reference for the emitted expression. -/
noncomputable def referenceCoefficient (e : Expression) (address : Nat) : ℝ :=
  if e.negative then -waveValue e.waveform (phase e.depthBits address)
  else waveValue e.waveform (phase e.depthBits address)

/-- Binary point expression passed to the ROM, retaining negative points. -/
def coefficientBinPoint (width : Int) (symmetric : Bool) : Int :=
  if symmetric then width - 2 else width - 1

/-- Fixed-point quantum for an arbitrary signed binary point. -/
noncomputable def coefficientQuantum (binaryPoint : Int) : ℝ :=
  (2 : ℝ) ^ (-binaryPoint)

/-- Positive excluded endpoint of the signed two's-complement real interval.
This continuous endpoint is not a claim that every real below it is exactly
representable, nor a claim about how a vendor rounds a real coefficient. -/
noncomputable def signedHeadroom (width binaryPoint : Int) : ℝ :=
  (2 : ℝ) ^ (width - 1 - binaryPoint)

@[simp] theorem phase_zero (d : Nat) : phase d 0 = 0 := by
  simp [phase]

theorem phase_quarter (d : Nat) : phase (d + 2) (2 ^ d) = Real.pi / 2 := by
  have hp : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
  simp only [phase, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  norm_num
  field_simp [hp]
  ring

theorem phase_half (d : Nat) : phase (d + 1) (2 ^ d) = Real.pi := by
  have hp : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
  simp only [phase, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  norm_num
  field_simp [hp]

theorem referenceCoefficient_positive (w : Waveform) (d k : Nat) :
    referenceCoefficient ⟨w, false, d⟩ k = waveValue w (phase d k) := by
  rfl

theorem referenceCoefficient_negative (w : Waveform) (d k : Nat) :
    referenceCoefficient ⟨w, true, d⟩ k =
      -referenceCoefficient ⟨w, false, d⟩ k := by
  rfl

theorem waveValue_abs_le_one (w : Waveform) (x : ℝ) :
    |waveValue w x| ≤ 1 := by
  cases w with
  | sine => exact Real.abs_sin_le_one x
  | cosine => exact Real.abs_cos_le_one x

theorem referenceCoefficient_abs_le_one (e : Expression) (k : Nat) :
    |referenceCoefficient e k| ≤ 1 := by
  unfold referenceCoefficient
  split
  · simpa only [abs_neg] using waveValue_abs_le_one e.waveform (phase e.depthBits k)
  · exact waveValue_abs_le_one e.waveform (phase e.depthBits k)

theorem referenceCoefficient_bounds (e : Expression) (k : Nat) :
    -1 ≤ referenceCoefficient e k ∧ referenceCoefficient e k ≤ 1 :=
  abs_le.mp (referenceCoefficient_abs_le_one e k)

@[simp] theorem referenceCoefficient_sine_zero (neg : Bool) (d : Nat) :
    referenceCoefficient ⟨.sine, neg, d⟩ 0 = 0 := by
  cases neg <;> simp [referenceCoefficient, waveValue]

@[simp] theorem referenceCoefficient_cosine_zero (neg : Bool) (d : Nat) :
    referenceCoefficient ⟨.cosine, neg, d⟩ 0 = if neg then -1 else 1 := by
  cases neg <;> simp [referenceCoefficient, waveValue]

/-- A productive cardinal coefficient in every table with at least four entries. -/
theorem referenceCoefficient_sine_quarter (neg : Bool) (d : Nat) :
    referenceCoefficient ⟨.sine, neg, d + 2⟩ (2 ^ d) =
      if neg then -1 else 1 := by
  cases neg <;> simp [referenceCoefficient, waveValue, phase_quarter]

theorem referenceCoefficient_cosine_quarter (neg : Bool) (d : Nat) :
    referenceCoefficient ⟨.cosine, neg, d + 2⟩ (2 ^ d) = 0 := by
  cases neg <;> simp [referenceCoefficient, waveValue, phase_quarter]

theorem referenceCoefficient_sine_half (neg : Bool) (d : Nat) :
    referenceCoefficient ⟨.sine, neg, d + 1⟩ (2 ^ d) = 0 := by
  cases neg <;> simp [referenceCoefficient, waveValue, phase_half]

theorem referenceCoefficient_cosine_half (neg : Bool) (d : Nat) :
    referenceCoefficient ⟨.cosine, neg, d + 1⟩ (2 ^ d) =
      if neg then 1 else -1 := by
  cases neg <;> simp [referenceCoefficient, waveValue, phase_half]

/-- The quarter-cycle witness names an address inside the requested table. -/
theorem quarter_address_in_table (d : Nat) : 2 ^ d < 2 ^ (d + 2) := by
  have hp : 0 < 2 ^ d := Nat.pow_pos (by decide)
  rw [pow_add]
  norm_num

/-- The half-cycle witness exists even in the smallest nonempty source table. -/
theorem half_address_in_table (d : Nat) : 2 ^ d < 2 ^ (d + 1) := by
  have hp : 0 < 2 ^ d := Nat.pow_pos (by decide)
  rw [pow_add]
  norm_num

theorem referenceCoefficient_distinguishes_sign (d : Nat) :
    referenceCoefficient ⟨.sine, false, d + 2⟩ (2 ^ d) ≠
      referenceCoefficient ⟨.sine, true, d + 2⟩ (2 ^ d) := by
  rw [referenceCoefficient_sine_quarter, referenceCoefficient_sine_quarter]
  norm_num

theorem referenceCoefficient_distinguishes_function (d : Nat) :
    referenceCoefficient ⟨.sine, false, d⟩ 0 ≠
      referenceCoefficient ⟨.cosine, false, d⟩ 0 := by
  simp

@[simp] theorem coefficientBinPoint_symmetric (w : Int) :
    coefficientBinPoint w true = w - 2 := rfl

@[simp] theorem coefficientBinPoint_asymmetric (w : Int) :
    coefficientBinPoint w false = w - 1 := rfl

theorem coefficientBinPoint_difference (w : Int) :
    coefficientBinPoint w true + 1 = coefficientBinPoint w false := by
  simp only [coefficientBinPoint_symmetric, coefficientBinPoint_asymmetric]
  omega

theorem coefficientQuantum_pos (b : Int) : 0 < coefficientQuantum b := by
  exact zpow_pos (by norm_num : (0 : ℝ) < 2) _

theorem signedHeadroom_symmetric (w : Int) :
    signedHeadroom w (coefficientBinPoint w true) = 2 := by
  have h : w - 1 - (w - 2) = 1 := by omega
  simp [signedHeadroom, coefficientBinPoint, h]

theorem signedHeadroom_asymmetric (w : Int) :
    signedHeadroom w (coefficientBinPoint w false) = 1 := by
  simp [signedHeadroom, coefficientBinPoint]

theorem referenceCoefficient_symmetric_headroom (e : Expression) (k : Nat) (w : Int) :
    |referenceCoefficient e k| < signedHeadroom w (coefficientBinPoint w true) := by
  rw [signedHeadroom_symmetric]
  have h := referenceCoefficient_abs_le_one e k
  linarith

/-- Positive cosine reaches the excluded positive endpoint in the asymmetric
format. This exposes why the actual conversion/overflow policy matters. -/
theorem cosine_asymmetric_endpoint (d : Nat) (w : Int) :
    referenceCoefficient ⟨.cosine, false, d⟩ 0 =
      signedHeadroom w (coefficientBinPoint w false) := by
  rw [signedHeadroom_asymmetric]
  simp

/-- Width one is kept explicitly: the symmetric point is negative, and its
quantum is two. The real value +1 is not thereby asserted representable. -/
theorem width_one_symmetric_format :
    coefficientBinPoint 1 true = -1 ∧
      coefficientQuantum (coefficientBinPoint 1 true) = 2 := by
  norm_num [coefficientBinPoint, coefficientQuantum]

end Casper.Blocks.SincosFamily
