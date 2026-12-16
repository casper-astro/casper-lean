import CasperLean.Mathlib
import CasperLean.Blocks.LoConstContract
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Round

/-!
# The ideal phase expression used by `lo_const`

The initializer forms `exp(double(phase)*1j)`, sends its real component to
`cos`, and sends the negative of its imaginary component to `sin`. These
definitions describe that ideal mathematical expression for every complex
phase after the cast. They are separate from MATLAB floating-point evaluation, decimal
serialization, and the vendor Constant block's fixed-point conversion.
-/

namespace Casper.LoConst

/-- Ideal value supplied to the Constant block named `const1` (whose output is
wired to Outport 1, named `sin`), before quantization. -/
noncomputable def idealSin (phase : Complex) : Real :=
  -(Complex.exp (phase * Complex.I)).im

/-- Ideal value supplied to the Constant block named `const` (whose output is
wired to Outport 2, named `cos`), before quantization. -/
noncomputable def idealCos (phase : Complex) : Real :=
  (Complex.exp (phase * Complex.I)).re

/-- The source expression is defined for arbitrary complex phases; its
imaginary phase component scales the negative-sine channel. -/
theorem idealSin_complex (phase : Complex) :
    idealSin phase = -(Real.exp (-phase.im) * Real.sin phase.re) := by
  simp [idealSin, Complex.exp_im, Complex.mul_re, Complex.mul_im]

/-- The corresponding all-complex-phase formula for the cosine channel. -/
theorem idealCos_complex (phase : Complex) :
    idealCos phase = Real.exp (-phase.im) * Real.cos phase.re := by
  simp [idealCos, Complex.exp_re, Complex.mul_re, Complex.mul_im]

/-- Cartesian phase coordinates expose the amplitude factor explicitly. -/
theorem idealPhase_cartesian (a b : Real) :
    idealSin ((a : Complex) + (b : Complex) * Complex.I) =
        -(Real.exp (-b) * Real.sin a) ∧
      idealCos ((a : Complex) + (b : Complex) * Complex.I) =
        Real.exp (-b) * Real.cos a := by
  simp [idealSin_complex, idealCos_complex, Complex.mul_re, Complex.mul_im]

/-- All real phases are covered, without an interval restriction. -/
@[simp] theorem idealSin_real (phase : Real) :
    idealSin (phase : Complex) = -Real.sin phase := by
  simp [idealSin]

/-- All real phases are covered, without an interval restriction. -/
@[simp] theorem idealCos_real (phase : Real) :
    idealCos (phase : Complex) = Real.cos phase := by
  simp [idealCos]

/-- The two ideal outputs form a circle of radius `exp(-im phase)`. -/
theorem idealPhase_energy (phase : Complex) :
    idealSin phase ^ 2 + idealCos phase ^ 2 = Real.exp (-phase.im) ^ 2 := by
  rw [idealSin_complex, idealCos_complex]
  calc
    (-(Real.exp (-phase.im) * Real.sin phase.re)) ^ 2 +
        (Real.exp (-phase.im) * Real.cos phase.re) ^ 2 =
        Real.exp (-phase.im) ^ 2 *
          (Real.sin phase.re ^ 2 + Real.cos phase.re ^ 2) := by ring
    _ = Real.exp (-phase.im) ^ 2 := by
      rw [Real.sin_sq_add_cos_sq, mul_one]

/-- Unit energy is a theorem for every real phase, before conversion to words. -/
theorem idealPhase_real_energy (phase : Real) :
    idealSin (phase : Complex) ^ 2 + idealCos (phase : Complex) ^ 2 = 1 := by
  simp

/-- Each ideal component fits in the closed mathematical interval [-1, 1].
This statement does not claim that positive one fits a signed Q1.(w-1) word. -/
theorem idealPhase_real_bounds (phase : Real) :
    |idealSin (phase : Complex)| ≤ 1 ∧ |idealCos (phase : Complex)| ≤ 1 := by
  simpa using And.intro (Real.abs_sin_le_one phase) (Real.abs_cos_le_one phase)

/-- Adding a full real revolution leaves both ideal outputs unchanged. -/
theorem idealPhase_periodic (phase : Complex) :
    idealSin (phase + 2 * (Real.pi : Complex)) = idealSin phase ∧
      idealCos (phase + 2 * (Real.pi : Complex)) = idealCos phase := by
  constructor
  · exact congrArg (fun z : Complex => -z.im) (Complex.exp_mul_I_periodic phase)
  · exact congrArg (fun z : Complex => z.re) (Complex.exp_mul_I_periodic phase)

/-- The zero-phase boundary produces the positive-one cosine endpoint. -/
theorem idealPhase_zero : idealSin 0 = 0 ∧ idealCos 0 = 1 := by
  simp [idealSin, idealCos]

/-- CASPER-363. The manual and initializer agree at every real phase.
The literal projections and public routing are part of this claim. -/
theorem documented_outputs (θ : Real) (r : Resolved) :
    expression true = "-imag(exp(double(phase)*1j))" ∧
    expression false = "real(exp(double(phase)*1j))" ∧
    (circuit r).name 2 = "sin" ∧ (circuit r).name 3 = "cos" ∧
    (circuit r).driver 2 1 = some (0, 1) ∧ (circuit r).driver 3 1 = some (1, 1) ∧
    idealSin (θ : Complex) = -Real.sin θ ∧ idealCos (θ : Complex) = Real.cos θ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, idealSin_real θ, idealCos_real θ⟩

/-- Negative phases are supported and reverse the negative-sine output. -/
theorem idealPhase_negative_quarter_turn :
    idealSin ((-(Real.pi / 2) : Real) : Complex) = 1 ∧
      idealCos ((-(Real.pi / 2) : Real) : Complex) = 0 := by
  rw [idealSin_real, idealCos_real]
  simp

/-! ## Clean reference configuration

The following definitions describe one mathematically clean resolution of a
requested width `n + 1` (so the scale `2^(width - 1)` is `2^n`) and a real phase
`θ`: each Constant receives the signed Q1.n descriptor and the nearest-integer
rounding of its ideal value times `2^n`. This is a reference configuration, not
a claim that the MATLAB/vendor frontend resolves the raw phase text this way.
Public array port 0 is Outport 1 (`sin`, Constant `const1`) and array port 1 is
Outport 2 (`cos`, Constant `const`). -/

open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Signed Q1.n descriptor: width `n + 1`, binary point `n`. -/
def referenceTy (n : Nat) : Ty := {w := n + 1, arith := .signed, bp := n}

/-- Nearest-integer rounding of an ideal value scaled by `2^n`, before clamping. -/
noncomputable def referenceRaw (n : Nat) (x : Real) : Int := _root_.round (x * 2 ^ n)

/-- The rounded value clamped to the signed Q1.n code interval. -/
noncomputable def referenceCode (n : Nat) (x : Real) : Int :=
  max (-(2 : Int) ^ n) (min ((2 : Int) ^ n - 1) (referenceRaw n x))

/-- Reference code pair for a real phase: `-sin θ` on `const1`/`sin` and
`cos θ` on `const`/`cos`, both obtained through `idealSin`/`idealCos`. -/
noncomputable def reference (n : Nat) (θ : Real) : Resolved :=
  ⟨⟨referenceTy n, referenceRaw n (idealSin (θ : Complex))⟩,
   ⟨referenceTy n, referenceRaw n (idealCos (θ : Complex))⟩⟩

/-- Requests matching the reference: requested width `n + 1`, any raw phase text. -/
def referenceRequest (n : Nat) (phase : String) : Request := ⟨(n : Int) + 1, phase⟩

theorem reference_code_eq (n : Nat) (x : Real) :
    code ⟨referenceTy n, referenceRaw n x⟩ = referenceCode n x := rfl

/-- Corollary of `full_contract` for the reference configuration: the actual
`Netlist.run` equals the independent specification; Outport 1 (`sin`) and
Outport 2 (`cos`) are present at every represented clock and decode exactly to
the rounded, clamped Q1.n codes of `-sin θ · 2^n` and `cos θ · 2^n`. -/
theorem reference_contract (n : Nat) (θ : Real) (phase : String)
    (ins : Array (Array (Option TV))) (T t : Nat) (ht : t ≤ T) :
    AsRequested (referenceRequest n phase) (reference n θ) ∧
    (full (referenceRequest n phase) (reference n θ)).run ins T =
      spec (referenceRequest n phase) (reference n θ) T ∧
    sample ((full (referenceRequest n phase) (reference n θ)).run ins T) 0 t =
      some (value (reference n θ).sin) ∧
    sample ((full (referenceRequest n phase) (reference n θ)).run ins T) 1 t =
      some (value (reference n θ).cos) ∧
    (value (reference n θ).sin).ty = referenceTy n ∧
    (value (reference n θ).cos).ty = referenceTy n ∧
    (value (reference n θ).sin).val = referenceCode n (-Real.sin θ) ∧
    (value (reference n θ).cos).val = referenceCode n (Real.cos θ) := by
  have hn : (n : Int) + 1 ≠ 0 := by omega
  have hrun := (full_contract (referenceRequest n phase) (reference n θ) ins T).1
  refine ⟨?_, hrun, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · simp [AsRequested, reference, referenceRequest, referenceTy]
  · rw [hrun]
    simp [spec, referenceRequest, hn, sample, stream, ht]
  · rw [hrun]
    simp [spec, referenceRequest, hn, sample, stream, ht]
  · rw [constant_decoded _ (by simp [reference, referenceTy])]
    simp only [reference, idealSin_real]
    exact reference_code_eq n _
  · rw [constant_decoded _ (by simp [reference, referenceTy])]
    simp only [reference, idealCos_real]
    exact reference_code_eq n _

/-- Quarter turn through the actual runner for every signed reference width.
Both public words, including their types, are determined even at width one. -/
theorem documented_quarter_codes (n T : Nat) (ins : Array (Array (Option TV))) :
    reference n (Real.pi / 2) = useful n ∧
    (full (referenceRequest n "pi/2") (reference n (Real.pi / 2))).run ins T =
      #[stream (useful n).sin T, stream (useful n).cos T] ∧
    (value (useful n).sin).val = -(2 : Int) ^ n ∧ (value (useful n).cos).val = 0 := by
  have hr : reference n (Real.pi / 2) = useful n := by
    have round_neg : _root_.round (-(2 ^ n : Real)) = -(2 : Int) ^ n := by
      simpa using (_root_.round_intCast (α := Real) (-(2 : Int) ^ n))
    simp only [reference, idealSin_real, idealCos_real, Real.sin_pi_div_two, Real.cos_pi_div_two,
      referenceRaw, neg_one_mul, round_neg, zero_mul, round_zero, referenceTy, useful]
  have hp := productive_witness n T 0 (Nat.zero_le _) ins
  refine ⟨hr, ?_, hp.2.2.2⟩
  rw [hr, (full_contract _ _ _ _).1]
  simp [spec, referenceRequest, show (n : Int) + 1 ≠ 0 by omega]

/-- When rounding stays inside the signed Q1.n interval, each decoded output is
within half an LSB (`2^-(n+1)`) of the ideal `-sin θ` / `cos θ`. -/
theorem reference_error (n : Nat) (x : Real)
    (hl : -(2 : Int) ^ n ≤ referenceRaw n x) (hu : referenceRaw n x ≤ (2 : Int) ^ n - 1) :
    |(referenceCode n x : Real) / 2 ^ n - x| ≤ 1 / 2 / 2 ^ n := by
  have hc : referenceCode n x = _root_.round (x * 2 ^ n) := by
    rw [referenceCode, min_eq_right hu, max_eq_right hl, referenceRaw]
  have hp : (0 : Real) < 2 ^ n := by positivity
  rw [hc, le_div_iff₀ hp]
  have key : ((_root_.round (x * 2 ^ n) : Int) : Real) / 2 ^ n - x =
      -((x * 2 ^ n - _root_.round (x * 2 ^ n)) / 2 ^ n) := by
    field_simp; ring
  rw [key, abs_neg, abs_div, abs_of_pos hp, div_mul_cancel₀ _ hp.ne']
  exact abs_sub_round _

end Casper.LoConst
