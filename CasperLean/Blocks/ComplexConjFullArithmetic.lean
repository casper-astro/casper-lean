import CasperLean.Blocks.BusNegateFullArithmetic

/-!
Scalar arithmetic for `casper_library_misc/complex_conj` at the pinned m2025a
source revision. The real component is a raw bit-field. The imaginary component
executes the accepted `bus_negate` primitive: fixed-point negation at unchanged
width/binary point, or the represented floating sign-bit operation.

The floating interpretation preserves the entire exponent/fraction payload,
including exceptional encodings. This is the scoped, executable Lean primitive;
no theorem here equates its NaN or denormal behavior to a vendor implementation.
The parent drawing and register composition are proved separately.
-/
namespace CasperLean.ComplexConjFull

open Casper.BusNegateFull

/-- One MSB-first complex lane consists of real bits followed by imaginary bits. -/
structure ComplexWord where
  re : Nat
  im : Nat
  deriving DecidableEq, Repr

/-- Executable scalar child composition. Real bits bypass negation; the imaginary
path uses the accepted, executable fixed/floating negate primitive. -/
def pairExec (mode : Mode) (l : Lane) (z : ComplexWord) :
    Except ArithmeticError ComplexWord :=
  (laneExec mode l z.im).map fun y => ⟨z.re % 2 ^ l.width, y⟩

/-- Independent scalar contract. `laneSpec` is the accepted signed-integer /
sign-field specification, defined independently of the arithmetic implementation. -/
def pairSpec (mode : Mode) (l : Lane) (z : ComplexWord) :
    Except ArithmeticError ComplexWord :=
  (laneSpec mode l z.im).map fun y => ⟨z.re % 2 ^ l.width, y⟩

/-- Every positive component width, both arithmetic modes, all overflow policies,
and every input word satisfy the independent complex-lane specification. -/
theorem pair_correct (mode : Mode) (l : Lane) (z : ComplexWord)
    (hw : 0 < l.width) : pairExec mode l z = pairSpec mode l z := by
  unfold pairExec pairSpec
  rw [lane_correct mode l z.im hw]

/-- Projecting the imaginary result recovers the actual scalar child's result,
including its arithmetic error. No output-side correctness premise is used. -/
theorem pair_imaginary (mode : Mode) (l : Lane) (z : ComplexWord) :
    (pairExec mode l z).map ComplexWord.im = laneExec mode l z.im := by
  cases he : laneExec mode l z.im <;> simp [pairExec, he, Except.map]

theorem pair_real (mode : Mode) (l : Lane) (z : ComplexWord) :
    (pairExec mode l z).map ComplexWord.re =
      (laneExec mode l z.im).map (fun _ => z.re % 2 ^ l.width) := by
  cases he : laneExec mode l z.im <;> simp [pairExec, he, Except.map]

/-- Successful output fields have exactly the declared component-width bounds. -/
theorem pair_width (mode : Mode) (l : Lane) (z out : ComplexWord)
    (h : pairExec mode l z = .ok out) :
    out.re < 2 ^ l.width ∧ out.im < 2 ^ l.width := by
  cases he : laneExec mode l z.im with
  | error e => simp [pairExec, he, Except.map] at h
  | ok y =>
    simp only [pairExec, he, Except.map, Except.ok.injEq] at h
    cases h
    exact ⟨Nat.mod_lt _ (by positivity), lane_width mode l z.im y he⟩

/-- The complete real bit-field survives without an arithmetic reinterpretation. -/
theorem pair_real_unchanged (mode : Mode) (l : Lane) (z out : ComplexWord)
    (hz : z.re < 2 ^ l.width) (h : pairExec mode l z = .ok out) :
    out.re = z.re := by
  cases he : laneExec mode l z.im with
  | error e => simp [pairExec, he, Except.map] at h
  | ok y =>
    simp only [pairExec, he, Except.map, Except.ok.injEq] at h
    cases h
    exact Nat.mod_eq_of_lt hz

/-- Exact fixed-point numerical result in integer units of the unchanged binary
point. Scaling both sides by `2^(-bp)` gives the corresponding represented value. -/
theorem pair_fixed_decoded (l : Lane) (z : ComplexWord) (hw : 0 < l.width) :
    (pairExec .fixed l z).map (fun y => signedInput l.width y.im) =
      signedSpec l.overflow l.width (signedInput l.width z.im) := by
  have hp : (pairExec .fixed l z).map (fun y => signedInput l.width y.im) =
      (laneExec .fixed l z.im).map (signedInput l.width) := by
    cases he : laneExec .fixed l z.im <;> simp [pairExec, he, Except.map]
  rw [hp]
  exact fixed_decoded l z.im hw

/-- Apart from the single most-negative signed value, conjugation is exact for
all overflow modes. It changes no fractional bits and performs no rounding. -/
theorem pair_fixed_exact (l : Lane) (z : ComplexWord) (hw : 0 < l.width)
    (hmin : signedInput l.width z.im ≠ -(2 : Int) ^ (l.width - 1)) :
    (pairExec .fixed l z).map (fun y => signedInput l.width y.im) =
      .ok (-signedInput l.width z.im) := by
  rw [pair_fixed_decoded l z hw]
  cases l.overflow <;> simp [signedSpec, hmin]

/-- Exact error from ideal imaginary negation: zero ordinarily, minus a complete
word modulus for minimum-input wrap, minus one LSB for minimum-input saturation,
and an explicit arithmetic failure in Flag-as-error mode. -/
theorem pair_fixed_residual (l : Lane) (z : ComplexWord) (hw : 0 < l.width) :
    (pairExec .fixed l z).map
      (fun y => signedInput l.width y.im + signedInput l.width z.im) =
      residualSpec l.overflow l.width (signedInput l.width z.im) := by
  have hp : (pairExec .fixed l z).map
      (fun y => signedInput l.width y.im + signedInput l.width z.im) =
      (laneExec .fixed l z.im).map
        (fun y => signedInput l.width y + signedInput l.width z.im) := by
    cases he : laneExec .fixed l z.im <;> simp [pairExec, he, Except.map]
  rw [hp]
  exact fixed_residual l z.im hw

/-- The error outcome is a model diagnostic, not an added physical output port. -/
theorem pair_fixed_error_iff (l : Lane) (z : ComplexWord) (hw : 0 < l.width) :
    pairExec .fixed l z = .error .overflow ↔
      l.overflow = .flagError ∧
        signedInput l.width z.im = -(2 : Int) ^ (l.width - 1) := by
  have hp : pairExec .fixed l z = .error .overflow ↔
      laneExec .fixed l z.im = .error .overflow := by
    cases he : laneExec .fixed l z.im <;> simp [pairExec, he, Except.map]
  exact hp.trans (fixed_error_iff l z.im hw)

/-- Every positive width and every fixed-point overflow policy has a productive
zero-imaginary input, with arbitrary real bits. -/
theorem pair_fixed_zero (l : Lane) (re : Nat) (hw : 0 < l.width) :
    pairExec .fixed l ⟨re, 0⟩ = .ok ⟨re % 2 ^ l.width, 0⟩ := by
  simp [pairExec, fixed_zero l hw, Except.map]

/-- Floating positive zero becomes negative zero at every positive word width. -/
theorem pair_floating_zero (l : Lane) (re : Nat) (hw : 0 < l.width) :
    pairExec .floating l ⟨re, 0⟩ =
      .ok ⟨re % 2 ^ l.width, 2 ^ (l.width - 1)⟩ := by
  simp [pairExec, floating_zero l hw, Except.map]

/-- Every valid scalar configuration admits a successful input. -/
theorem pair_productive (mode : Mode) (l : Lane) (re : Nat) (hw : 0 < l.width) :
    ∃ out, pairExec mode l ⟨re, 0⟩ = .ok out ∧
      out.re < 2 ^ l.width ∧ out.im < 2 ^ l.width := by
  cases mode with
  | fixed =>
    refine ⟨⟨re % 2 ^ l.width, 0⟩, pair_fixed_zero l re hw, ?_⟩
    exact pair_width .fixed l ⟨re, 0⟩ _ (pair_fixed_zero l re hw)
  | floating =>
    refine ⟨⟨re % 2 ^ l.width, 2 ^ (l.width - 1)⟩,
      pair_floating_zero l re hw, ?_⟩
    exact pair_width .floating l ⟨re, 0⟩ _ (pair_floating_zero l re hw)

/-- Floating conjugation is total in the represented sign-field model. -/
theorem pair_floating_formula (l : Lane) (z : ComplexWord) :
    pairExec .floating l z =
      .ok ⟨z.re % 2 ^ l.width, floatExec l.width z.im⟩ := rfl

/-- The exponent/fraction payload is unchanged for all encodings, including
signed zeros, subnormal encodings, infinities and NaN payloads. -/
theorem pair_floating_payload (l : Lane) (z out : ComplexWord)
    (hw : 0 < l.width) (h : pairExec .floating l z = .ok out) :
    out.im % 2 ^ (l.width - 1) = z.im % 2 ^ (l.width - 1) := by
  simp only [pair_floating_formula, Except.ok.injEq] at h
  cases h
  exact float_payload_preserved l.width z.im hw

/-- Exactly the imaginary sign bit changes, independently of the real sign. -/
theorem pair_floating_sign (l : Lane) (z out : ComplexWord)
    (hw : 0 < l.width) (h : pairExec .floating l z = .ok out) :
    (out.im < 2 ^ (l.width - 1)) ↔ 2 ^ (l.width - 1) ≤ z.im % 2 ^ l.width := by
  simp only [pair_floating_formula, Except.ok.injEq] at h
  cases h
  exact float_sign_changes l.width z.im hw

/-- Two floating conjugations restore both component bit-fields. -/
theorem pair_floating_involution (l : Lane) (z : ComplexWord) (hw : 0 < l.width) :
    (pairExec .floating l z).bind (pairExec .floating l) =
      .ok ⟨z.re % 2 ^ l.width, z.im % 2 ^ l.width⟩ := by
  simp [pairExec, laneExec, Except.map, Except.bind,
    float_involution l.width z.im hw]

/-- Binary-point metadata has no effect on same-scale negation's raw bits. -/
theorem pair_binary_point_irrelevant (mode : Mode) (l : Lane)
    (z : ComplexWord) (bp : Int) :
    pairExec mode {l with bp := bp} z = pairExec mode l z := by
  simp only [pairExec, lane_binary_point_irrelevant]

/-- Floating sign negation cannot overflow; the source forwards this setting
but it does not alter the represented scalar operation. -/
theorem pair_float_overflow_irrelevant (l : Lane) (z : ComplexWord) (o : Overflow) :
    pairExec .floating {l with overflow := o} z = pairExec .floating l z := rfl

/-- Boundary witnesses separate Wrap, Saturate, and Flag-as-error. -/
theorem minimum_wrap_witness :
    pairExec .fixed ⟨4, 3, .wrap⟩ ⟨5, 8⟩ = .ok ⟨5, 8⟩ := by decide

theorem minimum_saturate_witness :
    pairExec .fixed ⟨4, 3, .saturate⟩ ⟨5, 8⟩ = .ok ⟨5, 7⟩ := by decide

/-- Saturating conjugation is not an involution at the signed minimum. The
second application negates the saturated maximum, so it cannot recover 1000. -/
theorem saturating_noninvolution_witness :
    (pairExec .fixed ⟨4, 3, .saturate⟩ ⟨5, 8⟩).bind
      (pairExec .fixed ⟨4, 3, .saturate⟩) = .ok ⟨5, 9⟩ ∧
    (pairExec .fixed ⟨4, 3, .saturate⟩ ⟨5, 8⟩).bind
      (pairExec .fixed ⟨4, 3, .saturate⟩) ≠ .ok ⟨5, 8⟩ := by decide

theorem minimum_error_witness :
    pairExec .fixed ⟨4, 3, .flagError⟩ ⟨5, 8⟩ = .error .overflow := by decide

/-- A negative binary point is retained rather than coerced to a natural number. -/
theorem negative_binary_point_witness :
    pairExec .fixed ⟨4, -2, .flagError⟩ ⟨5, 13⟩ = .ok ⟨5, 3⟩ := by decide

theorem floating_signed_zero_witness :
    pairExec .floating ⟨32, 0, .wrap⟩ ⟨1065353216, 0⟩ =
      .ok ⟨1065353216, 2147483648⟩ ∧
    pairExec .floating ⟨32, 0, .wrap⟩ ⟨1065353216, 2147483648⟩ =
      .ok ⟨1065353216, 0⟩ := by decide

theorem floating_infinity_witness :
    pairExec .floating ⟨32, 0, .wrap⟩ ⟨1065353216, 2139095040⟩ =
      .ok ⟨1065353216, 4286578688⟩ := by decide

theorem floating_nan_payload_witness :
    pairExec .floating ⟨32, 0, .flagError⟩ ⟨1065353216, 2143289345⟩ =
      .ok ⟨1065353216, 4290772993⟩ := by decide

end CasperLean.ComplexConjFull
