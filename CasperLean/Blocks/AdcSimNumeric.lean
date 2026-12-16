import CasperLean.Blocks.XpsAdcOf1

/-!
Exact resolved arithmetic for the fixed `adc_sim` at 399af2db. The affine
stage is the RAW signal retained by the downsampler and read by the overflow
child. A distinct quantizer clips and rounds the data-output branch. The
resolved model preserves NaN, models both IEEE predecessor rails and native
integer rails, and proves the unsigned fixed-point ADC intermediate. The
family-owned AdcSimFixedPoint module proves the source-visible guard and
optional cast-back preserve that integer code for legal lane samples. Vendor
floating roundoff and MATLAB object representation remain external
correspondence boundaries; no lane-projection identity is assumed.
-/
namespace Casper.Blocks.AdcSim.Numeric

abbrev Number := CasperLean.XpsAdcOf1.Number

/-- Every signed width has a positive finite exact scale. This is an exact
integer-exponent adapter, not a claim about MATLAB floating-point overflow. -/
def scale (width : Int) : Rat := (2 : Rat) ^ (width - 1)

theorem scale_positive (width : Int) : 0 < scale width := by
  exact Rat.zpow_pos (by decide)

theorem scale_nonzero (width : Int) : scale width ≠ 0 :=
  Rat.ne_of_gt (scale_positive width)

/-- Resolved finite-constant Gain, including all nonfinite signal classes.
The zero and negative cases make the primitive semantics explicit; the source
adapter below proves its own factor is strictly positive. -/
def gain (factor : Rat) : Number → Number
  | .finite value => .finite (factor * value)
  | .negInf => if 0 < factor then .negInf else if factor < 0 then .posInf else .nan
  | .posInf => if 0 < factor then .posInf else if factor < 0 then .negInf else .nan
  | .nan => .nan

/-- Resolved finite-constant Bias. Finite values use exact rational addition;
adding a finite value does not change an infinite or unordered signal class. -/
def bias (offset : Rat) : Number → Number
  | .finite value => .finite (value + offset)
  | .negInf => .negInf
  | .posInf => .posInf
  | .nan => .nan

/-- Positive finite source constants after external expression/format resolution.
The same resolved constant drives both source primitives. -/
def resolvedAffineExec (factor : Rat) (input : Number) : Number :=
  bias factor (gain factor input)

def resolvedAffineSpec (factor : Rat) : Number → Number
  | .finite value => .finite (factor * (value + 1))
  | .negInf => .negInf
  | .posInf => .posInf
  | .nan => .nan

theorem resolved_affine_contract (factor : Rat) (positive : 0 < factor) (input : Number) :
    resolvedAffineExec factor input = resolvedAffineSpec factor input := by
  cases input with
  | finite value =>
      simp [resolvedAffineExec, resolvedAffineSpec, gain, bias, Rat.mul_add]
  | negInf => simp [resolvedAffineExec, resolvedAffineSpec, gain, bias, positive]
  | posInf => simp [resolvedAffineExec, resolvedAffineSpec, gain, bias, positive]
  | nan => rfl

/-- Executable composition in source order: Gain feeds Bias. -/
def affineExec (width : Int) (input : Number) : Number :=
  bias (scale width) (gain (scale width) input)

/-- Independent public affine formula. It calls neither primitive evaluator
nor the executable composition. Nonfinite input classes are stated explicitly. -/
def affineSpec (width : Int) : Number → Number
  | .finite value => .finite ((2 : Rat) ^ (width - 1) * (value + 1))
  | .negInf => .negInf
  | .posInf => .posInf
  | .nan => .nan

/-- The complete finite/nonfinite arithmetic refinement, for every signed width
and every represented input. No correctness or range hypothesis is assumed. -/
theorem affine_contract (width : Int) (input : Number) :
    affineExec width input = affineSpec width input := by
  cases input with
  | finite value =>
      simp [affineExec, affineSpec, gain, bias, scale, Rat.mul_add, Rat.mul_one]
  | negInf => simp [affineExec, affineSpec, gain, bias, scale_positive]
  | posInf => simp [affineExec, affineSpec, gain, bias, scale_positive]
  | nan => rfl

/-- Width resolution retains negative, zero and positive parameter classes. -/
theorem width_configuration_coverage (width : Int) :
    width < 0 ∨ width = 0 ∨ 0 < width := by
  omega

theorem affine_finite (width : Int) (input : Rat) :
    affineExec width (.finite input) = .finite (scale width * (input + 1)) := by
  rw [affine_contract]
  rfl

theorem affine_nonfinite (width : Int) :
    affineExec width .negInf = .negInf ∧
    affineExec width .posInf = .posInf ∧
    affineExec width .nan = .nan := by
  simp [affine_contract, affineSpec]

/-- Exact decoding exposes that the arithmetic model has no quantization loss. -/
def decodeFinite (width : Int) (value : Rat) : Rat := value / scale width - 1

theorem decode_affine (width : Int) (input : Rat) :
    decodeFinite width (scale width * (input + 1)) = input := by
  unfold decodeFinite
  rw [Rat.mul_comm (scale width) (input + 1), Rat.mul_div_cancel (scale_nonzero width)]
  exact Rat.add_sub_cancel

theorem affine_decoded (width : Int) (output : Rat) :
    affineExec width (.finite (decodeFinite width output)) = .finite output := by
  rw [affine_finite]
  unfold decodeFinite
  rw [Rat.sub_add_cancel, Rat.mul_comm (scale width) (output / scale width),
    Rat.div_mul_cancel (scale_nonzero width)]

/-- Every finite target value is attainable for each signed width. This is a
constructive witness for downstream in-range and overflowing operating cases. -/
theorem every_finite_value_attainable (width : Int) (output : Rat) :
    ∃ input : Number, affineExec width input = .finite output :=
  ⟨.finite (decodeFinite width output), affine_decoded width output⟩

theorem affine_injective (width : Int) (first second : Rat)
    (same : affineExec width (.finite first) = affineExec width (.finite second)) :
    first = second := by
  rw [affine_finite, affine_finite] at same
  have numeric : scale width * (first + 1) = scale width * (second + 1) :=
    CasperLean.XpsAdcOf1.Number.finite.inj same
  have decoded := congrArg (decodeFinite width) numeric
  simpa only [decode_affine] using decoded

/-- Strict ordering is preserved by the exact positive-gain adapter. -/
theorem affine_order (width : Int) (first second : Rat) :
    scale width * (first + 1) < scale width * (second + 1) ↔ first < second := by
  rw [Rat.mul_lt_mul_left (scale_positive width), Rat.add_lt_add_right]

theorem negative_endpoint (width : Int) :
    affineExec width (.finite (-1)) = .finite 0 := by
  rw [affine_finite]
  simp [Rat.neg_add_cancel]

theorem midpoint (width : Int) :
    affineExec width (.finite 0) = .finite (scale width) := by
  rw [affine_finite]
  simp [Rat.zero_add]

/-- A productive finite input exists for every signed width, without a legal
width range assumption. It maps the negative full-scale endpoint to zero. -/
theorem every_width_productive (width : Int) :
    ∃ input : Number, affineExec width input = .finite 0 :=
  ⟨.finite (-1), negative_endpoint width⟩

/-- Signed boundary cases distinguish the exact exponent adapter from truncating
the width to a natural number. -/
theorem signed_scale_witnesses :
    scale (-2) = 1 / 8 ∧ scale 0 = 1 / 2 ∧ scale 1 = 1 ∧ scale 8 = 128 := by
  decide +kernel

/-- `round` after nonnegative clipping and fixed-point `Nearest` both resolve
half ties toward positive infinity. Rational floor implements that exact rule. -/
def nearest (value : Rat) : Int := (value + 1 / 2).floor

/-- The source first clips floating lanes. The same numeric adapter describes
fixed-point Nearest/Saturate into the unsigned integer ADC intermediate. -/
def clamp (upper : Nat) (value : Rat) : Rat :=
  if value < 0 then 0 else if (upper : Rat) < value then upper else value

theorem clamp_bounds (upper : Nat) (value : Rat) :
    0 ≤ clamp upper value ∧ clamp upper value ≤ (upper : Rat) := by
  have hu : (0 : Rat) ≤ (upper : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le upper)
  unfold clamp
  split
  · exact ⟨Rat.le_refl, hu⟩
  · split
    · exact ⟨hu, Rat.le_refl⟩
    · constructor <;> grind

theorem nearest_integer_bounds (upper : Nat) (value : Rat) :
    0 ≤ nearest (clamp upper value) ∧ nearest (clamp upper value) ≤ (upper : Int) := by
  obtain ⟨lower, upperBound⟩ := clamp_bounds upper value
  have h0 : (0 : Rat) ≤ clamp upper value + 1 / 2 := by grind
  have h1 : clamp upper value + 1 / 2 < ((upper : Int) + 1 : Int) := by
    have cast : (((upper : Int) + 1 : Int) : Rat) = (upper : Rat) + 1 := by rw [Rat.intCast_add]; rfl
    rw [cast]
    grind
  have lo : (0 : Int) ≤ (clamp upper value + 1 / 2).floor := Rat.le_floor_iff.mpr (by simpa using h0)
  have hi : (clamp upper value + 1 / 2).floor < (upper : Int) + 1 := Rat.floor_lt_iff.mpr h1
  exact ⟨lo, by unfold nearest; omega⟩

/-- Exact signed code rails before any vendor representation conversion. -/
def adcRail (width : Nat) : Nat := 2 ^ width - 1

/-- Largest integer representable below 2^width at binary precision p.
For width ≤ p this is 2^width−1; wider floating lanes have a coarser top rail. -/
def predecessorRail (width precision : Nat) : Nat :=
  2 ^ width - 2 ^ (width - min width precision)

/-- The finite maximum of a binary floating type, represented exactly. -/
def finiteRail (precision exponent : Nat) : Nat :=
  (2 ^ precision - 1) * 2 ^ (exponent - precision)

inductive LaneFormat where
  | single
  | double
  | nativeInteger (maximum : Nat)
  | fixedPointIntermediate
  deriving DecidableEq

/-- Native integer maxima have already been resolved from the lane's class.
For fixed-point this is the exact ADC intermediate, before optional cast-back. -/
def upperRail (width : Nat) : LaneFormat → Nat
  | .single => min (predecessorRail width 24) (finiteRail 24 128)
  | .double => min (predecessorRail width 53) (finiteRail 53 1024)
  | .nativeInteger maximum => min (adcRail width) maximum
  | .fixedPointIntermediate => adcRail width

/-- Execute the clipping/rounding core with a resolved integral upper rail.
NaN survives MATLAB comparisons and round; infinities clip at the rails. -/
def quantizeAt (upper : Nat) : Number → Number
  | .finite value => .finite (nearest (clamp upper value))
  | .negInf => .finite 0
  | .posInf => .finite upper
  | .nan => .nan

def quantize (width : Int) (format : LaneFormat) : Number → Number :=
  quantizeAt (upperRail width.toNat format)

/-- The strong integer-code contract holds for every non-NaN resolved input,
including infinities, every code width and every represented lane-format rail. -/
theorem quantized_integer_sample (width : Int) (format : LaneFormat) (raw : Number)
    (ordered : raw ≠ .nan) :
    ∃ code : Int, 0 ≤ code ∧ code ≤ (upperRail width.toNat format : Int) ∧
      quantize width format raw = .finite code := by
  cases raw with
  | finite value =>
      obtain ⟨lo, hi⟩ := nearest_integer_bounds (upperRail width.toNat format) value
      exact ⟨_, lo, hi, rfl⟩
  | negInf => exact ⟨0, by omega, by omega, rfl⟩
  | posInf => exact ⟨_, by omega, by omega, rfl⟩
  | nan => exact False.elim (ordered rfl)

theorem quantized_finite_sample (width : Int) (format : LaneFormat) (raw : Rat) :
    ∃ code : Int, 0 ≤ code ∧ code ≤ (upperRail width.toNat format : Int) ∧
      quantize width format (.finite raw) = .finite code :=
  quantized_integer_sample width format (.finite raw) (by intro h; cases h)

theorem quantizer_nan (width : Int) (format : LaneFormat) :
    quantize width format .nan = .nan := rfl

/-- All low-width float rails coincide with the exact ADC rail. -/
theorem predecessor_exact (width precision : Nat) (fits : width ≤ precision) :
    predecessorRail width precision = adcRail width := by
  simp [predecessorRail, adcRail, Nat.min_eq_left fits]

theorem upperRail_le_adcRail (width : Nat) (format : LaneFormat) :
    upperRail width format ≤ adcRail width := by
  have step (p : Nat) : 1 ≤ 2 ^ (width - min width p) := by
    have positive : 0 < 2 ^ (width - min width p) := Nat.pow_pos (by decide)
    omega
  cases format with
  | single =>
      apply Nat.le_trans (Nat.min_le_left _ _)
      have h := step 24
      unfold predecessorRail adcRail
      omega
  | double =>
      apply Nat.le_trans (Nat.min_le_left _ _)
      have h := step 53
      unfold predecessorRail adcRail
      omega
  | nativeInteger maximum => exact Nat.min_le_left _ _
  | fixedPointIntermediate => exact Nat.le_refl _

theorem code_in_adc_range (width : Int) (format : LaneFormat) (raw : Number)
    (ordered : raw ≠ .nan) :
    ∃ code : Int, 0 ≤ code ∧ code ≤ (adcRail width.toNat : Int) ∧
      quantize width format raw = .finite code := by
  obtain ⟨code, lo, hi, result⟩ := quantized_integer_sample width format raw ordered
  have rail := upperRail_le_adcRail width.toNat format
  exact ⟨code, lo, by omega, result⟩

/-- The native integer clamp is narrower when the lane class cannot hold the
full ADC range. This is intentionally not asserted to equal the ADC rail. -/
theorem native_rail (width maximum : Nat) :
    upperRail width (.nativeInteger maximum) = min (2 ^ width - 1) maximum := rfl

theorem fixed_point_intermediate (width : Int) (raw : Rat) :
    ∃ code : Int, 0 ≤ code ∧ code ≤ ((2 ^ width.toNat - 1 : Nat) : Int) ∧
      quantize width .fixedPointIntermediate (.finite raw) = .finite code :=
  quantized_finite_sample width .fixedPointIntermediate raw

/-- Source data-output composition after raw sampling. It never feeds back
into the raw signal used by the overflow detector. -/
def codeExec (width : Int) (format : LaneFormat) (input : Number) : Number :=
  quantize width format (affineExec width input)

def codeSpec (width : Int) (format : LaneFormat) (input : Number) : Number :=
  quantize width format (affineSpec width input)

theorem code_contract (width : Int) (format : LaneFormat) (input : Number) :
    codeExec width format input = codeSpec width format input := by
  simp [codeExec, codeSpec, affine_contract]

theorem finite_adc_codes (width : Int) (format : LaneFormat) (input : Rat) :
    ∃ code : Int, 0 ≤ code ∧ code ≤ (upperRail width.toNat format : Int) ∧
      codeExec width format (.finite input) = .finite code := by
  unfold codeExec
  rw [affine_finite]
  exact quantized_finite_sample width format _

/-- Positive regression witnesses include rounding, lower/upper clipping and
width propagation. The raw overflow signal remains above-range at input 2. -/
theorem quantized_code_witnesses :
    codeExec 8 .double (.finite (1 / 256)) = .finite 129 ∧
    codeExec 8 .double (.finite 1) = .finite 255 ∧
    codeExec 8 .double (.finite 2) = .finite 255 ∧
    codeExec 8 .double (.finite (-2)) = .finite 0 ∧
    codeExec 10 .double (.finite 0) = .finite 512 ∧
    affineExec 8 (.finite 2) = .finite 384 := by
  decide +kernel

theorem float_rail_witnesses :
    upperRail 25 .single = 33554430 ∧
    upperRail 54 .double = 18014398509481982 ∧
    upperRail 8 (.nativeInteger 127) = 127 := by
  decide +kernel

end Casper.Blocks.AdcSim.Numeric
