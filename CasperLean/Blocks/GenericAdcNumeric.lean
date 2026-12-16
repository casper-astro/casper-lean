import Std

/- Exact arithmetic for the resolved generic ADC simulation primitives.
   The initializer does not set Gateway quantization or overflow. These policies
   are explicit model parameters; their association with vendor settings remains
   an external correspondence boundary. No binary floating-point claim is made. -/
namespace Casper.Blocks.GenericAdc.Numeric

structure Fraction where
  numerator : Int
  denominator : Nat
  positive : 0 < denominator

inductive Rounding where
  | floor | towardZero | ceiling | nearestAway | nearestEven | nearestUp
  deriving DecidableEq

inductive Overflow where
  | saturate | wrap | flag
  deriving DecidableEq

def halfRange (lowBits : Nat) : Nat := 2 ^ lowBits

def maximumCode (lowBits : Nat) : Int := 2 * (halfRange lowBits : Int) - 1

def gainNumerator (lowBits : Nat) (x : Fraction) : Int :=
  maximumCode lowBits * x.numerator

def biasedNumerator (lowBits : Nat) (x : Fraction) : Int :=
  gainNumerator lowBits x + maximumCode lowBits * (x.denominator : Int)

def scaledDenominator (x : Fraction) : Int := 2 * (x.denominator : Int)

def affineNumerator (lowBits : Nat) (x : Fraction) : Int :=
  maximumCode lowBits * (x.numerator + (x.denominator : Int))

theorem gain_bias_contract (lowBits : Nat) (x : Fraction) :
    biasedNumerator lowBits x = affineNumerator lowBits x := by
  simp [biasedNumerator, gainNumerator, affineNumerator, Int.mul_add]

theorem scaled_denominator_positive (x : Fraction) :
    0 < scaledDenominator x := by
  have h := x.positive
  unfold scaledDenominator
  omega

def roundQuotient (mode : Rounding) (n d : Int) : Int :=
  let q := n / d
  let r := n % d
  match mode with
  | .floor => q
  | .towardZero => if n < 0 && r != 0 then q + 1 else q
  | .ceiling => if r = 0 then q else q + 1
  | .nearestAway =>
    if 2 * r < d then q else if d < 2 * r then q + 1
    else if n < 0 then q else q + 1
  | .nearestEven =>
    if 2 * r < d then q else if d < 2 * r then q + 1
    else if q % 2 = 0 then q else q + 1
  | .nearestUp => if 2 * r < d then q else q + 1

/- The public numerical specification is an explicit piecewise integer equation.
   It does not call the executable gain, bias, or roundQuotient functions. -/
def roundedSpec (mode : Rounding) (n d : Int) : Int :=
  match mode with
  | .floor => n / d
  | .towardZero => if n < 0 ∧ n % d ≠ 0 then n / d + 1 else n / d
  | .ceiling => if n % d = 0 then n / d else n / d + 1
  | .nearestAway =>
    if 2 * (n % d) < d then n / d else if d < 2 * (n % d) then n / d + 1
    else if n < 0 then n / d else n / d + 1
  | .nearestEven =>
    if 2 * (n % d) < d then n / d else if d < 2 * (n % d) then n / d + 1
    else if (n / d) % 2 = 0 then n / d else n / d + 1
  | .nearestUp => if 2 * (n % d) < d then n / d else n / d + 1

theorem rounding_contract (mode : Rounding) (n d : Int) :
    roundQuotient mode n d = roundedSpec mode n d := by
  cases mode <;> simp [roundQuotient, roundedSpec]

/-- Every supported rounding policy changes a fraction by less than one step. -/
theorem quantization_error_bound (mode : Rounding) (n d : Int) (hd : 0 < d) :
    -d < d * roundQuotient mode n d - n ∧
      d * roundQuotient mode n d - n < d := by
  have hr0 := Int.emod_nonneg n (by omega : d ≠ 0)
  have hrd := Int.emod_lt_of_pos n hd
  have he := Int.emod_def n d
  cases mode <;> dsimp only [roundQuotient]
  all_goals try split
  all_goals try split
  all_goals try split
  all_goals simp_all [Int.mul_add]
  all_goals omega

/-- Nearest policies have at most half a step of error, including tie cases. -/
theorem nearest_quantization_error_bound (mode : Rounding) (n d : Int) (hd : 0 < d)
    (hm : mode = .nearestAway ∨ mode = .nearestEven ∨ mode = .nearestUp) :
    -d ≤ 2 * (d * roundQuotient mode n d - n) ∧
      2 * (d * roundQuotient mode n d - n) ≤ d := by
  have hr0 := Int.emod_nonneg n (by omega : d ≠ 0)
  have hrd := Int.emod_lt_of_pos n hd
  have he := Int.emod_def n d
  rcases hm with hm | hm | hm <;> subst mode <;> dsimp only [roundQuotient]
  all_goals try split
  all_goals try split
  all_goals try split
  all_goals simp_all [Int.mul_add]
  all_goals omega

def boundCode (mode : Overflow) (maximum q : Int) : Option Int :=
  match mode with
  | .saturate => some (if q < 0 then 0 else if maximum < q then maximum else q)
  | .wrap => some (q % (maximum + 1))
  | .flag => if q < 0 ∨ maximum < q then none else some q

def boundedSpec (mode : Overflow) (maximum q : Int) : Option Int :=
  match mode with
  | .saturate => some (min maximum (max 0 q))
  | .wrap => some (q % (maximum + 1))
  | .flag => if 0 ≤ q ∧ q ≤ maximum then some q else none

theorem overflow_contract (mode : Overflow) (maximum q : Int)
    (hmaximum : 0 ≤ maximum) :
    boundCode mode maximum q = boundedSpec mode maximum q := by
  cases mode with
  | saturate =>
    simp only [boundCode, boundedSpec]
    by_cases h : q < 0
    · simp [h, Int.max_eq_left (by omega : q ≤ 0), Int.min_eq_right hmaximum]
    · by_cases hq : maximum < q
      · simp [h, hq, Int.max_eq_right (by omega : 0 ≤ q), Int.min_eq_left (by omega : maximum ≤ q)]
      · simp [h, hq, Int.max_eq_right (by omega : 0 ≤ q), Int.min_eq_right (by omega : q ≤ maximum)]
  | wrap => rfl
  | flag =>
    simp only [boundCode, boundedSpec]
    by_cases h : 0 ≤ q ∧ q ≤ maximum
    · simp [h, show ¬(q < 0 ∨ maximum < q) by omega]
    · simp [h, show q < 0 ∨ maximum < q by omega]

def gateway (lowBits : Nat) (rounding : Rounding) (overflow : Overflow)
    (x : Fraction) : Option Int :=
  boundCode overflow (maximumCode lowBits)
    (roundQuotient rounding (biasedNumerator lowBits x) (scaledDenominator x))

def gatewaySpec (lowBits : Nat) (rounding : Rounding) (overflow : Overflow)
    (x : Fraction) : Option Int :=
  boundedSpec overflow (2 * (halfRange lowBits : Int) - 1)
    (roundedSpec rounding
      ((2 * (halfRange lowBits : Int) - 1) * (x.numerator + (x.denominator : Int)))
      (2 * (x.denominator : Int)))

theorem half_range_positive (lowBits : Nat) : 0 < halfRange lowBits := by
  exact Nat.pow_pos (by decide)

theorem maximum_code_nonnegative (lowBits : Nat) : 0 ≤ maximumCode lowBits := by
  have h := half_range_positive lowBits
  unfold maximumCode
  omega

theorem gateway_contract (lowBits : Nat) (rounding : Rounding) (overflow : Overflow)
    (x : Fraction) : gateway lowBits rounding overflow x =
      gatewaySpec lowBits rounding overflow x := by
  unfold gateway
  rw [gain_bias_contract, rounding_contract,
    overflow_contract overflow _ _ (maximum_code_nonnegative lowBits)]
  rfl

/- A lower slice is represented by its bounded unsigned value. For a code in
   [0, 2*h), removing its MSB is the following single subtraction. -/
def lowerSlice (h u : Int) : Int := if u < h then u else u - h

def invertedSign (h u : Int) : Int := if u < h then 1 else 0

def concatenate (h sign low : Int) : Int := sign * h + low

def reinterpretSigned (h word : Int) : Int :=
  if word < h then word else word - 2 * h

def offsetToSigned (h u : Int) : Int :=
  reinterpretSigned h (concatenate h (invertedSign h u) (lowerSlice h u))

theorem lower_slice_range (h u : Int) (hh : 0 < h) (hu : 0 ≤ u) (hut : u < 2 * h) :
    0 ≤ lowerSlice h u ∧ lowerSlice h u < h := by
  unfold lowerSlice
  split <;> omega

theorem lower_slice_is_remainder (h u : Int) (hu : 0 ≤ u) (hut : u < 2 * h) :
    lowerSlice h u = u % h := by
  by_cases hlo : u < h
  · simp [lowerSlice, hlo, Int.emod_eq_of_lt hu hlo]
  · simp only [lowerSlice, if_neg hlo]
    rw [← Int.sub_emod_right u h]
    exact (Int.emod_eq_of_lt (by omega : 0 ≤ u - h) (by omega : u - h < h)).symm

theorem concatenated_width (h u : Int) (hh : 0 < h) (hu : 0 ≤ u) (hut : u < 2 * h) :
    0 ≤ concatenate h (invertedSign h u) (lowerSlice h u) ∧
      concatenate h (invertedSign h u) (lowerSlice h u) < 2 * h := by
  by_cases hlo : u < h <;>
    simp [concatenate, invertedSign, lowerSlice, hlo] <;> omega

theorem sign_flip_contract (h u : Int) (hh : 0 < h) (hu : 0 ≤ u) (hut : u < 2 * h) :
    offsetToSigned h u = u - h := by
  unfold offsetToSigned reinterpretSigned concatenate invertedSign lowerSlice
  by_cases hlt : u < h
  · simp only [if_pos hlt, Int.one_mul]
    rw [if_neg (by omega : ¬h + u < h)]
    omega
  · simp only [if_neg hlt, Int.zero_mul, Int.zero_add]
    rw [if_pos (by omega : u - h < h)]

theorem signed_output_range (h u : Int) (hh : 0 < h) (hu : 0 ≤ u) (hut : u < 2 * h) :
    -h ≤ offsetToSigned h u ∧ offsetToSigned h u < h := by
  rw [sign_flip_contract h u hh hu hut]
  omega

def output (lowBits : Nat) (rounding : Rounding) (overflow : Overflow)
    (x : Fraction) : Option Int :=
  (gateway lowBits rounding overflow x).map (offsetToSigned (halfRange lowBits))

def outputSpec (lowBits : Nat) (rounding : Rounding) (overflow : Overflow)
    (x : Fraction) : Option Int :=
  (gatewaySpec lowBits rounding overflow x).map (fun u => u - (halfRange lowBits : Int))

theorem bounded_code_range (lowBits : Nat) (overflow : Overflow)
    (q u : Int) (h : boundCode overflow (maximumCode lowBits) q = some u) :
    0 ≤ u ∧ u < 2 * (halfRange lowBits : Int) := by
  have hm := maximum_code_nonnegative lowBits
  cases overflow with
  | saturate =>
    simp only [boundCode, Option.some.injEq] at h
    split at h
    · subst u; unfold maximumCode at hm; omega
    · split at h <;> subst u <;> unfold maximumCode at * <;> omega
  | wrap =>
    simp only [boundCode, Option.some.injEq] at h
    subst u
    have hpos : 0 < maximumCode lowBits + 1 := by omega
    have hlo := Int.emod_nonneg q (by omega : maximumCode lowBits + 1 ≠ 0)
    have hhi := Int.emod_lt_of_pos q hpos
    unfold maximumCode at hlo hhi ⊢
    omega
  | flag =>
    simp only [boundCode] at h
    split at h
    · contradiction
    · simp only [Option.some.injEq] at h
      subst u
      unfold maximumCode at *
      omega

theorem gateway_code_range (lowBits : Nat) (rounding : Rounding) (overflow : Overflow)
    (x : Fraction) (u : Int) (h : gateway lowBits rounding overflow x = some u) :
    0 ≤ u ∧ u < 2 * (halfRange lowBits : Int) := by
  exact bounded_code_range lowBits overflow _ u h

theorem numerical_contract (lowBits : Nat) (rounding : Rounding) (overflow : Overflow)
    (x : Fraction) : output lowBits rounding overflow x =
      outputSpec lowBits rounding overflow x := by
  unfold output outputSpec
  rw [← gateway_contract]
  cases h : gateway lowBits rounding overflow x with
  | none => rfl
  | some u =>
    simp only [Option.map_some]
    have hu := gateway_code_range lowBits rounding overflow x u h
    have hp := half_range_positive lowBits
    rw [sign_flip_contract _ u (by omega) hu.1 hu.2]

/- The source's delay is AFTER gain and bias. Runtime fill values therefore
   inhabit the scaled fraction domain directly, not the analog input domain. -/
def affine (lowBits : Nat) (x : Fraction) : Fraction :=
  ⟨biasedNumerator lowBits x, 2 * x.denominator, by have h := x.positive; omega⟩

def scaledGateway (lowBits : Nat) (rounding : Rounding) (overflow : Overflow)
    (x : Fraction) : Option Int :=
  boundCode overflow (maximumCode lowBits)
    (roundQuotient rounding x.numerator (x.denominator : Int))

def scaledOutput (lowBits : Nat) (rounding : Rounding) (overflow : Overflow)
    (x : Fraction) : Option Int :=
  (scaledGateway lowBits rounding overflow x).map (offsetToSigned (halfRange lowBits))

def scaledOutputSpec (lowBits : Nat) (rounding : Rounding) (overflow : Overflow)
    (x : Fraction) : Option Int :=
  (boundedSpec overflow (maximumCode lowBits)
    (roundedSpec rounding x.numerator (x.denominator : Int))).map
    (fun u => u - (halfRange lowBits : Int))

theorem scaled_numerical_contract (lowBits : Nat) (rounding : Rounding) (overflow : Overflow)
    (x : Fraction) : scaledOutput lowBits rounding overflow x =
      scaledOutputSpec lowBits rounding overflow x := by
  unfold scaledOutput scaledOutputSpec
  rw [← overflow_contract overflow _ _ (maximum_code_nonnegative lowBits),
    ← rounding_contract]
  change (scaledGateway lowBits rounding overflow x).map _ =
    (scaledGateway lowBits rounding overflow x).map _
  cases h : scaledGateway lowBits rounding overflow x with
  | none => rfl
  | some u =>
    simp only [Option.map_some]
    have hu := bounded_code_range lowBits overflow _ u h
    have hp := half_range_positive lowBits
    rw [sign_flip_contract _ u (by omega) hu.1 hu.2]

theorem scaled_output_range (lowBits : Nat) (rounding : Rounding) (overflow : Overflow)
    (x : Fraction) (z : Int) (h : scaledOutput lowBits rounding overflow x = some z) :
    -(halfRange lowBits : Int) ≤ z ∧ z < (halfRange lowBits : Int) := by
  unfold scaledOutput at h
  cases hg : scaledGateway lowBits rounding overflow x with
  | none => simp [hg] at h
  | some u =>
    simp only [hg, Option.map_some, Option.some.injEq] at h
    rw [← h]
    have hu := bounded_code_range lowBits overflow _ u hg
    have hp := half_range_positive lowBits
    exact signed_output_range _ u (by omega) hu.1 hu.2

theorem scaled_output_total (lowBits : Nat) (rounding : Rounding) (overflow : Overflow)
    (x : Fraction) (h : overflow ≠ .flag) :
    ∃ z, scaledOutput lowBits rounding overflow x = some z := by
  cases overflow with
  | saturate =>
    simp only [scaledOutput, scaledGateway, boundCode, Option.map_some]
    exact ⟨_, rfl⟩
  | wrap =>
    simp only [scaledOutput, scaledGateway, boundCode, Option.map_some]
    exact ⟨_, rfl⟩
  | flag => exact False.elim (h rfl)

theorem gain_delay_conversion (lowBits : Nat) (rounding : Rounding) (overflow : Overflow)
    (x : Fraction) : scaledOutput lowBits rounding overflow (affine lowBits x) =
      output lowBits rounding overflow x := by
  simp [scaledOutput, scaledGateway, output, gateway, affine, scaledDenominator]

def scaledOutOfRange (lowBits : Nat) (x : Fraction) : Bool :=
  decide (x.numerator < 0 ∨ maximumCode lowBits * (x.denominator : Int) < x.numerator)

def outOfRange (lowBits : Nat) (x : Fraction) : Bool :=
  decide (biasedNumerator lowBits x < 0 ∨
    maximumCode lowBits * scaledDenominator x < biasedNumerator lowBits x)

theorem gain_delay_overrange (lowBits : Nat) (x : Fraction) :
    scaledOutOfRange lowBits (affine lowBits x) = outOfRange lowBits x := by
  simp [scaledOutOfRange, outOfRange, affine, scaledDenominator]
  rfl

theorem overrange_contract (lowBits : Nat) (x : Fraction) :
    outOfRange lowBits x = true ↔
      affineNumerator lowBits x < 0 ∨
      maximumCode lowBits * scaledDenominator x < affineNumerator lowBits x := by
  simp [outOfRange, gain_bias_contract]

theorem overrange_independent_of_quantization (lowBits : Nat) (x : Fraction)
    (a b : Rounding) (c d : Overflow) :
    (outOfRange lowBits x, output lowBits a c x).1 =
      (outOfRange lowBits x, output lowBits b d x).1 := by
  rfl

def fraction (n : Int) : Fraction := ⟨n, 1, by decide⟩

theorem negative_endpoint (lowBits : Nat) (rounding : Rounding) (overflow : Overflow) :
    output lowBits rounding overflow (fraction (-1)) =
      some (-(halfRange lowBits : Int)) := by
  have hr : roundedSpec rounding 0 2 = 0 := by
    cases rounding <;> decide
  have hm := maximum_code_nonnegative lowBits
  have hb : boundedSpec overflow (maximumCode lowBits) 0 = some 0 := by
    cases overflow <;> simp [boundedSpec, hm, Int.min_eq_right hm]
  have hg : gatewaySpec lowBits rounding overflow (fraction (-1)) = some 0 := by
    simpa [gatewaySpec, fraction, maximumCode, hr] using hb
  rw [numerical_contract]
  simp [outputSpec, hg]

theorem eight_bit_negative_endpoint : output 7 .nearestAway .saturate (fraction (-1)) = some (-128) := by
  decide

theorem eight_bit_positive_endpoint : output 7 .nearestAway .saturate (fraction 1) = some 127 := by
  decide

theorem eight_bit_zero_rounding_distinction :
    output 7 .floor .saturate (fraction 0) = some (-1) ∧
    output 7 .nearestAway .saturate (fraction 0) = some 0 := by
  decide

theorem eight_bit_overflow_distinction :
    output 7 .nearestAway .saturate (fraction 2) = some 127 ∧
    output 7 .nearestAway .wrap (fraction 2) = some (-1) ∧
    output 7 .nearestAway .flag (fraction 2) = none ∧
    outOfRange 7 (fraction 2) = true := by
  decide

theorem strict_endpoints_not_overrange :
    outOfRange 7 (fraction (-1)) = false ∧ outOfRange 7 (fraction 1) = false := by
  decide

end Casper.Blocks.GenericAdc.Numeric
