import CasperLean.Blocks.Cmult4bitSlArithmetic
import Init.Data.Rat

/-!
Exact representation of arbitrary resolved binary fixed-point inputs.  Each
component may have its own width, signedness and integer binary point.  A common
power-of-two denominator reduces these values to the integer circuit; the
public contract below is stated independently over rational input values.

The chosen common grid is a mathematical representation.  It is deliberately
not a claim that the external System Generator engine chooses this exact
minimal or nonminimal physical output format.
-/

namespace Casper.Cmult4bitSl

structure FixedFormat where
  width : Nat
  signed : Bool
  binaryPoint : Int
  deriving DecidableEq

/-- A resolved finite input word.  Format legality imposed by a specific vendor
frontend remains separate; the mathematical decoder is total even at width 0. -/
structure FixedWord where
  format : FixedFormat
  bits : BitVec format.width

def decodeWord (x : FixedWord) : Int :=
  if x.format.signed then x.bits.toInt else (x.bits.toNat : Int)

theorem decode_signed (x : FixedWord) (h : x.format.signed = true) :
    decodeWord x = x.bits.toInt := by
  simp [decodeWord, h]

theorem decode_unsigned (x : FixedWord) (h : x.format.signed = false) :
    decodeWord x = (x.bits.toNat : Int) := by
  simp [decodeWord, h]

theorem signed_input_range (x : FixedWord)
    (hs : x.format.signed = true) (hw : 0 < x.format.width) :
    FitsSigned x.format.width (decodeWord x) := by
  rw [decode_signed x hs]
  exact ⟨hw, BitVec.le_toInt x.bits, BitVec.toInt_lt⟩

theorem unsigned_input_range (x : FixedWord)
    (hs : x.format.signed = false) (hw : 0 < x.format.width) :
    FitsUnsigned x.format.width (decodeWord x) := by
  rw [decode_unsigned x hs]
  refine ⟨hw, Int.natCast_nonneg _, ?_⟩
  have h : (x.bits.toNat : Int) < ((2 ^ x.format.width : Nat) : Int) :=
    Int.ofNat_lt.mpr (BitVec.toNat_lt_twoPow_of_le (x := x.bits) (Nat.le_refl _))
  simpa [Int.natCast_pow] using h

structure FixedPoint where
  coefficient : Int
  binaryPoint : Int
  deriving DecidableEq

def wordFixedPoint (x : FixedWord) : FixedPoint :=
  ⟨decodeWord x, x.format.binaryPoint⟩

/-- Integer binary points may be negative: negative points multiply the
numerator, while nonnegative points supply a denominator. -/
def fixedNumerator (x : FixedPoint) : Int :=
  x.coefficient * (2 : Int) ^ (-x.binaryPoint).toNat

def fixedDenominator (x : FixedPoint) : Nat := 2 ^ x.binaryPoint.toNat

def fixedValue (x : FixedPoint) : Rat := mkRat (fixedNumerator x) (fixedDenominator x)

theorem fixedDenominator_nonzero (x : FixedPoint) : fixedDenominator x ≠ 0 := by
  have h := nat_lt_two_pow x.binaryPoint.toNat
  unfold fixedDenominator
  omega

theorem nonnegative_binary_point_value (coefficient : Int) (point : Nat) :
    fixedValue ⟨coefficient, (point : Int)⟩ = mkRat coefficient (2 ^ point) := by
  simp [fixedValue, fixedNumerator, fixedDenominator]

theorem negative_binary_point_value (coefficient : Int) (point : Nat) :
    fixedValue ⟨coefficient, -(point : Int)⟩ =
      mkRat (coefficient * (2 : Int) ^ point) 1 := by
  simp [fixedValue, fixedNumerator, fixedDenominator]

structure FixedInput where
  a : FixedPoint
  b : FixedPoint
  c : FixedPoint
  d : FixedPoint
  deriving DecidableEq

def decodeInputs (a b c d : FixedWord) : FixedInput :=
  ⟨wordFixedPoint a, wordFixedPoint b, wordFixedPoint c, wordFixedPoint d⟩

/-- A common exact denominator; powers of two make every alignment integral.
No rounding, overflow, wrap or saturation is inserted. -/
def commonDenominator (x : FixedInput) : Nat :=
  fixedDenominator x.a * fixedDenominator x.b *
    fixedDenominator x.c * fixedDenominator x.d

def commonBinaryPoint (x : FixedInput) : Nat :=
  x.a.binaryPoint.toNat + x.b.binaryPoint.toNat +
    x.c.binaryPoint.toNat + x.d.binaryPoint.toNat

theorem common_denominator_is_power_two (x : FixedInput) :
    commonDenominator x = 2 ^ commonBinaryPoint x := by
  simp [commonDenominator, commonBinaryPoint, fixedDenominator, Nat.pow_add]

theorem commonDenominator_nonzero (x : FixedInput) : commonDenominator x ≠ 0 := by
  rw [common_denominator_is_power_two]
  have h := nat_lt_two_pow (commonBinaryPoint x)
  omega

/-- Rescaling is exact multiplication by other input denominators. -/
def alignedInput (x : FixedInput) : Input :=
  { a := fixedNumerator x.a *
      (fixedDenominator x.b * fixedDenominator x.c * fixedDenominator x.d : Nat)
    b := fixedNumerator x.b *
      (fixedDenominator x.a * fixedDenominator x.c * fixedDenominator x.d : Nat)
    c := fixedNumerator x.c *
      (fixedDenominator x.a * fixedDenominator x.b * fixedDenominator x.d : Nat)
    d := fixedNumerator x.d *
      (fixedDenominator x.a * fixedDenominator x.b * fixedDenominator x.c : Nat) }

theorem aligned_a_exact (x : FixedInput) :
    mkRat (alignedInput x).a (commonDenominator x) = fixedValue x.a := by
  have hz : fixedDenominator x.b * fixedDenominator x.c * fixedDenominator x.d ≠ 0 :=
    Nat.mul_ne_zero (Nat.mul_ne_zero (fixedDenominator_nonzero x.b)
      (fixedDenominator_nonzero x.c)) (fixedDenominator_nonzero x.d)
  simpa only [alignedInput, commonDenominator, fixedValue, Nat.mul_assoc] using
    (Rat.mkRat_mul_right (n := fixedNumerator x.a) (d := fixedDenominator x.a) hz)

theorem aligned_b_exact (x : FixedInput) :
    mkRat (alignedInput x).b (commonDenominator x) = fixedValue x.b := by
  have hz : fixedDenominator x.a * fixedDenominator x.c * fixedDenominator x.d ≠ 0 :=
    Nat.mul_ne_zero (Nat.mul_ne_zero (fixedDenominator_nonzero x.a)
      (fixedDenominator_nonzero x.c)) (fixedDenominator_nonzero x.d)
  have hd : commonDenominator x = fixedDenominator x.b *
      (fixedDenominator x.a * fixedDenominator x.c * fixedDenominator x.d) := by
    simp [commonDenominator, Nat.mul_assoc, Nat.mul_left_comm]
  rw [hd]
  exact Rat.mkRat_mul_right hz

theorem aligned_c_exact (x : FixedInput) :
    mkRat (alignedInput x).c (commonDenominator x) = fixedValue x.c := by
  have hz : fixedDenominator x.a * fixedDenominator x.b * fixedDenominator x.d ≠ 0 :=
    Nat.mul_ne_zero (Nat.mul_ne_zero (fixedDenominator_nonzero x.a)
      (fixedDenominator_nonzero x.b)) (fixedDenominator_nonzero x.d)
  have hd : commonDenominator x = fixedDenominator x.c *
      (fixedDenominator x.a * fixedDenominator x.b * fixedDenominator x.d) := by
    simp [commonDenominator, Nat.mul_assoc, Nat.mul_left_comm]
  rw [hd]
  exact Rat.mkRat_mul_right hz

theorem aligned_d_exact (x : FixedInput) :
    mkRat (alignedInput x).d (commonDenominator x) = fixedValue x.d := by
  have hz : fixedDenominator x.a * fixedDenominator x.b * fixedDenominator x.c ≠ 0 :=
    Nat.mul_ne_zero (Nat.mul_ne_zero (fixedDenominator_nonzero x.a)
      (fixedDenominator_nonzero x.b)) (fixedDenominator_nonzero x.c)
  have hd : commonDenominator x = fixedDenominator x.d *
      (fixedDenominator x.a * fixedDenominator x.b * fixedDenominator x.c) := by
    simp [commonDenominator, Nat.mul_assoc, Nat.mul_comm]
  rw [hd]
  exact Rat.mkRat_mul_right hz

theorem rational_same_denominator_add (a b : Int) (d : Nat) (hd : d ≠ 0) :
    mkRat a d + mkRat b d = mkRat (a + b) d := by
  rw [Rat.mkRat_add_mkRat a b hd hd, ← Int.add_mul]
  exact Rat.mkRat_mul_right hd

theorem rational_same_denominator_sub (a b : Int) (d : Nat) (hd : d ≠ 0) :
    mkRat a d - mkRat b d = mkRat (a - b) d := by
  rw [Rat.sub_eq_add_neg, Rat.neg_mkRat, rational_same_denominator_add a (-b) d hd]
  rfl

structure RationalOutput where
  real : Rat
  imag : Rat
  deriving DecidableEq

theorem rational_output_ext {x y : RationalOutput}
    (hr : x.real = y.real) (hi : x.imag = y.imag) : x = y := by
  cases x
  cases y
  cases hr
  cases hi
  rfl

/-- Independent numerical public contract, without alignedInput or children. -/
def fixedSpec (x : FixedInput) : RationalOutput :=
  { real := fixedValue x.a * fixedValue x.c - fixedValue x.b * fixedValue x.d
    imag := fixedValue x.a * fixedValue x.d + fixedValue x.b * fixedValue x.c }

def outputValue (denominator : Nat) (out : Output) : RationalOutput :=
  ⟨mkRat out.real denominator, mkRat out.imag denominator⟩

/-- Arithmetic execution of the four source multipliers and two AddSub children
on the exact aligned representation. -/
def fixedExecute (x : FixedInput) : RationalOutput :=
  outputValue (commonDenominator x * commonDenominator x)
    (combineChildren (multiplyChildren (alignedInput x)))

theorem aligned_real_exact (x : FixedInput) :
    mkRat (multiplySpec (alignedInput x)).real
      (commonDenominator x * commonDenominator x) = (fixedSpec x).real := by
  have hd := commonDenominator_nonzero x
  have hd2 := Nat.mul_ne_zero hd hd
  change mkRat ((alignedInput x).a * (alignedInput x).c -
      (alignedInput x).b * (alignedInput x).d)
      (commonDenominator x * commonDenominator x) = _
  rw [← rational_same_denominator_sub _ _ _ hd2]
  rw [← Rat.mkRat_mul_mkRat (alignedInput x).a (alignedInput x).c
      (commonDenominator x) (commonDenominator x),
    ← Rat.mkRat_mul_mkRat (alignedInput x).b (alignedInput x).d
      (commonDenominator x) (commonDenominator x)]
  rw [aligned_a_exact, aligned_b_exact, aligned_c_exact, aligned_d_exact]
  rfl

theorem aligned_imag_exact (x : FixedInput) :
    mkRat (multiplySpec (alignedInput x)).imag
      (commonDenominator x * commonDenominator x) = (fixedSpec x).imag := by
  have hd := commonDenominator_nonzero x
  have hd2 := Nat.mul_ne_zero hd hd
  change mkRat ((alignedInput x).a * (alignedInput x).d +
      (alignedInput x).b * (alignedInput x).c)
      (commonDenominator x * commonDenominator x) = _
  rw [← rational_same_denominator_add _ _ _ hd2]
  rw [← Rat.mkRat_mul_mkRat (alignedInput x).a (alignedInput x).d
      (commonDenominator x) (commonDenominator x),
    ← Rat.mkRat_mul_mkRat (alignedInput x).b (alignedInput x).c
      (commonDenominator x) (commonDenominator x)]
  rw [aligned_a_exact, aligned_b_exact, aligned_c_exact, aligned_d_exact]
  rfl

/-- Complete exact numerical refinement for every four integer binary points
and coefficients, hence for every decoded resolved signed/unsigned input word. -/
theorem fixed_point_contract (x : FixedInput) : fixedExecute x = fixedSpec x := by
  unfold fixedExecute
  rw [children_correct]
  apply rational_output_ext
  · exact aligned_real_exact x
  · exact aligned_imag_exact x

theorem decoded_words_contract (a b c d : FixedWord) :
    fixedExecute (decodeInputs a b c d) = fixedSpec (decodeInputs a b c d) := by
  exact fixed_point_contract _

theorem output_binary_point_exact (x : FixedInput) :
    commonDenominator x * commonDenominator x = 2 ^ (2 * commonBinaryPoint x) := by
  rw [common_denominator_is_power_two, ← Nat.pow_add]
  congr 1
  omega

/-- Every resolved four-word input has a constructive finite signed encoding
whose decoded value has exactly the independently specified rational result.
The encoding width is sufficient, without claiming vendor minimality. -/
theorem fixed_packed_output_exact (x : FixedInput) :
    outputValue (commonDenominator x * commonDenominator x)
      (unpackSignedOutput
        (packOutput (outputWidth (alignedInput x)) (multiplySpec (alignedInput x)))) =
      fixedSpec x := by
  rw [general_packed_output_exact]
  apply rational_output_ext
  · exact aligned_real_exact x
  · exact aligned_imag_exact x

theorem fixed_output_format (x : FixedInput) :
    0 < outputWidth (alignedInput x) ∧
    commonDenominator x * commonDenominator x = 2 ^ (2 * commonBinaryPoint x) ∧
    FitsSigned (outputWidth (alignedInput x)) (multiplySpec (alignedInput x)).real ∧
    FitsSigned (outputWidth (alignedInput x)) (multiplySpec (alignedInput x)).imag := by
  have h := general_output_packing (alignedInput x)
  exact ⟨output_width_positive _, output_binary_point_exact _, h.1, h.2.1⟩

/-- Witnesses for signed, unsigned, fractional, and negative binary points. -/
theorem signed_unsigned_distinguished :
    decodeWord ⟨⟨4, true, 0⟩, BitVec.ofNat 4 8⟩ = -8 ∧
    decodeWord ⟨⟨4, false, 0⟩, BitVec.ofNat 4 8⟩ = 8 := by decide

theorem heterogeneous_grid_witness :
    fixedExecute ⟨⟨1, 1⟩, ⟨1, -1⟩, ⟨3, 2⟩, ⟨1, 0⟩⟩ =
      ⟨mkRat (-13) 8, mkRat 2 1⟩ := by decide

theorem zero_width_decoder (signed : Bool) (point : Int) :
    decodeWord ⟨⟨0, signed, point⟩, BitVec.ofNat 0 0⟩ = 0 := by
  cases signed <;> rfl

end Casper.Cmult4bitSl
