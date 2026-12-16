import Std

/-!
# Exact resolved initialization arithmetic

`doubles2unsigned.m` rounds to nearest with ties away from zero, saturates to
the signed source-lane range, wraps negative integers, and packs MSB first.
This module describes the exact rational arithmetic after raw MATLAB expression
resolution.  Its bridge stops before MATLAB binary64 and uint64 execution;
arbitrary resolved initial bits remain permitted by the memory contract.
-/

namespace Casper.BusDualPortRam

namespace Initialization

/-- Magnitude of a rational number after multiplication by its binary scale. -/
structure RationalMagnitude where
  negative : Bool
  numerator : Nat
  denominator : Nat
  deriving Repr, DecidableEq

def scale (binaryPoint : Int) (value : RationalMagnitude) : RationalMagnitude :=
  if 0 ≤ binaryPoint then
    { value with numerator := value.numerator * 2 ^ binaryPoint.toNat }
  else { value with denominator := value.denominator * 2 ^ (-binaryPoint).toNat }

theorem scale_denominator_positive (binaryPoint : Int) (value : RationalMagnitude)
    (positive : 0 < value.denominator) : 0 < (scale binaryPoint value).denominator := by
  unfold scale
  split
  · exact positive
  · exact Nat.mul_pos positive (Nat.two_pow_pos _)

theorem scale_preserves_sign (binaryPoint : Int) (value : RationalMagnitude) :
    (scale binaryPoint value).negative = value.negative := by
  unfold scale
  split <;> rfl

/-- Floor(x+1/2) for nonnegative rational x; the sign is restored afterwards. -/
def roundedMagnitude (numerator denominator : Nat) : Nat :=
  (2 * numerator + denominator) / (2 * denominator)

def roundedUnits (value : RationalMagnitude) : Int :=
  let magnitude := Int.ofNat (roundedMagnitude value.numerator value.denominator)
  if value.negative then -magnitude else magnitude

/-- Exact half-LSB bound, expressed without a real-number oracle. -/
theorem rounding_error_bound (numerator denominator : Nat) (hd : 0 < denominator) :
    2 * numerator ≤ 2 * (denominator * roundedMagnitude numerator denominator) + denominator ∧
    2 * (denominator * roundedMagnitude numerator denominator) ≤ 2 * numerator + denominator := by
  have hp : 0 < 2 * denominator := by omega
  have hr := Nat.mod_lt (2 * numerator + denominator) hp
  have he := Nat.mod_add_div (2 * numerator + denominator) (2 * denominator)
  simp only [Nat.mul_assoc] at he
  unfold roundedMagnitude
  omega

/-- The same half-LSB bound after any signed binary-point scaling. -/
theorem scaled_rounding_error_bound (binaryPoint : Int) (value : RationalMagnitude)
    (positive : 0 < value.denominator) :
    let scaled := scale binaryPoint value
    2 * scaled.numerator ≤
      2 * (scaled.denominator * roundedMagnitude scaled.numerator scaled.denominator) +
        scaled.denominator ∧
    2 * (scaled.denominator * roundedMagnitude scaled.numerator scaled.denominator) ≤
      2 * scaled.numerator + scaled.denominator := by
  exact rounding_error_bound _ _ (scale_denominator_positive binaryPoint value positive)

theorem positive_half_ties_round_away (integer : Nat) :
    roundedUnits ⟨false, 2 * integer + 1, 2⟩ = Int.ofNat (integer + 1) := by
  have h : roundedMagnitude (2 * integer + 1) 2 = integer + 1 := by
    unfold roundedMagnitude
    omega
  simp [roundedUnits, h]

theorem negative_half_ties_round_away (integer : Nat) :
    roundedUnits ⟨true, 2 * integer + 1, 2⟩ = -Int.ofNat (integer + 1) := by
  have h : roundedMagnitude (2 * integer + 1) 2 = integer + 1 := by
    unfold roundedMagnitude
    omega
  simp [roundedUnits, h]

theorem exact_integers_round_exactly (integer : Nat) (negative : Bool) :
    roundedUnits ⟨negative, integer, 1⟩ =
      (if negative then -Int.ofNat integer else Int.ofNat integer) := by
  have h : roundedMagnitude integer 1 = integer := by
    unfold roundedMagnitude
    omega
  simp [roundedUnits, h]

/-- A signed lane has `fractionBits + 1` total bits.  The field name here
denotes the number of bits below the sign bit, not a binary point. -/
def halfRange (fractionBits : Nat) : Int := Int.ofNat (2 ^ fractionBits)

def saturate (fractionBits : Nat) (units : Int) : Int :=
  max (-halfRange fractionBits) (min (halfRange fractionBits - 1) units)

def wrapUnsigned (fractionBits : Nat) (units : Int) : Int :=
  let signed := saturate fractionBits units
  if signed < 0 then 2 * halfRange fractionBits + signed else signed

def decodeSigned (fractionBits : Nat) (word : Int) : Int :=
  if word < halfRange fractionBits then word else word - 2 * halfRange fractionBits

def encode (fractionBits : Nat) (binaryPoint : Int) (value : RationalMagnitude) : Int :=
  wrapUnsigned fractionBits (roundedUnits (scale binaryPoint value))

theorem halfRange_positive (fractionBits : Nat) : 0 < halfRange fractionBits := by
  change (0 : Int) < ↑(2 ^ fractionBits : Nat)
  exact Int.ofNat_lt.mpr (Nat.two_pow_pos fractionBits)

theorem saturation_bounds (fractionBits : Nat) (units : Int) :
    -halfRange fractionBits ≤ saturate fractionBits units ∧
    saturate fractionBits units < halfRange fractionBits := by
  have h := halfRange_positive fractionBits
  unfold saturate
  omega

theorem saturation_inside (fractionBits : Nat) (units : Int)
    (lower : -halfRange fractionBits ≤ units) (upper : units < halfRange fractionBits) :
    saturate fractionBits units = units := by
  unfold saturate
  omega

theorem saturation_above (fractionBits : Nat) (units : Int)
    (upper : halfRange fractionBits ≤ units) :
    saturate fractionBits units = halfRange fractionBits - 1 := by
  have h := halfRange_positive fractionBits
  unfold saturate
  omega

theorem saturation_below (fractionBits : Nat) (units : Int)
    (lower : units < -halfRange fractionBits) :
    saturate fractionBits units = -halfRange fractionBits := by
  have h := halfRange_positive fractionBits
  unfold saturate
  omega

theorem encoded_unsigned_range (fractionBits : Nat) (units : Int) :
    0 ≤ wrapUnsigned fractionBits units ∧
    wrapUnsigned fractionBits units < 2 * halfRange fractionBits := by
  have hp := halfRange_positive fractionBits
  have hb := saturation_bounds fractionBits units
  dsimp only [wrapUnsigned]
  split <;> omega

theorem signed_decode_after_encoding (fractionBits : Nat) (units : Int) :
    decodeSigned fractionBits (wrapUnsigned fractionBits units) =
      saturate fractionBits units := by
  have hp := halfRange_positive fractionBits
  have hb := saturation_bounds fractionBits units
  dsimp only [wrapUnsigned, decodeSigned]
  split <;> split <;> omega

theorem resolved_initialization_contract (fractionBits : Nat) (binaryPoint : Int)
    (value : RationalMagnitude) :
    0 ≤ encode fractionBits binaryPoint value ∧
    encode fractionBits binaryPoint value < 2 * halfRange fractionBits ∧
    decodeSigned fractionBits (encode fractionBits binaryPoint value) =
      saturate fractionBits (roundedUnits (scale binaryPoint value)) := by
  exact ⟨(encoded_unsigned_range _ _).1, (encoded_unsigned_range _ _).2,
    signed_decode_after_encoding _ _⟩

theorem signed_initialization_distinguishing_witness :
    encode 3 0 ⟨true, 3, 2⟩ = 14 ∧
    encode 3 0 ⟨false, 19, 2⟩ = 7 ∧
    encode 3 0 ⟨true, 19, 2⟩ = 8 ∧
    encode 3 (-1) ⟨false, 3, 1⟩ = 2 ∧
    encode 3 1 ⟨false, 3, 2⟩ = 3 := by decide

/-- CASPER-326. For any in-range negative magnitude, the exact encoding
is the lane-limited complement of magnitude minus one. This arithmetic
identity does not assume a binary64 addition can implement wrapping. -/
theorem negative_code_exact (fractionBits : Nat) (magnitude : Int)
    (pos : 0 < magnitude) (bound : magnitude ≤ halfRange fractionBits) :
    wrapUnsigned fractionBits (-magnitude) = (2 * halfRange fractionBits - 1) - (magnitude - 1) := by
  have hp := halfRange_positive fractionBits
  unfold wrapUnsigned
  rw [saturation_inside _ _ (by omega) (by omega)]
  simp only [show -magnitude < 0 by omega, ↓reduceIte]
  omega

/-- CASPER-337. Extract exactly the low bits still needed in this word.
The quotient is the untouched remainder for the next iteration. -/
def packedChunk (code offset take : Nat) : Nat := (code / 2^offset) % 2^take

theorem packed_chunk_exact (code offset take : Nat) :
    packedChunk code offset take < 2^take ∧
    packedChunk code offset take + 2^take * (code / 2^(offset + take)) = code / 2^offset := by
  unfold packedChunk
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
  exact ⟨Nat.mod_lt _ (Nat.two_pow_pos _), Nat.mod_add_div _ _⟩

/-- Shift the all-ones uint64 right to retain exactly the requested bits. -/
def lowBitsMask (take : Nat) : Nat := (2^64 - 1) >>> (64 - min 64 take)

theorem mask_exact (take : Nat) (h : take ≤ 64) :
    lowBitsMask take = 2^take - 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [lowBitsMask, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    Nat.testBit_two_pow_sub_one, Nat.min_eq_right h]
  simp only [show (64 - take + i < 64) ↔ i < take by omega]

theorem masked_chunk (code offset take : Nat) (h : take ≤ 64) :
    ((code / 2^offset) &&& lowBitsMask take) = packedChunk code offset take := by
  rw [mask_exact _ h, Nat.and_two_pow_sub_one_eq_mod]
  rfl

/-- A 54-bit −1 and two adjacent 55-bit lanes, the high lane holding
2^52 and the low lane zero. The first split leaves one bit of the high
lane in the current 4-bit word. Its bit 52 must survive 13 further words. -/
theorem wide_initialization_examples :
    encode 52 0 ⟨true, 1, 1⟩ = 2^53-1 ∧
    encode 53 0 ⟨true, 1, 1⟩ = 2^54-1 ∧
    encode 63 0 ⟨true, 1, 1⟩ = 2^64-1 ∧
    encode 63 0 ⟨true, 2^63, 1⟩ = 2^63 ∧
    encode 63 0 ⟨false, 2^63, 1⟩ = 2^63-1 ∧
    packedChunk (2^52 * 2^55) 104 4 = 8 ∧
    packedChunk (2^52) 1 54 = 2^51 ∧
    packedChunk (2^64-1) 0 64 = 2^64-1 ∧
    packedChunk (2^64-1) 0 0 = 0 := by decide

end Initialization
end Casper.BusDualPortRam
