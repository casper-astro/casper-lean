import Std

/-!+# Exact full-precision payload arithmetic for `vacc_tvg`

The source muxes use Full precision. Their manual 8-bit precision settings are
inactive. The incoming data format is not fixed by the subsystem: every
positive-width signed/unsigned format and every integer binary-point location
is represented here. Counter and software-register alternatives are unsigned
32-bit words. The dyadic-value relation below is independent of the embedding
functions and compares integer cross-products with positive denominators.
-/

namespace Casper.VaccTvg

abbrev Word := BitVec 32

structure DataFormat where
  width : Nat
  positive : 0 < width
  signed : Bool
  frac : Int
  deriving Repr

def pow2 (n : Nat) : Int := ((2 ^ n : Nat) : Int)

theorem pow2_pos (n : Nat) : 0 < pow2 n :=
  Int.natCast_pos.mpr (Nat.two_pow_pos n)

theorem pow2_ne_zero (n : Nat) : pow2 n ≠ 0 := by
  have := pow2_pos n
  omega

theorem pow2_add (a b : Nat) : pow2 (a + b) = pow2 a * pow2 b := by
  simp [pow2, Nat.pow_add, Int.natCast_mul]

theorem pow2_mono {a b : Nat} (h : a ≤ b) : pow2 a ≤ pow2 b :=
  Int.ofNat_le.mpr (Nat.pow_le_pow_of_le (by decide) h)

def commonFrac (f : DataFormat) : Int := max f.frac 0

def inputShift (f : DataFormat) : Nat := (commonFrac f - f.frac).toNat

def wordShift (f : DataFormat) : Nat := (commonFrac f).toNat

def commonWidth (f : DataFormat) : Nat :=
  max (f.width + inputShift f)
    (32 + wordShift f + if f.signed then 1 else 0)

theorem commonWidth_positive (f : DataFormat) : 0 < commonWidth f := by
  have h := Nat.le_max_left (f.width + inputShift f)
    (32 + wordShift f + if f.signed then 1 else 0)
  have hp := f.positive
  unfold commonWidth
  omega

def commonFormat (f : DataFormat) : DataFormat where
  width := commonWidth f
  positive := commonWidth_positive f
  signed := f.signed
  frac := commonFrac f

def codeFits (f : DataFormat) (x : Int) : Prop :=
  if f.signed then
    -(pow2 (f.width - 1)) ≤ x ∧ x < pow2 (f.width - 1)
  else
    0 ≤ x ∧ x < pow2 f.width

def outputFits (f : DataFormat) (x : Int) : Prop := codeFits (commonFormat f) x

def embedInput (f : DataFormat) (x : Int) : Int := x * pow2 (inputShift f)

def embedWord (f : DataFormat) (x : Word) : Int := (x.toNat : Int) * pow2 (wordShift f)

def valueNumerator (x b : Int) : Int :=
  if b < 0 then x * pow2 (-b).toNat else x

def valueDenominator (b : Int) : Int :=
  if b < 0 then 1 else pow2 b.toNat

/-- Equality of the exact dyadic numbers `x * 2^(-b)` and `y * 2^(-c)`. -/
def numericEq (x b y c : Int) : Prop :=
  valueNumerator x b * valueDenominator c =
    valueNumerator y c * valueDenominator b

theorem valueDenominator_positive (b : Int) : 0 < valueDenominator b := by
  unfold valueDenominator
  split
  · decide
  · exact pow2_pos _

theorem commonFrac_nonnegative (f : DataFormat) : 0 ≤ commonFrac f := by
  unfold commonFrac
  omega

theorem commonFrac_covers_input (f : DataFormat) : f.frac ≤ commonFrac f := by
  unfold commonFrac
  omega

theorem inputShift_exact (f : DataFormat) :
    (inputShift f : Int) = commonFrac f - f.frac := by
  have := commonFrac_covers_input f
  unfold inputShift
  omega

theorem wordShift_exact (f : DataFormat) :
    (wordShift f : Int) = commonFrac f := by
  have := commonFrac_nonnegative f
  unfold wordShift
  omega

theorem embedInput_exact (f : DataFormat) (x : Int) :
    numericEq x f.frac (embedInput f x) (commonFrac f) := by
  by_cases h : f.frac < 0
  · have hm : commonFrac f = 0 := by unfold commonFrac; omega
    simp [numericEq, valueNumerator, valueDenominator, embedInput,
      inputShift, hm, h, pow2]
  · have hm : commonFrac f = f.frac := by unfold commonFrac; omega
    simp [numericEq, valueNumerator, valueDenominator, embedInput,
      inputShift, hm, h, pow2]

theorem embedWord_exact (f : DataFormat) (x : Word) :
    numericEq (x.toNat : Int) 0 (embedWord f x) (commonFrac f) := by
  have h : ¬commonFrac f < 0 := by have := commonFrac_nonnegative f; omega
  simp [numericEq, valueNumerator, valueDenominator, embedWord,
    wordShift, h, pow2]

theorem embedInput_injective (f : DataFormat) {a b : Int}
    (h : embedInput f a = embedInput f b) : a = b :=
  Int.eq_of_mul_eq_mul_right (pow2_ne_zero (inputShift f)) h

theorem embedWord_injective (f : DataFormat) {a b : Word}
    (h : embedWord f a = embedWord f b) : a = b := by
  apply BitVec.eq_of_toNat_eq
  have he : (a.toNat : Int) = (b.toNat : Int) :=
    Int.eq_of_mul_eq_mul_right (pow2_ne_zero (wordShift f)) h
  omega

theorem scale_unsigned_fits (w k : Nat) (x : Int)
    (h : 0 ≤ x ∧ x < pow2 w) :
    0 ≤ x * pow2 k ∧ x * pow2 k < pow2 (w + k) := by
  constructor
  · exact Int.mul_nonneg h.1 (Int.le_of_lt (pow2_pos k))
  · rw [pow2_add]
    exact Int.mul_lt_mul_of_pos_right h.2 (pow2_pos k)

theorem scale_signed_fits (w k : Nat) (x : Int)
    (h : -(pow2 (w - 1)) ≤ x ∧ x < pow2 (w - 1)) :
    -(pow2 (w - 1 + k)) ≤ x * pow2 k ∧
      x * pow2 k < pow2 (w - 1 + k) := by
  constructor
  · have hh := Int.mul_le_mul_of_nonneg_right h.1 (Int.le_of_lt (pow2_pos k))
    simpa only [Int.neg_mul, pow2_add] using hh
  · rw [pow2_add]
    exact Int.mul_lt_mul_of_pos_right h.2 (pow2_pos k)

theorem embedInput_fits (f : DataFormat) (x : Int) (h : codeFits f x) :
    outputFits f (embedInput f x) := by
  have hw : f.width + inputShift f ≤ commonWidth f :=
    Nat.le_max_left _ _
  cases hs : f.signed with
  | false =>
    have hx : 0 ≤ x ∧ x < pow2 f.width := by simpa [codeFits, hs] using h
    have hh := scale_unsigned_fits f.width (inputShift f) x hx
    have hu := Int.lt_of_lt_of_le hh.2 (pow2_mono hw)
    simpa [outputFits, codeFits, commonFormat, hs, embedInput] using
      (show 0 ≤ x * pow2 (inputShift f) ∧
        x * pow2 (inputShift f) < pow2 (commonWidth f) from ⟨hh.1, hu⟩)
  | true =>
    have hx : -(pow2 (f.width - 1)) ≤ x ∧ x < pow2 (f.width - 1) := by
      simpa [codeFits, hs] using h
    have hh := scale_signed_fits f.width (inputShift f) x hx
    have hw' : f.width - 1 + inputShift f ≤ commonWidth f - 1 := by
      have := f.positive
      omega
    have hp := pow2_mono hw'
    have hl : -(pow2 (commonWidth f - 1)) ≤ x * pow2 (inputShift f) := by omega
    have hu := Int.lt_of_lt_of_le hh.2 hp
    simpa [outputFits, codeFits, commonFormat, hs, embedInput] using
      (show -(pow2 (commonWidth f - 1)) ≤ x * pow2 (inputShift f) ∧
        x * pow2 (inputShift f) < pow2 (commonWidth f - 1) from ⟨hl, hu⟩)

theorem embedWord_fits (f : DataFormat) (x : Word) : outputFits f (embedWord f x) := by
  have hx : 0 ≤ (x.toNat : Int) ∧ (x.toNat : Int) < pow2 32 :=
    ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr x.isLt⟩
  have hh := scale_unsigned_fits 32 (wordShift f) (x.toNat : Int) hx
  have hw : 32 + wordShift f + (if f.signed then 1 else 0) ≤ commonWidth f :=
    Nat.le_max_right _ _
  cases hs : f.signed with
  | false =>
    have hw' : 32 + wordShift f ≤ commonWidth f := by simpa [hs] using hw
    have hu := Int.lt_of_lt_of_le hh.2 (pow2_mono hw')
    simpa [outputFits, codeFits, commonFormat, hs, embedWord] using
      (show 0 ≤ (x.toNat : Int) * pow2 (wordShift f) ∧
        (x.toNat : Int) * pow2 (wordShift f) < pow2 (commonWidth f) from ⟨hh.1, hu⟩)
  | true =>
    have hw' : 32 + wordShift f ≤ commonWidth f - 1 := by
      have hw'' : 32 + wordShift f + 1 ≤ commonWidth f := by simpa [hs] using hw
      omega
    have hp := pow2_pos (commonWidth f - 1)
    have hl : -(pow2 (commonWidth f - 1)) ≤ (x.toNat : Int) * pow2 (wordShift f) := by omega
    have hu := Int.lt_of_lt_of_le hh.2 (pow2_mono hw')
    simpa [outputFits, codeFits, commonFormat, hs, embedWord] using
      (show -(pow2 (commonWidth f - 1)) ≤ (x.toNat : Int) * pow2 (wordShift f) ∧
        (x.toNat : Int) * pow2 (wordShift f) < pow2 (commonWidth f - 1) from ⟨hl, hu⟩)

theorem zero_codeFits (f : DataFormat) : codeFits f 0 := by
  cases hs : f.signed with
  | false =>
    have hp := pow2_pos f.width
    simpa [codeFits, hs] using (show (0 : Int) ≤ 0 ∧ 0 < pow2 f.width by omega)
  | true =>
    have hp := pow2_pos (f.width - 1)
    simpa [codeFits, hs] using
      (show -(pow2 (f.width - 1)) ≤ 0 ∧ 0 < pow2 (f.width - 1) by omega)

theorem common_inputShift_zero (f : DataFormat) : inputShift (commonFormat f) = 0 := by
  change (max (commonFrac f) 0 - commonFrac f).toNat = 0
  have := commonFrac_nonnegative f
  omega

theorem common_wordShift_same (f : DataFormat) : wordShift (commonFormat f) = wordShift f := by
  change (max (commonFrac f) 0).toNat = (commonFrac f).toNat
  have := commonFrac_nonnegative f
  omega

/-- The later Full-precision muxes add no additional widening once the input
    format has already been joined with unsigned32. -/
theorem commonWidth_idempotent (f : DataFormat) :
    commonWidth (commonFormat f) = commonWidth f := by
  change max (commonWidth f + inputShift (commonFormat f))
    (32 + wordShift (commonFormat f) + if f.signed then 1 else 0) = commonWidth f
  rw [common_inputShift_zero, common_wordShift_same, Nat.add_zero]
  have hw : 32 + wordShift f + (if f.signed then 1 else 0) ≤ commonWidth f :=
    Nat.le_max_right _ _
  omega

theorem embedCommonInput_identity (f : DataFormat) (x : Int) :
    embedInput (commonFormat f) x = x := by
  simp [embedInput, common_inputShift_zero, pow2]

/-- Every supported input code and every replacement word fit the common
    full-precision wire format, with exact dyadic value and no quantization. -/
theorem numeric_contract (f : DataFormat) (x : Int) (w : Word) (h : codeFits f x) :
    outputFits f (embedInput f x) ∧
    outputFits f (embedWord f w) ∧
    numericEq x f.frac (embedInput f x) (commonFrac f) ∧
    numericEq (w.toNat : Int) 0 (embedWord f w) (commonFrac f) ∧
    (commonFormat f).signed = f.signed ∧
    (commonFormat f).frac = max f.frac 0 :=
  ⟨embedInput_fits f x h, embedWord_fits f w, embedInput_exact f x,
    embedWord_exact f w, rfl, rfl⟩

def unsigned32Format : DataFormat := ⟨32, by decide, false, 0⟩

def negativeBinaryPointFormat : DataFormat := ⟨8, by decide, true, -3⟩

def fractionalFormat : DataFormat := ⟨8, by decide, false, 4⟩

theorem negative_binary_point_witness :
    codeFits negativeBinaryPointFormat (-1) ∧
    embedInput negativeBinaryPointFormat (-1) = -8 ∧
    commonWidth negativeBinaryPointFormat = 33 := by
  unfold codeFits
  decide

theorem fractional_payload_witness :
    codeFits fractionalFormat 15 ∧
    embedInput fractionalFormat 15 = 15 ∧
    embedWord fractionalFormat (1 : Word) = 16 ∧
    commonWidth fractionalFormat = 36 := by
  unfold codeFits
  decide

end Casper.VaccTvg
