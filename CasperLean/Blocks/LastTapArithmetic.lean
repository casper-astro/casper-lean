import Std

/-!
# Arithmetic primitives of `casper_library_pfbs/last_tap`

The source fixes full signed multiplication, MSB-first complex packing,
fixed-width PFB slices, scaling, and saturating signed output conversion.
The three quantizer labels are represented by truncation toward minus infinity,
nearest with ties away from zero, and nearest with ties even. The tie meanings
are explicit vendor-primitive semantics; labels in MATLAB do not prove a vendor
implementation. This file proves the represented arithmetic against independent
integer relations, without assuming primitive correctness.
-/

namespace CasperLean.LastTap

/-- The three resolved mask choices, with no silently selected fallback. -/
inductive Quantization where
  | truncate
  | nearestAway
  | convergent
  deriving DecidableEq, Repr

/-- Two signed component words. Physical complex buses place real bits first. -/
structure ComplexWord (width : Nat) where
  re : BitVec width
  im : BitVec width
  deriving DecidableEq, Repr

def pack (z : ComplexWord width) : BitVec (width + width) := z.re ++ z.im

def unpack (bits : BitVec (width + width)) : ComplexWord width :=
  ⟨bits.extractLsb' width width, bits.extractLsb' 0 width⟩

theorem unpack_pack (z : ComplexWord width) : unpack (pack z) = z := by
  cases z
  simp [unpack, pack, BitVec.extractLsb'_append_eq_left,
    BitVec.extractLsb'_append_eq_right]

theorem pack_unpack (bits : BitVec (width + width)) : pack (unpack bits) = bits :=
  BitVec.extractLsb'_append_extractLsb'

theorem pack_real_high (z : ComplexWord width) :
    (pack z).extractLsb' width width = z.re :=
  BitVec.extractLsb'_append_eq_left

theorem pack_imag_low (z : ComplexWord width) :
    (pack z).extractLsb' 0 width = z.im :=
  BitVec.extractLsb'_append_eq_right

/-- The fixed-width c_to_ri slices the two ends, even for unusual port widths. -/
def unpackEnds (componentWidth : Nat) (bits : BitVec actualWidth) :
    ComplexWord componentWidth :=
  ⟨bits.extractLsb' (actualWidth - componentWidth) componentWidth,
   bits.extractLsb' 0 componentWidth⟩

theorem unpackEnds_pack (z : ComplexWord width) : unpackEnds width (pack z) = z := by
  simpa [unpackEnds, unpack] using unpack_pack z

theorem unpackEnds_toInt (componentWidth : Nat) (bits : BitVec actualWidth) :
    (unpackEnds componentWidth bits).re.toInt =
      ((bits.toNat >>> (actualWidth - componentWidth)) : Int).bmod (2 ^ componentWidth) ∧
    (unpackEnds componentWidth bits).im.toInt =
      (bits.toNat : Int).bmod (2 ^ componentWidth) := by
  simp [unpackEnds]

/-- Numerical concatenation law; no physical-width alignment assumption is used. -/
theorem append_toNat (hi : BitVec highWidth) (lo : BitVec lowWidth) :
    (hi ++ lo).toNat = hi.toNat * 2 ^ lowWidth + lo.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt lo.isLt, Nat.shiftLeft_eq]

/-- A Slice relative to the input MSB; legality of the requested range is separate. -/
def sliceMSB (bits : BitVec total) (offset width : Nat) : BitVec width :=
  bits.extractLsb' (total - offset - width) width

/-- Exact bit interpretation, including mismatched product and slice widths. -/
theorem sliceMSB_toNat (bits : BitVec total) (offset width : Nat) :
    (sliceMSB bits offset width).toNat =
      (bits.toNat >>> (total - offset - width)) % 2 ^ width := rfl

theorem sliceMSB_toInt (bits : BitVec total) (offset width : Nat) :
    (sliceMSB bits offset width).toInt =
      ((bits.toNat >>> (total - offset - width)) : Int).bmod (2 ^ width) :=
  BitVec.toInt_extractLsb'

theorem sliceMSB_high (hi : BitVec highWidth) (lo : BitVec lowWidth) :
    sliceMSB (hi ++ lo) 0 highWidth = hi := by
  simp only [sliceMSB, Nat.sub_zero, Nat.add_sub_cancel_left]
  exact BitVec.extractLsb'_append_eq_left

theorem sliceMSB_low (hi : BitVec highWidth) (lo : BitVec lowWidth) :
    sliceMSB (hi ++ lo) highWidth lowWidth = lo := by
  simp only [sliceMSB, Nat.add_sub_cancel_left, Nat.sub_self]
  exact BitVec.extractLsb'_append_eq_right

/-- Full signed product: the result width is the sum of the physical input widths. -/
def fullProduct (din : BitVec inputWidth) (coeff : BitVec coefficientWidth) :
    BitVec (inputWidth + coefficientWidth) :=
  BitVec.ofInt (inputWidth + coefficientWidth) (din.toInt * coeff.toInt)

private theorem product_box {a b x y : Int} (hb : 0 ≤ b)
    (hxlo : -a ≤ x) (hxhi : x ≤ a) (hylo : -b ≤ y) (hyhi : y ≤ b) :
    -(a * b) ≤ x * y ∧ x * y ≤ a * b := by
  by_cases hx : 0 ≤ x
  · have hlo := Int.mul_le_mul_of_nonneg_left hylo hx
    have hhi := Int.mul_le_mul_of_nonneg_left hyhi hx
    have hab := Int.mul_le_mul_of_nonneg_right hxhi hb
    simp only [Int.mul_neg] at hlo
    constructor <;> omega
  · have hx' : x ≤ 0 := by omega
    have hlo := Int.mul_le_mul_of_nonpos_left hx' hyhi
    have hhi := Int.mul_le_mul_of_nonpos_left hx' hylo
    have hab := Int.mul_le_mul_of_nonneg_right hxlo hb
    simp only [Int.mul_neg] at hhi
    simp only [Int.neg_mul] at hab
    constructor <;> omega

theorem signed_product_bounds (hd : 0 < wd) (hc : 0 < wc)
    (din : BitVec wd) (coeff : BitVec wc) :
    -(2 : Int) ^ (wd + wc - 1) ≤ din.toInt * coeff.toInt ∧
    din.toInt * coeff.toInt < (2 : Int) ^ (wd + wc - 1) := by
  have ha : 0 < (2 : Int) ^ (wd - 1) := Int.pow_pos (by decide)
  have hb : 0 < (2 : Int) ^ (wc - 1) := Int.pow_pos (by decide)
  have hbox := product_box (by omega : 0 ≤ (2 : Int) ^ (wc - 1))
    (BitVec.le_toInt din) (Int.le_of_lt (BitVec.toInt_lt (x := din)))
    (BitVec.le_toInt coeff) (Int.le_of_lt (BitVec.toInt_lt (x := coeff)))
  have hprod : 0 < (2 : Int) ^ (wd - 1) * (2 : Int) ^ (wc - 1) :=
    Int.mul_pos ha hb
  have hpow : (2 : Int) ^ (wd + wc - 1) =
      ((2 : Int) ^ (wd - 1) * (2 : Int) ^ (wc - 1)) * 2 := by
    rw [show wd + wc - 1 = ((wd - 1) + (wc - 1)) + 1 by omega,
      Int.pow_succ, Int.pow_add]
  rw [hpow]
  constructor <;> omega

theorem fullProduct_toInt_of_pos (hd : 0 < wd) (hc : 0 < wc)
    (din : BitVec wd) (coeff : BitVec wc) :
    (fullProduct din coeff).toInt = din.toInt * coeff.toInt := by
  have h := signed_product_bounds hd hc din coeff
  exact BitVec.toInt_ofInt_eq_self (by omega) h.1 h.2

/-- Internal zero-width bitvectors also have the exact, necessarily zero, product. -/
theorem fullProduct_toInt (din : BitVec wd) (coeff : BitVec wc) :
    (fullProduct din coeff).toInt = din.toInt * coeff.toInt := by
  by_cases hd : wd = 0
  · subst wd
    simp [fullProduct, BitVec.toInt_zero_length]
  by_cases hc : wc = 0
  · subst wc
    simp [fullProduct, BitVec.toInt_zero_length]
  exact fullProduct_toInt_of_pos (by omega) (by omega) din coeff

def realProduct (din : ComplexWord wd) (coeff : BitVec wc) : ComplexWord (wd + wc) :=
  ⟨fullProduct din.re coeff, fullProduct din.im coeff⟩

theorem realProduct_exact (din : ComplexWord wd) (coeff : BitVec wc) :
    (realProduct din coeff).re.toInt = din.re.toInt * coeff.toInt ∧
    (realProduct din coeff).im.toInt = din.im.toInt * coeff.toInt :=
  ⟨fullProduct_toInt _ _, fullProduct_toInt _ _⟩

/--
The packed primitive product equals a pure integer code. The right side is usable
by an independent specification without calling the multiplier or packing model.
-/
theorem pack_product_toNat (din : ComplexWord wd) (coeff : BitVec wc) :
    (pack (realProduct din coeff)).toNat =
      (din.re.toInt * coeff.toInt % (2 : Int) ^ (wd + wc)).toNat * 2 ^ (wd + wc) +
      (din.im.toInt * coeff.toInt % (2 : Int) ^ (wd + wc)).toNat := by
  unfold pack
  rw [append_toNat]
  simp [realProduct, fullProduct, BitVec.toNat_ofInt, Int.natCast_pow]

/-- End-slicing and multiplication have a closed formula from the public raw inputs. -/
theorem packed_raw_product_toNat (componentWidth : Nat)
    (din : BitVec actualWidth) (coeff : BitVec wc) :
    (pack (realProduct (unpackEnds componentWidth din) coeff)).toNat =
      ((((din.toNat >>> (actualWidth - componentWidth)) : Int).bmod (2 ^ componentWidth) *
        coeff.toInt) % (2 : Int) ^ (componentWidth + wc)).toNat * 2 ^ (componentWidth + wc) +
      (((din.toNat : Int).bmod (2 ^ componentWidth) * coeff.toInt) %
        (2 : Int) ^ (componentWidth + wc)).toNat := by
  rw [pack_product_toNat, (unpackEnds_toInt componentWidth din).1,
    (unpackEnds_toInt componentWidth din).2]

/-- A quotient/remainder implementation of all three quantizers. -/
def roundQuotient (mode : Quantization) (x divisor : Int) : Int :=
  let lower := x / divisor
  let residual := x % divisor
  match mode with
  | .truncate => lower
  | .nearestAway =>
    if 2 * residual < divisor then lower
    else if divisor < 2 * residual then lower + 1
    else if x < 0 then lower else lower + 1
  | .convergent =>
    if 2 * residual < divisor then lower
    else if divisor < 2 * residual then lower + 1
    else if lower % 2 = 0 then lower else lower + 1

/-- Independent half-unit interval for a nearest integer result. -/
def Nearest (x divisor z : Int) : Prop :=
  -divisor ≤ 2 * (x - z * divisor) ∧ 2 * (x - z * divisor) ≤ divisor

/--
Public mathematical quantization contract. No implementation appears here:
truncation has a half-open unit interval; nearest modes have a closed half-unit
interval with a sign or parity rule to select its unique endpoint on ties.
-/
def Quantized (mode : Quantization) (x divisor z : Int) : Prop :=
  match mode with
  | .truncate => 0 ≤ x - z * divisor ∧ x - z * divisor < divisor
  | .nearestAway =>
    Nearest x divisor z ∧
    (2 * (x - z * divisor) = divisor → x < 0) ∧
    (2 * (x - z * divisor) = -divisor → 0 ≤ x)
  | .convergent =>
    Nearest x divisor z ∧
    (2 * (x - z * divisor) = divisor ∨
      2 * (x - z * divisor) = -divisor → z % 2 = 0)

/-- Every quotient/remainder branch satisfies the independent interval and tie rule. -/
theorem roundQuotient_contract (mode : Quantization) (x divisor : Int)
    (positive : 0 < divisor) :
    Quantized mode x divisor (roundQuotient mode x divisor) := by
  have hnonneg := Int.emod_nonneg x (by omega : divisor ≠ 0)
  have hsmall := Int.emod_lt_of_pos x positive
  have hresidual : x % divisor = x - (x / divisor) * divisor := by
    simpa only [Int.mul_comm divisor (x / divisor)] using Int.emod_def x divisor
  cases mode with
  | truncate =>
    simp only [roundQuotient, Quantized]
    omega
  | nearestAway =>
    simp only [roundQuotient]
    split
    · simp only [Quantized, Nearest]
      omega
    · split
      · simp only [Quantized, Nearest, Int.add_mul, Int.one_mul]
        omega
      · split
        · simp only [Quantized, Nearest]
          omega
        · simp only [Quantized, Nearest, Int.add_mul, Int.one_mul]
          omega
  | convergent =>
    simp only [roundQuotient]
    split
    · simp only [Quantized, Nearest]
      omega
    · split
      · simp only [Quantized, Nearest, Int.add_mul, Int.one_mul]
        omega
      · split
        · simp only [Quantized, Nearest]
          omega
        · simp only [Quantized, Nearest, Int.add_mul, Int.one_mul]
          omega

private theorem nearest_distinct {x divisor a b : Int} (positive : 0 < divisor)
    (ha : Nearest x divisor a) (hb : Nearest x divisor b) (hab : a < b) :
    b = a + 1 ∧ 2 * (x - a * divisor) = divisor ∧
      2 * (x - b * divisor) = -divisor := by
  have hmul := Int.mul_le_mul_of_nonneg_right (by omega : a + 1 ≤ b)
    (by omega : 0 ≤ divisor)
  simp only [Int.add_mul, Int.one_mul] at hmul
  have hnot : ¬ a + 1 < b := by
    intro gap
    have hm := Int.mul_lt_mul_of_pos_right gap positive
    simp only [Int.add_mul, Int.one_mul] at hm
    simp only [Nearest] at ha hb
    omega
  simp only [Nearest] at ha hb
  omega

/-- The independently stated public quantizer contract determines exactly one integer. -/
theorem quantized_unique {mode : Quantization} {x divisor a b : Int}
    (positive : 0 < divisor) (ha : Quantized mode x divisor a)
    (hb : Quantized mode x divisor b) : a = b := by
  cases mode with
  | truncate =>
    have qa : x / divisor = a := (Int.ediv_eq_iff_of_pos positive).2 (by
      simp only [Quantized] at ha
      omega)
    have qb : x / divisor = b := (Int.ediv_eq_iff_of_pos positive).2 (by
      simp only [Quantized] at hb
      omega)
    omega
  | nearestAway =>
    by_cases hab : a < b
    · have h := nearest_distinct positive ha.1 hb.1 hab
      have hneg := ha.2.1 h.2.1
      have hpos := hb.2.2 h.2.2
      omega
    · by_cases hba : b < a
      · have h := nearest_distinct positive hb.1 ha.1 hba
        have hneg := hb.2.1 h.2.1
        have hpos := ha.2.2 h.2.2
        omega
      · omega
  | convergent =>
    by_cases hab : a < b
    · have h := nearest_distinct positive ha.1 hb.1 hab
      have hea := ha.2 (Or.inl h.2.1)
      have heb := hb.2 (Or.inr h.2.2)
      omega
    · by_cases hba : b < a
      · have h := nearest_distinct positive hb.1 ha.1 hba
        have heb := hb.2 (Or.inl h.2.1)
        have hea := ha.2 (Or.inr h.2.2)
        omega
      · omega

def quantize (mode : Quantization) (x : Int) (discard : Nat) : Int :=
  roundQuotient mode x ((2 : Int) ^ discard)

theorem quantize_contract (mode : Quantization) (x : Int) (discard : Nat) :
    Quantized mode x ((2 : Int) ^ discard) (quantize mode x discard) :=
  roundQuotient_contract mode x _ (Int.pow_pos (by decide))

theorem truncate_error (x : Int) (discard : Nat) :
    0 ≤ x - quantize .truncate x discard * (2 : Int) ^ discard ∧
    x - quantize .truncate x discard * (2 : Int) ^ discard < (2 : Int) ^ discard :=
  quantize_contract .truncate x discard

theorem nearestAway_error (x : Int) (discard : Nat) :
    -(2 : Int) ^ discard ≤ 2 * (x - quantize .nearestAway x discard * (2 : Int) ^ discard) ∧
    2 * (x - quantize .nearestAway x discard * (2 : Int) ^ discard) ≤ (2 : Int) ^ discard :=
  (quantize_contract .nearestAway x discard).1

theorem convergent_error (x : Int) (discard : Nat) :
    -(2 : Int) ^ discard ≤ 2 * (x - quantize .convergent x discard * (2 : Int) ^ discard) ∧
    2 * (x - quantize .convergent x discard * (2 : Int) ^ discard) ≤ (2 : Int) ^ discard :=
  (quantize_contract .convergent x discard).1

/-- Every mode preserves an exactly representable scaled integer, of either sign. -/
theorem quantize_exact_multiple (mode : Quantization) (z : Int) (discard : Nat) :
    quantize mode (z * (2 : Int) ^ discard) discard = z := by
  have hp : 0 < (2 : Int) ^ discard := Int.pow_pos (by decide)
  apply quantized_unique hp (quantize_contract mode _ discard)
  cases mode <;> simp only [Quantized, Nearest, Int.sub_self, Int.mul_zero] <;> omega

/-- Exact left shifts and quantized right shifts share a signed exponent. -/
def rescale (mode : Quantization) (shift x : Int) : Int :=
  if 0 ≤ shift then quantize mode x shift.toNat
  else x * (2 : Int) ^ (-shift).toNat

/-- Independent scale/quantization relation, including widening conversions. -/
def Scaled (mode : Quantization) (shift x z : Int) : Prop :=
  if 0 ≤ shift then Quantized mode x ((2 : Int) ^ shift.toNat) z
  else z = x * (2 : Int) ^ (-shift).toNat

theorem rescale_contract (mode : Quantization) (shift x : Int) :
    Scaled mode shift x (rescale mode shift x) := by
  by_cases h : 0 ≤ shift
  · simp only [Scaled, rescale, h, ↓reduceIte]
    exact quantize_contract mode x shift.toNat
  · simp [Scaled, rescale, h]

theorem scaled_unique {mode : Quantization} {shift x a b : Int}
    (ha : Scaled mode shift x a) (hb : Scaled mode shift x b) : a = b := by
  by_cases h : 0 ≤ shift
  · simp only [Scaled, h, ↓reduceIte] at ha hb
    exact quantized_unique (Int.pow_pos (by decide)) ha hb
  · simp only [Scaled, h, ↓reduceIte] at ha hb
    omega

def signedLow (width : Nat) : Int := -(2 : Int) ^ (width - 1)
def signedHigh (width : Nat) : Int := (2 : Int) ^ (width - 1) - 1

/-- Saturation implementation, before encoding the signed word. -/
def saturate (width : Nat) (x : Int) : Int :=
  if x < signedLow width then signedLow width
  else if signedHigh width < x then signedHigh width else x

/-- Independent projection onto the signed representable interval. -/
def clamp (width : Nat) (x : Int) : Int :=
  min (signedHigh width) (max (signedLow width) x)

theorem signedLow_le_high (width : Nat) : signedLow width ≤ signedHigh width := by
  have h : 0 < (2 : Int) ^ (width - 1) := Int.pow_pos (by decide)
  simp only [signedLow, signedHigh]
  omega

theorem saturate_eq_clamp (width : Nat) (x : Int) : saturate width x = clamp width x := by
  have h := signedLow_le_high width
  by_cases hl : x < signedLow width
  · simp [saturate, clamp, hl,
      Int.max_eq_left (Int.le_of_lt hl), Int.min_eq_right h]
  · by_cases hh : signedHigh width < x
    · have hx : signedLow width ≤ x := by omega
      simp [saturate, clamp, hl, hh, Int.max_eq_right hx, Int.min_eq_left (Int.le_of_lt hh)]
    · have hx : signedLow width ≤ x := by omega
      have hx' : x ≤ signedHigh width := by omega
      simp [saturate, clamp, hl, hh, Int.max_eq_right hx, Int.min_eq_right hx']

theorem saturate_range (width : Nat) (x : Int) :
    signedLow width ≤ saturate width x ∧ saturate width x ≤ signedHigh width := by
  have h := signedLow_le_high width
  unfold saturate
  split <;> (try split) <;> omega

/-- Signed output conversion; scale is supplied separately to preserve its source meaning. -/
def convert (mode : Quantization) (width : Nat) (shift x : Int) : BitVec width :=
  BitVec.ofInt width (saturate width (rescale mode shift x))

theorem convert_toInt (mode : Quantization) (positive : 0 < width) (shift x : Int) :
    (convert mode width shift x).toInt = clamp width (rescale mode shift x) := by
  have h := saturate_range width (rescale mode shift x)
  have hdecode : (convert mode width shift x).toInt = saturate width (rescale mode shift x) :=
    BitVec.toInt_ofInt_eq_self positive h.1 (by
      simp only [signedHigh] at h
      omega)
  rw [hdecode, saturate_eq_clamp]

/--
Independent public conversion contract: existence of a uniquely quantized value,
followed by mathematical clipping. It does not call a conversion implementation.
-/
def Converted (mode : Quantization) (width : Nat) (shift x : Int) (bits : BitVec width) : Prop :=
  ∃ z, Scaled mode shift x z ∧ bits.toInt = clamp width z

theorem convert_refines (mode : Quantization) (positive : 0 < width) (shift x : Int) :
    Converted mode width shift x (convert mode width shift x) :=
  ⟨rescale mode shift x, rescale_contract mode shift x, convert_toInt mode positive shift x⟩

theorem converted_unique {mode : Quantization} {width : Nat} {shift x : Int}
    {a b : BitVec width} (ha : Converted mode width shift x a)
    (hb : Converted mode width shift x b) : a = b := by
  rcases ha with ⟨za, hza, ha⟩
  rcases hb with ⟨zb, hzb, hb⟩
  have hz := scaled_unique hza hzb
  apply BitVec.toInt_inj.mp
  rw [ha, hb, hz]

theorem quantize_zero (mode : Quantization) (discard : Nat) : quantize mode 0 discard = 0 := by
  have hp : 0 < (2 : Int) ^ discard := Int.pow_pos (by decide)
  cases mode <;> simp [quantize, roundQuotient, hp]

theorem rescale_zero (mode : Quantization) (shift : Int) : rescale mode shift 0 = 0 := by
  by_cases h : 0 ≤ shift <;> simp [rescale, h, quantize_zero]

theorem saturate_zero (width : Nat) : saturate width 0 = 0 := by
  have hp : 0 < (2 : Int) ^ (width - 1) := Int.pow_pos (by decide)
  unfold saturate
  split <;> (try split) <;> simp only [signedLow, signedHigh] at * <;> omega

theorem convert_zero (mode : Quantization) (width : Nat) (shift : Int) :
    convert mode width shift 0 = 0 := by
  simp [convert, rescale_zero, saturate_zero]

/-- Both signed lanes and a negative coefficient are independently observable. -/
theorem complex_signed_witness :
    (realProduct (⟨BitVec.ofInt 8 (-2), BitVec.ofNat 8 3⟩ : ComplexWord 8)
      (BitVec.ofInt 8 (-3))).re.toInt = 6 ∧
    (realProduct (⟨BitVec.ofInt 8 (-2), BitVec.ofNat 8 3⟩ : ComplexWord 8)
      (BitVec.ofInt 8 (-3))).im.toInt = -9 := by decide

theorem truncation_negative_witness : quantize .truncate (-3) 1 = -2 := by decide

theorem signed_tie_witness :
    quantize .nearestAway 5 1 = 3 ∧ quantize .nearestAway (-5) 1 = -3 ∧
    quantize .convergent 5 1 = 2 ∧ quantize .convergent (-5) 1 = -2 := by decide

theorem even_tie_witness :
    quantize .convergent 3 1 = 2 ∧ quantize .convergent (-3) 1 = -2 := by decide

theorem saturation_witness :
    (convert .truncate 4 0 100).toInt = 7 ∧
    (convert .truncate 4 0 (-100)).toInt = -8 := by decide

theorem left_shift_witness : (convert .convergent 8 (-2) 3).toInt = 12 := by decide

end CasperLean.LastTap
