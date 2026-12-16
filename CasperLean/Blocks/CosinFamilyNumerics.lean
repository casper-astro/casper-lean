import Std

/-! Exact arithmetic for the resolved `cosin` drawing.  Fixed conversion uses
nearest, ties away from zero, followed by signed saturation.  Floating conversion
is an explicit nearest-even reference policy; the source Convert block leaves
that policy unspecified, so identifying it with a vendor is a separate bridge. -/
namespace Casper.Blocks.CosinFamily

def wordModulus (width : Nat) : Nat := 2 ^ width

theorem wordModulus_pos (width : Nat) : 0 < wordModulus width := by
  induction width with
  | zero => decide
  | succ width ih =>
    simp only [wordModulus, Nat.pow_succ] at *
    exact Nat.mul_pos ih (by decide)

theorem wordModulus_succ (width : Nat) :
    wordModulus (width + 1) = 2 * wordModulus width := by
  simp [wordModulus, Nat.pow_succ, Nat.mul_comm]

/-- Canonical two's-complement encoding; zero bits have the unique word zero. -/
def encode (width : Nat) (code : Int) : Nat :=
  (code % (wordModulus width : Int)).toNat

theorem encode_bound (width : Nat) (code : Int) :
    encode width code < wordModulus width := by
  have hp := wordModulus_pos width
  have hpi : (0 : Int) < (wordModulus width : Int) := by omega
  have hn := Int.emod_nonneg code (by omega : (wordModulus width : Int) ≠ 0)
  have hl := Int.emod_lt_of_pos code hpi
  unfold encode
  omega

@[simp] theorem encode_zero (width : Nat) : encode width 0 = 0 := by
  simp [encode]

@[simp] theorem encode_zero_width (code : Int) : encode 0 code = 0 := by
  simp [encode, wordModulus]

def signedMin (width : Nat) : Int := -(wordModulus (width - 1) : Int)
def signedMax (width : Nat) : Int := (wordModulus (width - 1) : Int) - 1

/-- Decoding first normalizes an arbitrary natural input to the declared width. -/
def signedDecode (width : Nat) (bits : Nat) : Int :=
  if width = 0 then 0 else
  let word := bits % wordModulus width
  if word < wordModulus (width - 1) then (word : Int)
  else (word : Int) - (wordModulus width : Int)

@[simp] theorem signedDecode_zero (width : Nat) : signedDecode width 0 = 0 := by
  simp [signedDecode, wordModulus_pos]

theorem signed_limits_order (width : Nat) : signedMin width ≤ signedMax width := by
  have := wordModulus_pos (width - 1)
  unfold signedMin signedMax
  omega

theorem signedDecode_bounds (width bits : Nat) (hw : 0 < width) :
    signedMin width ≤ signedDecode width bits ∧
    signedDecode width bits ≤ signedMax width := by
  have hp := wordModulus_pos (width - 1)
  have hb := Nat.mod_lt bits (wordModulus_pos width)
  have he : width = (width - 1) + 1 := by omega
  have hm : wordModulus width = 2 * wordModulus (width - 1) := by
    calc
      wordModulus width = wordModulus ((width - 1) + 1) := congrArg wordModulus he
      _ = 2 * wordModulus (width - 1) := wordModulus_succ (width - 1)
  simp only [signedDecode, Nat.ne_of_gt hw, ↓reduceIte]
  unfold signedMin signedMax
  split <;> omega

def saturateSigned (width : Nat) (code : Int) : Int :=
  if width = 0 then 0 else
  if code < signedMin width then signedMin width else
  if signedMax width < code then signedMax width else code

theorem saturateSigned_bounds (width : Nat) (code : Int) (hw : 0 < width) :
    signedMin width ≤ saturateSigned width code ∧
    saturateSigned width code ≤ signedMax width := by
  have := signed_limits_order width
  simp only [saturateSigned, Nat.ne_of_gt hw, ↓reduceIte]
  split
  · omega
  · split <;> omega

theorem saturateSigned_in_range (width : Nat) (code : Int) (hw : 0 < width)
    (hlo : signedMin width ≤ code) (hhi : code ≤ signedMax width) :
    saturateSigned width code = code := by
  simp [saturateSigned, Nat.ne_of_gt hw, Int.not_lt.mpr hlo, Int.not_lt.mpr hhi]

def saturatingNegate (width bits : Nat) : Nat :=
  encode width (saturateSigned width (-signedDecode width bits))

theorem saturatingNegate_formula (width bits : Nat) (hw : 0 < width) :
    saturatingNegate width bits = encode width
      (if signedDecode width bits = signedMin width then signedMax width
       else -signedDecode width bits) := by
  have hb := signedDecode_bounds width bits hw
  have hp := wordModulus_pos (width - 1)
  unfold saturatingNegate
  by_cases h : signedDecode width bits = signedMin width
  · rw [ite_eq_left h, h]
    have hlo : ¬ -signedMin width < signedMin width := by
      unfold signedMin
      omega
    have hhi : signedMax width < -signedMin width := by
      unfold signedMin signedMax
      omega
    simp [saturateSigned, Nat.ne_of_gt hw, hlo, hhi]
  · rw [ite_eq_right h]
    apply congrArg (encode width)
    apply saturateSigned_in_range width _ hw
    · unfold signedMin signedMax at *
      omega
    · unfold signedMin signedMax at *
      omega

theorem saturatingNegate_bound (width bits : Nat) :
    saturatingNegate width bits < wordModulus width :=
  encode_bound _ _

/-- High lane followed by low lane, exactly as the source's concatenation. -/
def packWords (width high low : Nat) : Nat := high * wordModulus width + low
def unpackHigh (width bits : Nat) : Nat := bits / wordModulus width
def unpackLow (width bits : Nat) : Nat := bits % wordModulus width

theorem unpackLow_packWords (width high low : Nat) (hl : low < wordModulus width) :
    unpackLow width (packWords width high low) = low := by
  simp [unpackLow, packWords, Nat.mod_eq_of_lt hl]

theorem unpackHigh_packWords (width high low : Nat) (hl : low < wordModulus width) :
    unpackHigh width (packWords width high low) = high := by
  unfold unpackHigh packWords
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (wordModulus_pos width)]
  simp [Nat.div_eq_of_lt hl]

theorem packWords_roundtrip (width bits : Nat) :
    packWords width (unpackHigh width bits) (unpackLow width bits) = bits := by
  simp only [packWords, unpackHigh, unpackLow]
  simpa [Nat.mul_comm] using Nat.div_add_mod bits (wordModulus width)

theorem packWords_bound (width high low : Nat)
    (hh : high < wordModulus width) (hl : low < wordModulus width) :
    packWords width high low < wordModulus width * wordModulus width := by
  unfold packWords
  have h := Nat.mul_le_mul_right (wordModulus width) (Nat.succ_le_of_lt hh)
  simp only [Nat.succ_mul] at h
  omega

structure RationalSample where
  num : Int
  den : Nat
  positive : 0 < den

/-- Both branches retain negative binary points rather than dropping them. -/
def scaledNumerator (binaryPoint : Int) (sample : RationalSample) : Int :=
  if 0 ≤ binaryPoint then sample.num * (wordModulus binaryPoint.toNat : Int)
  else sample.num

def scaledDenominator (binaryPoint : Int) (sample : RationalSample) : Nat :=
  if 0 ≤ binaryPoint then sample.den
  else sample.den * wordModulus (-binaryPoint).toNat

theorem scaledDenominator_pos (binaryPoint : Int) (sample : RationalSample) :
    0 < scaledDenominator binaryPoint sample := by
  unfold scaledDenominator
  split
  · exact sample.positive
  · exact Nat.mul_pos sample.positive (wordModulus_pos _)

/-- Round the nonnegative magnitude; equality takes the larger integer. -/
def roundAwayMagnitude (numerator denominator : Nat) : Nat :=
  if 2 * (numerator % denominator) < denominator then numerator / denominator
  else numerator / denominator + 1

theorem roundAwayMagnitude_below (n d : Nat) (h : 2 * (n % d) < d) :
    roundAwayMagnitude n d = n / d := by simp [roundAwayMagnitude, h]

theorem roundAwayMagnitude_at_or_above (n d : Nat) (h : d ≤ 2 * (n % d)) :
    roundAwayMagnitude n d = n / d + 1 := by
  simp [roundAwayMagnitude, Nat.not_lt.mpr h]

theorem roundAwayMagnitude_error (n d : Nat) (hd : 0 < d) :
    2 * n ≤ 2 * (d * roundAwayMagnitude n d) + d ∧
    2 * (d * roundAwayMagnitude n d) ≤ 2 * n + d := by
  have hq := Nat.div_add_mod n d
  have hr := Nat.mod_lt n hd
  unfold roundAwayMagnitude
  split <;> (try simp only [Nat.mul_add, Nat.mul_one]) <;> omega

def roundScaledAway (binaryPoint : Int) (sample : RationalSample) : Int :=
  let n := scaledNumerator binaryPoint sample
  let q := roundAwayMagnitude n.natAbs (scaledDenominator binaryPoint sample)
  if n < 0 then -(q : Int) else (q : Int)

def quantizeFixed (width : Nat) (binaryPoint : Int) (sample : RationalSample) : Nat :=
  encode width (saturateSigned width (roundScaledAway binaryPoint sample))

theorem quantizeFixed_bound (width : Nat) (binaryPoint : Int) (sample : RationalSample) :
    quantizeFixed width binaryPoint sample < wordModulus width := encode_bound _ _

theorem quantizeFixed_no_saturation (width : Nat) (bp : Int) (sample : RationalSample)
    (hw : 0 < width)
    (hlo : signedMin width ≤ roundScaledAway bp sample)
    (hhi : roundScaledAway bp sample ≤ signedMax width) :
    quantizeFixed width bp sample = encode width (roundScaledAway bp sample) := by
  rw [quantizeFixed, saturateSigned_in_range width _ hw hlo hhi]

/- The following floating reference is fully executable integer arithmetic. It
uses precision INCLUDING the implicit leading bit (Single = 8/24, half = 5/11).
NaNs are quieted to a canonical payload when a fraction bit exists; precision one
has no NaN encoding and maps this class to infinity. Signed zero and infinities
are retained. Every positive exponent/precision pair has an explicit reference,
including degenerate formats. These choices do not assert vendor legality or
infer unspecified System Generator defaults. -/

inductive FloatValue where
  | zero (negative : Bool)
  | finite (negative : Bool) (significand : Nat) (exponent : Int)
  | infinity (negative : Bool)
  | nan (negative : Bool) (payload : Nat)
  deriving DecidableEq, Repr

def floatFractionBits (precision : Nat) : Nat := precision - 1
def floatPayloadWidth (exponentBits precision : Nat) : Nat :=
  exponentBits + floatFractionBits precision
def floatWordWidth (exponentBits precision : Nat) : Nat :=
  1 + floatPayloadWidth exponentBits precision

theorem floatWordWidth_eq (exponentBits precision : Nat) (hp : 0 < precision) :
    floatWordWidth exponentBits precision = exponentBits + precision := by
  unfold floatWordWidth floatPayloadWidth floatFractionBits
  omega

def floatBias (exponentBits : Nat) : Int := (wordModulus (exponentBits - 1) : Int) - 1
def floatMaxExponentCode (exponentBits : Nat) : Nat := wordModulus exponentBits - 1

def assembleFloat (exponentBits precision : Nat) (negative : Bool)
    (exponentCode fraction : Nat) : Nat :=
  let f := floatFractionBits precision
  (if negative then wordModulus (floatPayloadWidth exponentBits precision) else 0) +
    (exponentCode % wordModulus exponentBits) * wordModulus f +
    fraction % wordModulus f

@[simp] theorem assembleFloat_zero (exponentBits precision : Nat) :
    assembleFloat exponentBits precision false 0 0 = 0 := by
  simp [assembleFloat]

theorem precision_one_no_nan_payload (exponentBits : Nat) (negative : Bool) :
    assembleFloat exponentBits 1 negative (floatMaxExponentCode exponentBits)
      (wordModulus (1 - 2)) =
    assembleFloat exponentBits 1 negative (floatMaxExponentCode exponentBits) 0 := by
  simp [assembleFloat, floatFractionBits, wordModulus]

theorem assembleFloat_bound (exponentBits precision : Nat) (negative : Bool)
    (exponentCode fraction : Nat) :
    assembleFloat exponentBits precision negative exponentCode fraction <
      wordModulus (floatWordWidth exponentBits precision) := by
  have he := Nat.mod_lt exponentCode (wordModulus_pos exponentBits)
  have hf := Nat.mod_lt fraction (wordModulus_pos (floatFractionBits precision))
  have hx := Nat.mul_le_mul_right (wordModulus (floatFractionBits precision))
    (Nat.succ_le_of_lt he)
  simp only [Nat.succ_mul] at hx
  have hm : wordModulus (floatPayloadWidth exponentBits precision) =
      wordModulus exponentBits * wordModulus (floatFractionBits precision) := by
    simp [floatPayloadWidth, wordModulus, Nat.pow_add]
  have hw : wordModulus (floatWordWidth exponentBits precision) =
      2 * wordModulus (floatPayloadWidth exponentBits precision) := by
    simpa [floatWordWidth, Nat.add_comm] using
      wordModulus_succ (floatPayloadWidth exponentBits precision)
  rw [hw, hm]
  cases negative <;>
    simp only [assembleFloat, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hm] <;> omega

def decodeFloat (exponentBits precision bits : Nat) : FloatValue :=
  let f := floatFractionBits precision
  let negative := bits / wordModulus (floatPayloadWidth exponentBits precision) % 2 == 1
  let ec := bits / wordModulus f % wordModulus exponentBits
  let frac := bits % wordModulus f
  if ec = 0 then
    if frac = 0 then .zero negative
    else .finite negative frac (1 - floatBias exponentBits - (f : Int))
  else if ec = floatMaxExponentCode exponentBits then
    if frac = 0 then .infinity negative else .nan negative frac
  else .finite negative (wordModulus f + frac)
      ((ec : Int) - floatBias exponentBits - (f : Int))

@[simp] theorem decodeFloat_zero (exponentBits precision : Nat) :
    decodeFloat exponentBits precision 0 = .zero false := by
  simp [decodeFloat]

/-- Nonnegative nearest-even division, with a declared tie rule. -/
def roundEvenMagnitude (numerator denominator : Nat) : Nat :=
  let q := numerator / denominator
  let twiceRemainder := 2 * (numerator % denominator)
  if twiceRemainder < denominator then q
  else if denominator < twiceRemainder then q + 1
  else if q % 2 = 0 then q else q + 1

@[simp] theorem roundEvenMagnitude_zero (denominator : Nat) :
    roundEvenMagnitude 0 denominator = 0 := by
  simp [roundEvenMagnitude]

theorem roundEvenMagnitude_below (n d : Nat) (h : 2 * (n % d) < d) :
    roundEvenMagnitude n d = n / d := by simp [roundEvenMagnitude, h]

theorem roundEvenMagnitude_above (n d : Nat) (h : d < 2 * (n % d)) :
    roundEvenMagnitude n d = n / d + 1 := by
  simp [roundEvenMagnitude, h, Nat.not_lt.mpr (Nat.le_of_lt h)]

theorem roundEvenMagnitude_tie_even (n d : Nat) (h : 2 * (n % d) = d)
    (he : n / d % 2 = 0) : roundEvenMagnitude n d = n / d := by
  simp [roundEvenMagnitude, h, he]

theorem roundEvenMagnitude_tie_odd (n d : Nat) (h : 2 * (n % d) = d)
    (he : n / d % 2 ≠ 0) : roundEvenMagnitude n d = n / d + 1 := by
  simp [roundEvenMagnitude, h, he]

theorem roundEvenMagnitude_error (n d : Nat) (hd : 0 < d) :
    2 * n ≤ 2 * (d * roundEvenMagnitude n d) + d ∧
    2 * (d * roundEvenMagnitude n d) ≤ 2 * n + d := by
  have hq := Nat.div_add_mod n d
  have hr := Nat.mod_lt n hd
  unfold roundEvenMagnitude
  dsimp
  split
  · omega
  · split
    · simp only [Nat.mul_add, Nat.mul_one]
      omega
    · split <;> (try simp only [Nat.mul_add, Nat.mul_one]) <;> omega

/-- Quantize `significand * 2^exponent` to units of `2^quantum`. -/
def roundDyadic (significand : Nat) (exponent quantum : Int) : Nat :=
  if quantum ≤ exponent then significand * wordModulus (exponent - quantum).toNat
  else roundEvenMagnitude significand (wordModulus (quantum - exponent).toNat)

@[simp] theorem roundDyadic_zero (exponent quantum : Int) :
    roundDyadic 0 exponent quantum = 0 := by
  simp [roundDyadic]

def encodeDyadic (exponentBits precision : Nat) (negative : Bool)
    (significand : Nat) (exponent : Int) : Nat :=
  if exponentBits = 0 ∨ precision = 0 then 0 else
  let f := floatFractionBits precision
  let minQuantum := 1 - floatBias exponentBits - (f : Int)
  let leadingExponent := (significand.log2 : Int) + exponent
  let quantum := max minQuantum (leadingExponent - (f : Int))
  let rounded := roundDyadic significand exponent quantum
  let carry := wordModulus precision ≤ rounded
  let rounded := if carry then rounded / 2 else rounded
  let quantum := if carry then quantum + 1 else quantum
  if rounded = 0 then assembleFloat exponentBits precision negative 0 0
  else if rounded < wordModulus f then
    assembleFloat exponentBits precision negative 0 rounded
  else
    let ec := quantum + (f : Int) + floatBias exponentBits
    if (floatMaxExponentCode exponentBits : Int) ≤ ec then
      assembleFloat exponentBits precision negative (floatMaxExponentCode exponentBits) 0
    else assembleFloat exponentBits precision negative ec.toNat rounded

@[simp] theorem encodeDyadic_zero (exponentBits precision : Nat) (exponent : Int) :
    encodeDyadic exponentBits precision false 0 exponent = 0 := by
  simp [encodeDyadic]

theorem encodeDyadic_bound (exponentBits precision : Nat) (negative : Bool)
    (significand : Nat) (exponent : Int) :
    encodeDyadic exponentBits precision negative significand exponent <
      wordModulus (floatWordWidth exponentBits precision) := by
  unfold encodeDyadic
  split
  · exact wordModulus_pos _
  · dsimp only
    split
    · split
      · exact assembleFloat_bound _ _ _ _ _
      · split
        · exact assembleFloat_bound _ _ _ _ _
        · split <;> exact assembleFloat_bound _ _ _ _ _
    · split
      · exact assembleFloat_bound _ _ _ _ _
      · split
        · exact assembleFloat_bound _ _ _ _ _
        · split <;> exact assembleFloat_bound _ _ _ _ _

def convertFloat (inputExp inputPrecision outputExp outputPrecision bits : Nat) : Nat :=
  match decodeFloat inputExp inputPrecision bits with
  | .zero sign => assembleFloat outputExp outputPrecision sign 0 0
  | .finite sign significand exponent =>
      encodeDyadic outputExp outputPrecision sign significand exponent
  | .infinity sign =>
      assembleFloat outputExp outputPrecision sign (floatMaxExponentCode outputExp) 0
  | .nan sign _ =>
      assembleFloat outputExp outputPrecision sign (floatMaxExponentCode outputExp)
        (wordModulus (outputPrecision - 2))

@[simp] theorem convertFloat_zero (ie ip oe op : Nat) :
    convertFloat ie ip oe op 0 = 0 := by
  simp [convertFloat]

def fixedToFloat (width : Nat) (binaryPoint : Int) (exponentBits precision bits : Nat) : Nat :=
  let value := signedDecode width bits
  encodeDyadic exponentBits precision (decide (value < 0)) value.natAbs (-binaryPoint)

@[simp] theorem fixedToFloat_zero (width : Nat) (bp : Int) (e p : Nat) :
    fixedToFloat width bp e p 0 = 0 := by
  simp [fixedToFloat]

theorem convertFloat_bound (ie ip oe op bits : Nat) :
    convertFloat ie ip oe op bits < wordModulus (floatWordWidth oe op) := by
  unfold convertFloat
  split
  · exact assembleFloat_bound _ _ _ _ _
  · exact encodeDyadic_bound _ _ _ _ _
  · exact assembleFloat_bound _ _ _ _ _
  · exact assembleFloat_bound _ _ _ _ _

theorem fixedToFloat_bound (width : Nat) (bp : Int) (e p bits : Nat) :
    fixedToFloat width bp e p bits < wordModulus (floatWordWidth e p) :=
  encodeDyadic_bound _ _ _ _ _

def toggleSign (payloadWidth bits : Nat) : Nat :=
  let m := wordModulus payloadWidth
  let word := bits % (2 * m)
  if word < m then word + m else word - m

def floatNegate (exponentBits precision bits : Nat) : Nat :=
  toggleSign (floatPayloadWidth exponentBits precision) bits

theorem toggleSign_bound (payloadWidth bits : Nat) :
    toggleSign payloadWidth bits < 2 * wordModulus payloadWidth := by
  have hp := wordModulus_pos payloadWidth
  have hb := Nat.mod_lt bits (by omega : 0 < 2 * wordModulus payloadWidth)
  unfold toggleSign
  dsimp only
  split <;> omega

theorem floatNegate_bound (exponentBits precision bits : Nat) :
    floatNegate exponentBits precision bits <
      wordModulus (floatWordWidth exponentBits precision) := by
  change toggleSign (floatPayloadWidth exponentBits precision) bits <
    wordModulus (1 + floatPayloadWidth exponentBits precision)
  rw [Nat.add_comm 1 (floatPayloadWidth exponentBits precision), wordModulus_succ]
  exact toggleSign_bound _ _

theorem toggleSign_involution (payloadWidth bits : Nat) :
    toggleSign payloadWidth (toggleSign payloadWidth bits) =
      bits % (2 * wordModulus payloadWidth) := by
  have hp := wordModulus_pos payloadWidth
  have hb := Nat.mod_lt bits (by omega : 0 < 2 * wordModulus payloadWidth)
  by_cases h : bits % (2 * wordModulus payloadWidth) < wordModulus payloadWidth
  · have ht : bits % (2 * wordModulus payloadWidth) + wordModulus payloadWidth <
        2 * wordModulus payloadWidth := by omega
    have hs : ¬ bits % (2 * wordModulus payloadWidth) + wordModulus payloadWidth <
        wordModulus payloadWidth := by omega
    simp only [toggleSign, h, ↓reduceIte, Nat.mod_eq_of_lt ht, hs]
    omega
  · have ht : bits % (2 * wordModulus payloadWidth) - wordModulus payloadWidth <
        2 * wordModulus payloadWidth := by omega
    have hs : bits % (2 * wordModulus payloadWidth) - wordModulus payloadWidth <
        wordModulus payloadWidth := by omega
    simp only [toggleSign, h, ↓reduceIte, Nat.mod_eq_of_lt ht, hs]
    omega

theorem floatNegate_involution (exponentBits precision bits : Nat) :
    floatNegate exponentBits precision (floatNegate exponentBits precision bits) =
      bits % (2 * wordModulus (floatPayloadWidth exponentBits precision)) :=
  toggleSign_involution _ _

theorem convertFloat_finite_formula (ie ip oe op bits sig : Nat) (sgn : Bool) (ex : Int)
    (h : decodeFloat ie ip bits = .finite sgn sig ex) :
    convertFloat ie ip oe op bits = encodeDyadic oe op sgn sig ex := by
  simp [convertFloat, h]

theorem convertFloat_zero_formula (ie ip oe op bits : Nat) (sgn : Bool)
    (h : decodeFloat ie ip bits = .zero sgn) :
    convertFloat ie ip oe op bits = assembleFloat oe op sgn 0 0 := by
  simp [convertFloat, h]

theorem convertFloat_infinity_formula (ie ip oe op bits : Nat) (sgn : Bool)
    (h : decodeFloat ie ip bits = .infinity sgn) :
    convertFloat ie ip oe op bits = assembleFloat oe op sgn (floatMaxExponentCode oe) 0 := by
  simp [convertFloat, h]

theorem convertFloat_nan_formula (ie ip oe op bits payload : Nat) (sgn : Bool)
    (h : decodeFloat ie ip bits = .nan sgn payload) :
    convertFloat ie ip oe op bits = assembleFloat oe op sgn (floatMaxExponentCode oe)
      (wordModulus (op - 2)) := by
  simp [convertFloat, h]

theorem fixed_half_away_witness :
    quantizeFixed 4 0 ⟨1, 2, by decide⟩ = 1 ∧
    quantizeFixed 4 0 ⟨-1, 2, by decide⟩ = 15 := by decide

theorem fixed_saturation_witness :
    quantizeFixed 4 0 ⟨100, 1, by decide⟩ = 7 ∧
    quantizeFixed 4 0 ⟨-100, 1, by decide⟩ = 8 := by decide

theorem fixed_negative_binary_point_witness :
    quantizeFixed 4 (-1) ⟨3, 1, by decide⟩ = 2 := by decide

theorem most_negative_saturation_witness : saturatingNegate 4 8 = 7 := by decide

theorem packed_lane_order_witness :
    packWords 32 4294967295 1 = 18446744069414584321 ∧
    unpackHigh 32 18446744069414584321 = 4294967295 ∧
    unpackLow 32 18446744069414584321 = 1 := by decide

theorem float_single_half_witness : convertFloat 8 24 5 11 1065353216 = 15360 := by decide

theorem float_tie_even_witness :
    convertFloat 8 24 5 11 1065357312 = 15360 ∧
    convertFloat 8 24 5 11 1065365504 = 15362 := by decide

theorem float_subnormal_witness :
    convertFloat 8 24 5 11 864026624 = 1 ∧
    convertFloat 8 24 5 11 855638016 = 0 ∧
    convertFloat 8 24 5 11 868220928 = 2 := by decide

theorem float_overflow_witness : convertFloat 8 24 5 11 1199566848 = 31744 := by decide

theorem float_signed_zero_witness :
    convertFloat 8 24 5 11 2147483648 = 32768 ∧ floatNegate 5 11 0 = 32768 := by decide

theorem fixed_to_single_witness :
    fixedToFloat 8 6 8 24 64 = 1065353216 ∧
    fixedToFloat 8 6 8 24 128 = 3221225472 := by decide

theorem positive_degenerate_format_witness :
    convertFloat 8 24 1 2 1065353216 = 1 ∧
    convertFloat 8 24 2 1 1065353216 = 1 := by decide

end Casper.Blocks.CosinFamily
