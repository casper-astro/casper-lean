import Std

/-!
# Resolved fixed-point arithmetic for fir_dbl_tap

All arithmetic is executable integer arithmetic. `truncate` is floor, as for
throwing away two's-complement low bits. The other modes round to nearest, with
named tie policies: away from zero, even, toward zero, odd, up, or down.
Widths and binary points are explicit. Zero-width words denote zero; a rational
factor with denominator zero is a total-model extension denoting zero. The
checked family adapter determines which resolved configurations are legal.
These definitions do not establish the defaults of a proprietary vendor block.
-/

namespace Casper.FirDblTap

inductive Quant where
  | truncate | roundInf | roundEven | roundZero | roundOdd | roundUp | roundDown
  deriving DecidableEq, Repr, Inhabited

inductive Overflow where
  | wrap | saturate
  deriving DecidableEq, Repr, Inhabited

structure Format where
  width : Nat
  signed : Bool
  bp : Int
  deriving DecidableEq, Repr, Inhabited

structure Word where
  format : Format
  bits : Nat
  deriving DecidableEq, Repr, Inhabited

structure Factor where
  num : Int
  den : Nat
  deriving DecidableEq, Repr, Inhabited

inductive Precision where
  | full
  | user (format : Format) (quant : Quant) (overflow : Overflow)
  deriving DecidableEq, Repr, Inhabited

/-- Integer power of two; the exponent is a bit count, not a binary point. -/
def pow2 (n : Nat) : Int := (2 ^ n : Nat)

private theorem nat_pow2_pos (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [Nat.pow_succ]; omega

theorem pow2_pos (n : Nat) : 0 < pow2 n := by
  have h := nat_pow2_pos n
  unfold pow2
  omega

theorem pow2_succ (n : Nat) : pow2 (n + 1) = 2 * pow2 n := by
  simp [pow2, Nat.pow_succ, Int.mul_comm]

theorem pow2_add (a b : Nat) : pow2 (a + b) = pow2 a * pow2 b := by
  simp [pow2, Nat.pow_add]

private theorem nat_pow2_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst a
    exact Nat.le_refl _
  | succ b ih =>
    by_cases hab : a ≤ b
    · have h' := ih hab
      have hp := nat_pow2_pos b
      simp only [Nat.pow_succ]
      omega
    · have ha : a = b + 1 := by omega
      subst a
      exact Nat.le_refl _

theorem pow2_mono {a b : Nat} (h : a ≤ b) : pow2 a ≤ pow2 b := by
  have hp := nat_pow2_mono h
  unfold pow2
  omega

/-- Euclidean division with independently selected nearest-tie policies. -/
def roundDiv (quant : Quant) (num : Int) (den : Nat) : Int :=
  if den = 0 then 0 else
  let q := num / (den : Int)
  let r := num % (den : Int)
  match quant with
  | .truncate => q
  | _ =>
    if 2 * r < (den : Int) then q
    else if (den : Int) < 2 * r then q + 1
    else match quant with
      | .truncate => q
      | .roundInf => if num < 0 then q else q + 1
      | .roundEven => if q % 2 = 0 then q else q + 1
      | .roundZero => if num < 0 then q + 1 else q
      | .roundOdd => if q % 2 = 0 then q + 1 else q
      | .roundUp => q + 1
      | .roundDown => q

/-- Change a code's binary point without changing its represented real value
except for the explicitly selected low-bit quantization. -/
def requant (quant : Quant) (fromBp toBp : Int) (code : Int) : Int :=
  if fromBp ≤ toBp then code * pow2 (toBp - fromBp).toNat
  else roundDiv quant code (2 ^ (fromBp - toBp).toNat)

/-- Mathematical signed/unsigned residue decoding, including width zero. -/
def wrap (format : Format) (code : Int) : Int :=
  if format.width = 0 then 0 else
  let r := code % pow2 format.width
  if format.signed then
    if r < pow2 (format.width - 1) then r else r - pow2 format.width
  else r

def lower (format : Format) : Int :=
  if format.width = 0 then 0 else
  if format.signed then -pow2 (format.width - 1) else 0

def upper (format : Format) : Int :=
  if format.width = 0 then 0 else
  if format.signed then pow2 (format.width - 1) - 1 else pow2 format.width - 1

/-- Overflow preparation. Wrap reduction is performed by `encode`/`decode`;
saturation clamps before that reduction. -/
def fit (format : Format) (overflow : Overflow) (code : Int) : Int :=
  match overflow with
  | .wrap => code
  | .saturate => max (lower format) (min (upper format) code)

/-- Canonical bit encoding. Negative integers use Euclidean residue, never
`Int.toNat` before taking the residue. -/
def encode (format : Format) (overflow : Overflow) (code : Int) : Word :=
  ⟨format, (fit format overflow code % pow2 format.width).toNat⟩

/-- Normalize arbitrary raw bits before signed decoding. -/
def decode (word : Word) : Int := wrap word.format (word.bits : Int)

/-- Exact rational-to-fixed-point coefficient code. `den = 0` denotes zero in
this total extension; it is not a claim that MATLAB accepts division by zero. -/
def factorCode (format : Format) (quant : Quant) (factor : Factor) : Int :=
  if factor.den = 0 then 0 else
  if 0 ≤ format.bp then
    roundDiv quant (factor.num * pow2 format.bp.toNat) factor.den
  else
    roundDiv quant factor.num (factor.den * 2 ^ (-format.bp).toNat)

def coefficient (format : Format) (quant : Quant) (overflow : Overflow)
    (factor : Factor) : Word :=
  encode format overflow (factorCode format quant factor)

/-- Headroom after binary-point alignment and unsigned-to-signed extension. -/
def alignedWidth (word : Word) (bp : Int) : Nat :=
  word.format.width + (bp - word.format.bp).toNat +
    (if word.format.signed then 0 else 1)

def fullAddFormat (x y : Word) : Format :=
  let bp := max x.format.bp y.format.bp
  ⟨1 + max (alignedWidth x bp) (alignedWidth y bp), true, bp⟩

def fullMulFormat (x y : Word) : Format :=
  ⟨x.format.width + y.format.width + 2, true, x.format.bp + y.format.bp⟩

def alignedCode (word : Word) (bp : Int) : Int :=
  decode word * pow2 (bp - word.format.bp).toNat

/-- Primitive implementation helper: the full result is converted only when a
user-defined format has actually been selected. -/
def emitArithmetic (fullFormat : Format) (precision : Precision) (code : Int) : Word :=
  match precision with
  | .full => encode fullFormat .wrap code
  | .user format quant overflow =>
    encode format overflow (requant quant fullFormat.bp format.bp code)

def addValue (sub : Bool) (precision : Precision) (x y : Word) : Word :=
  let f := fullAddFormat x y
  let a := alignedCode x f.bp
  let b := alignedCode y f.bp
  emitArithmetic f precision (if sub then a - b else a + b)

def mulValue (precision : Precision) (x y : Word) : Word :=
  emitArithmetic (fullMulFormat x y) precision (decode x * decode y)

/-- Direct arithmetic contract, independent of the executable circuit evaluator
and of `addValue`/`emitArithmetic`. Only the integer encoding/quantizer is shared. -/
def addSpec (sub : Bool) (precision : Precision) (x y : Word) : Word :=
  let bp := max x.format.bp y.format.bp
  let a := decode x * pow2 (bp - x.format.bp).toNat
  let b := decode y * pow2 (bp - y.format.bp).toNat
  let code := if sub then a - b else a + b
  match precision with
  | .full =>
    encode ⟨1 + max (alignedWidth x bp) (alignedWidth y bp), true, bp⟩ .wrap code
  | .user format quant overflow =>
    encode format overflow (requant quant bp format.bp code)

/-- Direct multiplication contract, independent of the executable circuit. -/
def mulSpec (precision : Precision) (x y : Word) : Word :=
  match precision with
  | .full =>
    encode ⟨x.format.width + y.format.width + 2, true, x.format.bp + y.format.bp⟩
      .wrap (decode x * decode y)
  | .user format quant overflow =>
    encode format overflow
      (requant quant (x.format.bp + y.format.bp) format.bp (decode x * decode y))

theorem addValue_eq_spec (sub : Bool) (precision : Precision) (x y : Word) :
    addValue sub precision x y = addSpec sub precision x y := by
  cases precision <;> rfl

theorem mulValue_eq_spec (precision : Precision) (x y : Word) :
    mulValue precision x y = mulSpec precision x y := by
  cases precision <;> rfl

theorem encode_format (format : Format) (overflow : Overflow) (code : Int) :
    (encode format overflow code).format = format := rfl

theorem encode_canonical (format : Format) (overflow : Overflow) (code : Int) :
    (encode format overflow code).bits < 2 ^ format.width := by
  have hp := pow2_pos format.width
  have hn := Int.emod_nonneg (fit format overflow code) (by omega : pow2 format.width ≠ 0)
  have hl := Int.emod_lt_of_pos (fit format overflow code) hp
  change (fit format overflow code % pow2 format.width).toNat < 2 ^ format.width
  rw [Int.toNat_lt hn]
  exact hl

theorem wrap_residue (format : Format) (code : Int) :
    wrap format (code % pow2 format.width) = wrap format code := by
  simp [wrap]

theorem decode_encode (format : Format) (overflow : Overflow) (code : Int) :
    decode (encode format overflow code) = wrap format (fit format overflow code) := by
  have hp := pow2_pos format.width
  have hn := Int.emod_nonneg (fit format overflow code) (by omega : pow2 format.width ≠ 0)
  simp only [decode, encode, Int.toNat_of_nonneg hn]
  exact wrap_residue format (fit format overflow code)

theorem lower_nonpos (format : Format) : lower format ≤ 0 := by
  have hp := pow2_pos (format.width - 1)
  unfold lower
  split
  · omega
  · split <;> omega

theorem upper_nonneg (format : Format) : 0 ≤ upper format := by
  have hp := pow2_pos (format.width - 1)
  have hm := pow2_pos format.width
  unfold upper
  split
  · omega
  · split <;> omega

theorem fit_zero (format : Format) (overflow : Overflow) : fit format overflow 0 = 0 := by
  cases overflow with
  | wrap => rfl
  | saturate =>
    unfold fit
    rw [Int.min_eq_right (upper_nonneg format), Int.max_eq_right (lower_nonpos format)]

theorem encode_zero (format : Format) (overflow : Overflow) :
    encode format overflow 0 = ⟨format, 0⟩ := by
  simp [encode, fit_zero]

theorem roundDiv_zero_denominator (quant : Quant) (num : Int) :
    roundDiv quant num 0 = 0 := by simp [roundDiv]

theorem roundDiv_unit_denominator (quant : Quant) (num : Int) :
    roundDiv quant num 1 = num := by
  cases quant <;> simp [roundDiv]

theorem roundDiv_zero (quant : Quant) (den : Nat) : roundDiv quant 0 den = 0 := by
  by_cases h : den = 0
  · simp [roundDiv, h]
  · cases quant <;> simp [roundDiv, h]

theorem requant_zero (quant : Quant) (fromBp toBp : Int) :
    requant quant fromBp toBp 0 = 0 := by
  simp [requant, roundDiv_zero]

theorem requant_same_bp (quant : Quant) (bp code : Int) :
    requant quant bp bp code = code := by
  simp [requant, pow2]

theorem factorCode_zero_denominator (format : Format) (quant : Quant) (num : Int) :
    factorCode format quant ⟨num, 0⟩ = 0 := by simp [factorCode]

theorem factorCode_zero_numerator (format : Format) (quant : Quant) (den : Nat) :
    factorCode format quant ⟨0, den⟩ = 0 := by
  simp [factorCode, roundDiv_zero]

theorem coefficient_zero (format : Format) (quant : Quant) (overflow : Overflow)
    (den : Nat) : coefficient format quant overflow ⟨0, den⟩ = ⟨format, 0⟩ := by
  simp [coefficient, factorCode_zero_numerator, encode_zero]

theorem coefficient_decode (format : Format) (quant : Quant) (overflow : Overflow)
    (factor : Factor) : decode (coefficient format quant overflow factor) =
      wrap format (fit format overflow (factorCode format quant factor)) := by
  exact decode_encode format overflow (factorCode format quant factor)

theorem coefficient_canonical (format : Format) (quant : Quant) (overflow : Overflow)
    (factor : Factor) : (coefficient format quant overflow factor).bits < 2 ^ format.width :=
  encode_canonical format overflow (factorCode format quant factor)

theorem addValue_format (sub : Bool) (precision : Precision) (x y : Word) :
    (addValue sub precision x y).format =
      match precision with | .full => fullAddFormat x y | .user f _ _ => f := by
  cases precision <;> rfl

theorem mulValue_format (precision : Precision) (x y : Word) :
    (mulValue precision x y).format =
      match precision with | .full => fullMulFormat x y | .user f _ _ => f := by
  cases precision <;> rfl

theorem addValue_canonical (sub : Bool) (precision : Precision) (x y : Word) :
    (addValue sub precision x y).bits < 2 ^ (addValue sub precision x y).format.width := by
  cases precision <;> exact encode_canonical _ _ _

theorem mulValue_canonical (precision : Precision) (x y : Word) :
    (mulValue precision x y).bits < 2 ^ (mulValue precision x y).format.width := by
  cases precision <;> exact encode_canonical _ _ _

theorem addValue_full_decode (sub : Bool) (x y : Word) :
    decode (addValue sub .full x y) =
      wrap (fullAddFormat x y)
        (if sub then alignedCode x (fullAddFormat x y).bp - alignedCode y (fullAddFormat x y).bp
          else alignedCode x (fullAddFormat x y).bp + alignedCode y (fullAddFormat x y).bp) := by
  exact decode_encode _ .wrap _

theorem addValue_user_decode (sub : Bool) (format : Format) (quant : Quant)
    (overflow : Overflow) (x y : Word) :
    decode (addValue sub (.user format quant overflow) x y) =
      wrap format (fit format overflow
        (requant quant (max x.format.bp y.format.bp) format.bp
          (if sub then alignedCode x (max x.format.bp y.format.bp) - alignedCode y (max x.format.bp y.format.bp)
            else alignedCode x (max x.format.bp y.format.bp) + alignedCode y (max x.format.bp y.format.bp)))) := by
  exact decode_encode _ _ _

theorem mulValue_full_decode (x y : Word) :
    decode (mulValue .full x y) = wrap (fullMulFormat x y) (decode x * decode y) := by
  exact decode_encode _ .wrap _

theorem mulValue_user_decode (format : Format) (quant : Quant) (overflow : Overflow)
    (x y : Word) : decode (mulValue (.user format quant overflow) x y) =
      wrap format (fit format overflow
        (requant quant (x.format.bp + y.format.bp) format.bp (decode x * decode y))) := by
  exact decode_encode _ _ _

/-- All seven rounding policies at the positive half-integer 3/2. -/
theorem rounding_positive_ties (quant : Quant) : roundDiv quant 3 2 =
    match quant with
    | .truncate => 1 | .roundInf => 2 | .roundEven => 2 | .roundZero => 1
    | .roundOdd => 1 | .roundUp => 2 | .roundDown => 1 := by
  cases quant <;> decide

/-- All seven policies at -3/2; detects a wrong truncation sign or tie priority. -/
theorem rounding_negative_ties (quant : Quant) : roundDiv quant (-3) 2 =
    match quant with
    | .truncate => -2 | .roundInf => -2 | .roundEven => -2 | .roundZero => -1
    | .roundOdd => -1 | .roundUp => -1 | .roundDown => -2 := by
  cases quant <;> decide

/-- The second parity distinguishes even and odd tie-breaking. -/
theorem rounding_even_odd_ties :
    roundDiv .roundEven 5 2 = 2 ∧ roundDiv .roundOdd 5 2 = 3 ∧
    roundDiv .roundEven (-5) 2 = -2 ∧ roundDiv .roundOdd (-5) 2 = -3 := by decide

theorem coefficient_negative_witness :
    decode (coefficient ⟨8, true, 4⟩ .truncate .wrap ⟨-3, 2⟩) = -24 ∧
    (coefficient ⟨8, true, 4⟩ .truncate .wrap ⟨-3, 2⟩).bits = 232 := by decide

theorem coefficient_positive_witness :
    decode (coefficient ⟨8, true, 4⟩ .truncate .wrap ⟨3, 2⟩) = 24 := by decide

theorem wrap_saturate_positive_witness :
    decode (encode ⟨3, true, 0⟩ .wrap 5) = -3 ∧
    decode (encode ⟨3, true, 0⟩ .saturate 5) = 3 := by decide

theorem wrap_saturate_negative_witness :
    decode (encode ⟨3, true, 0⟩ .wrap (-5)) = 3 ∧
    decode (encode ⟨3, true, 0⟩ .saturate (-5)) = -4 := by decide

theorem unsigned_sign_witness :
    decode ⟨⟨3, false, 0⟩, 7⟩ = 7 ∧ decode ⟨⟨3, true, 0⟩, 7⟩ = -1 := by decide

theorem zero_width_decode (signed : Bool) (bp : Int) (bits : Nat) :
    decode ⟨⟨0, signed, bp⟩, bits⟩ = 0 := by simp [decode, wrap]


/-- Explicit integer laws for both scaling directions and both overflow modes. -/
theorem scaling_laws (f : Format) (q : Quant) (x : Factor) (a b z : Int) :
    factorCode f q x =
      (if x.den = 0 then 0 else if 0 ≤ f.bp then
         roundDiv q (x.num * (2 ^ f.bp.toNat : Nat)) x.den
       else roundDiv q x.num (x.den * 2 ^ (-f.bp).toNat)) ∧
    requant q a b z =
      (if a ≤ b then z * (2 ^ (b-a).toNat : Nat) else roundDiv q z (2 ^ (a-b).toNat)) ∧
    fit f .wrap z = z ∧ fit f .saturate z = max (lower f) (min (upper f) z) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem rounding_intervals (q : Quant) (n : Int) (d : Nat) (hd : d ≠ 0) :
    roundDiv q n d =
      if q = .truncate ∨ 2 * (n % (d : Int)) < (d : Int) then n / (d : Int)
      else if (d : Int) < 2 * (n % (d : Int)) then n / (d : Int) + 1
      else
        let k := n / (d : Int)
        match q with
        | .roundInf => if n < 0 then k else k + 1
        | .roundEven => if k % 2 = 0 then k else k + 1
        | .roundOdd => if k % 2 = 0 then k + 1 else k
        | .roundZero => if n < 0 then k + 1 else k
        | .roundUp => k + 1
        | _ => k := by
  cases q <;> simp [roundDiv, hd]

theorem word_ranges (w : Nat) (s : Bool) (bp z : Int) :
    lower ⟨w,s,bp⟩ = (if w = 0 then 0 else if s then -pow2 (w-1) else 0) ∧
    upper ⟨w,s,bp⟩ = (if w = 0 then 0 else if s then pow2 (w-1)-1 else pow2 w-1) ∧
    wrap ⟨w,s,bp⟩ z = (if w = 0 then 0 else
      let residue := z % pow2 w
      if s then if residue < pow2 (w-1) then residue else residue - pow2 w else residue) :=
  ⟨rfl,rfl,rfl⟩
end Casper.FirDblTap
