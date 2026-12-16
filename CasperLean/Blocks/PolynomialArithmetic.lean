import CasperLean.Blocks.PolynomialConfig

/-!
Exact fixed-point arithmetic for the polynomial family.

A dyadic `(n,b)` denotes `n * 2^(-b)`; no restriction is placed on the
binary point. Full-precision arithmetic preserves this exact representation.
Conversions operate on integer quotient/remainder pairs and return finite
two's-complement or unsigned words. The relational rounding specification
does not call the conversion implementation or use integer division.

The pinned initializer fixes convx to Signed/Truncate/Wrap and all multipliers
to Full. It does not fix AddSub operation/precision or final signedness.
Those choices are explicit parameters of the enclosing resolved model.
-/

namespace Casper.Polynomial

def pow2 (n : Nat) : Int := ((2 : Nat) ^ n : Nat)

theorem pow2_pos (n : Nat) : 0 < pow2 n := by
  have h : 0 < (2 : Nat) ^ n := Nat.pow_pos (by decide)
  unfold pow2
  omega

@[simp] theorem pow2_zero : pow2 0 = 1 := rfl

theorem pow2_succ (n : Nat) : pow2 (n + 1) = 2 * pow2 n := by
  simp [pow2, Nat.pow_succ, Int.mul_comm]

theorem pow2_add (n m : Nat) : pow2 (n + m) = pow2 n * pow2 m := by
  simp [pow2, Nat.pow_add]

theorem pow2_mono {m n : Nat} (h : m ≤ n) : pow2 m ≤ pow2 n := by
  have hp := pow2_pos (n - m)
  have hq := pow2_pos m
  have hm := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ pow2 (n - m) by omega)
    (Int.le_of_lt hq)
  have he : n = m + (n - m) := by omega
  rw [he, pow2_add]
  simpa using hm

structure Format where
  width : Nat
  signed : Bool
  binPt : Int
  deriving DecidableEq, Repr

structure Word where
  format : Format
  raw : Nat
  deriving DecidableEq, Repr

structure Dyadic where
  numerator : Int
  binPt : Int
  deriving DecidableEq, Repr

def modulus (f : Format) : Int := pow2 f.width
def halfRange (f : Format) : Int := pow2 (f.width - 1)
def lowerBound (f : Format) : Int := if f.signed then -halfRange f else 0
def upperBound (f : Format) : Int :=
  if f.signed then halfRange f - 1 else modulus f - 1

def Fits (f : Format) (n : Int) : Prop := lowerBound f ≤ n ∧ n ≤ upperBound f

instance (f : Format) (n : Int) : Decidable (Fits f n) := inferInstanceAs
  (Decidable (lowerBound f ≤ n ∧ n ≤ upperBound f))

def encode (f : Format) (n : Int) : Word := ⟨f, (n % modulus f).toNat⟩

def decode (w : Word) : Int :=
  let r := (w.raw : Int) % modulus w.format
  if w.format.signed && decide (halfRange w.format ≤ r) then
    r - modulus w.format
  else r

def wordValue (w : Word) : Dyadic := ⟨decode w, w.format.binPt⟩

def Dyadic.ofInt (n : Int) : Dyadic := ⟨n, 0⟩

def Dyadic.mul (a b : Dyadic) : Dyadic :=
  ⟨a.numerator * b.numerator, a.binPt + b.binPt⟩

def liftNumerator (x : Dyadic) (b : Int) : Int :=
  x.numerator * pow2 (b - x.binPt).toNat

def Dyadic.add (a b : Dyadic) : Dyadic :=
  ⟨liftNumerator a (max a.binPt b.binPt) + liftNumerator b (max a.binPt b.binPt),
   max a.binPt b.binPt⟩

def Dyadic.sub (a b : Dyadic) : Dyadic :=
  ⟨liftNumerator a (max a.binPt b.binPt) - liftNumerator b (max a.binPt b.binPt),
   max a.binPt b.binPt⟩

theorem dyadic_mul_exact (a b : Dyadic) :
    (a.mul b).numerator = a.numerator * b.numerator ∧
    (a.mul b).binPt = a.binPt + b.binPt := ⟨rfl, rfl⟩

theorem dyadic_add_exact (a b : Dyadic) :
    (a.add b).binPt = max a.binPt b.binPt ∧
    (a.add b).numerator =
      a.numerator * pow2 (max a.binPt b.binPt - a.binPt).toNat +
      b.numerator * pow2 (max a.binPt b.binPt - b.binPt).toNat := ⟨rfl, rfl⟩

theorem dyadic_sub_exact (a b : Dyadic) :
    (a.sub b).binPt = max a.binPt b.binPt ∧
    (a.sub b).numerator =
      a.numerator * pow2 (max a.binPt b.binPt - a.binPt).toNat -
      b.numerator * pow2 (max a.binPt b.binPt - b.binPt).toNat := ⟨rfl, rfl⟩

theorem Dyadic.mul_assoc (a b c : Dyadic) : (a.mul b).mul c = a.mul (b.mul c) := by
  cases a; cases b; cases c
  simp [Dyadic.mul, Int.mul_assoc, Int.add_assoc]

theorem Dyadic.mul_comm (a b : Dyadic) : a.mul b = b.mul a := by
  cases a; cases b
  simp [Dyadic.mul, Int.mul_comm, Int.add_comm]

@[simp] theorem Dyadic.mul_one (a : Dyadic) : a.mul (.ofInt 1) = a := by
  cases a
  simp [Dyadic.mul, Dyadic.ofInt]

@[simp] theorem Dyadic.one_mul (a : Dyadic) : (Dyadic.ofInt 1).mul a = a := by
  rw [Dyadic.mul_comm, Dyadic.mul_one]

@[simp] theorem Dyadic.int_mul (a b : Int) :
    (Dyadic.ofInt a).mul (.ofInt b) = .ofInt (a * b) := by
  simp [Dyadic.mul, Dyadic.ofInt]

@[simp] theorem Dyadic.int_add (a b : Int) :
    (Dyadic.ofInt a).add (.ofInt b) = .ofInt (a + b) := by
  simp [Dyadic.add, Dyadic.ofInt, liftNumerator]

@[simp] theorem Dyadic.int_sub (a b : Int) :
    (Dyadic.ofInt a).sub (.ofInt b) = .ofInt (a - b) := by
  simp [Dyadic.sub, Dyadic.ofInt, liftNumerator]

def chooseRounded (q : Quantization) (n d a r : Int) : Int :=
  match q with
  | .truncate => a
  | .nearestAway =>
      if 2 * r < d then a else if d < 2 * r then a + 1
      else if n < 0 then a else a + 1
  | .nearestEven =>
      if 2 * r < d then a else if d < 2 * r then a + 1
      else if a % 2 = 0 then a else a + 1

def roundDiv (q : Quantization) (n d : Int) : Int :=
  chooseRounded q n d (n / d) (n % d)

/- The relation refers only to a Euclidean decomposition and comparisons.
   In particular it does not use roundDiv, chooseRounded, or integer division. -/
def RoundingChoice (q : Quantization) (n d a r z : Int) : Prop :=
  match q with
  | .truncate => z = a
  | .nearestAway =>
      (2 * r < d ∧ z = a) ∨ (d < 2 * r ∧ z = a + 1) ∨
      (2 * r = d ∧ ((n < 0 ∧ z = a) ∨ (0 ≤ n ∧ z = a + 1)))
  | .nearestEven =>
      (2 * r < d ∧ z = a) ∨ (d < 2 * r ∧ z = a + 1) ∨
      (2 * r = d ∧ ((a % 2 = 0 ∧ z = a) ∨ (a % 2 ≠ 0 ∧ z = a + 1)))

def Rounded (q : Quantization) (n d z : Int) : Prop :=
  ∃ a r : Int, r + d * a = n ∧ 0 ≤ r ∧ r < d ∧ RoundingChoice q n d a r z

theorem roundingChoice_iff (q : Quantization) (n d a r z : Int) :
    RoundingChoice q n d a r z ↔ chooseRounded q n d a r = z := by
  cases q with
  | truncate => simp [RoundingChoice, chooseRounded, eq_comm]
  | nearestAway =>
      by_cases hl : 2 * r < d <;> by_cases hg : d < 2 * r <;>
        by_cases hn : n < 0 <;>
        simp_all [RoundingChoice, chooseRounded] <;> omega
  | nearestEven =>
      by_cases hl : 2 * r < d <;> by_cases hg : d < 2 * r <;>
        by_cases he : a % 2 = 0 <;>
        simp_all [RoundingChoice, chooseRounded] <;> omega

theorem roundDiv_iff (q : Quantization) (n d z : Int) (hd : 0 < d) :
    Rounded q n d z ↔ roundDiv q n d = z := by
  constructor
  · rintro ⟨a, r, heq, hlo, hhi, hc⟩
    have hqr := (Int.ediv_emod_unique hd).mpr ⟨heq, hlo, hhi⟩
    unfold roundDiv
    rw [hqr.1, hqr.2]
    exact (roundingChoice_iff q n d a r z).mp hc
  · intro hz
    refine ⟨n / d, n % d, Int.emod_add_mul_ediv n d,
      Int.emod_nonneg n (Int.ne_of_gt hd), Int.emod_lt_of_pos n hd, ?_⟩
    exact (roundingChoice_iff q n d (n / d) (n % d) z).mpr hz

theorem roundDiv_correct (q : Quantization) (n d : Int) (hd : 0 < d) :
    Rounded q n d (roundDiv q n d) := (roundDiv_iff q n d _ hd).mpr rfl

theorem rounded_unique (q : Quantization) (n d u v : Int) (hd : 0 < d)
    (hu : Rounded q n d u) (hv : Rounded q n d v) : u = v := by
  have h₁ := (roundDiv_iff q n d u hd).mp hu
  have h₂ := (roundDiv_iff q n d v hd).mp hv
  omega

theorem truncate_error_bound (n d : Int) (hd : 0 < d) :
    roundDiv .truncate n d * d ≤ n ∧
    n < (roundDiv .truncate n d + 1) * d := by
  have h₀ := Int.emod_nonneg n (Int.ne_of_gt hd)
  have h₁ := Int.emod_lt_of_pos n hd
  have h₂ := Int.emod_add_mul_ediv n d
  simp only [roundDiv, chooseRounded]
  rw [Int.add_mul, Int.one_mul, Int.mul_comm (n / d) d]
  omega

theorem rounded_nearest_error_bound (q : Quantization) (n d z : Int)
    (hq : q ≠ .truncate) (h : Rounded q n d z) :
    -d ≤ 2 * (z * d - n) ∧ 2 * (z * d - n) ≤ d := by
  rcases h with ⟨a, r, heq, hlo, hhi, hc⟩
  cases q with
  | truncate => exact False.elim (hq rfl)
  | nearestAway =>
      simp only [RoundingChoice] at hc
      rcases hc with ⟨hl, hz⟩ | ⟨hg, hz⟩ | ⟨ht, ⟨_, hz⟩ | ⟨_, hz⟩⟩
      all_goals rw [hz]
      all_goals simp only [Int.add_mul, Int.one_mul, Int.mul_comm a d]
      all_goals omega
  | nearestEven =>
      simp only [RoundingChoice] at hc
      rcases hc with ⟨hl, hz⟩ | ⟨hg, hz⟩ | ⟨ht, ⟨_, hz⟩ | ⟨_, hz⟩⟩
      all_goals rw [hz]
      all_goals simp only [Int.add_mul, Int.one_mul, Int.mul_comm a d]
      all_goals omega

theorem roundDiv_nearest_error_bound (q : Quantization) (n d : Int)
    (hq : q ≠ .truncate) (hd : 0 < d) :
    -d ≤ 2 * (roundDiv q n d * d - n) ∧
    2 * (roundDiv q n d * d - n) ≤ d :=
  rounded_nearest_error_bound q n d _ hq (roundDiv_correct q n d hd)

@[simp] theorem roundDiv_one (q : Quantization) (n : Int) : roundDiv q n 1 = n := by
  cases q <;> simp [roundDiv, chooseRounded]

theorem roundDiv_zero (q : Quantization) (d : Int) (hd : 0 < d) : roundDiv q 0 d = 0 := by
  cases q <;> simp [roundDiv, chooseRounded, hd]

def scaleNumerator (x : Dyadic) (b : Int) : Int :=
  if x.binPt ≤ b then x.numerator * pow2 (b - x.binPt).toNat else x.numerator

def scaleDenominator (x : Dyadic) (b : Int) : Int :=
  if x.binPt ≤ b then 1 else pow2 (x.binPt - b).toNat

theorem scaleDenominator_pos (x : Dyadic) (b : Int) : 0 < scaleDenominator x b := by
  unfold scaleDenominator
  split
  · omega
  · exact pow2_pos _

def quantizedCode (f : Format) (q : Quantization) (x : Dyadic) : Int :=
  roundDiv q (scaleNumerator x f.binPt) (scaleDenominator x f.binPt)

theorem quantizedCode_correct (f : Format) (q : Quantization) (x : Dyadic) :
    Rounded q (scaleNumerator x f.binPt) (scaleDenominator x f.binPt)
      (quantizedCode f q x) := roundDiv_correct q _ _ (scaleDenominator_pos x _)

theorem quantizedCode_same_binary_point (f : Format) (q : Quantization) (x : Dyadic)
    (hb : x.binPt = f.binPt) : quantizedCode f q x = x.numerator := by
  simp [quantizedCode, scaleNumerator, scaleDenominator, hb]

theorem quantizedCode_zero (f : Format) (q : Quantization) (x : Dyadic)
    (hz : x.numerator = 0) : quantizedCode f q x = 0 := by
  have hs : scaleNumerator x f.binPt = 0 := by simp [scaleNumerator, hz]
  unfold quantizedCode
  rw [hs, roundDiv_zero q _ (scaleDenominator_pos x f.binPt)]

def clampCode (f : Format) (n : Int) : Int :=
  if n < lowerBound f then lowerBound f else if upperBound f < n then upperBound f else n

def finishConversion (f : Format) (o : Overflow) (n : Int) : Option Word :=
  match o with
  | .wrap => some (encode f n)
  | .saturate => some (encode f (clampCode f n))
  | .error => if Fits f n then some (encode f n) else none

def convert (f : Format) (q : Quantization) (o : Overflow) (x : Dyadic) : Option Word :=
  finishConversion f o (quantizedCode f q x)

def castValue (f : Format) (q : Quantization) (o : Overflow) (x : Dyadic) : Option Dyadic :=
  (convert f q o x).map wordValue

def OverflowResult (f : Format) (o : Overflow) (n : Int) (w : Option Word) : Prop :=
  match o with
  | .wrap => ∃ v, w = some v ∧ v.format = f ∧ v.raw = (n % modulus f).toNat
  | .saturate => ∃ v, w = some v ∧ v.format = f ∧
      ((n < lowerBound f ∧ v.raw = (lowerBound f % modulus f).toNat) ∨
       (upperBound f < n ∧ ¬ n < lowerBound f ∧
         v.raw = (upperBound f % modulus f).toNat) ∨
       (lowerBound f ≤ n ∧ n ≤ upperBound f ∧ v.raw = (n % modulus f).toNat))
  | .error => (¬ Fits f n ∧ w = none) ∨
      (Fits f n ∧ ∃ v, w = some v ∧ v.format = f ∧ v.raw = (n % modulus f).toNat)

def ConversionSpec (f : Format) (q : Quantization) (o : Overflow)
    (x : Dyadic) (w : Option Word) : Prop :=
  ∃ z : Int, Rounded q (scaleNumerator x f.binPt) (scaleDenominator x f.binPt) z ∧
    OverflowResult f o z w

theorem finishConversion_correct (f : Format) (o : Overflow) (n : Int) :
    OverflowResult f o n (finishConversion f o n) := by
  cases o with
  | wrap => exact ⟨encode f n, rfl, rfl, rfl⟩
  | saturate =>
      refine ⟨encode f (clampCode f n), rfl, rfl, ?_⟩
      by_cases hl : n < lowerBound f
      · exact Or.inl ⟨hl, by simp [encode, clampCode, hl]⟩
      · by_cases hu : upperBound f < n
        · exact Or.inr (Or.inl ⟨hu, hl, by simp [encode, clampCode, hl, hu]⟩)
        · exact Or.inr (Or.inr ⟨by omega, by omega, by simp [encode, clampCode, hl, hu]⟩)
  | error =>
      by_cases h : Fits f n
      · exact Or.inr ⟨h, encode f n, by simp [finishConversion, h], rfl, rfl⟩
      · exact Or.inl ⟨h, by simp [finishConversion, h]⟩

theorem convert_correct (f : Format) (q : Quantization) (o : Overflow) (x : Dyadic) :
    ConversionSpec f q o x (convert f q o x) :=
  ⟨quantizedCode f q x, quantizedCode_correct f q x, finishConversion_correct f o _⟩

theorem encode_width (f : Format) (n : Int) : (encode f n).raw < 2 ^ f.width := by
  have hp := pow2_pos f.width
  have hlo := Int.emod_nonneg n (Int.ne_of_gt hp)
  have hhi := Int.emod_lt_of_pos n hp
  simp only [encode, modulus, pow2] at *
  omega

theorem modulus_eq_twice_half (f : Format) (hw : 0 < f.width) :
    modulus f = 2 * halfRange f := by
  calc
    modulus f = pow2 ((f.width - 1) + 1) := by
      unfold modulus
      congr 1
      omega
    _ = 2 * halfRange f := pow2_succ _

theorem decode_encode_formula (f : Format) (n : Int) :
    decode (encode f n) =
      if f.signed && decide (halfRange f ≤ n % modulus f) then
        n % modulus f - modulus f else n % modulus f := by
  have hlo : 0 ≤ n % modulus f := Int.emod_nonneg n (Int.ne_of_gt (pow2_pos f.width))
  have hc : (((n % modulus f).toNat : Nat) : Int) = n % modulus f := by omega
  simp [decode, encode, hc]

theorem decode_encode_of_fits (f : Format) (n : Int) (hw : 0 < f.width)
    (hn : Fits f n) : decode (encode f n) = n := by
  rcases hn with ⟨hlo, hhi⟩
  have hp := pow2_pos f.width
  have hh := pow2_pos (f.width - 1)
  have hm := modulus_eq_twice_half f hw
  rw [decode_encode_formula]
  cases hs : f.signed with
  | false =>
      simp [lowerBound, upperBound, hs] at hlo hhi
      have hmod : n % modulus f = n := Int.emod_eq_of_lt hlo (by omega)
      simp [hmod]
  | true =>
      simp [lowerBound, upperBound, hs] at hlo hhi
      by_cases hz : 0 ≤ n
      · have hmod : n % modulus f = n := Int.emod_eq_of_lt hz (by omega)
        have hnoth : ¬ halfRange f ≤ n := by omega
        simp [hmod, hnoth]
      · have hlift : 0 ≤ n + modulus f := by omega
        have hliftlt : n + modulus f < modulus f := by omega
        have hliftmod := Int.emod_eq_of_lt hlift hliftlt
        have hmod : n % modulus f = n + modulus f := by
          simpa only [Int.add_emod_right] using hliftmod
        have hhalf : halfRange f ≤ n + modulus f := by omega
        simp [hmod, hhalf]

theorem decode_unsigned_range (w : Word) (hs : w.format.signed = false) :
    0 ≤ decode w ∧ decode w < modulus w.format := by
  have hp := pow2_pos w.format.width
  have hlo := Int.emod_nonneg (w.raw : Int) (Int.ne_of_gt hp)
  have hhi := Int.emod_lt_of_pos (w.raw : Int) hp
  simpa [decode, hs, modulus] using And.intro hlo hhi

theorem decode_fits (w : Word) (hw : 0 < w.format.width) : Fits w.format (decode w) := by
  have hp : 0 < modulus w.format := pow2_pos w.format.width
  have hlo := Int.emod_nonneg (w.raw : Int) (Int.ne_of_gt hp)
  have hhi := Int.emod_lt_of_pos (w.raw : Int) hp
  have hm := modulus_eq_twice_half w.format hw
  cases hs : w.format.signed with
  | false =>
      have hr := decode_unsigned_range w hs
      simp only [Fits, lowerBound, upperBound, hs]
      simp
      omega
  | true =>
      by_cases hh : halfRange w.format ≤ (w.raw : Int) % modulus w.format
      · simp [Fits, decode, lowerBound, upperBound, hs, hh]
        omega
      · simp [Fits, decode, lowerBound, upperBound, hs, hh]
        omega

def magnitude (n : Int) : Int := (n.natAbs : Int)

theorem magnitude_nonnegative (n : Int) : 0 ≤ magnitude n := by
  unfold magnitude
  omega

theorem magnitude_mul (a b : Int) : magnitude (a * b) = magnitude a * magnitude b := by
  simp [magnitude, Int.natAbs_mul]

theorem magnitude_of_nonnegative (n : Int) (h : 0 ≤ n) : magnitude n = n :=
  Int.natAbs_of_nonneg h

theorem magnitude_add_le (a b : Int) : magnitude (a + b) ≤ magnitude a + magnitude b := by
  have h := Int.natAbs_add_le a b
  unfold magnitude
  omega

theorem magnitude_sub_le (a b : Int) : magnitude (a - b) ≤ magnitude a + magnitude b := by
  have h := Int.natAbs_sub_le a b
  unfold magnitude
  omega

theorem decode_signed_magnitude (w : Word) (hw : 0 < w.format.width)
    (hs : w.format.signed = true) : magnitude (decode w) ≤ halfRange w.format := by
  have hf := decode_fits w hw
  simp [Fits, lowerBound, upperBound, hs] at hf
  rcases Int.natAbs_eq (decode w) with h | h <;> unfold magnitude <;> omega

theorem decode_unsigned_magnitude (w : Word) (hs : w.format.signed = false) :
    magnitude (decode w) < modulus w.format := by
  have hr := decode_unsigned_range w hs
  have he := Int.natAbs_of_nonneg hr.1
  unfold magnitude
  omega

theorem decode_magnitude_lt_modulus (w : Word) (hw : 0 < w.format.width) :
    magnitude (decode w) < modulus w.format := by
  cases hs : w.format.signed with
  | false => exact decode_unsigned_magnitude w hs
  | true =>
      have h := decode_signed_magnitude w hw hs
      have hp := pow2_pos (w.format.width - 1)
      have he := modulus_eq_twice_half w.format hw
      unfold halfRange at h he
      omega

theorem fits_signed_of_magnitude_lt (f : Format) (n : Int) (hs : f.signed = true)
    (h : magnitude n < halfRange f) : Fits f n := by
  rcases Int.natAbs_eq n with he | he
  all_goals simp [Fits, lowerBound, upperBound, hs]
  all_goals unfold magnitude at h
  all_goals omega

theorem bounds_ordered (f : Format) : lowerBound f ≤ upperBound f := by
  have hp := pow2_pos f.width
  have hh := pow2_pos (f.width - 1)
  cases h : f.signed <;> simp [lowerBound, upperBound, h, modulus, halfRange] at * <;> omega

theorem zero_fits (f : Format) : Fits f 0 := by
  have hp := pow2_pos f.width
  have hh := pow2_pos (f.width - 1)
  cases h : f.signed <;> simp [Fits, lowerBound, upperBound, h, modulus, halfRange] at * <;> omega

theorem clampCode_zero (f : Format) : clampCode f 0 = 0 := by
  have hf := zero_fits f
  unfold Fits at hf
  simp [clampCode, show ¬ (0 : Int) < lowerBound f by omega,
    show ¬ upperBound f < (0 : Int) by omega]

theorem clampCode_fits (f : Format) (n : Int) : Fits f (clampCode f n) := by
  have ho := bounds_ordered f
  unfold clampCode Fits
  split <;> rename_i h
  · omega
  · split <;> omega

theorem finishConversion_format (f : Format) (o : Overflow) (n : Int) (w : Word)
    (h : finishConversion f o n = some w) : w.format = f := by
  cases o <;> simp only [finishConversion] at h
  · cases h; rfl
  · cases h; rfl
  · split at h
    · cases h; rfl
    · contradiction

theorem finishConversion_width (f : Format) (o : Overflow) (n : Int) (w : Word)
    (h : finishConversion f o n = some w) : w.raw < 2 ^ f.width := by
  cases o <;> simp only [finishConversion] at h
  · cases h; exact encode_width f n
  · cases h; exact encode_width f (clampCode f n)
  · split at h
    · cases h; exact encode_width f n
    · contradiction

theorem convert_output_format (f : Format) (q : Quantization) (o : Overflow)
    (x : Dyadic) (w : Word) (h : convert f q o x = some w) : w.format = f :=
  finishConversion_format f o _ w h

theorem convert_output_width (f : Format) (q : Quantization) (o : Overflow)
    (x : Dyadic) (w : Word) (h : convert f q o x = some w) : w.raw < 2 ^ f.width :=
  finishConversion_width f o _ w h

theorem convert_wrap_total (f : Format) (q : Quantization) (x : Dyadic) :
    ∃ w, convert f q .wrap x = some w := ⟨encode f (quantizedCode f q x), rfl⟩

theorem convert_saturate_total (f : Format) (q : Quantization) (x : Dyadic) :
    ∃ w, convert f q .saturate x = some w :=
  ⟨encode f (clampCode f (quantizedCode f q x)), rfl⟩

theorem convert_error_none_iff (f : Format) (q : Quantization) (x : Dyadic) :
    convert f q .error x = none ↔ ¬ Fits f (quantizedCode f q x) := by
  simp [convert, finishConversion]

theorem convert_error_delivery (f : Format) (q : Quantization) (x : Dyadic)
    (h : Fits f (quantizedCode f q x)) :
    convert f q .error x = some (encode f (quantizedCode f q x)) := by
  simp [convert, finishConversion, h]

theorem convert_saturate_decoded (f : Format) (q : Quantization) (x : Dyadic)
    (hw : 0 < f.width) :
    (convert f q .saturate x).map decode = some (clampCode f (quantizedCode f q x)) := by
  simp only [convert, finishConversion, Option.map_some]
  rw [decode_encode_of_fits f _ hw (clampCode_fits f _)]

theorem convert_error_decoded (f : Format) (q : Quantization) (x : Dyadic)
    (hw : 0 < f.width) (h : Fits f (quantizedCode f q x)) :
    (convert f q .error x).map decode = some (quantizedCode f q x) := by
  rw [convert_error_delivery f q x h]
  simp only [Option.map_some]
  rw [decode_encode_of_fits f _ hw h]

theorem convert_zero (f : Format) (q : Quantization) (o : Overflow) (x : Dyadic)
    (hz : x.numerator = 0) : convert f q o x = some (encode f 0) := by
  unfold convert
  rw [quantizedCode_zero f q x hz]
  cases o <;> simp [finishConversion, clampCode_zero, zero_fits]

theorem encode_zero_value (f : Format) : wordValue (encode f 0) = ⟨0, f.binPt⟩ := by
  have hh := pow2_pos (f.width - 1)
  have hn : ¬ halfRange f ≤ 0 := by unfold halfRange; omega
  have hd : decode (encode f 0) = 0 := by
    rw [decode_encode_formula]
    simp [hn]
  change Dyadic.mk (decode (encode f 0)) f.binPt = _
  rw [hd]

def inputFormat (bitsIn : Nat) (binPtIn : Int) : Format :=
  ⟨bitsIn + 1, true, binPtIn⟩

def convertX (bitsIn : Nat) (binPtIn : Int) (x : Word) : Word :=
  encode (inputFormat bitsIn binPtIn)
    (quantizedCode (inputFormat bitsIn binPtIn) .truncate (wordValue x))

theorem convertX_is_source_conversion (bitsIn : Nat) (binPtIn : Int) (x : Word) :
    convert (inputFormat bitsIn binPtIn) .truncate .wrap (wordValue x) =
      some (convertX bitsIn binPtIn x) := rfl

theorem convertX_format (bitsIn : Nat) (binPtIn : Int) (x : Word) :
    (convertX bitsIn binPtIn x).format = ⟨bitsIn + 1, true, binPtIn⟩ := rfl

theorem convertX_width (bitsIn : Nat) (binPtIn : Int) (x : Word) :
    (convertX bitsIn binPtIn x).raw < 2 ^ (bitsIn + 1) := encode_width _ _

theorem convertX_unsigned_preserved (bitsIn : Nat) (binPtIn : Int) (x : Word)
    (hs : x.format.signed = false) (hw : x.format.width = bitsIn)
    (hb : x.format.binPt = binPtIn) :
    wordValue (convertX bitsIn binPtIn x) = wordValue x := by
  have hr := decode_unsigned_range x hs
  have hp := pow2_pos bitsIn
  have hf : Fits (inputFormat bitsIn binPtIn) (decode x) := by
    simp [Fits, lowerBound, upperBound, halfRange, inputFormat]
    simp [modulus, hw] at hr
    omega
  have hc : quantizedCode (inputFormat bitsIn binPtIn) .truncate (wordValue x) = decode x :=
    quantizedCode_same_binary_point _ _ _ (by simpa [wordValue, inputFormat] using hb)
  have hd := decode_encode_of_fits (inputFormat bitsIn binPtIn) (decode x)
    (by simp [inputFormat]) hf
  unfold convertX
  rw [hc]
  change Dyadic.mk (decode (encode (inputFormat bitsIn binPtIn) (decode x))) binPtIn = wordValue x
  rw [hd]
  simp [wordValue, hb]

def fullProductFormat (a b : Format) : Format :=
  ⟨a.width + b.width, a.signed || b.signed, a.binPt + b.binPt⟩

def mulWord (a b : Word) : Word :=
  encode (fullProductFormat a.format b.format) (decode a * decode b)

theorem mulWord_format (a b : Word) :
    (mulWord a b).format = fullProductFormat a.format b.format := rfl

theorem fullProductFormat_positive (a b : Format) (ha : 0 < a.width) (hb : 0 < b.width) :
    0 < (fullProductFormat a b).width := by
  simp only [fullProductFormat]
  omega

theorem mulWord_width (a b : Word) :
    (mulWord a b).raw < 2 ^ (fullProductFormat a.format b.format).width := encode_width _ _

theorem fullProductFormat_comm (a b : Format) : fullProductFormat a b = fullProductFormat b a := by
  simp [fullProductFormat, Nat.add_comm, Bool.or_comm, Int.add_comm]

theorem fullProduct_modulus (a b : Format) :
    modulus (fullProductFormat a b) = modulus a * modulus b :=
  pow2_add a.width b.width

theorem fullProduct_half_left (a b : Format) (ha : 0 < a.width) :
    halfRange (fullProductFormat a b) = halfRange a * modulus b := by
  unfold halfRange fullProductFormat modulus
  have he : a.width + b.width - 1 = (a.width - 1) + b.width := by omega
  rw [he, pow2_add]

theorem product_headroom_signed_left (a b : Word)
    (ha : 0 < a.format.width) (hb : 0 < b.format.width)
    (sa : a.format.signed = true) :
    Fits (fullProductFormat a.format b.format) (decode a * decode b) := by
  have hA := decode_signed_magnitude a ha sa
  have hApos := pow2_pos (a.format.width - 1)
  have he := fullProduct_half_left a.format b.format ha
  apply fits_signed_of_magnitude_lt _ _ (by simp [fullProductFormat, sa])
  cases sb : b.format.signed with
  | false =>
      have hB := decode_unsigned_magnitude b sb
      have hm := Int.mul_lt_mul' hA hB (magnitude_nonnegative (decode b)) hApos
      rw [magnitude_mul, he]
      exact hm
  | true =>
      have hB := decode_signed_magnitude b hb sb
      have hBpos := pow2_pos (b.format.width - 1)
      have hm := Int.mul_le_mul hA hB (magnitude_nonnegative (decode b))
        (Int.le_of_lt hApos)
      have hprod : 0 < halfRange a.format * halfRange b.format :=
        Int.mul_pos hApos hBpos
      have hMB := modulus_eq_twice_half b.format hb
      rw [magnitude_mul, he, hMB]
      have halgebra : halfRange a.format * (2 * halfRange b.format) =
          2 * (halfRange a.format * halfRange b.format) := by
        simp [Int.mul_left_comm]
      rw [halgebra]
      omega

theorem fullProduct_headroom (a b : Word)
    (ha : 0 < a.format.width) (hb : 0 < b.format.width) :
    Fits (fullProductFormat a.format b.format) (decode a * decode b) := by
  cases sa : a.format.signed with
  | true => exact product_headroom_signed_left a b ha hb sa
  | false =>
      cases sb : b.format.signed with
      | true =>
          have h := product_headroom_signed_left b a hb ha sb
          simpa [fullProductFormat_comm b.format a.format, Int.mul_comm] using h
      | false =>
          have hA := decode_unsigned_range a sa
          have hB := decode_unsigned_range b sb
          have hp := pow2_pos a.format.width
          have hm := Int.mul_lt_mul' (Int.le_of_lt hA.2) hB.2 hB.1 hp
          have hnonneg := Int.mul_nonneg hA.1 hB.1
          have hbound : decode a * decode b < pow2 (a.format.width + b.format.width) := by
            rw [pow2_add]
            exact hm
          simp [Fits, lowerBound, upperBound, fullProductFormat, sa, sb, modulus]
          omega

theorem mulWord_exact_of_headroom (a b : Word)
    (hw : 0 < a.format.width + b.format.width)
    (h : Fits (fullProductFormat a.format b.format) (decode a * decode b)) :
    wordValue (mulWord a b) = (wordValue a).mul (wordValue b) := by
  have hd := decode_encode_of_fits (fullProductFormat a.format b.format) _ hw h
  simp only [wordValue, mulWord, encode, fullProductFormat, Dyadic.mul] at *
  rw [hd]

theorem mulWord_exact (a b : Word)
    (ha : 0 < a.format.width) (hb : 0 < b.format.width) :
    wordValue (mulWord a b) = (wordValue a).mul (wordValue b) :=
  mulWord_exact_of_headroom a b (by omega) (fullProduct_headroom a b ha hb)

/-- A format's complete code is shifted left by this many binary places when
    aligning it to a common binary point. -/
def alignedWidth (f : Format) (targetBp : Int) : Nat :=
  f.width + (targetBp - f.binPt).toNat

/-- Canonical resolved Full AddSub representation.  Signed width
    `max(aligned widths)+2` is conservative for all signed/unsigned inputs
    and both operations.  It is not a claim about an unset vendor default;
    the theorem below establishes exact numerical preservation. -/
def fullAddSubFormat (a b : Format) : Format :=
  { width := max (alignedWidth a (max a.binPt b.binPt))
      (alignedWidth b (max a.binPt b.binPt)) + 2,
    signed := true, binPt := max a.binPt b.binPt }

def fullAddSubValue (subtract : Bool) (a b : Word) : Dyadic :=
  if subtract then (wordValue a).sub (wordValue b) else (wordValue a).add (wordValue b)

def fullAddSubCode (subtract : Bool) (a b : Word) : Int :=
  (fullAddSubValue subtract a b).numerator

def fullAddSubWord (subtract : Bool) (a b : Word) : Word :=
  encode (fullAddSubFormat a.format b.format) (fullAddSubCode subtract a b)

theorem fullAddSubFormat_positive (a b : Format) :
    0 < (fullAddSubFormat a b).width := by
  simp [fullAddSubFormat]

theorem fullAddSubWord_format (subtract : Bool) (a b : Word) :
    (fullAddSubWord subtract a b).format = fullAddSubFormat a.format b.format := rfl

theorem fullAddSubWord_width (subtract : Bool) (a b : Word) :
    (fullAddSubWord subtract a b).raw < 2 ^ (fullAddSubFormat a.format b.format).width :=
  encode_width _ _

theorem liftedMagnitude_bound (w : Word) (targetBp : Int) (hw : 0 < w.format.width) :
    magnitude (liftNumerator (wordValue w) targetBp) < pow2 (alignedWidth w.format targetBp) := by
  have hword := decode_magnitude_lt_modulus w hw
  have hfactor := pow2_pos (targetBp - w.format.binPt).toNat
  have hmul := Int.mul_lt_mul_of_pos_right hword hfactor
  change magnitude (decode w * pow2 (targetBp - w.format.binPt).toNat) <
    pow2 (w.format.width + (targetBp - w.format.binPt).toNat)
  rw [magnitude_mul, magnitude_of_nonnegative _ (Int.le_of_lt hfactor), pow2_add]
  exact hmul

theorem fullAddSub_headroom (subtract : Bool) (a b : Word)
    (ha : 0 < a.format.width) (hb : 0 < b.format.width) :
    Fits (fullAddSubFormat a.format b.format) (fullAddSubCode subtract a b) := by
  let bp := max a.format.binPt b.format.binPt
  let k := max (alignedWidth a.format bp) (alignedWidth b.format bp)
  have hA₀ := liftedMagnitude_bound a bp ha
  have hB₀ := liftedMagnitude_bound b bp hb
  have hA₁ : pow2 (alignedWidth a.format bp) ≤ pow2 k := pow2_mono (Nat.le_max_left _ _)
  have hB₁ : pow2 (alignedWidth b.format bp) ≤ pow2 k := pow2_mono (Nat.le_max_right _ _)
  have hA : magnitude (liftNumerator (wordValue a) bp) < pow2 k := Int.lt_of_lt_of_le hA₀ hA₁
  have hB : magnitude (liftNumerator (wordValue b) bp) < pow2 k := Int.lt_of_lt_of_le hB₀ hB₁
  have hhalf : halfRange (fullAddSubFormat a.format b.format) = 2 * pow2 k := by
    change pow2 ((k + 2) - 1) = 2 * pow2 k
    have ht : (k + 2) - 1 = k + 1 := by omega
    rw [ht, pow2_succ]
  apply fits_signed_of_magnitude_lt _ _ rfl
  rw [hhalf]
  cases hs : subtract with
  | false =>
      have hsumbound := magnitude_add_le (liftNumerator (wordValue a) bp)
        (liftNumerator (wordValue b) bp)
      change magnitude (liftNumerator (wordValue a) bp + liftNumerator (wordValue b) bp) < 2 * pow2 k
      omega
  | true =>
      have hdiffbound := magnitude_sub_le (liftNumerator (wordValue a) bp)
        (liftNumerator (wordValue b) bp)
      change magnitude (liftNumerator (wordValue a) bp - liftNumerator (wordValue b) bp) < 2 * pow2 k
      omega

theorem fullAddSubWord_exact (subtract : Bool) (a b : Word)
    (ha : 0 < a.format.width) (hb : 0 < b.format.width) :
    wordValue (fullAddSubWord subtract a b) =
      if subtract then (wordValue a).sub (wordValue b) else (wordValue a).add (wordValue b) := by
  have hd := decode_encode_of_fits (fullAddSubFormat a.format b.format)
    (fullAddSubCode subtract a b) (fullAddSubFormat_positive _ _) (fullAddSub_headroom subtract a b ha hb)
  change Dyadic.mk (decode (encode (fullAddSubFormat a.format b.format) (fullAddSubCode subtract a b)))
      (fullAddSubFormat a.format b.format).binPt = _
  rw [hd]
  cases subtract <;> rfl

/- Distinguishing controls: negative truncation, both tie rules, signed wrap,
   signed saturation, and Error are separately visible to the kernel. -/
theorem negative_truncation_witness : roundDiv .truncate (-3) 2 = -2 := by decide
theorem away_tie_witness : roundDiv .nearestAway (-3) 2 = -2 ∧
    roundDiv .nearestAway 3 2 = 2 := by decide
theorem even_tie_witness : roundDiv .nearestEven 5 2 = 2 ∧
    roundDiv .nearestEven 7 2 = 4 := by decide
theorem signed_wrap_witness :
    (convert ⟨4, true, 0⟩ .truncate .wrap (.ofInt 9)).map decode = some (-7) := by decide
theorem signed_saturation_witness :
    (convert ⟨4, true, 0⟩ .truncate .saturate (.ofInt 9)).map decode = some 7 := by decide
theorem overflow_error_witness :
    convert ⟨4, true, 0⟩ .truncate .error (.ofInt 9) = none := by decide
theorem negative_binary_point_witness :
    (convert ⟨8, true, -2⟩ .truncate .wrap (.ofInt 13)).map decode = some 3 := by decide
theorem signed_decode_witness : decode ⟨⟨8, true, 0⟩, 255⟩ = -1 := by decide
theorem unsigned_decode_witness : decode ⟨⟨8, false, 0⟩, 255⟩ = 255 := by decide

theorem full_unsigned_subtract_witness :
    wordValue (fullAddSubWord true ⟨⟨8, false, 0⟩, 0⟩ ⟨⟨8, false, 0⟩, 1⟩) =
      Dyadic.ofInt (-1) := by decide

theorem full_mixed_binary_add_witness :
    wordValue (fullAddSubWord false ⟨⟨4, true, 1⟩, 3⟩ ⟨⟨4, false, -1⟩, 2⟩) =
      ⟨11, 1⟩ := by decide

end Casper.Polynomial
