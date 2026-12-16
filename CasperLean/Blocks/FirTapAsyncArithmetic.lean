import Std

/-!
# Resolved fixed-point arithmetic for `fir_tap_async`

The tap fixes coefficient signedness, and specifies rounding and saturation
for its wide Convert. Other primitive choices are explicit resolved inputs.
No value below purports to recover undocumented `xbsIndex_r4` defaults.

`Fixed.code` denotes an integer multiplied by `2 ^ (-Fixed.point)`.  An integer
binary point permits both fractional and left-shifted fixed-point formats.  The
exact arithmetic interface retains arbitrary precision; an explicit format
applies the selected rounding and overflow operation.  Finite binary floating
point constants can be supplied exactly as `Fixed`; parsing MATLAB expressions,
non-finite constants, and vendor type inference are outside this module.
-/

namespace CasperLean.FirTapAsync

structure Fixed where
  code : Int
  point : Int
  deriving DecidableEq, Repr

def zeroAt (point : Int) : Fixed := ⟨0, point⟩

structure WordFormat where
  width : Nat
  point : Int
  signed : Bool
  deriving DecidableEq, Repr

/-- A checked mathematical format adapter; the outer block handles width zero
    as its successful empty-library configuration before using this adapter. -/
def checkedWordFormat (width point : Int) (signed : Bool) : Option WordFormat :=
  if 0 ≤ width then some ⟨width.toNat, point, signed⟩ else none

theorem checkedWordFormat_negative (width point : Int) (signed : Bool)
    (h : width < 0) : checkedWordFormat width point signed = none := by
  simp [checkedWordFormat, show ¬ 0 ≤ width by omega]

theorem checkedWordFormat_nonnegative (width point : Int) (signed : Bool)
    (h : 0 ≤ width) :
    checkedWordFormat width point signed = some ⟨width.toNat, point, signed⟩ := by
  simp [checkedWordFormat, h]

inductive Quantization where
  /-- Discard low bits, equivalently round toward negative infinity. -/
  | truncate
  | towardZero
  | nearestAway
  | nearestEven
  | nearestPositive
  | nearestZero
  deriving DecidableEq, Repr

inductive Overflow where
  | wrap
  | saturate
  deriving DecidableEq, Repr

inductive Precision where
  | full
  | quantized (format : WordFormat) (rounding : Quantization) (overflow : Overflow)
  deriving DecidableEq, Repr

def powerTwo (n : Nat) : Int := (2 : Int) ^ n

theorem powerTwo_positive (n : Nat) : 0 < powerTwo n := by
  exact Int.pow_pos (by decide)

def WordFormat.modulus (f : WordFormat) : Int := powerTwo f.width

/-- Width zero has the single mathematical code zero. Physical vendor legality
    remains separate, and the block's zero-width branch has no ports. -/
def WordFormat.lower (f : WordFormat) : Int :=
  if f.signed then -(f.modulus / 2) else 0

def WordFormat.upper (f : WordFormat) : Int := f.lower + f.modulus

def WordFormat.Contains (f : WordFormat) (code : Int) : Prop :=
  f.lower ≤ code ∧ code < f.upper

theorem WordFormat.modulus_positive (f : WordFormat) : 0 < f.modulus :=
  powerTwo_positive f.width

theorem WordFormat.lower_lt_upper (f : WordFormat) : f.lower < f.upper := by
  have := f.modulus_positive
  unfold WordFormat.upper
  omega

theorem WordFormat.zero_in_range (f : WordFormat) : f.Contains 0 := by
  have hp := f.modulus_positive
  unfold WordFormat.Contains WordFormat.upper WordFormat.lower
  cases f.signed <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Decide whether to use the upper neighbor of Euclidean division. `d` is a
    positive power of two whenever this is called by `rescaleCode`. -/
def roundUp (mode : Quantization) (n d : Int) : Bool :=
  match mode with
  | .truncate => false
  | .towardZero => decide (n < 0 ∧ n % d ≠ 0)
  | .nearestAway => decide (d < 2 * (n % d) ∨ (d = 2 * (n % d) ∧ 0 ≤ n))
  | .nearestEven => decide (d < 2 * (n % d) ∨ (d = 2 * (n % d) ∧ (n / d) % 2 ≠ 0))
  | .nearestPositive => decide (d ≤ 2 * (n % d))
  | .nearestZero => decide (d < 2 * (n % d) ∨ (d = 2 * (n % d) ∧ n < 0))

def roundDiv (mode : Quantization) (n d : Int) : Int :=
  n / d + if roundUp mode n d then 1 else 0

theorem roundDiv_neighbors (mode : Quantization) (n d : Int) :
    roundDiv mode n d = n / d ∨ roundDiv mode n d = n / d + 1 := by
  unfold roundDiv
  cases roundUp mode n d <;> simp

theorem roundUp_false_of_divisible (mode : Quantization) (n d : Int)
    (hd : 0 < d) (hr : n % d = 0) : roundUp mode n d = false := by
  cases mode <;> simp [roundUp, hr] <;> omega

theorem roundDiv_exact_of_divisible (mode : Quantization) (n d : Int)
    (hd : 0 < d) (hr : n % d = 0) : roundDiv mode n d = n / d := by
  simp [roundDiv, roundUp_false_of_divisible mode n d hd hr]

/-- Exact pre-overflow quantization equation, including the signed remainder
    and the chosen neighbor; no floating-point or real-number oracle is used. -/
theorem roundDiv_error_equation (mode : Quantization) (n d : Int) :
    roundDiv mode n d * d - n =
      (if roundUp mode n d then d else 0) - n % d := by
  have h := Int.mul_ediv_add_emod n d
  rw [Int.mul_comm d (n / d)] at h
  unfold roundDiv
  cases roundUp mode n d <;> simp only [Bool.false_eq_true, ↓reduceIte,
    Int.add_zero, Int.zero_sub, Int.add_mul, Int.one_mul] <;> omega

/-- Every supported rounding mode has pre-overflow error strictly less than
    one target unit. Overflow is handled separately and is never hidden in
    this bound. -/
theorem roundDiv_error_bound (mode : Quantization) (n d : Int) (hd : 0 < d) :
    -d < roundDiv mode n d * d - n ∧ roundDiv mode n d * d - n < d := by
  have hr0 := Int.emod_nonneg n (Int.ne_of_gt hd)
  have hrd := Int.emod_lt_of_pos n hd
  simp only [roundDiv_error_equation]
  cases h : roundUp mode n d with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_sub]; omega
  | true =>
      have hr : n % d ≠ 0 := by
        intro hz
        have := roundUp_false_of_divisible mode n d hd hz
        simp [h] at this
      simp only [↓reduceIte]
      omega

def rescaleCode (mode : Quantization) (x : Fixed) (point : Int) : Int :=
  if x.point ≤ point then
    x.code * powerTwo (point - x.point).toNat
  else
    roundDiv mode x.code (powerTwo (x.point - point).toNat)

theorem rescaleCode_same_point (mode : Quantization) (x : Fixed) :
    rescaleCode mode x x.point = x.code := by
  simp [rescaleCode, powerTwo]

theorem rescaleCode_up (mode : Quantization) (x : Fixed) (point : Int)
    (h : x.point ≤ point) :
    rescaleCode mode x point = x.code * powerTwo (point - x.point).toNat := by
  simp [rescaleCode, h]

theorem rescaleCode_down_error (mode : Quantization) (x : Fixed) (point : Int)
    (h : point < x.point) :
    let d := powerTwo (x.point - point).toNat;
    -d < rescaleCode mode x point * d - x.code ∧
      rescaleCode mode x point * d - x.code < d := by
  simp only [rescaleCode, (show ¬ x.point ≤ point by omega), ↓reduceIte]
  exact roundDiv_error_bound mode x.code _ (powerTwo_positive _)

def overflowCode (mode : Overflow) (f : WordFormat) (code : Int) : Int :=
  match mode with
  | .wrap => (code - f.lower) % f.modulus + f.lower
  | .saturate =>
      if code < f.lower then f.lower
      else if f.upper ≤ code then f.upper - 1 else code

theorem overflowCode_range (mode : Overflow) (f : WordFormat) (code : Int) :
    f.Contains (overflowCode mode f code) := by
  have hp := f.modulus_positive
  have hlu := f.lower_lt_upper
  cases mode with
  | wrap =>
      have hz := Int.emod_nonneg (code - f.lower) (Int.ne_of_gt hp)
      have hl := Int.emod_lt_of_pos (code - f.lower) hp
      simp only [overflowCode, WordFormat.Contains, WordFormat.upper]
      omega
  | saturate =>
      by_cases hl : code < f.lower
      · simp only [overflowCode, hl, ↓reduceIte, WordFormat.Contains]
        exact ⟨Int.le_refl _, hlu⟩
      · by_cases hu : f.upper ≤ code
        · simp only [overflowCode, hl, hu, ↓reduceIte, WordFormat.Contains]
          constructor <;> omega
        · simp only [overflowCode, hl, hu, ↓reduceIte, WordFormat.Contains]
          constructor <;> omega

theorem overflowCode_identity (mode : Overflow) (f : WordFormat) (code : Int)
    (h : f.Contains code) : overflowCode mode f code = code := by
  rcases h with ⟨hl, hu⟩
  cases mode with
  | wrap =>
      have hz : 0 ≤ code - f.lower := by omega
      have ht : code - f.lower < f.modulus := by
        unfold WordFormat.upper at hu
        omega
      simp [overflowCode, Int.emod_eq_of_lt hz ht]
  | saturate =>
      simp [overflowCode, show ¬ code < f.lower by omega,
        show ¬ f.upper ≤ code by omega]

/-- Wrapping preserves precisely the residue class of the represented code. -/
theorem overflowCode_wrap_residue (f : WordFormat) (code : Int) :
    (overflowCode .wrap f code - f.lower) % f.modulus =
      (code - f.lower) % f.modulus := by
  simp [overflowCode]

/-- Saturation is the mathematical clamp to the inclusive representable range. -/
theorem overflowCode_saturate_clamp (f : WordFormat) (code : Int) :
    overflowCode .saturate f code = max f.lower (min (f.upper - 1) code) := by
  have hlu := f.lower_lt_upper
  by_cases hl : code < f.lower
  · have hmin : min (f.upper - 1) code = code := Int.min_eq_right (by omega)
    have hmax : max f.lower code = f.lower := Int.max_eq_left (by omega)
    simp [overflowCode, hl, hmin, hmax]
  · by_cases hu : f.upper ≤ code
    · have hmin : min (f.upper - 1) code = f.upper - 1 := Int.min_eq_left (by omega)
      have hmax : max f.lower (f.upper - 1) = f.upper - 1 := Int.max_eq_right (by omega)
      simp [overflowCode, hl, hu, hmin, hmax]
    · have hmin : min (f.upper - 1) code = code := Int.min_eq_right (by omega)
      have hmax : max f.lower code = code := Int.max_eq_right (by omega)
      simp [overflowCode, hl, hu, hmin, hmax]

def applyPrecision (p : Precision) (x : Fixed) : Fixed :=
  match p with
  | .full => x
  | .quantized f q o => ⟨overflowCode o f (rescaleCode q x f.point), f.point⟩

@[simp] theorem applyPrecision_full (x : Fixed) : applyPrecision .full x = x := rfl

theorem applyPrecision_range (f : WordFormat) (q : Quantization) (o : Overflow)
    (x : Fixed) :
    f.Contains (applyPrecision (.quantized f q o) x).code ∧
      (applyPrecision (.quantized f q o) x).point = f.point := by
  exact ⟨overflowCode_range o f _, rfl⟩

theorem applyPrecision_no_overflow (f : WordFormat) (q : Quantization)
    (o : Overflow) (x : Fixed) (h : f.Contains (rescaleCode q x f.point)) :
    applyPrecision (.quantized f q o) x = ⟨rescaleCode q x f.point, f.point⟩ := by
  simp [applyPrecision, overflowCode_identity o f _ h]

theorem applyPrecision_preserves_representable (f : WordFormat)
    (q : Quantization) (o : Overflow) (x : Fixed)
    (hp : x.point = f.point) (hc : f.Contains x.code) :
    applyPrecision (.quantized f q o) x = x := by
  cases x with
  | mk code point =>
      change point = f.point at hp
      change f.Contains code at hc
      subst point
      simp [applyPrecision, rescaleCode, powerTwo, overflowCode_identity o f code hc]

/-- Addition first aligns both integer codes at their maximum binary point. -/
def addExact (a b : Fixed) : Fixed :=
  let point := max a.point b.point
  ⟨a.code * powerTwo (point - a.point).toNat +
    b.code * powerTwo (point - b.point).toNat, point⟩

def mulExact (a b : Fixed) : Fixed := ⟨a.code * b.code, a.point + b.point⟩

def add (p : Precision) (a b : Fixed) : Fixed := applyPrecision p (addExact a b)

def mul (p : Precision) (a b : Fixed) : Fixed := applyPrecision p (mulExact a b)

theorem add_full_formula (a b : Fixed) :
    (add .full a b).code =
      a.code * powerTwo (max a.point b.point - a.point).toNat +
      b.code * powerTwo (max a.point b.point - b.point).toNat ∧
    (add .full a b).point = max a.point b.point := ⟨rfl, rfl⟩

theorem mul_full_formula (a b : Fixed) :
    (mul .full a b).code = a.code * b.code ∧
      (mul .full a b).point = a.point + b.point := ⟨rfl, rfl⟩

theorem add_full_same_point (a b : Fixed) (h : a.point = b.point) :
    add .full a b = ⟨a.code + b.code, a.point⟩ := by
  simp [add, addExact, applyPrecision, ← h, powerTwo]

theorem add_comm (p : Precision) (a b : Fixed) : add p a b = add p b a := by
  have hm := Int.max_comm a.point b.point
  simp only [add, addExact, hm]
  rw [Int.add_comm (a.code * _) (b.code * _)]

theorem mul_comm (p : Precision) (a b : Fixed) : mul p a b = mul p b a := by
  simp only [mul, mulExact, Int.mul_comm a.code b.code, Int.add_comm a.point b.point]

theorem add_quantized_range (f : WordFormat) (q : Quantization) (o : Overflow)
    (a b : Fixed) :
    f.Contains (add (.quantized f q o) a b).code ∧
      (add (.quantized f q o) a b).point = f.point :=
  applyPrecision_range f q o (addExact a b)

theorem mul_quantized_range (f : WordFormat) (q : Quantization) (o : Overflow)
    (a b : Fixed) :
    f.Contains (mul (.quantized f q o) a b).code ∧
      (mul (.quantized f q o) a b).point = f.point :=
  applyPrecision_range f q o (mulExact a b)

theorem negative_tie_distinguishes_even_and_away :
    roundDiv .nearestEven (-1) 2 = 0 ∧ roundDiv .nearestAway (-1) 2 = -1 := by
  decide

theorem wrap_and_saturate_distinguish :
    let f : WordFormat := ⟨3, 0, true⟩
    overflowCode .wrap f 5 = -3 ∧ overflowCode .saturate f 5 = 3 := by
  decide

theorem unsigned_wrap_distinguishes_negative :
    let f : WordFormat := ⟨3, 0, false⟩
    overflowCode .wrap f (-1) = 7 ∧ overflowCode .saturate f (-1) = 0 := by
  decide

theorem signed_product_witness :
    mul .full ⟨-3, 2⟩ ⟨5, 1⟩ = ⟨-15, 3⟩ := by decide


/-- Exact numerical decisions independent of the rounding and overflow helpers.
    Half ties of the wide Convert go away from zero. -/
theorem rounding_modes (n d : Int) :
    let r := 2 * (n % d)
    roundUp .truncate n d = false ∧
    roundUp .towardZero n d = decide (n < 0 ∧ n % d ≠ 0) ∧
    roundUp .nearestAway n d = decide (r > d ∨ (r = d ∧ n ≥ 0)) ∧
    roundUp .nearestEven n d = decide (r > d ∨ (r = d ∧ (n / d) % 2 ≠ 0)) ∧
    roundUp .nearestPositive n d = decide (r ≥ d) ∧
    roundUp .nearestZero n d = decide (r > d ∨ (r = d ∧ n < 0)) := by
  simp only [roundUp, eq_comm (a := d) (b := 2 * (n % d)), and_self]

theorem quantized_formula (f : WordFormat) (q : Quantization) (o : Overflow) (x : Fixed) :
    let d := (2 : Int) ^ (x.point - f.point).toNat
    let n := if x.point ≤ f.point then x.code * (2 : Int) ^ (f.point - x.point).toNat
      else x.code / d + if roundUp q x.code d then 1 else 0
    let span := (2 : Int) ^ f.width
    let base := if f.signed then -(span / 2) else 0
    applyPrecision (.quantized f q o) x =
      ⟨match o with
       | .wrap => (n - base) % span + base
       | .saturate => max base (min (base + span - 1) n), f.point⟩ := by
  cases o with
  | wrap => rfl
  | saturate => simp only [applyPrecision, overflowCode_saturate_clamp]; rfl

theorem zeroAt_contract (k : Int) : zeroAt k = ⟨0, k⟩ := rfl

end CasperLean.FirTapAsync
