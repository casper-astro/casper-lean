import Std
import Lean.Elab.Tactic.Omega

/-!
Exact arithmetic for the resolved `casper_library_bus/bus_addsub` family.

The fixed-point path follows the source's two quantizers and three overflow
modes.  A flag-as-error overflow is an explicit absent result, not a wrap.
The floating-point primitive is an executable finite search, deliberately
independent of a vendor implementation.  Its policy is binary round-to-nearest,
ties-to-even, input/result denormal flushing, quiet canonical NaNs and signed
zeros (AMD PG060 v7.1).  The CASPER-to-vendor and HDL bridges remain external.
The public floating rounding relation quantifies over every finite normal word;
it does not invoke the search which is proved to satisfy it.
-/

namespace Casper.BusAddsubFamily

def pow2 (n : Nat) : Nat := 2 ^ n

theorem pow2_positive (n : Nat) : 0 < pow2 n := by
  exact Nat.pow_pos (by decide)

inductive Quantization where
  | truncate
  | nearestAway
  deriving DecidableEq, Repr

inductive Overflow where
  | wrap
  | saturate
  | flag
  deriving DecidableEq, Repr

structure FixedFormat where
  width : Nat
  signed : Bool
  bp : Int
  deriving DecidableEq, Repr

structure FixedLane where
  a : FixedFormat
  b : FixedFormat
  out : FixedFormat
  subtract : Bool
  quantization : Quantization
  overflow : Overflow
  deriving DecidableEq, Repr

/-- Unsigned canonical payload; the bus adapter supplies the field width. -/
def unsignedWord (w bits : Nat) : Nat := bits % pow2 w

/-- Exact two's-complement decode, with no conversion to floating arithmetic. -/
def decodeFixed (f : FixedFormat) (bits : Nat) : Int :=
  let u := unsignedWord f.width bits
  if f.signed && decide (pow2 (f.width - 1) ≤ u) then
    (u : Int) - (pow2 f.width : Int)
  else (u : Int)

def lowerBound (f : FixedFormat) : Int :=
  if f.signed then -(pow2 (f.width - 1) : Int) else 0

def upperBound (f : FixedFormat) : Int :=
  if f.signed then (pow2 (f.width - 1) : Int) - 1 else (pow2 f.width : Int) - 1

def inRange (f : FixedFormat) (n : Int) : Prop := lowerBound f ≤ n ∧ n ≤ upperBound f

instance (f : FixedFormat) (n : Int) : Decidable (inRange f n) := by
  unfold inRange
  infer_instance

/-- Low `w` bits. Euclidean remainder also handles negative results exactly. -/
def wrapWord (w : Nat) (n : Int) : Nat := (n % (pow2 w : Int)).toNat

theorem wrapWord_bound (w : Nat) (n : Int) : wrapWord w n < pow2 w := by
  have hp : (0 : Int) < (pow2 w : Int) := by have h := pow2_positive w; omega
  have hn := Int.emod_nonneg n (by omega : (pow2 w : Int) ≠ 0)
  have hl := Int.emod_lt_of_pos n hp
  unfold wrapWord
  omega

theorem wrapWord_integer (w : Nat) (n : Int) :
    (wrapWord w n : Int) = n % (pow2 w : Int) := by
  have hp := pow2_positive w
  have hn := Int.emod_nonneg n (by omega : (pow2 w : Int) ≠ 0)
  unfold wrapWord
  omega

theorem pow2_twice_half (w : Nat) (hw : 0 < w) : pow2 w = 2 * pow2 (w - 1) := by
  have he : w = (w - 1) + 1 := by omega
  conv => lhs; rw [he]
  simp [pow2, Nat.pow_succ, Nat.mul_comm]

/-- Encoding followed by two's-complement decoding preserves every in-range
integer. This makes the saturation/error contracts exact decoded-value facts. -/
theorem decodeFixed_wrap_inRange (f : FixedFormat) (hw : 0 < f.width) (n : Int)
    (hr : inRange f n) : decodeFixed f (wrapWord f.width n) = n := by
  have hp := pow2_positive f.width
  have hhalf := pow2_positive (f.width - 1)
  have htwice := pow2_twice_half f.width hw
  have hi := wrapWord_integer f.width n
  have hcanonical : unsignedWord f.width (wrapWord f.width n) = wrapWord f.width n :=
    Nat.mod_eq_of_lt (wrapWord_bound _ _)
  cases hs : f.signed with
  | false =>
      have hb : 0 ≤ n ∧ n < (pow2 f.width : Int) := by
        simp [inRange, lowerBound, upperBound, hs] at hr
        omega
      have hm := Int.emod_eq_of_lt hb.1 hb.2
      have he : (wrapWord f.width n : Int) = n := by rw [hm] at hi; exact hi
      simpa [decodeFixed, hcanonical, hs] using he
  | true =>
      have hb : -(pow2 (f.width - 1) : Int) ≤ n ∧ n < (pow2 (f.width - 1) : Int) := by
        simp [inRange, lowerBound, upperBound, hs] at hr
        omega
      by_cases hn : 0 ≤ n
      · have hm := Int.emod_eq_of_lt hn (by omega : n < (pow2 f.width : Int))
        have he : (wrapWord f.width n : Int) = n := by rw [hm] at hi; exact hi
        have hsmall : ¬pow2 (f.width - 1) ≤ wrapWord f.width n := by omega
        simpa [decodeFixed, hcanonical, hs, hsmall] using he
      · have hsum0 : 0 ≤ n + (pow2 f.width : Int) := by omega
        have hsumlt : n + (pow2 f.width : Int) < (pow2 f.width : Int) := by omega
        have hm : n % (pow2 f.width : Int) = n + (pow2 f.width : Int) := by
          rw [Int.emod_eq_add_self_emod, Int.emod_eq_of_lt hsum0 hsumlt]
        rw [hm] at hi
        have hlarge : pow2 (f.width - 1) ≤ wrapWord f.width n := by omega
        simp [decodeFixed, hcanonical, hs, hlarge]
        omega

/-- Both inputs expressed at the finer input binary point. Negative binary
points are retained; only differences of binary points become exponents. -/
def commonBp (c : FixedLane) : Int := max c.a.bp c.b.bp

def alignedA (c : FixedLane) (a : Nat) : Int :=
  decodeFixed c.a a * (pow2 (commonBp c - c.a.bp).toNat : Int)

def alignedB (c : FixedLane) (b : Nat) : Int :=
  decodeFixed c.b b * (pow2 (commonBp c - c.b.bp).toNat : Int)

def exactNumerator (c : FixedLane) (a b : Nat) : Int :=
  if c.subtract then alignedA c a - alignedB c b else alignedA c a + alignedB c b

/-- Exact rational output-code value, represented as an integer numerator and
positive integer denominator, before any quantization or overflow action. -/
def scaledNumerator (c : FixedLane) (a b : Nat) : Int :=
  if commonBp c ≤ c.out.bp then
    exactNumerator c a b * (pow2 (c.out.bp - commonBp c).toNat : Int)
  else exactNumerator c a b

def scaleDenominator (c : FixedLane) : Int :=
  if commonBp c ≤ c.out.bp then 1
  else (pow2 (commonBp c - c.out.bp).toNat : Int)

theorem scaleDenominator_positive (c : FixedLane) : 0 < scaleDenominator c := by
  unfold scaleDenominator
  split
  · decide
  · have h := pow2_positive (commonBp c - c.out.bp).toNat
    omega

/-- Integer arithmetic implementation of truncate and nearest/ties-away. -/
def quantize (q : Quantization) (n d : Int) : Int :=
  match q with
  | .truncate => n / d
  | .nearestAway =>
      if n < 0 then -((-2 * n + d) / (2 * d)) else (2 * n + d) / (2 * d)

/-- Independent interval characterization: truncate chooses the floor cell;
nearest/ties-away chooses the half-open cell after reflecting negative input.
The reflected endpoints make the tie rule explicit and avoid any appeal to an
external arithmetic or floating-point oracle. -/
def QuantizationContract (q : Quantization) (n d result : Int) : Prop :=
  match q with
  | .truncate => result * d ≤ n ∧ n < (result + 1) * d
  | .nearestAway =>
      if n < 0 then
        (-result) * (2 * d) ≤ -2 * n + d ∧
          -2 * n + d < (-result + 1) * (2 * d)
      else
        result * (2 * d) ≤ 2 * n + d ∧
          2 * n + d < (result + 1) * (2 * d)

theorem quantize_contract (q : Quantization) (n d : Int) (hd : 0 < d) :
    QuantizationContract q n d (quantize q n d) := by
  cases q with
  | truncate =>
      exact ⟨Int.ediv_mul_le n (by omega), Int.lt_ediv_add_one_mul_self n hd⟩
  | nearestAway =>
      have h2 : 0 < 2 * d := by omega
      by_cases hn : n < 0
      · simp only [QuantizationContract, quantize, ite_eq_left hn, Int.neg_neg]
        exact ⟨Int.ediv_mul_le _ (by omega), Int.lt_ediv_add_one_mul_self _ h2⟩
      · simp only [QuantizationContract, quantize, ite_eq_right hn]
        exact ⟨Int.ediv_mul_le _ (by omega), Int.lt_ediv_add_one_mul_self _ h2⟩

theorem quantize_unique (q : Quantization) (n d result : Int) (hd : 0 < d)
    (h : QuantizationContract q n d result) : quantize q n d = result := by
  cases q with
  | truncate =>
      apply (Int.ediv_eq_iff_of_pos hd).2
      exact ⟨h.1, by simpa [Int.add_mul] using h.2⟩
  | nearestAway =>
      have h2 : 0 < 2 * d := by omega
      by_cases hn : n < 0
      · simp only [QuantizationContract, ite_eq_left hn] at h
        have he : (-2 * n + d) / (2 * d) = -result :=
          (Int.ediv_eq_iff_of_pos h2).2 ⟨h.1, by simpa [Int.add_mul] using h.2⟩
        simp [quantize, hn, he]
      · simp only [QuantizationContract, ite_eq_right hn] at h
        have he : (2 * n + d) / (2 * d) = result :=
          (Int.ediv_eq_iff_of_pos h2).2 ⟨h.1, by simpa [Int.add_mul] using h.2⟩
        simp [quantize, hn, he]

/-- All overflow behavior is explicit, including the source's error mode. -/
def applyOverflow (f : FixedFormat) (mode : Overflow) (n : Int) : Option Nat :=
  match mode with
  | .wrap => some (wrapWord f.width n)
  | .saturate => some (wrapWord f.width (max (lowerBound f) (min (upperBound f) n)))
  | .flag => if inRange f n then some (wrapWord f.width n) else none

/-- Independent disjunction specifying the three source modes. -/
def OverflowContract (f : FixedFormat) (mode : Overflow) (n : Int)
    (result : Option Nat) : Prop :=
  (mode = .wrap ∧ result = some (wrapWord f.width n)) ∨
  (mode = .saturate ∧ result = some (wrapWord f.width (max (lowerBound f) (min (upperBound f) n)))) ∨
  (mode = .flag ∧ ((inRange f n ∧ result = some (wrapWord f.width n)) ∨
    (¬inRange f n ∧ result = none)))

theorem applyOverflow_contract (f : FixedFormat) (mode : Overflow) (n : Int) :
    OverflowContract f mode n (applyOverflow f mode n) := by
  cases mode with
  | wrap => exact Or.inl ⟨rfl, rfl⟩
  | saturate => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | flag =>
      right; right
      refine ⟨rfl, ?_⟩
      by_cases h : inRange f n
      · exact Or.inl ⟨h, by simp [applyOverflow, h]⟩
      · exact Or.inr ⟨h, by simp [applyOverflow, h]⟩

theorem applyOverflow_unique (f : FixedFormat) (mode : Overflow) (n : Int)
    (result : Option Nat) (h : OverflowContract f mode n result) :
    applyOverflow f mode n = result := by
  cases mode with
  | wrap =>
      have hr : result = some (wrapWord f.width n) := by simpa [OverflowContract] using h
      exact hr.symm
  | saturate =>
      have hr : result = some (wrapWord f.width (max (lowerBound f) (min (upperBound f) n))) := by
        simpa [OverflowContract] using h
      exact hr.symm
  | flag =>
      have hr : (inRange f n ∧ result = some (wrapWord f.width n)) ∨
          (¬inRange f n ∧ result = none) := by simpa [OverflowContract] using h
      cases hr with
      | inl hh => simp [applyOverflow, hh.1, hh.2]
      | inr hh => simp [applyOverflow, hh.1, hh.2]

def fixedEval (c : FixedLane) (a b : Nat) : Option Nat :=
  applyOverflow c.out c.overflow
    (quantize c.quantization (scaledNumerator c a b) (scaleDenominator c))

/-- Exact public numerical contract, expressed by quantizer cells and overflow
clauses, independently of the executable lane evaluator. -/
def FixedNumericalContract (c : FixedLane) (a b : Nat) (result : Option Nat) : Prop :=
  ∃ q : Int,
    QuantizationContract c.quantization (scaledNumerator c a b) (scaleDenominator c) q ∧
    OverflowContract c.out c.overflow q result

theorem fixedEval_contract (c : FixedLane) (a b : Nat) :
    FixedNumericalContract c a b (fixedEval c a b) := by
  exact ⟨_, quantize_contract _ _ _ (scaleDenominator_positive c),
    applyOverflow_contract _ _ _⟩

theorem fixedEval_unique (c : FixedLane) (a b : Nat) (result : Option Nat)
    (h : FixedNumericalContract c a b result) : fixedEval c a b = result := by
  obtain ⟨q, hq, ho⟩ := h
  have hquant := quantize_unique _ _ _ q (scaleDenominator_positive c) hq
  unfold fixedEval
  rw [hquant]
  exact applyOverflow_unique _ _ _ _ ho

theorem applyOverflow_bound (f : FixedFormat) (mode : Overflow) (n : Int)
    (word : Nat) (h : applyOverflow f mode n = some word) : word < pow2 f.width := by
  cases mode with
  | wrap => simp only [applyOverflow, Option.some.injEq] at h; subst word; exact wrapWord_bound _ _
  | saturate => simp only [applyOverflow, Option.some.injEq] at h; subst word; exact wrapWord_bound _ _
  | flag =>
      simp only [applyOverflow] at h
      split at h
      · cases h; exact wrapWord_bound _ _
      · cases h

theorem fixedEval_bound (c : FixedLane) (a b word : Nat)
    (h : fixedEval c a b = some word) : word < pow2 c.out.width := by
  exact applyOverflow_bound _ _ _ _ h

theorem flag_overflow_iff (f : FixedFormat) (n : Int) :
    applyOverflow f .flag n = none ↔ ¬inRange f n := by
  simp [applyOverflow]

theorem zero_inRange (f : FixedFormat) : inRange f 0 := by
  have h1 := pow2_positive (f.width - 1)
  have h2 := pow2_positive f.width
  cases hs : f.signed <;> simp [inRange, lowerBound, upperBound, hs] <;> omega

theorem decodeFixed_zero (f : FixedFormat) : decodeFixed f 0 = 0 := by
  have h := pow2_positive (f.width - 1)
  have hn : ¬pow2 (f.width - 1) ≤ 0 := by omega
  simp [decodeFixed, unsignedWord, hn]

theorem quantize_zero (q : Quantization) (d : Int) (hd : 0 < d) : quantize q 0 d = 0 := by
  cases q with
  | truncate => simp [quantize]
  | nearestAway =>
      have h : d / (2 * d) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
      simpa [quantize] using h

theorem applyOverflow_zero (f : FixedFormat) (mode : Overflow) :
    applyOverflow f mode 0 = some 0 := by
  have h := zero_inRange f
  have hlo : lowerBound f ≤ 0 := h.1
  have hhi : 0 ≤ upperBound f := h.2
  cases mode <;> simp [applyOverflow, h, Int.min_eq_right hhi, Int.max_eq_right hlo, wrapWord]

/-- A productive exact zero operation exists for every fixed configuration,
including flag-as-error, signedness, binary-point choice, and quantizer. -/
theorem fixedEval_zero (c : FixedLane) : fixedEval c 0 0 = some 0 := by
  have ha : alignedA c 0 = 0 := by simp [alignedA, decodeFixed_zero]
  have hb : alignedB c 0 = 0 := by simp [alignedB, decodeFixed_zero]
  have hn : exactNumerator c 0 0 = 0 := by simp [exactNumerator, ha, hb]
  have hs : scaledNumerator c 0 0 = 0 := by simp [scaledNumerator, hn]
  simp only [fixedEval, hs, quantize_zero _ _ (scaleDenominator_positive c)]
  exact applyOverflow_zero _ _

theorem nearestAway_positive_tie : quantize .nearestAway 3 2 = 2 := by decide
theorem nearestAway_negative_tie : quantize .nearestAway (-3) 2 = -2 := by decide
theorem truncate_negative : quantize .truncate (-3) 2 = -2 := by decide
theorem wrap_negative : wrapWord 4 (-1) = 15 := by decide
theorem saturation_signed : applyOverflow ⟨4, true, 0⟩ .saturate 9 = some 7 := by decide
theorem flag_signed : applyOverflow ⟨4, true, 0⟩ .flag 9 = none := by decide

theorem fixed_negative_binary_point :
    fixedEval ⟨⟨4, false, -2⟩, ⟨4, false, -1⟩, ⟨6, false, -1⟩,
      false, .truncate, .flag⟩ 3 2 = some 8 := by decide

theorem fixed_signed_addition :
    fixedEval ⟨⟨4, true, 0⟩, ⟨4, true, 0⟩, ⟨4, true, 0⟩,
      false, .truncate, .wrap⟩ 15 2 = some 1 := by decide

/-! ## Finite floating arithmetic -/

structure FloatFormat where
  exponent : Nat
  precision : Nat
  deriving DecidableEq, Repr

/-- `precision` includes the hidden leading bit; total storage is e+p. -/
def FloatFormat.width (f : FloatFormat) : Nat := f.exponent + f.precision
def FloatFormat.fracBits (f : FloatFormat) : Nat := f.precision - 1
def FloatFormat.fracUnit (f : FloatFormat) : Nat := pow2 f.fracBits
def FloatFormat.sentinel (f : FloatFormat) : Nat := pow2 f.exponent - 1
def FloatFormat.signBit (f : FloatFormat) : Nat := pow2 (f.width - 1)
def FloatFormat.Valid (f : FloatFormat) : Prop := 2 ≤ f.exponent ∧ 2 ≤ f.precision

def floatFraction (f : FloatFormat) (word : Nat) : Nat := word % f.fracUnit
def floatExponent (f : FloatFormat) (word : Nat) : Nat := (word / f.fracUnit) % pow2 f.exponent
def floatSign (f : FloatFormat) (word : Nat) : Bool := decide (word / f.signBit % 2 = 1)

/-- Normal magnitude in exact units of the smallest IEEE subnormal of this
format. No real-number approximation enters the implementation or contract. -/
def floatMagnitude (f : FloatFormat) (word : Nat) : Nat :=
  if floatExponent f word = 0 then 0
  else (f.fracUnit + floatFraction f word) * pow2 (floatExponent f word - 1)

inductive FloatValue where
  | nan
  | infinity (negative : Bool)
  | zero (negative : Bool)
  | finite (value : Int)
  deriving DecidableEq, Repr

def floatDecode (f : FloatFormat) (word : Nat) : FloatValue :=
  let sign := floatSign f word
  if floatExponent f word = f.sentinel then
    if floatFraction f word = 0 then .infinity sign else .nan
  else if floatExponent f word = 0 then .zero sign
  else .finite (if sign then -(floatMagnitude f word : Int) else (floatMagnitude f word : Int))

def negateFloat : FloatValue → FloatValue
  | .nan => .nan
  | .infinity s => .infinity (!s)
  | .zero s => .zero (!s)
  | .finite n => .finite (-n)

def signedEncoding (f : FloatFormat) (negative : Bool) (magnitudeWord : Nat) : Nat :=
  ((if negative then f.signBit else 0) + magnitudeWord) % pow2 f.width

def floatZero (f : FloatFormat) (negative : Bool) : Nat := signedEncoding f negative 0
def floatInfinity (f : FloatFormat) (negative : Bool) : Nat :=
  signedEncoding f negative (f.sentinel * f.fracUnit)
def floatNaN (f : FloatFormat) : Nat :=
  signedEncoding f false (f.sentinel * f.fracUnit + pow2 (f.precision - 2))

/-- Highest unsigned finite-normal encoding. -/
def lastFiniteWord (f : FloatFormat) : Nat := f.sentinel * f.fracUnit - 1

/-- Enumerate zero and every normal finite positive encoding; denormal bit
patterns map to zero. Duplicate zero candidates do not affect minimization. -/
def finiteCandidate (f : FloatFormat) (i : Nat) : Nat :=
  if i < f.fracUnit then 0 else i

def distance (a b : Nat) : Nat := (a - b) + (b - a)

/-- Distance is primary; the low significand bit breaks exact ties toward even. -/
def roundingScore (f : FloatFormat) (magnitude index : Nat) : Nat :=
  2 * distance magnitude (floatMagnitude f (finiteCandidate f index)) +
    finiteCandidate f index % 2

/-- Executable bounded search; ties in the complete score keep the earlier
candidate. The proof below works for every scoring function and finite bound. -/
def minimumIndex (score : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
      let old := minimumIndex score n
      if score (n + 1) < score old then n + 1 else old

theorem minimumIndex_bound (score : Nat → Nat) (n : Nat) : minimumIndex score n ≤ n := by
  induction n with
  | zero => simp [minimumIndex]
  | succ n ih =>
      simp only [minimumIndex]
      split <;> omega

theorem minimumIndex_minimal (score : Nat → Nat) (n i : Nat) (hi : i ≤ n) :
    score (minimumIndex score n) ≤ score i := by
  induction n generalizing i with
  | zero =>
      have h : i = 0 := by omega
      subst i
      simp [minimumIndex]
  | succ n ih =>
      by_cases hnew : score (n + 1) < score (minimumIndex score n)
      · simp only [minimumIndex, ite_eq_left hnew]
        by_cases hlast : i = n + 1
        · subst i; exact Nat.le_refl _
        · exact Nat.le_trans (Nat.le_of_lt hnew) (ih i (by omega))
      · simp only [minimumIndex, ite_eq_right hnew]
        by_cases hlast : i = n + 1
        · subst i; omega
        · exact ih i (by omega)

def roundFinite (f : FloatFormat) (magnitude : Nat) : Nat :=
  finiteCandidate f (minimumIndex (roundingScore f magnitude) (lastFiniteWord f))

theorem float_signBit_factorization (f : FloatFormat) (hp : 1 ≤ f.precision) :
    f.signBit = pow2 f.exponent * f.fracUnit := by
  have hexp : f.width - 1 = f.exponent + (f.precision - 1) := by
    unfold FloatFormat.width
    omega
  simp only [FloatFormat.signBit, hexp, pow2, Nat.pow_add,
    FloatFormat.fracUnit, FloatFormat.fracBits]

theorem float_totalWidth_factorization (f : FloatFormat) (hp : 1 ≤ f.precision) :
    pow2 f.width = 2 * f.signBit := by
  have hw : 0 < f.width := by unfold FloatFormat.width; omega
  have hexp : f.width = (f.width - 1) + 1 := by omega
  conv => lhs; rw [hexp]
  simp only [pow2, Nat.pow_succ, FloatFormat.signBit]
  omega

theorem finiteCandidate_bound (f : FloatFormat) (hp : 1 ≤ f.precision)
    (i : Nat) (hi : i ≤ lastFiniteWord f) : finiteCandidate f i < f.signBit := by
  have hunit := pow2_positive f.fracBits
  have hexp := pow2_positive f.exponent
  have hsent : f.sentinel < pow2 f.exponent := by
    unfold FloatFormat.sentinel
    omega
  have htop := Nat.mul_lt_mul_of_pos_right hsent hunit
  change f.sentinel * f.fracUnit < pow2 f.exponent * f.fracUnit at htop
  have hsign := float_signBit_factorization f hp
  have hc : finiteCandidate f i ≤ i := by
    unfold finiteCandidate
    split <;> omega
  unfold lastFiniteWord at hi
  change 0 < f.fracUnit at hunit
  omega

theorem roundFinite_bound (f : FloatFormat) (hp : 1 ≤ f.precision) (m : Nat) :
    roundFinite f m < f.signBit := by
  exact finiteCandidate_bound f hp _ (minimumIndex_bound _ _)

/-- The final modulo is only totalization outside valid formats: a valid
finite candidate's sign and payload survive encoding without truncation. -/
theorem signedEncoding_exact (f : FloatFormat) (hp : 1 ≤ f.precision)
    (s : Bool) (word : Nat) (hw : word < f.signBit) :
    signedEncoding f s word = (if s then f.signBit else 0) + word := by
  have htotal := float_totalWidth_factorization f hp
  have hsum : (if s then f.signBit else 0) + word < pow2 f.width := by
    cases s <;> simp <;> omega
  exact Nat.mod_eq_of_lt hsum

/-- This relation quantifies over all representable finite candidates and
contains neither `minimumIndex` nor `roundFinite`. -/
def NearestFiniteContract (f : FloatFormat) (magnitude word : Nat) : Prop :=
  (∃ i, i ≤ lastFiniteWord f ∧ word = finiteCandidate f i) ∧
  ∀ i, i ≤ lastFiniteWord f →
    2 * distance magnitude (floatMagnitude f word) + word % 2 ≤
      2 * distance magnitude (floatMagnitude f (finiteCandidate f i)) +
        finiteCandidate f i % 2

theorem roundFinite_contract (f : FloatFormat) (magnitude : Nat) :
    NearestFiniteContract f magnitude (roundFinite f magnitude) := by
  refine ⟨⟨_, minimumIndex_bound _ _, rfl⟩, ?_⟩
  intro i hi
  exact minimumIndex_minimal (roundingScore f magnitude) (lastFiniteWord f) i hi

/-- Numeric nearestness, with no output-side assumption. -/
theorem roundFinite_nearest (f : FloatFormat) (magnitude i : Nat)
    (hi : i ≤ lastFiniteWord f) :
    distance magnitude (floatMagnitude f (roundFinite f magnitude)) ≤
      distance magnitude (floatMagnitude f (finiteCandidate f i)) := by
  have h := (roundFinite_contract f magnitude).2 i hi
  have hp := Nat.mod_lt (finiteCandidate f i) (by decide : 0 < 2)
  omega

/-- If an equally near even candidate exists, the result has even low bit. -/
theorem roundFinite_ties_even (f : FloatFormat) (magnitude i : Nat)
    (hi : i ≤ lastFiniteWord f)
    (hequal : distance magnitude (floatMagnitude f (finiteCandidate f i)) =
      distance magnitude (floatMagnitude f (roundFinite f magnitude)))
    (heven : finiteCandidate f i % 2 = 0) : roundFinite f magnitude % 2 = 0 := by
  have h := (roundFinite_contract f magnitude).2 i hi
  omega

def overflowThreshold (f : FloatFormat) : Nat :=
  floatMagnitude f (lastFiniteWord f) + pow2 (f.sentinel - 3)

/-- The pre-round denormal test is intentional: vendor floating cores flush
such a result even if rounding in gradual-underflow IEEE arithmetic could make
it normal. Finite search covers the remaining full single/custom domain. -/
def encodeFloatInteger (f : FloatFormat) (n : Int) : Nat :=
  let sign := decide (n < 0)
  if n.natAbs < f.fracUnit then floatZero f sign
  else if overflowThreshold f ≤ n.natAbs then floatInfinity f sign
  else signedEncoding f sign (roundFinite f n.natAbs)

def addFloatValues (f : FloatFormat) : FloatValue → FloatValue → Nat
  | .nan, _ => floatNaN f
  | _, .nan => floatNaN f
  | .infinity a, .infinity b => if a == b then floatInfinity f a else floatNaN f
  | .infinity a, _ => floatInfinity f a
  | _, .infinity b => floatInfinity f b
  | .zero a, .zero b => floatZero f (a && b)
  | .zero _, .finite n => encodeFloatInteger f n
  | .finite n, .zero _ => encodeFloatInteger f n
  | .finite a, .finite b => encodeFloatInteger f (a + b)

def floatEval (f : FloatFormat) (subtract : Bool) (a b : Nat) : Nat :=
  addFloatValues f (floatDecode f a)
    (if subtract then negateFloat (floatDecode f b) else floatDecode f b)

/-- Independent result clauses for exact finite signed sums. -/
def FloatIntegerContract (f : FloatFormat) (n : Int) (result : Nat) : Prop :=
  (n.natAbs < f.fracUnit ∧ result = floatZero f (decide (n < 0))) ∨
  (f.fracUnit ≤ n.natAbs ∧ overflowThreshold f ≤ n.natAbs ∧
    result = floatInfinity f (decide (n < 0))) ∨
  (f.fracUnit ≤ n.natAbs ∧ n.natAbs < overflowThreshold f ∧
    ∃ word, NearestFiniteContract f n.natAbs word ∧
      result = signedEncoding f (decide (n < 0)) word)

theorem encodeFloatInteger_contract (f : FloatFormat) (n : Int) :
    FloatIntegerContract f n (encodeFloatInteger f n) := by
  unfold FloatIntegerContract
  by_cases hsmall : n.natAbs < f.fracUnit
  · exact Or.inl ⟨hsmall, by simp [encodeFloatInteger, hsmall]⟩
  · by_cases hlarge : overflowThreshold f ≤ n.natAbs
    · exact Or.inr (Or.inl ⟨by omega, hlarge, by simp [encodeFloatInteger, hsmall, hlarge]⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega, _, roundFinite_contract _ _,
        by simp [encodeFloatInteger, hsmall, hlarge]⟩)

theorem encodeFloatInteger_normal_bits (f : FloatFormat) (hp : 1 ≤ f.precision)
    (n : Int) (hsmall : f.fracUnit ≤ n.natAbs)
    (hlarge : n.natAbs < overflowThreshold f) :
    encodeFloatInteger f n = (if n < 0 then f.signBit else 0) + roundFinite f n.natAbs := by
  have hzero : ¬n.natAbs < f.fracUnit := by omega
  have hinf : ¬overflowThreshold f ≤ n.natAbs := by omega
  simp only [encodeFloatInteger, ite_eq_right hzero, ite_eq_right hinf]
  simpa using signedEncoding_exact f hp (decide (n < 0)) (roundFinite f n.natAbs)
    (roundFinite_bound f hp _)

/-- The full scalar floating contract includes all special cases as well as
finite exact sums. No executable floating arithmetic function appears here. -/
def FloatValuesContract (f : FloatFormat) (a b : FloatValue) (result : Nat) : Prop :=
  match a, b with
  | .nan, _ => result = floatNaN f
  | _, .nan => result = floatNaN f
  | .infinity x, .infinity y =>
      if x == y then result = floatInfinity f x else result = floatNaN f
  | .infinity x, _ => result = floatInfinity f x
  | _, .infinity y => result = floatInfinity f y
  | .zero x, .zero y => result = floatZero f (x && y)
  | .zero _, .finite n => FloatIntegerContract f n result
  | .finite n, .zero _ => FloatIntegerContract f n result
  | .finite x, .finite y => FloatIntegerContract f (x + y) result

theorem addFloatValues_contract (f : FloatFormat) (a b : FloatValue) :
    FloatValuesContract f a b (addFloatValues f a b) := by
  cases a <;> cases b <;> simp only [FloatValuesContract, addFloatValues]
  all_goals first
    | rfl
    | exact encodeFloatInteger_contract _ _
    | (split <;> rfl)

def FloatNumericalContract (f : FloatFormat) (subtract : Bool) (a b result : Nat) : Prop :=
  FloatValuesContract f (floatDecode f a)
    (if subtract then negateFloat (floatDecode f b) else floatDecode f b) result

theorem floatEval_contract (f : FloatFormat) (subtract : Bool) (a b : Nat) :
    FloatNumericalContract f subtract a b (floatEval f subtract a b) := by
  exact addFloatValues_contract _ _ _

theorem float_finite_addition (f : FloatFormat) (a b : Nat) (x y : Int)
    (ha : floatDecode f a = .finite x) (hb : floatDecode f b = .finite y) :
    FloatIntegerContract f (x + y) (floatEval f false a b) := by
  simpa [floatEval, ha, hb, addFloatValues] using encodeFloatInteger_contract f (x + y)

theorem float_finite_subtraction (f : FloatFormat) (a b : Nat) (x y : Int)
    (ha : floatDecode f a = .finite x) (hb : floatDecode f b = .finite y) :
    FloatIntegerContract f (x - y) (floatEval f true a b) := by
  simpa [floatEval, ha, hb, negateFloat, addFloatValues, Int.sub_eq_add_neg]
    using encodeFloatInteger_contract f (x - y)

theorem signedEncoding_bound (f : FloatFormat) (s : Bool) (word : Nat) :
    signedEncoding f s word < pow2 f.width := by
  exact Nat.mod_lt _ (pow2_positive _)

theorem encodeFloatInteger_bound (f : FloatFormat) (n : Int) :
    encodeFloatInteger f n < pow2 f.width := by
  unfold encodeFloatInteger
  split
  · exact signedEncoding_bound _ _ _
  · split <;> exact signedEncoding_bound _ _ _

theorem addFloatValues_bound (f : FloatFormat) (a b : FloatValue) :
    addFloatValues f a b < pow2 f.width := by
  cases a <;> cases b <;> simp only [addFloatValues]
  all_goals first
    | exact signedEncoding_bound _ _ _
    | exact encodeFloatInteger_bound _ _
    | (split <;> exact signedEncoding_bound _ _ _)

theorem floatEval_bound (f : FloatFormat) (subtract : Bool) (a b : Nat) :
    floatEval f subtract a b < pow2 f.width := by
  exact addFloatValues_bound _ _ _

/-- The common lane API used by the generated bus circuit. -/
inductive ArithmeticConfig where
  | fixed (lane : FixedLane)
  | floating (format : FloatFormat) (subtract : Bool)
  deriving DecidableEq, Repr

def arithmeticWidth : ArithmeticConfig → Nat
  | .fixed lane => lane.out.width
  | .floating format _ => format.width

def arithmeticEval : ArithmeticConfig → Nat → Nat → Option Nat
  | .fixed lane, a, b => fixedEval lane a b
  | .floating format sub, a, b => some (floatEval format sub a b)

def ArithmeticContract (c : ArithmeticConfig) (a b : Nat) (result : Option Nat) : Prop :=
  match c with
  | .fixed lane => FixedNumericalContract lane a b result
  | .floating f sub => ∃ word, result = some word ∧ FloatNumericalContract f sub a b word

theorem arithmeticEval_contract (c : ArithmeticConfig) (a b : Nat) :
    ArithmeticContract c a b (arithmeticEval c a b) := by
  cases c with
  | fixed lane => exact fixedEval_contract _ _ _
  | floating f sub => exact ⟨_, rfl, floatEval_contract _ _ _ _⟩

theorem arithmeticEval_bound (c : ArithmeticConfig) (a b word : Nat)
    (h : arithmeticEval c a b = some word) : word < pow2 (arithmeticWidth c) := by
  cases c with
  | fixed lane => exact fixedEval_bound lane a b word h
  | floating f sub =>
      simp only [arithmeticEval, Option.some.injEq] at h
      subst word
      exact floatEval_bound _ _ _ _

/-- Parameterized productive witnesses: error mode accepts a zero result for
every positive output width; other modes always produce an encoded word. -/
theorem wrap_produces (f : FixedFormat) (n : Int) : ∃ word, applyOverflow f .wrap n = some word :=
  ⟨_, rfl⟩

theorem saturate_produces (f : FixedFormat) (n : Int) : ∃ word, applyOverflow f .saturate n = some word :=
  ⟨_, rfl⟩

theorem float_produces (f : FloatFormat) (sub : Bool) (a b : Nat) :
    ∃ word, arithmeticEval (.floating f sub) a b = some word := ⟨_, rfl⟩

theorem float_single_negative_zeros : floatEval ⟨8, 24⟩ false 2147483648 2147483648 = 2147483648 := by decide
theorem float_single_cancellation_infinities : floatEval ⟨8, 24⟩ false 2139095040 4286578688 = 2143289344 := by decide
theorem float_single_subnormal_flushed : floatEval ⟨8, 24⟩ false 1 0 = 0 := by decide
set_option maxRecDepth 10000 in
theorem float_custom_one_plus_one : floatEval ⟨4, 4⟩ false 56 56 = 64 := by decide

end Casper.BusAddsubFamily
