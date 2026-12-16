import Std

/-!
Concrete numerical floating arithmetic for the Hilbert represented circuit.

Finite values are signed integer coefficients of a format's common minimum
quantum.  Thus normal and subnormal finite values share an exact integer domain.
The primitive computes a half sum, rounds it to an adaptive power-of-two
lattice (nearest, ties to even), and maps exponent overflow to signed infinity.
NaN and infinities have explicit executable tables.  The specification below
uses lattice membership, a half-spacing error interval, even ties, and an
independent output classification; it does not invoke the executable adder.

This is a concrete numerical model, not a claim of equivalence to every Xilinx
floating implementation.  It identifies positive and negative zero and all NaN
payloads.  Physical sign-zero/payload bits, vendor custom-format admissibility,
denormal policy, packed-word encoding and primitive startup remain external
correspondence boundaries.  In particular no hardware IEEE bridge is assumed.
-/

namespace Casper.Blocks.HilbertFamily.Float

structure Format where
  expWidth : Nat
  precision : Nat
  deriving DecidableEq, Repr

def Format.single : Format := ⟨8, 24⟩

/-- The source's precision includes the implicit leading significand bit. -/
def Format.bitWidth (f : Format) : Nat := f.expWidth + f.precision

/-- Meaningful standard/custom numerical formats; malformed resolved inputs
are retained by the enclosing Hilbert configuration resolver. -/
def Format.Valid (f : Format) : Prop := 2 ≤ f.expWidth ∧ 2 ≤ f.precision

instance formatValidDecidable (f : Format) : Decidable f.Valid := inferInstanceAs
  (Decidable (2 ≤ f.expWidth ∧ 2 ≤ f.precision))

/-- One coefficient denotes this power of two in ordinary real units. -/
def Format.minimumQuantumExponent (f : Format) : Int :=
  3 - (2 : Int) ^ (f.expWidth - 1) - (f.precision : Int)

/-- Largest finite binade's shift above the common minimum quantum. -/
def Format.maxShift (f : Format) : Nat := 2 ^ f.expWidth - 3

/-- Overflow occurs when the rounded magnitude reaches this coefficient. -/
def Format.overflowMagnitude (f : Format) : Int :=
  (2 : Int) ^ (f.precision + f.maxShift)

inductive Value where
  | finite (coefficient : Int)
  | posInf
  | negInf
  | nan
  deriving DecidableEq, Repr

/-- Adaptive lattice: retain at most precision significant binary digits
before a possible carry; values below the normal threshold use spacing one. -/
def roundingShift (f : Format) (z : Int) : Nat :=
  z.natAbs.log2 - f.precision

def spacing (f : Format) (z : Int) : Int :=
  (2 : Int) ^ roundingShift f z

/-- Integer-only executable round-to-nearest, ties to an even lattice index. -/
def roundedIndex (z s : Int) : Int :=
  let q := z / s
  let r := z % s
  if 2 * r < s then q
  else if s < 2 * r then q + 1
  else if q % 2 = 0 then q else q + 1

def roundedCoefficient (f : Format) (z : Int) : Int :=
  roundedIndex z (2 * spacing f z) * spacing f z

def classify (f : Format) (z : Int) : Value :=
  if z ≤ -f.overflowMagnitude then .negInf
  else if f.overflowMagnitude ≤ z then .posInf
  else .finite z

def quantize (f : Format) (z : Int) : Value :=
  classify f (roundedCoefficient f z)

/-- Independent numerical rounding condition on a lattice, including negative
inputs and both possible ties.  The interval is an exact half-ULP bound in
minimum-quantum units; the even-index condition resolves ties. -/
def NearestEven (s z y : Int) : Prop :=
  ∃ k : Int, y = k * s ∧
    -s ≤ 2 * (y - z) ∧ 2 * (y - z) ≤ s ∧
    ((2 * (y - z) = -s ∨ 2 * (y - z) = s) → k % 2 = 0)

/-- Independent finite/overflow partition of a rounded numerical coefficient. -/
def Classification (f : Format) (y : Int) (out : Value) : Prop :=
  (out = .finite y ∧ -f.overflowMagnitude < y ∧ y < f.overflowMagnitude) ∨
  (out = .posInf ∧ f.overflowMagnitude ≤ y) ∨
  (out = .negInf ∧ y ≤ -f.overflowMagnitude)

/-- Double the output lattice and compare with the undivided numerator.
This makes half-quantum ties exact, including at the subnormal threshold. -/
def HalfNearest (s z y : Int) : Prop := NearestEven (2*s) z (2*y)

def NumericSpec (f : Format) (z : Int) (out : Value) : Prop :=
  ∃ y : Int, HalfNearest (spacing f z) z y ∧ Classification f y out

theorem int_two_pow_pos (n : Nat) : 0 < (2 : Int) ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [Int.pow_succ]
    omega

theorem spacing_pos (f : Format) (z : Int) : 0 < spacing f z :=
  int_two_pow_pos _

theorem overflowMagnitude_pos (f : Format) : 0 < f.overflowMagnitude :=
  int_two_pow_pos _

theorem roundedIndex_nearest (z s : Int) (hs : 0 < s) :
    NearestEven s z (roundedIndex z s * s) := by
  have hr0 : 0 ≤ z % s := Int.emod_nonneg _ (by omega)
  have hr1 : z % s < s := Int.emod_lt_of_pos _ hs
  have hz : z = z / s * s + z % s := by
    simpa [Int.mul_comm] using (Int.mul_ediv_add_emod z s).symm
  have hn : (z / s + 1) * s = z / s * s + s := by
    simp [Int.add_mul]
  unfold roundedIndex
  dsimp only
  split
  · refine ⟨z / s, rfl, ?_, ?_, ?_⟩
    · omega
    · omega
    · intro h
      omega
  · split
    · refine ⟨z / s + 1, rfl, ?_, ?_, ?_⟩
      · omega
      · omega
      · intro h
        omega
    · split
      · refine ⟨z / s, rfl, ?_, ?_, ?_⟩
        · omega
        · omega
        · intro _
          assumption
      · refine ⟨z / s + 1, rfl, ?_, ?_, ?_⟩
        · omega
        · omega
        · intro _
          omega

theorem roundedCoefficient_nearest (f : Format) (z : Int) :
    HalfNearest (spacing f z) z (roundedCoefficient f z) :=
  by
    have hs := spacing_pos f z
    have h := roundedIndex_nearest z (2 * spacing f z) (by omega)
    unfold HalfNearest roundedCoefficient
    rw [Int.mul_left_comm]
    exact h

theorem roundedCoefficient_error (f : Format) (z : Int) :
    -spacing f z ≤ 2 * roundedCoefficient f z - z ∧
      2 * roundedCoefficient f z - z ≤ spacing f z := by
  obtain ⟨_, _, hlo, hhi, _⟩ := roundedCoefficient_nearest f z
  omega

private theorem nearestEven_no_index_lt (s z k l : Int) (hs : 0 < s)
    (hklo : -s ≤ 2 * (k * s - z)) (_hkhi : 2 * (k * s - z) ≤ s)
    (hkTie : (2 * (k * s - z) = -s ∨ 2 * (k * s - z) = s) → k % 2 = 0)
    (_hllo : -s ≤ 2 * (l * s - z)) (hlhi : 2 * (l * s - z) ≤ s)
    (hlTie : (2 * (l * s - z) = -s ∨ 2 * (l * s - z) = s) → l % 2 = 0) :
    ¬ k < l := by
  intro hlt
  have hstep : (k + 1) * s ≤ l * s :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  simp only [Int.add_mul, Int.one_mul] at hstep
  have hkt : 2 * (k * s - z) = -s := by omega
  have hlt' : 2 * (l * s - z) = s := by omega
  have hke : k % 2 = 0 := hkTie (Or.inl hkt)
  have hle : l % 2 = 0 := hlTie (Or.inr hlt')
  have htwo : k + 2 ≤ l := by omega
  have hstep2 : (k + 2) * s ≤ l * s :=
    Int.mul_le_mul_of_nonneg_right htwo (by omega)
  simp only [Int.add_mul] at hstep2
  omega

/-- The independent nearest-even relation determines one coefficient; it
cannot conceal an arbitrary choice of rounded result. -/
theorem nearestEven_unique (s z y w : Int) (hs : 0 < s)
    (hy : NearestEven s z y) (hw : NearestEven s z w) : y = w := by
  obtain ⟨k, rfl, hklo, hkhi, hkt⟩ := hy
  obtain ⟨l, rfl, hllo, hlhi, hlt⟩ := hw
  have hkl := nearestEven_no_index_lt s z k l hs hklo hkhi hkt hllo hlhi hlt
  have hlk := nearestEven_no_index_lt s z l k hs hllo hlhi hlt hklo hkhi hkt
  have heq : k = l := by omega
  simp [heq]

theorem classify_correct (f : Format) (y : Int) :
    Classification f y (classify f y) := by
  unfold classify Classification
  split
  · exact Or.inr (Or.inr ⟨rfl, by assumption⟩)
  · split
    · exact Or.inr (Or.inl ⟨rfl, by assumption⟩)
    · exact Or.inl ⟨rfl, by omega, by omega⟩

theorem quantize_correct (f : Format) (z : Int) :
    NumericSpec f z (quantize f z) :=
  ⟨roundedCoefficient f z, roundedCoefficient_nearest f z, classify_correct f _⟩

theorem classify_finite_iff (f : Format) (y v : Int) :
    classify f y = .finite v ↔
      y = v ∧ -f.overflowMagnitude < y ∧ y < f.overflowMagnitude := by
  unfold classify
  split
  · simp_all <;> omega
  · split <;> simp_all <;> omega

theorem classify_positive_overflow_iff (f : Format) (y : Int) :
    classify f y = .posInf ↔ f.overflowMagnitude ≤ y := by
  have hp := overflowMagnitude_pos f
  unfold classify
  split
  · simp_all <;> omega
  · split <;> simp_all

theorem classify_negative_overflow_iff (f : Format) (y : Int) :
    classify f y = .negInf ↔ y ≤ -f.overflowMagnitude := by
  have hp := overflowMagnitude_pos f
  unfold classify
  split
  · simp_all
  · split <;> simp_all

theorem classification_iff (f : Format) (y : Int) (out : Value) :
    Classification f y out ↔ out = classify f y := by
  have hp := overflowMagnitude_pos f
  constructor
  · intro h
    rcases h with ⟨rfl, hlo, hhi⟩ | ⟨rfl, hhi⟩ | ⟨rfl, hlo⟩
    · simp [classify, show ¬ y ≤ -f.overflowMagnitude by omega,
        show ¬ f.overflowMagnitude ≤ y by omega]
    · simp [classify, show ¬ y ≤ -f.overflowMagnitude by omega, hhi]
    · simp [classify, hlo]
  · rintro rfl
    exact classify_correct f y

/-- Completeness as well as soundness: the independent numerical relation
characterizes exactly the executable primitive result. -/
theorem numericSpec_iff (f : Format) (z : Int) (out : Value) :
    NumericSpec f z out ↔ out = quantize f z := by
  constructor
  · rintro ⟨y, hy, hout⟩
    have hs := spacing_pos f z
    have h2 := nearestEven_unique (2 * spacing f z) z (2*y) (2*roundedCoefficient f z)
      (by omega) hy (roundedCoefficient_nearest f z)
    have heq : y = roundedCoefficient f z := by omega
    subst y
    exact (classification_iff f _ out).mp hout
  · rintro rfl
    exact quantize_correct f z

theorem quantize_finite_error (f : Format) (z v : Int)
    (h : quantize f z = .finite v) :
    HalfNearest (spacing f z) z v ∧
      -f.overflowMagnitude < v ∧ v < f.overflowMagnitude := by
  obtain ⟨heq, hlo, hhi⟩ := (classify_finite_iff f (roundedCoefficient f z) v).mp h
  subst v
  exact ⟨roundedCoefficient_nearest f z, hlo, hhi⟩

def neg : Value → Value
  | .finite x => .finite (-x)
  | .posInf => .negInf
  | .negInf => .posInf
  | .nan => .nan

def add (f : Format) : Value → Value → Value
  | .nan, _ => .nan
  | _, .nan => .nan
  | .posInf, .negInf => .nan
  | .negInf, .posInf => .nan
  | .posInf, _ => .posInf
  | _, .posInf => .posInf
  | .negInf, _ => .negInf
  | _, .negInf => .negInf
  | .finite x, .finite y => quantize f (x + y)

def sub (f : Format) (a b : Value) : Value := add f a (neg b)

/-- Independent public addition contract.  Finite arithmetic is a numerical
relation, while nonfinite cases state their complete observable table. -/
def AddSpec (f : Format) (a b out : Value) : Prop :=
  match a, b with
  | .finite x, .finite y => NumericSpec f (x + y) out
  | .nan, _ => out = .nan
  | _, .nan => out = .nan
  | .posInf, .negInf => out = .nan
  | .negInf, .posInf => out = .nan
  | .posInf, _ => out = .posInf
  | _, .posInf => out = .posInf
  | .negInf, _ => out = .negInf
  | _, .negInf => out = .negInf

/-- Independent subtraction specification; finite input is x-y, and the
infinity table is stated directly rather than delegated to the adder. -/
def SubSpec (f : Format) (a b out : Value) : Prop :=
  match a, b with
  | .finite x, .finite y => NumericSpec f (x - y) out
  | .nan, _ => out = .nan
  | _, .nan => out = .nan
  | .posInf, .posInf => out = .nan
  | .negInf, .negInf => out = .nan
  | .posInf, _ => out = .posInf
  | .negInf, _ => out = .negInf
  | _, .posInf => out = .negInf
  | _, .negInf => out = .posInf

theorem add_correct (f : Format) (a b : Value) : AddSpec f a b (add f a b) := by
  cases a <;> cases b <;> simp [AddSpec, add, quantize_correct]

theorem sub_correct (f : Format) (a b : Value) : SubSpec f a b (sub f a b) := by
  cases a <;> cases b <;> simp [SubSpec, sub, add, neg, Int.sub_eq_add_neg,
    quantize_correct]

theorem add_spec_iff (f : Format) (a b out : Value) :
    AddSpec f a b out ↔ out = add f a b := by
  cases a <;> cases b <;> simp [AddSpec, add, numericSpec_iff]

theorem sub_spec_iff (f : Format) (a b out : Value) :
    SubSpec f a b out ↔ out = sub f a b := by
  cases a <;> cases b <;> simp [SubSpec, sub, add, neg, Int.sub_eq_add_neg,
    numericSpec_iff]

theorem add_finite_error (f : Format) (x y v : Int)
    (h : add f (.finite x) (.finite y) = .finite v) :
    HalfNearest (spacing f (x + y)) (x + y) v ∧
      -f.overflowMagnitude < v ∧ v < f.overflowMagnitude :=
  quantize_finite_error f (x + y) v h

theorem sub_finite_error (f : Format) (x y v : Int)
    (h : sub f (.finite x) (.finite y) = .finite v) :
    HalfNearest (spacing f (x - y)) (x - y) v ∧
      -f.overflowMagnitude < v ∧ v < f.overflowMagnitude := by
  apply quantize_finite_error f (x - y) v
  simpa [sub, add, neg, Int.sub_eq_add_neg] using h

theorem neg_involutive (x : Value) : neg (neg x) = x := by
  cases x <;> simp [neg]

theorem special_table (f : Format) :
    add f .posInf .negInf = .nan ∧
    add f .negInf .posInf = .nan ∧
    add f .posInf .posInf = .posInf ∧
    add f .negInf .negInf = .negInf ∧
    sub f .posInf .posInf = .nan ∧
    sub f .negInf .negInf = .nan ∧
    sub f .posInf .negInf = .posInf ∧
    sub f .negInf .posInf = .negInf := by
  simp [add, sub, neg]

theorem nan_absorbing (f : Format) (v : Value) :
    add f .nan v = .nan ∧ add f v .nan = .nan ∧
    sub f .nan v = .nan ∧ sub f v .nan = .nan := by
  cases v <;> simp [add, sub, neg]

theorem roundedIndex_zero (s : Int) (hs : 0 < s) : roundedIndex 0 s = 0 := by
  simp [roundedIndex, hs]

theorem quantize_zero (f : Format) : quantize f 0 = .finite 0 := by
  have hs := spacing_pos f 0
  have hp := overflowMagnitude_pos f
  have hhi : ¬ f.overflowMagnitude ≤ (0 : Int) := by omega
  simp [quantize, roundedCoefficient, roundedIndex_zero (2 * spacing f 0) (by omega), classify, hhi]

/-- Every custom parameter pair admits a productive finite input, including
the zero/subnormal boundary; this does not require a correctness hypothesis. -/
theorem productive_zero (f : Format) :
    add f (.finite 0) (.finite 0) = .finite 0 ∧
    sub f (.finite 0) (.finite 0) = .finite 0 := by
  simp [add, sub, neg, quantize_zero]

/-- The coefficient for ordinary numerical one when the minimum quantum
exponent is nonpositive, as it is for every Format.Valid format. -/
def oneCoefficient (f : Format) : Int :=
  (2 : Int) ^ (2 ^ (f.expWidth - 1) + f.precision - 3)

def one (f : Format) : Value := .finite (oneCoefficient f)

theorem single_metadata :
    Format.single.Valid ∧ Format.single.bitWidth = 32 ∧
      Format.single.minimumQuantumExponent = -149 := by
  decide

theorem single_one_add_one :
    add Format.single (one Format.single) (one Format.single) =
      one Format.single := by decide +kernel

theorem single_half_sum :
    add Format.single (one Format.single) (.finite 0) =
      .finite ((2 : Int)^148) ∧
    sub Format.single (.finite 0) (one Format.single) =
      .finite (-((2 : Int)^148)) := by decide +kernel

def witnessFormat : Format := ⟨2, 3⟩

theorem custom_rounding_witnesses :
    roundedCoefficient witnessFormat 18 = 8 ∧
    roundedCoefficient witnessFormat 22 = 12 ∧
    roundedCoefficient witnessFormat (-18) = -8 ∧
    roundedCoefficient witnessFormat (-22) = -12 := by
  decide

theorem custom_subnormal_and_overflow_witnesses :
    add witnessFormat (.finite 1) (.finite 1) = .finite 1 ∧
    add witnessFormat (.finite 14) (.finite 14) = .finite 14 ∧
    add witnessFormat (.finite (-14)) (.finite (-14)) = .finite (-14) ∧
    sub witnessFormat (.finite 14) (.finite 14) = .finite 0 := by
  decide

theorem custom_one_add_one :
    add witnessFormat (one witnessFormat) (one witnessFormat) =
      one witnessFormat := by
  decide

theorem subnormal_half_ties :
    add witnessFormat (.finite 1) (.finite 0) = .finite 0 ∧
    sub witnessFormat (.finite 1) (.finite (-2)) = .finite 2 ∧
    add witnessFormat (.finite (-3)) (.finite 0) = .finite (-2) := by decide

end Casper.Blocks.HilbertFamily.Float
