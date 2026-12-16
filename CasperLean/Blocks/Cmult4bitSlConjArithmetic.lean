import CasperLean.Blocks.Cmult4bitSlConjModel

/-!
Exact full-precision arithmetic and decoding for the source-routed circuit.
Integer coefficients carry arbitrary inherited binary points. The common-scale
theorems state the mathematical conjugating product in one exact unit, including
mixed points; there is no quantization, saturation, or modular arithmetic in the
represented six-child computation. Bit-vector packing below is a proved corollary,
not an assertion about the proprietary vendor's inferred output type.
-/
namespace Casper.Cmult4bitSlConj

theorem outputPoint_eq_publicPoint (f : Formats) (p : OutputPort) :
    outputPoint f p = publicPoint f p := by
  cases p <;> rfl

theorem product_clauses (x : Values) :
    mulChildren x .ac = x .a * x .c ∧
    mulChildren x .ad = x .a * x .d ∧
    mulChildren x .bc = x .b * x .c ∧
    mulChildren x .bd = x .b * x .d := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Child arithmetic composes to the independently stated public specification. -/
theorem arithmetic_contract (f : Formats) (x : Values) :
    addChildren f (mulChildren x) = publicSpec f x := by
  funext p
  cases p <;> rfl

theorem addSample_productSample (f : Formats) (tick : Nat) (x : Input) :
    addSample f (productSample tick x) = specSample f tick x := by
  simp only [addSample, productSample, specSample, arithmetic_contract]

theorem align_refl (point coefficient : Int) : align point point coefficient = coefficient := by
  simp [align]

theorem align_add (target source a b : Int) :
    align target source (a + b) = align target source a + align target source b := by
  simp only [align, Int.add_mul]

theorem align_sub (target source a b : Int) :
    align target source (a - b) = align target source a - align target source b := by
  simp only [align, Int.sub_mul]

/-- Alignment to a finer point is exact; two successive left shifts compose. -/
theorem align_trans (target middle source coefficient : Int)
    (hsource : source ≤ middle) (htarget : middle ≤ target) :
    align target middle (align middle source coefficient) = align target source coefficient := by
  have h : (middle - source).toNat + (target - middle).toNat =
      (target - source).toNat := by omega
  simp only [align, Int.mul_assoc, ← Int.pow_add, h]

/-- A product observed at point q+q is the product of operands observed at q. -/
theorem align_product (q pa pb a b : Int) (ha : pa ≤ q) (hb : pb ≤ q) :
    align (q + q) (pa + pb) (a * b) = align q pa a * align q pb b := by
  have h : (q - pa).toNat + (q - pb).toNat = ((q + q) - (pa + pb)).toNat := by
    omega
  simp only [align, ← h, Int.pow_add]
  simp only [Int.mul_assoc, Int.mul_left_comm]

theorem output_alignment_nonnegative (f : Formats) (p : OutputPort) :
    productPoint f (addInputs p).1 ≤ outputPoint f p ∧
    productPoint f (addInputs p).2 ≤ outputPoint f p := by
  exact ⟨Int.le_max_left _ _, Int.le_max_right _ _⟩

theorem real_at_finer_point (f : Formats) (x : Values) (q : Int)
    (hq : publicPoint f .real ≤ q) :
    align q (publicPoint f .real) (publicSpec f x .real) =
      align q ((f .a).binPoint + (f .c).binPoint) (x .a * x .c) +
      align q ((f .b).binPoint + (f .d).binPoint) (x .b * x .d) := by
  change align q (publicPoint f .real)
    (align (publicPoint f .real) ((f .a).binPoint + (f .c).binPoint) (x .a * x .c) +
     align (publicPoint f .real) ((f .b).binPoint + (f .d).binPoint) (x .b * x .d)) = _
  rw [align_add,
    align_trans q (publicPoint f .real) _ _ (Int.le_max_left _ _) hq,
    align_trans q (publicPoint f .real) _ _ (Int.le_max_right _ _) hq]

theorem imag_at_finer_point (f : Formats) (x : Values) (q : Int)
    (hq : publicPoint f .imag ≤ q) :
    align q (publicPoint f .imag) (publicSpec f x .imag) =
      align q ((f .b).binPoint + (f .c).binPoint) (x .b * x .c) -
      align q ((f .a).binPoint + (f .d).binPoint) (x .a * x .d) := by
  change align q (publicPoint f .imag)
    (align (publicPoint f .imag) ((f .b).binPoint + (f .c).binPoint) (x .b * x .c) -
     align (publicPoint f .imag) ((f .a).binPoint + (f .d).binPoint) (x .a * x .d)) = _
  rw [align_sub,
    align_trans q (publicPoint f .imag) _ _ (Int.le_max_left _ _) hq,
    align_trans q (publicPoint f .imag) _ _ (Int.le_max_right _ _) hq]

/-- This common point exists for every format, including negative binary points. -/
def commonPoint (f : Formats) : Int :=
  max (max (f .a).binPoint (f .b).binPoint) (max (f .c).binPoint (f .d).binPoint)

theorem commonPoint_covers (f : Formats) (p : InputPort) : (f p).binPoint ≤ commonPoint f := by
  cases p with
  | a => exact Int.le_trans (Int.le_max_left _ _) (Int.le_max_left _ _)
  | b => exact Int.le_trans (Int.le_max_right _ _) (Int.le_max_left _ _)
  | c => exact Int.le_trans (Int.le_max_left _ _) (Int.le_max_right _ _)
  | d => exact Int.le_trans (Int.le_max_right _ _) (Int.le_max_right _ _)

def commonValues (f : Formats) (x : Values) : Values :=
  fun p => align (commonPoint f) (f p).binPoint (x p)

/-- Numerical semantics independent of the child graph, at a common exact scale. -/
theorem exact_conjugating_arithmetic (f : Formats) (x : Values) :
    align (commonPoint f + commonPoint f) (publicPoint f .real) (publicSpec f x .real) =
      commonValues f x .a * commonValues f x .c + commonValues f x .b * commonValues f x .d ∧
    align (commonPoint f + commonPoint f) (publicPoint f .imag) (publicSpec f x .imag) =
      commonValues f x .b * commonValues f x .c - commonValues f x .a * commonValues f x .d := by
  have ha := commonPoint_covers f .a
  have hb := commonPoint_covers f .b
  have hc := commonPoint_covers f .c
  have hd := commonPoint_covers f .d
  have hr : publicPoint f .real ≤ commonPoint f + commonPoint f := by
    simp only [publicPoint, Int.max_le]
    omega
  have hi : publicPoint f .imag ≤ commonPoint f + commonPoint f := by
    simp only [publicPoint, Int.max_le]
    omega
  constructor
  · rw [real_at_finer_point f x _ hr, align_product _ _ _ _ _ ha hc,
      align_product _ _ _ _ _ hb hd]
    rfl
  · rw [imag_at_finer_point f x _ hi, align_product _ _ _ _ _ hb hc,
      align_product _ _ _ _ _ ha hd]
    rfl

theorem decode_signed_bounds (f : PortFormat) (x : BitVec f.width) (hs : f.signed = true) :
    -(2 : Int) ^ (f.width - 1) ≤ decodeWord f x ∧
    decodeWord f x < (2 : Int) ^ (f.width - 1) := by
  simpa [decodeWord, hs] using
    And.intro (BitVec.le_toInt x) (BitVec.toInt_lt (x := x))

theorem decode_unsigned_bounds (f : PortFormat) (x : BitVec f.width) (hs : f.signed = false) :
    0 ≤ decodeWord f x ∧ decodeWord f x < (2 : Int) ^ f.width := by
  have h : (x.toNat : Int) < ((2 ^ f.width : Nat) : Int) := Int.ofNat_lt.mpr x.isLt
  simp only [Int.natCast_pow, Int.cast_ofNat_Int] at h
  simpa [decodeWord, hs] using And.intro (Int.natCast_nonneg x.toNat) h

/-- Both interpretations decode every bit word without losing its encoding. -/
theorem decode_roundtrip (f : PortFormat) (x : BitVec f.width) :
    BitVec.ofInt f.width (decodeWord f x) = x := by
  cases hs : f.signed <;> simp [decodeWord, hs]

theorem decode_zero (f : PortFormat) : decodeWord f (BitVec.ofNat f.width 0) = 0 := by
  cases hs : f.signed <;> simp [decodeWord, hs]

def uniformFormats (width : Nat) (signed : Bool) (point : Int) : Formats :=
  fun _ => ⟨width, signed, point⟩

theorem uniform_formats_legal (width : Nat) (signed : Bool) (point : Int) (hw : 0 < width) :
    legalFormats (uniformFormats width signed point) := by
  intro p
  exact hw

theorem uniform_output_point (width : Nat) (signed : Bool) (point : Int) (p : OutputPort) :
    publicPoint (uniformFormats width signed point) p = point + point := by
  cases p <;> simp [publicPoint, uniformFormats]

theorem uniform_arithmetic (width : Nat) (signed : Bool) (point : Int) (x : Values) :
    publicSpec (uniformFormats width signed point) x .real = x .a * x .c + x .b * x .d ∧
    publicSpec (uniformFormats width signed point) x .imag = x .b * x .c - x .a * x .d := by
  simp [publicSpec, publicPoint, uniformFormats]

/-- Four-bit bounds are a corollary; the inherited family is not restricted to them. -/
theorem integer_fourbit_product_bounds (x y : Int)
    (hx : -8 ≤ x ∧ x ≤ 7) (hy : -8 ≤ y ∧ y ≤ 7) :
    -56 ≤ x * y ∧ x * y ≤ 64 := by
  by_cases hx0 : 0 ≤ x
  · by_cases hy0 : 0 ≤ y
    · have h0 := Int.mul_nonneg hx0 hy0
      have h1 := Int.mul_le_mul_of_nonneg_right hx.2 hy0
      omega
    · have h0 := Int.mul_nonpos_of_nonneg_of_nonpos hx0 (by omega : y ≤ 0)
      have h1 := Int.mul_le_mul_of_nonpos_right hx.2 (by omega : y ≤ 0)
      omega
  · by_cases hy0 : 0 ≤ y
    · have h0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega : x ≤ 0) hy0
      have h1 := Int.mul_le_mul_of_nonneg_right hx.1 hy0
      omega
    · have h0 := Int.mul_nonneg_of_nonpos_of_nonpos (by omega : x ≤ 0) (by omega : y ≤ 0)
      have h1 := Int.mul_le_mul_of_nonpos_right hx.1 (by omega : y ≤ 0)
      omega

def signedFourbit (x : Values) : Prop := ∀ p, -8 ≤ x p ∧ x p ≤ 7

theorem decoded_fourbit (point : Int) (x : Words (uniformFormats 4 true point)) :
    signedFourbit (decodeWords (uniformFormats 4 true point) x) := by
  intro p
  have h := decode_signed_bounds (uniformFormats 4 true point p) (x p) rfl
  change -8 ≤ decodeWord (uniformFormats 4 true point p) (x p) ∧
    decodeWord (uniformFormats 4 true point p) (x p) ≤ 7
  change -8 ≤ decodeWord (uniformFormats 4 true point p) (x p) ∧
    decodeWord (uniformFormats 4 true point p) (x p) < 8 at h
  omega

theorem fourbit_output_bounds (point : Int) (x : Values) (hx : signedFourbit x) :
    (-112 ≤ publicSpec (uniformFormats 4 true point) x .real ∧
       publicSpec (uniformFormats 4 true point) x .real ≤ 128) ∧
    (-120 ≤ publicSpec (uniformFormats 4 true point) x .imag ∧
       publicSpec (uniformFormats 4 true point) x .imag ≤ 120) := by
  have hac := integer_fourbit_product_bounds (x .a) (x .c) (hx .a) (hx .c)
  have had := integer_fourbit_product_bounds (x .a) (x .d) (hx .a) (hx .d)
  have hbc := integer_fourbit_product_bounds (x .b) (x .c) (hx .b) (hx .c)
  have hbd := integer_fourbit_product_bounds (x .b) (x .d) (hx .b) (hx .d)
  have h := uniform_arithmetic 4 true point x
  omega

/-- Nine signed bits preserve both four-bit-input results exactly. -/
theorem fourbit_nine_bit_packing (point : Int) (x : Values) (hx : signedFourbit x)
    (p : OutputPort) :
    (BitVec.ofInt 9 (publicSpec (uniformFormats 4 true point) x p)).toInt =
      publicSpec (uniformFormats 4 true point) x p := by
  have h := fourbit_output_bounds point x hx
  apply BitVec.toInt_ofInt_eq_self (by decide)
  · change -256 ≤ publicSpec (uniformFormats 4 true point) x p
    cases p <;> omega
  · change publicSpec (uniformFormats 4 true point) x p < 256
    cases p <;> omega

def tupleValues (a b c d : Int) : Values
  | .a => a | .b => b | .c => c | .d => d

theorem conjugation_witness (point : Int) :
    publicSpec (uniformFormats 4 true point) (tupleValues 1 2 3 4) .real = 11 ∧
    publicSpec (uniformFormats 4 true point) (tupleValues 1 2 3 4) .imag = 2 := by
  simpa [tupleValues] using uniform_arithmetic 4 true point (tupleValues 1 2 3 4)

theorem full_precision_headroom_witness (point : Int) :
    signedFourbit (tupleValues (-8) (-8) (-8) (-8)) ∧
    publicSpec (uniformFormats 4 true point) (tupleValues (-8) (-8) (-8) (-8)) .real = 128 ∧
    publicSpec (uniformFormats 4 true point) (tupleValues (-8) (-8) (-8) (-8)) .imag = 0 := by
  constructor
  · intro p
    cases p <;> decide
  · simpa [tupleValues] using
      uniform_arithmetic 4 true point (tupleValues (-8) (-8) (-8) (-8))

/-- Activating the inactive eight-bit manual precision would change the answer. -/
theorem eight_bit_wrap_counterexample : (BitVec.ofInt 8 128).toInt = -128 ∧
    (BitVec.ofInt 8 128).toInt ≠ (128 : Int) := by decide

/-- The stored seven-bit multiplier field likewise cannot truncate full precision. -/
theorem seven_bit_product_counterexample : (BitVec.ofInt 7 (Int.mul (-8) (-8))).toInt = -64 ∧
    (BitVec.ofInt 7 (Int.mul (-8) (-8))).toInt ≠ Int.mul (-8) (-8) := by decide

theorem zero_arithmetic (f : Formats) : publicSpec f (fun _ => 0) = fun _ => 0 := by
  funext p
  cases p <;> simp [publicSpec]

/-- Every inherited format has a concrete input word, including narrow widths. -/
def zeroWords (f : Formats) : Words f := fun p => BitVec.ofNat (f p).width 0

theorem zeroWords_decode (f : Formats) : decodeWords f (zeroWords f) = fun _ => 0 := by
  funext p
  exact decode_zero (f p)

theorem zeroWords_arithmetic (f : Formats) :
    publicSpec f (decodeWords f (zeroWords f)) = fun _ => 0 := by
  rw [zeroWords_decode]
  exact zero_arithmetic f

theorem signedness_witness :
    decodeWord ⟨4, true, 0⟩ (BitVec.ofNat 4 15) = -1 ∧
    decodeWord ⟨4, false, 0⟩ (BitVec.ofNat 4 15) = 15 := by decide

def mixedPointFormats : Formats
  | .a => ⟨4, true, 0⟩ | .b => ⟨4, true, 1⟩
  | .c => ⟨4, true, 2⟩ | .d => ⟨4, true, 3⟩

/-- Unequal inherited points require exact shifts even with four-bit input words. -/
theorem mixed_point_witness :
    legalFormats mixedPointFormats ∧
    publicPoint mixedPointFormats .real = 4 ∧ publicPoint mixedPointFormats .imag = 3 ∧
    publicSpec mixedPointFormats (tupleValues 1 2 3 4) .real = 20 ∧
    publicSpec mixedPointFormats (tupleValues 1 2 3 4) .imag = 2 := by
  constructor
  · intro p
    cases p <;> decide
  · decide

end Casper.Cmult4bitSlConj
