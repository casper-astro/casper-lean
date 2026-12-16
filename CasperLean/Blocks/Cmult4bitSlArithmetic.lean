import Std

/-!
Exact arithmetic for the ordinary multiplier saved at subsystem SID 146 in
`casper_library_multipliers.slx` at the pinned m2025a revision.  The source's
`precision=Full` children are represented by integer multiplication and exact
addition/subtraction.  Finite-width input decoding is separate from arithmetic;
the saved, inactive user-defined output widths are not quantizers in this model.
-/

namespace Casper.Cmult4bitSl

/-- One coherent input event, with all four components expressed as exact integer
coefficients on a common fixed-point grid. -/
structure Input where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

/-- The two public output components, in port order. -/
structure Output where
  real : Int
  imag : Int
  deriving DecidableEq

/-- Values of the four separate multiplier children. -/
structure Products where
  ac : Int
  bd : Int
  ad : Int
  bc : Int
  deriving DecidableEq

/-- Public algebraic contract, independent of the child-register implementation. -/
def multiplySpec (x : Input) : Output :=
  { real := x.a * x.c - x.b * x.d
    imag := x.a * x.d + x.b * x.c }

/-- The four full-precision Mult primitives, following their source wires. -/
def multiplyChildren (x : Input) : Products :=
  { ac := x.a * x.c
    bd := x.b * x.d
    ad := x.a * x.d
    bc := x.b * x.c }

/-- The AddSub children; imag_sum's first input is bc and its second is ad. -/
def combineChildren (p : Products) : Output :=
  { real := p.ac - p.bd
    imag := p.bc + p.ad }

theorem children_correct (x : Input) :
    combineChildren (multiplyChildren x) = multiplySpec x := by
  simp only [combineChildren, multiplyChildren, multiplySpec, Int.add_comm]

theorem real_child_exact (x : Input) :
    (combineChildren (multiplyChildren x)).real = x.a * x.c - x.b * x.d := by
  rfl

theorem imag_child_exact (x : Input) :
    (combineChildren (multiplyChildren x)).imag = x.a * x.d + x.b * x.c := by
  exact Int.add_comm _ _

/-- Signed representability includes a positive word width. -/
def FitsSigned (width : Nat) (value : Int) : Prop :=
  0 < width ∧ -(2 : Int) ^ (width - 1) ≤ value ∧ value < (2 : Int) ^ (width - 1)

def FitsUnsigned (width : Nat) (value : Int) : Prop :=
  0 < width ∧ 0 ≤ value ∧ value < (2 : Int) ^ width

def FourBit (value : Int) : Prop := -8 ≤ value ∧ value ≤ 7

def FourBitInput (x : Input) : Prop :=
  FourBit x.a ∧ FourBit x.b ∧ FourBit x.c ∧ FourBit x.d

theorem fourBit_iff_fitsSigned (value : Int) :
    FourBit value ↔ FitsSigned 4 value := by
  change (-8 ≤ value ∧ value ≤ 7) ↔ (0 < 4 ∧ -8 ≤ value ∧ value < 8)
  omega

/-- Exact extrema for a product of two signed four-bit coefficients.  Only one
operand is partitioned; the other remains universally quantified. -/
theorem fourBit_mul_bounds {x y : Int} (hx : FourBit x) (hy : FourBit y) :
    -56 ≤ x * y ∧ x * y ≤ 64 := by
  have hx' : x = -8 ∨ x = -7 ∨ x = -6 ∨ x = -5 ∨ x = -4 ∨ x = -3 ∨
      x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨
      x = 5 ∨ x = 6 ∨ x = 7 := by
    unfold FourBit at hx
    omega
  unfold FourBit at hy
  rcases hx' with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst x <;> omega

theorem fourBit_output_bounds (x : Input) (hx : FourBitInput x) :
    -120 ≤ (multiplySpec x).real ∧ (multiplySpec x).real ≤ 120 ∧
    -112 ≤ (multiplySpec x).imag ∧ (multiplySpec x).imag ≤ 128 := by
  obtain ⟨ha, hb, hc, hd⟩ := hx
  have hac := fourBit_mul_bounds ha hc
  have hbd := fourBit_mul_bounds hb hd
  have had := fourBit_mul_bounds ha hd
  have hbc := fourBit_mul_bounds hb hc
  dsimp [multiplySpec]
  omega

theorem fourBit_outputs_fit_signed_nine (x : Input) (hx : FourBitInput x) :
    FitsSigned 9 (multiplySpec x).real ∧ FitsSigned 9 (multiplySpec x).imag := by
  have h := fourBit_output_bounds x hx
  change (0 < 9 ∧ -256 ≤ (multiplySpec x).real ∧ (multiplySpec x).real < 256) ∧
    (0 < 9 ∧ -256 ≤ (multiplySpec x).imag ∧ (multiplySpec x).imag < 256)
  omega

theorem fourBit_real_fits_signed_eight (x : Input) (hx : FourBitInput x) :
    FitsSigned 8 (multiplySpec x).real := by
  have h := fourBit_output_bounds x hx
  change 0 < 8 ∧ -128 ≤ (multiplySpec x).real ∧ (multiplySpec x).real < 128
  omega

/-- A pair of finite output words; width is explicit and both public lanes are
retained. -/
def packOutput (width : Nat) (y : Output) : BitVec width × BitVec width :=
  (BitVec.ofInt width y.real, BitVec.ofInt width y.imag)

def unpackSignedOutput {width : Nat} (words : BitVec width × BitVec width) : Output :=
  ⟨words.1.toInt, words.2.toInt⟩

theorem signed_word_roundtrip (width : Nat) (value : Int) (h : FitsSigned width value) :
    (BitVec.ofInt width value).toInt = value := by
  exact BitVec.toInt_ofInt_eq_self h.1 h.2.1 h.2.2

theorem packed_output_roundtrip (width : Nat) (y : Output)
    (hr : FitsSigned width y.real) (hi : FitsSigned width y.imag) :
    unpackSignedOutput (packOutput width y) = y := by
  cases y with
  | mk real imag =>
    simp only [packOutput, unpackSignedOutput]
    rw [signed_word_roundtrip width real hr, signed_word_roundtrip width imag hi]

theorem fourBit_packed_output_exact (x : Input) (hx : FourBitInput x) :
    unpackSignedOutput (packOutput 9 (multiplySpec x)) = multiplySpec x := by
  have h := fourBit_outputs_fit_signed_nine x hx
  exact packed_output_roundtrip 9 (multiplySpec x) h.1 h.2

/-- A full-precision output requiring nine signed bits despite the saved
inactive AddSub n_bits=8 field. -/
def extremeInput : Input := ⟨-8, -8, -8, -8⟩

theorem extremeInput_legal : FourBitInput extremeInput := by
  unfold FourBitInput FourBit extremeInput
  decide

theorem extremeInput_value : multiplySpec extremeInput = ⟨0, 128⟩ := by decide

theorem extremeInput_imag_not_signed_eight :
    ¬ FitsSigned 8 (multiplySpec extremeInput).imag := by
  unfold FitsSigned multiplySpec extremeInput
  decide

theorem extremeInput_imag_signed_nine :
    FitsSigned 9 (multiplySpec extremeInput).imag := by
  unfold FitsSigned multiplySpec extremeInput
  decide

theorem lower_real_attained : multiplySpec ⟨-8, -8, 7, -8⟩ = ⟨-120, 8⟩ := by decide

theorem upper_real_attained : multiplySpec ⟨-8, -8, -8, 7⟩ = ⟨120, 8⟩ := by decide

theorem lower_imag_attained : multiplySpec ⟨-8, -8, 7, 7⟩ = ⟨0, -112⟩ := by decide

theorem zero_input_value : multiplySpec ⟨0, 0, 0, 0⟩ = ⟨0, 0⟩ := by decide

theorem real_identity_value (a b : Int) : multiplySpec ⟨a, b, 1, 0⟩ = ⟨a, b⟩ := by
  simp [multiplySpec]

/-- A magnitude bound valid for any signed/unsigned resolved input widths. -/
theorem output_magnitude_bound (x : Input) (bound : Nat)
    (ha : x.a.natAbs ≤ bound) (hb : x.b.natAbs ≤ bound)
    (hc : x.c.natAbs ≤ bound) (hd : x.d.natAbs ≤ bound) :
    (multiplySpec x).real.natAbs ≤ 2 * (bound * bound) ∧
    (multiplySpec x).imag.natAbs ≤ 2 * (bound * bound) := by
  have hac : (x.a * x.c).natAbs ≤ bound * bound := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul ha hc
  have hbd : (x.b * x.d).natAbs ≤ bound * bound := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul hb hd
  have had : (x.a * x.d).natAbs ≤ bound * bound := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul ha hd
  have hbc : (x.b * x.c).natAbs ≤ bound * bound := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul hb hc
  have hr := Int.natAbs_sub_le (x.a * x.c) (x.b * x.d)
  have hi := Int.natAbs_add_le (x.a * x.d) (x.b * x.c)
  dsimp [multiplySpec]
  omega

/-- A constructive exponential bound, using induction and checked arithmetic. -/
theorem nat_lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

/-- A deliberately conservative signed width for every integer of bounded
magnitude.  No representability conclusion is assumed. -/
theorem fitsSigned_of_natAbs_le (value : Int) (bound : Nat)
    (h : value.natAbs ≤ bound) : FitsSigned (bound + 1) value := by
  have hp : (bound : Int) < (2 : Int) ^ bound := by
    have hcast := Int.ofNat_lt.mpr (nat_lt_two_pow bound)
    simpa [Int.natCast_pow] using hcast
  have hb : (value.natAbs : Int) ≤ (bound : Int) := Int.ofNat_le.mpr h
  have hu : value ≤ (value.natAbs : Int) := Int.le_natAbs
  have hl : -value ≤ ((-value).natAbs : Int) := Int.le_natAbs
  rw [Int.natAbs_neg] at hl
  change 0 < bound + 1 ∧ -(2 : Int) ^ bound ≤ value ∧ value < (2 : Int) ^ bound
  omega

/-- A uniform finite output encoding valid for every event whose four input
coefficients satisfy the given input-side magnitude bounds. -/
theorem uniform_output_packing (x : Input) (bound : Nat)
    (ha : x.a.natAbs ≤ bound) (hb : x.b.natAbs ≤ bound)
    (hc : x.c.natAbs ≤ bound) (hd : x.d.natAbs ≤ bound) :
    FitsSigned (2 * (bound * bound) + 1) (multiplySpec x).real ∧
    FitsSigned (2 * (bound * bound) + 1) (multiplySpec x).imag ∧
    unpackSignedOutput (packOutput (2 * (bound * bound) + 1) (multiplySpec x)) =
      multiplySpec x := by
  have h := output_magnitude_bound x bound ha hb hc hd
  have hr := fitsSigned_of_natAbs_le (multiplySpec x).real (2 * (bound * bound)) h.1
  have hi := fitsSigned_of_natAbs_le (multiplySpec x).imag (2 * (bound * bound)) h.2
  exact ⟨hr, hi, packed_output_roundtrip _ _ hr hi⟩

/-- A total, constructive bound when the caller has not selected a uniform
input format bound.  It is a mathematical encoding, not a dynamic hardware port. -/
def inputMagnitude (x : Input) : Nat :=
  x.a.natAbs + x.b.natAbs + x.c.natAbs + x.d.natAbs

def outputWidth (x : Input) : Nat :=
  2 * (inputMagnitude x * inputMagnitude x) + 1

theorem input_magnitude_bounds (x : Input) :
    x.a.natAbs ≤ inputMagnitude x ∧ x.b.natAbs ≤ inputMagnitude x ∧
    x.c.natAbs ≤ inputMagnitude x ∧ x.d.natAbs ≤ inputMagnitude x := by
  unfold inputMagnitude
  omega

theorem output_width_positive (x : Input) : 0 < outputWidth x := by
  unfold outputWidth
  omega

theorem general_output_packing (x : Input) :
    FitsSigned (outputWidth x) (multiplySpec x).real ∧
    FitsSigned (outputWidth x) (multiplySpec x).imag ∧
    unpackSignedOutput (packOutput (outputWidth x) (multiplySpec x)) =
      multiplySpec x := by
  have h := input_magnitude_bounds x
  exact uniform_output_packing x (inputMagnitude x) h.1 h.2.1 h.2.2.1 h.2.2.2

theorem general_packed_output_exact (x : Input) :
    unpackSignedOutput (packOutput (outputWidth x) (multiplySpec x)) =
      multiplySpec x := by
  exact (general_output_packing x).2.2

/-- Any finite set of coherent lanes is interpreted elementwise.  Zero lanes is
the successful empty mathematical vector, not a vendor legality assertion. -/
def vectorChildren (lanes : Nat) (xs : Fin lanes → Input) : Fin lanes → Output :=
  fun lane => combineChildren (multiplyChildren (xs lane))

def vectorSpec (lanes : Nat) (xs : Fin lanes → Input) : Fin lanes → Output :=
  fun lane => multiplySpec (xs lane)

theorem vector_children_correct (lanes : Nat) (xs : Fin lanes → Input) :
    vectorChildren lanes xs = vectorSpec lanes xs := by
  funext lane
  exact children_correct (xs lane)

theorem vector_lane_identity (lanes : Nat) (xs : Fin lanes → Input) (lane : Fin lanes) :
    vectorChildren lanes xs lane = multiplySpec (xs lane) := by
  exact children_correct (xs lane)

theorem vector_empty_unique (xs ys : Fin 0 → Input) :
    vectorChildren 0 xs = vectorChildren 0 ys := by
  funext lane
  exact Fin.elim0 lane

end Casper.Cmult4bitSl
