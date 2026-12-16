import CasperLean.Blocks.VaccAsyncConfig
import Init.Data.BitVec.Lemmas
import Init.Data.Int.DivMod.Lemmas

/-! Exact fixed-point arithmetic for the represented source AddSub.
No non-overflow premise is required by the principal wrap law. Input samples
carry arbitrary integer codes and integer binary points, including negatives.
The truncation remainder is stated in integer units so no real-number oracle,
floating-point approximation, or external solver enters the proof boundary. -/

namespace Casper.VaccAsync


/-- An inherited fixed-point input, with an arbitrary signed integer code and
integer binary point. Frontend format inference is an external boundary. -/
structure Sample where
  code : Int
  binaryPoint : Int
  deriving DecidableEq, Repr

def scaledInput (c : Config) (x : Sample) : Int :=
  if x.binaryPoint ≤ c.binaryPoint then
    x.code * (2 : Int) ^ (c.binaryPoint - x.binaryPoint).toNat
  else x.code / (2 : Int) ^ (x.binaryPoint - c.binaryPoint).toNat

def decode (c : Config) (word : BitVec c.width) : Int :=
  match c.arithmetic with
  | .signed => word.toInt
  | .unsigned => word.toNat

def addWord (c : Config) (x : Sample) (feedback : BitVec c.width) : BitVec c.width :=
  BitVec.ofInt c.width (scaledInput c x + decode c feedback)

/-- Both source arithmetic modes encode the decoded feedback back to the
identical word. Signed interpretation cannot change the modular bit pattern. -/
theorem encode_decode (c : Config) (word : BitVec c.width) :
    BitVec.ofInt c.width (decode c word) = word := by
  cases h : c.arithmetic with
  | signed => simp [decode, h]
  | unsigned =>
    apply BitVec.eq_of_toNat_eq
    simp [decode, h]

/-- The arithmetic child is exact modular addition after explicit rescaling. -/
theorem addWord_bits (c : Config) (x : Sample) (feedback : BitVec c.width) :
    addWord c x feedback = BitVec.ofInt c.width (scaledInput c x) + feedback := by
  rw [addWord, BitVec.ofInt_add, encode_decode]

theorem encode_zero (c : Config) : BitVec.ofInt c.width 0 = 0 := by simp

theorem decode_zero (c : Config) : decode c (0 : BitVec c.width) = 0 := by
  cases h : c.arithmetic <;> simp [decode, h]

theorem addWord_clear (c : Config) (x : Sample) :
    addWord c x 0 = BitVec.ofInt c.width (scaledInput c x) := by
  simp [addWord_bits]

/-- Exact representative in [0,2^width), including every overflow and underflow. -/
theorem addWord_modular (c : Config) (x : Sample) (feedback : BitVec c.width) :
    ((addWord c x feedback).toNat : Int) =
      (scaledInput c x + decode c feedback) % (2 : Int) ^ c.width := by
  have hp : 0 < (2 : Int) ^ c.width := Int.pow_pos (by decide)
  have hn : ((2 ^ c.width : Nat) : Int) ≠ 0 := by
    simpa using (Int.ne_of_gt hp)
  have hr := Int.emod_nonneg (scaledInput c x + decode c feedback) hn
  simp only [addWord, BitVec.toNat_ofInt]
  simpa using (Int.toNat_of_nonneg hr)

theorem decode_unsigned (c : Config) (word : BitVec c.width)
    (mode : c.arithmetic = .unsigned) : decode c word = word.toNat := by
  simp [decode, mode]

/-- The signed decoding explicitly exposes the negative half of the word range. -/
theorem decode_signed (c : Config) (word : BitVec c.width)
    (mode : c.arithmetic = .signed) :
    decode c word = if 2 * word.toNat < 2 ^ c.width then (word.toNat : Int)
      else (word.toNat : Int) - (2 : Int) ^ c.width := by
  simp [decode, mode, BitVec.toInt_eq_toNat_cond]

theorem unsigned_decode_bounds (c : Config) (word : BitVec c.width)
    (mode : c.arithmetic = .unsigned) :
    0 ≤ decode c word ∧ decode c word < (2 : Int) ^ c.width := by
  rw [decode_unsigned c word mode]
  have h := word.isLt
  change 0 ≤ (word.toNat : Int) ∧ (word.toNat : Int) < ((2 ^ c.width : Nat) : Int)
  omega

theorem signed_decode_bounds (c : Config) (word : BitVec c.width)
    (mode : c.arithmetic = .signed) :
    -(2 : Int) ^ (c.width - 1) ≤ decode c word ∧
      decode c word < (2 : Int) ^ (c.width - 1) := by
  simpa [decode, mode] using
    And.intro (BitVec.le_toInt word) (BitVec.toInt_lt (x := word))

/-- Signed wrap uses the same encoding but the centered representative. -/
theorem addWord_signed_wrap (c : Config) (x : Sample) (feedback : BitVec c.width)
    (mode : c.arithmetic = .signed) :
    decode c (addWord c x feedback) =
      (scaledInput c x + decode c feedback).bmod (2 ^ c.width) := by
  simp [decode, mode, addWord]

theorem addWord_unsigned_wrap (c : Config) (x : Sample) (feedback : BitVec c.width)
    (mode : c.arithmetic = .unsigned) :
    decode c (addWord c x feedback) =
      (scaledInput c x + decode c feedback) % (2 : Int) ^ c.width := by
  rw [decode_unsigned c _ mode]
  exact addWord_modular c x feedback

/-- The only hypotheses are explicit numerical headroom bounds, not a child
correctness premise. All-overflow operation is already covered above. -/
theorem addWord_signed_headroom (c : Config) (x : Sample) (feedback : BitVec c.width)
    (mode : c.arithmetic = .signed)
    (lo : -(2 : Int) ^ (c.width - 1) ≤ scaledInput c x + decode c feedback)
    (hi : scaledInput c x + decode c feedback < (2 : Int) ^ (c.width - 1)) :
    decode c (addWord c x feedback) = scaledInput c x + decode c feedback := by
  change (match c.arithmetic with
    | .signed => (addWord c x feedback).toInt
    | .unsigned => ((addWord c x feedback).toNat : Int)) = _
  rw [mode]
  exact BitVec.toInt_ofInt_eq_self c.width_pos lo hi

theorem addWord_unsigned_headroom (c : Config) (x : Sample) (feedback : BitVec c.width)
    (mode : c.arithmetic = .unsigned)
    (lo : 0 ≤ scaledInput c x + decode c feedback)
    (hi : scaledInput c x + decode c feedback < (2 : Int) ^ c.width) :
    decode c (addWord c x feedback) = scaledInput c x + decode c feedback := by
  rw [addWord_unsigned_wrap c x feedback mode]
  exact Int.emod_eq_of_lt lo hi

/-- Increasing the output binary point adds only exact powers of two. -/
theorem scaledInput_up (c : Config) (x : Sample) (h : x.binaryPoint ≤ c.binaryPoint) :
    scaledInput c x = x.code * (2 : Int) ^ (c.binaryPoint - x.binaryPoint).toNat := by
  simp [scaledInput, h]

theorem scaledInput_down (c : Config) (x : Sample) (h : c.binaryPoint < x.binaryPoint) :
    scaledInput c x = x.code / (2 : Int) ^ (x.binaryPoint - c.binaryPoint).toNat := by
  simp [scaledInput, show ¬x.binaryPoint ≤ c.binaryPoint by omega]

theorem scaledInput_same_point (c : Config) (code : Int) :
    scaledInput c ⟨code, c.binaryPoint⟩ = code := by
  simp [scaledInput]

theorem scaledInput_zero (c : Config) (binaryPoint : Int) :
    scaledInput c ⟨0, binaryPoint⟩ = 0 := by
  simp [scaledInput]

/-- The exact quotient/remainder law covers negative input codes as well:
the discarded remainder is nonnegative and strictly below one output unit
expressed at the input scale. Thus truncation is toward minus infinity. -/
theorem truncation_quotient_remainder (c : Config) (x : Sample)
    (h : c.binaryPoint < x.binaryPoint) :
    let denominator := (2 : Int) ^ (x.binaryPoint - c.binaryPoint).toNat
    x.code = denominator * scaledInput c x + x.code % denominator ∧
      0 ≤ x.code % denominator ∧ x.code % denominator < denominator := by
  dsimp
  rw [scaledInput_down c x h]
  have hp : 0 < (2 : Int) ^ (x.binaryPoint - c.binaryPoint).toNat :=
    Int.pow_pos (by decide)
  exact ⟨(Int.mul_ediv_add_emod _ _).symm,
    Int.emod_nonneg _ (Int.ne_of_gt hp), Int.emod_lt_of_pos _ hp⟩

/-- A quantified strict one-LSB error bound before modular wrap, stated without
division on the inequality endpoints. The bound is unaffected by feedback,
because feedback already lies on the output binary-point grid. -/
theorem truncation_error_bound (c : Config) (x : Sample)
    (h : c.binaryPoint < x.binaryPoint) :
    let denominator := (2 : Int) ^ (x.binaryPoint - c.binaryPoint).toNat
    0 ≤ x.code - denominator * scaledInput c x ∧
      x.code - denominator * scaledInput c x < denominator := by
  have hr := truncation_quotient_remainder c x h
  dsimp at hr ⊢
  omega

theorem truncation_interval (c : Config) (x : Sample)
    (h : c.binaryPoint < x.binaryPoint) :
    let denominator := (2 : Int) ^ (x.binaryPoint - c.binaryPoint).toNat
    denominator * scaledInput c x ≤ x.code ∧
      x.code < denominator * (scaledInput c x + 1) := by
  have hr := truncation_error_bound c x h
  dsimp at hr ⊢
  rw [Int.mul_add, Int.mul_one]
  omega

/-- Quantizing the exact sum and quantizing the input before adding the already
quantized feedback agree; no extra rounding error is hidden in addWord. -/
theorem truncation_commutes_with_feedback (c : Config) (x : Sample)
    (feedback : Int) (h : c.binaryPoint < x.binaryPoint) :
    let denominator := (2 : Int) ^ (x.binaryPoint - c.binaryPoint).toNat
    (x.code + feedback * denominator) / denominator = scaledInput c x + feedback := by
  dsimp
  rw [scaledInput_down c x h]
  exact Int.add_mul_ediv_right _ _ (Int.pow_ne_zero (by decide))

/-- Every finite binary-point pair falls in the exact or truncating branch. -/
theorem complete_rescaling_partition (c : Config) (x : Sample) :
    (x.binaryPoint ≤ c.binaryPoint ∧
      scaledInput c x = x.code * (2 : Int) ^ (c.binaryPoint - x.binaryPoint).toNat) ∨
    (c.binaryPoint < x.binaryPoint ∧
      let denominator := (2 : Int) ^ (x.binaryPoint - c.binaryPoint).toNat
      x.code = denominator * scaledInput c x + x.code % denominator ∧
      0 ≤ x.code % denominator ∧ x.code % denominator < denominator) := by
  by_cases h : x.binaryPoint ≤ c.binaryPoint
  · exact Or.inl ⟨h, scaledInput_up c x h⟩
  · have hh : c.binaryPoint < x.binaryPoint := by omega
    exact Or.inr ⟨hh, truncation_quotient_remainder c x hh⟩

def arithmeticParameters (c : Config) :
    Nat × Int × ArithmeticMode × Nat × String × String × Bool × Bool :=
  (c.width, c.binaryPoint, c.arithmetic, 1, "Truncate", "Wrap", false, false)

/-- The declared format is the source AddSub format and its executable value
law is modular addition. This is a represented-structure bridge, not a claim
about the absent vendor implementation. -/
theorem arithmetic_format (c : Config) (x : Sample) (feedback : BitVec c.width) :
    arithmeticParameters c =
      (c.width, c.binaryPoint, c.arithmetic, 1, "Truncate", "Wrap", false, false) ∧
    addWord c x feedback = BitVec.ofInt c.width (scaledInput c x) + feedback := by
  exact ⟨rfl, addWord_bits c x feedback⟩

/-- Distinguishing controls: signed wrap differs from saturation, the same bits
decode differently as unsigned, and negative truncation is not toward zero. -/
theorem arithmetic_boundary_witness :
    let s : Config := ⟨1, 4, by decide, 0, .signed⟩
    let u : Config := ⟨1, 4, by decide, 0, .unsigned⟩
    decode s (addWord s ⟨7, 0⟩ 1) = -8 ∧
      decode u (addWord u ⟨15, 0⟩ 1) = 0 ∧
      decode s (BitVec.ofInt 4 15) = -1 ∧
      decode u (BitVec.ofInt 4 15) = 15 ∧
      scaledInput s ⟨-1, 1⟩ = -1 ∧ scaledInput s ⟨1, 1⟩ = 0 := by
  decide

end Casper.VaccAsync
