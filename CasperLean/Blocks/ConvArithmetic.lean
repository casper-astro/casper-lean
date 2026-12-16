/-
  Arithmetic consequences of the independent static-conv contract.
  These results describe every raw TV representative, not only canonical
  eight-bit inputs. The intended offset-binary theorem is explicitly scoped
  to the source-documented eight-bit unsigned domain.
-/
import CasperLean.Blocks.ConvContract

namespace Casper.Blocks.Conv
open Casper.HW

@[simp] theorem word_ty (v : TV) : (word v).ty = outputTy := rfl
@[simp] theorem word_width (v : TV) : (word v).ty.w = 8 := rfl
@[simp] theorem word_arith (v : TV) : (word v).ty.arith = .signed := rfl
@[simp] theorem word_binary_point (v : TV) : (word v).ty.bp = 7 := rfl
@[simp] theorem word_not_boolean (v : TV) : (word v).ty.bool = false := rfl

theorem highBit_lt_two (v : TV) : highBit v < 2 := Nat.mod_lt _ (by decide)

theorem highBit_cases (v : TV) : highBit v = 0 ∨ highBit v = 1 := by
  have := highBit_lt_two v
  omega

/-- Every represented result is canonical, including noncanonical input TVs. -/
theorem word_bits_lt (v : TV) : (word v).bits < 256 := by
  have h := highBit_lt_two v
  have hlow := Nat.mod_lt v.bits (by decide : 0 < 128)
  dsimp [word]
  omega

theorem word_canonical (v : TV) : (word v).bits < 2 ^ (word v).ty.w :=
  word_bits_lt v

/-- The output retains all seven low input bits exactly. -/
theorem word_low_seven (v : TV) : (word v).bits % 128 = v.bits % 128 := by
  simp [word, Nat.add_mod]

/-- The output's high bit is the complement of the input's selected MSB. -/
theorem word_high_bit (v : TV) : (word v).bits / 128 = 1 - highBit v := by
  have hlow := Nat.mod_lt v.bits (by decide : 0 < 128)
  dsimp [word]
  omega

@[simp] theorem highBit_word (v : TV) : highBit (word v) = 1 - highBit v := by
  have h := highBit_lt_two v
  change (word v).bits / 128 % 2 = _
  rw [word_high_bit]
  omega

/-- Exact information retained by the circuit for arbitrary inherited widths. -/
theorem word_eq_iff (a b : TV) :
    word a = word b ↔ a.bits % 128 = b.bits % 128 ∧ highBit a = highBit b := by
  constructor
  · intro h
    have hlo := congrArg (fun v : TV => v.bits % 128) h
    have hhi := congrArg (fun v : TV => v.bits / 128) h
    rw [word_low_seven, word_low_seven] at hlo
    rw [word_high_bit, word_high_bit] at hhi
    have ha := highBit_lt_two a
    have hb := highBit_lt_two b
    exact ⟨hlo, by omega⟩
  · rintro ⟨hlow, hhigh⟩
    simp [word, hlow, hhigh]

/-- Numerical interpretation for every raw representative and width.
The output has exactly eight signed bits, irrespective of input metadata. -/
theorem word_val (v : TV) :
    (word v).val = ((v.bits % 128 : ℕ) : ℤ) - 128 * (1 - highBit v : ℕ) := by
  have hlow := Nat.mod_lt v.bits (by decide : 0 < 128)
  have hhigh := highBit_lt_two v
  change Casper.Fixed.ofBits true 8
    (v.bits % 128 + 128 * (1 - highBit v)) = _
  norm_num [Casper.Fixed.ofBits]
  split <;> omega

/-- No rounding or numerical error is introduced by the represented recoding. -/
theorem word_decode (v : TV) :
    decode (word v) = (((v.bits % 128 : ℕ) : ℚ) - 128 * (1 - highBit v : ℕ)) / 128 := by
  unfold decode
  rw [word_val]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]

theorem word_val_bounds (v : TV) : -128 ≤ (word v).val ∧ (word v).val ≤ 127 := by
  rw [word_val]
  have hlow := Nat.mod_lt v.bits (by decide : 0 < 128)
  have hhigh := highBit_lt_two v
  omega

theorem word_decode_bounds (v : TV) :
    -1 ≤ decode (word v) ∧ decode (word v) ≤ 127 / 128 := by
  obtain ⟨hlo, hhi⟩ := word_val_bounds v
  have hlo' : (-128 : ℚ) ≤ ((word v).val : ℚ) := by exact_mod_cast hlo
  have hhi' : ((word v).val : ℚ) ≤ 127 := by exact_mod_cast hhi
  unfold decode
  constructor <;> linarith

/-- Output sign is determined precisely by the complemented selected MSB. -/
theorem word_negative_iff (v : TV) : (word v).val < 0 ↔ highBit v = 0 := by
  rw [word_val]
  have hlow := Nat.mod_lt v.bits (by decide : 0 < 128)
  have hhigh := highBit_lt_two v
  omega

/-- Signedness, binary point and Boolean metadata of the input do not alter the bits. -/
theorem word_metadata_independent (a b : TV) (hw : a.ty.w = b.ty.w)
    (hb : a.bits = b.bits) : word a = word b := by
  simp [word, highBit, hw, hb]

/-- Applying the recoding twice restores exactly the eight represented source bits. -/
theorem word_twice_bits (v : TV) :
    (word (word v)).bits = v.bits % 128 + 128 * highBit v := by
  change (word v).bits % 128 + 128 * (1 - highBit (word v)) = _
  rw [word_low_seven, highBit_word]
  have h := highBit_lt_two v
  omega

theorem intended_width (v : TV) (h : Intended v) : v.ty.w = 8 := by
  rw [h.1]

theorem intended_high_bit (v : TV) (h : Intended v) : highBit v = v.bits / 128 := by
  have hb := h.2
  have hd : v.bits / 128 < 2 := by omega
  simp [highBit, h.1, Nat.mod_eq_of_lt hd]

/-- The complete intended unsigned-eight-bit word formula, including both sign regions. -/
theorem intended_word_bits (v : TV) (h : Intended v) :
    (word v).bits = if v.bits < 128 then v.bits + 128 else v.bits - 128 := by
  change v.bits % 128 + 128 * (1 - highBit v) = _
  rw [intended_high_bit v h]
  have hb := h.2
  split <;> omega

/-- Principal exact integer recoding: unsigned offset binary is centered at 128. -/
theorem intended_word_val (v : TV) (h : Intended v) :
    (word v).val = (v.bits : ℤ) - 128 := by
  rw [word_val, intended_high_bit v h]
  have hb := h.2
  omega

/-- Principal exact fixed-point recoding, with zero numerical error. -/
theorem intended_word_decode (v : TV) (h : Intended v) :
    decode (word v) = ((v.bits : ℚ) - 128) / 128 := by
  unfold decode
  rw [intended_word_val v h]
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]

/-- The documented input has the unsigned integer interpretation used by the contract. -/
theorem intended_input_val (v : TV) (h : Intended v) : v.val = v.bits := by
  simp [TV.val, h.1, Casper.Fixed.ofBits]

theorem intended_exact_scale (v : TV) (h : Intended v) :
    128 * decode (word v) = (v.val : ℚ) - 128 := by
  rw [intended_word_decode v h, intended_input_val v h]
  simp only [Int.cast_natCast]
  ring

/-- Arbitrary canonical eight-bit words, regardless of metadata, are recovered by two recodings. -/
theorem word_involutive_bits (v : TV) (hw : v.ty.w = 8) (hb : v.bits < 256) :
    (word (word v)).bits = v.bits := by
  rw [word_twice_bits]
  have hd : v.bits / 128 < 2 := by omega
  simp only [highBit, hw]
  norm_num
  rw [Nat.mod_eq_of_lt hd]
  omega

/-- There is no payload loss in the intended eight-bit domain. -/
theorem intended_word_injective (a b : TV) (ha : Intended a) (hb : Intended b)
    (h : word a = word b) : a = b := by
  have hv := congrArg TV.val h
  rw [intended_word_val a ha, intended_word_val b hb] at hv
  have hbits : a.bits = b.bits := by omega
  have hty : a.ty = b.ty := ha.1.trans hb.1.symm
  cases a
  cases b
  simp_all

/-- The raw eight-bit code map on its exact finite domain. -/
def word8 (x : Fin 256) : Fin 256 :=
  ⟨(word ⟨{ w := 8 }, x.val⟩).bits, word_bits_lt _⟩

theorem word8_involutive : Function.Involutive word8 := by
  intro x
  apply Fin.ext
  have h := word_involutive_bits (⟨{ w := 8 }, x.val⟩ : TV) rfl x.isLt
  simpa [word8, word, highBit, outputTy] using h

/-- Every output code appears once and only once in the intended domain. -/
theorem word8_bijective : Function.Bijective word8 := word8_involutive.bijective

theorem intended_numerical_order (a b : TV) (ha : Intended a) (hb : Intended b) :
    (word a).val < (word b).val ↔ a.bits < b.bits := by
  rw [intended_word_val a ha, intended_word_val b hb]
  omega

/-- Any modeled width at least seven admits a present, canonical, nonzero output. -/
theorem productive_each_width (w : ℕ) (hw : 7 ≤ w) :
    sample (some ⟨{ w := w }, 0⟩) = some ⟨outputTy, 128⟩ ∧
    (word ⟨{ w := w }, 0⟩).val = -128 := by
  constructor
  · simp [sample, hw, word, highBit]
  · norm_num [word_val, highBit]

/-- Different consecutive input events can carry different payloads at every legal width. -/
theorem distinct_each_width (w : ℕ) (_hw : 7 ≤ w) :
    word ⟨{ w := w }, 0⟩ ≠ word ⟨{ w := w }, 1⟩ := by
  intro h
  have hlo := (word_eq_iff _ _).mp h
  norm_num at hlo

/-- The seven-bit inherited domain overlaps the selected MSB with the low slice. -/
theorem seven_bit_overlap :
    (word ⟨{ w := 7 }, 0⟩).val = -128 ∧
    (word ⟨{ w := 7 }, 63⟩).val = -65 ∧
    (word ⟨{ w := 7 }, 64⟩).val = 64 ∧
    (word ⟨{ w := 7 }, 127⟩).val = 127 := by
  norm_num [word_val, highBit]

/-- Complete canonical seven-bit branch; the input MSB is retained twice. -/
theorem seven_bit_value (v : TV) (hw : v.ty.w = 7) (hb : v.bits < 128) :
    (word v).val = if v.bits < 64 then (v.bits : ℤ) - 128 else (v.bits : ℤ) := by
  rw [word_val]
  simp only [highBit, hw]
  norm_num
  have hd : v.bits / 64 < 2 := by omega
  split <;> omega

/-- Every wider-than-eight-bit domain contains distinct canonical inputs with equal outputs. -/
theorem wider_collision (w : ℕ) (hw : 9 ≤ w) :
    word ⟨{ w := w }, 0⟩ = word ⟨{ w := w }, 128⟩ := by
  have he : 8 ≤ w - 1 := by omega
  have hp : 256 ≤ 2 ^ (w - 1) := by
    simpa using (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) he)
  have hdiv : 128 / 2 ^ (w - 1) = 0 := Nat.div_eq_of_lt (by omega)
  simp [word, highBit, hdiv]

/-- A wider input loses middle bits: the stronger arbitrary-width injectivity claim is false. -/
theorem nine_bit_collision :
    (⟨{ w := 9 }, 0⟩ : TV) ≠ ⟨{ w := 9 }, 128⟩ ∧
    word ⟨{ w := 9 }, 0⟩ = word ⟨{ w := 9 }, 128⟩ := by
  constructor
  · decide
  · norm_num [word, highBit]

/-- The intended recoding changes zero to minus one in Q1.7, not to numerical zero. -/
theorem zero_is_not_unsigned_value_preservation :
    decode (word ⟨{ w := 8 }, 0⟩) = -1 ∧
    decode (word ⟨{ w := 8 }, 0⟩) ≠ 0 := by
  norm_num [word_decode, highBit]

/-- All four decisive endpoints, including the sign transition at 127/128. -/
theorem intended_boundary_codes :
    (word ⟨{ w := 8 }, 0⟩).bits = 128 ∧
    (word ⟨{ w := 8 }, 127⟩).bits = 255 ∧
    (word ⟨{ w := 8 }, 128⟩).bits = 0 ∧
    (word ⟨{ w := 8 }, 255⟩).bits = 127 := by
  norm_num [word, highBit]

/-- Noncanonical raw representatives are explicitly modeled, not silently excluded. -/
theorem noncanonical_wrap_example :
    word ⟨{ w := 8 }, 256⟩ = word ⟨{ w := 8 }, 0⟩ := by
  norm_num [word, highBit]

end Casper.Blocks.Conv
