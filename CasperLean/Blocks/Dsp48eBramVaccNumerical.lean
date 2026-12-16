import CasperLean.Blocks.Dsp48eBramVaccArithmetic
import CasperLean.Blocks.Dsp48eBramVaccContract

/-! Exact integer meaning of ingress, accumulation and public decoding.
The input Int is the signed or unsigned numerator inherited from the incoming
fixed-point format. Reinterpret_C removes its binary point without rounding;
all subsequent finite-width losses are exactly modular wrap. -/

namespace Casper.Dsp48eBramVacc

theorem integer_power_two_positive (w : Nat) : 0 < (2 : Int) ^ w :=
  Int.pow_pos (by decide)

theorem integer_power_two_divides (small large : Nat) (h : small ≤ large) :
    (2 : Int) ^ small ∣ (2 : Int) ^ large := by
  refine ⟨(2 : Int) ^ (large - small), ?_⟩
  rw [← Int.pow_add]
  congr 1
  omega

theorem trunc_cast (w x : Nat) :
    (trunc w x : Int) = (x : Int) % (2 : Int) ^ w := by
  exact Int.natCast_emod x (2 ^ w)

theorem ingress_cast (z : Int) :
    (ingress z : Int) = z % (2 : Int) ^ 48 := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg z (by decide))

theorem ingress_narrow_cast (w : Nat) (z : Int) (hw : w ≤ 48) :
    (trunc w (ingress z) : Int) = z % (2 : Int) ^ w := by
  rw [trunc_cast, ingress_cast]
  exact Int.emod_emod_of_dvd z (integer_power_two_divides w 48 hw)

/-- Signed input conversion through 48 bits cannot alter any narrower supported
output residue. Negative inputs are included without a nonnegativity premise. -/
theorem ingress_narrow (w : Nat) (z : Int) (hw : w ≤ 48) :
    trunc w (ingress z) = (z % (2 : Int) ^ w).toNat := by
  simpa using congrArg Int.toNat (ingress_narrow_cast w z hw)

/-- This specification sums the original signed input numerators, with no call
to ingress or DSP arithmetic. The list identifies the contributing events. -/
def signedEventSum (xs : Nat → Input) : List Nat → Int
  | [] => 0
  | e :: es => (xs e).numerator + signedEventSum xs es

theorem event_sum_modulo_cast (w : Nat) (xs : Nat → Input) (events : List Nat)
    (hw : w ≤ 48) :
    (trunc w (eventSum xs events) : Int) =
      signedEventSum xs events % (2 : Int) ^ w := by
  induction events with
  | nil => simp [eventSum, signedEventSum, trunc]
  | cons e es ih =>
    simp only [eventSum, signedEventSum]
    rw [trunc_add, trunc_cast, Int.natCast_add]
    rw [ingress_narrow_cast w (xs e).numerator hw, ih]
    exact (Int.add_emod (xs e).numerator (signedEventSum xs es) ((2 : Int) ^ w)).symm

/-- Summing individually wrapped 48-bit ingress words and finally narrowing is
exactly the mathematical signed sum reduced once modulo the output width. -/
theorem event_sum_modulo (w : Nat) (xs : Nat → Input) (events : List Nat)
    (hw : w ≤ 48) :
    trunc w (eventSum xs events) =
      (signedEventSum xs events % (2 : Int) ^ w).toNat := by
  simpa using congrArg Int.toNat (event_sum_modulo_cast w xs events hw)

/-- Exact arithmetic for every output clock and arbitrary signed input/control
history. There is no saturation or unquantified approximation/error term. -/
theorem output_signed_sum_contract (c : Config) (xs : Nat → Input) (t : Nat) :
    outputBits c (run c xs t) =
      (signedEventSum xs (histories c (fun s => (xs s).newAcc) t 0) %
        (2 : Int) ^ c.width).toNat := by
  rw [output_bits_contract]
  unfold specBits
  exact event_sum_modulo c.width xs _ (by have := c.width_le; omega)

theorem signed_numerator_range (w x : Nat) (hw : 0 < w) :
    -((2 ^ (w - 1) : Nat) : Int) ≤ signedNumerator w x ∧
      signedNumerator w x < ((2 ^ (w - 1) : Nat) : Int) := by
  have hbits := trunc_bound w x
  have hpow : 2 ^ w = 2 ^ (w - 1) * 2 := by
    calc
      2 ^ w = 2 ^ ((w - 1) + 1) := by congr 1 <;> omega
      _ = 2 ^ (w - 1) * 2 := Nat.pow_succ 2 (w - 1)
  unfold signedNumerator
  split <;> omega

theorem decode_unsigned_numerator (c : Config) (x : Nat)
    (ha : c.arithmetic = .unsigned) :
    (decode c x).numerator = (trunc c.width x : Int) := by
  simp [decode, ha]

theorem decode_signed_numerator (c : Config) (x : Nat)
    (ha : c.arithmetic = .signed) :
    (decode c x).numerator = signedNumerator c.width x := by
  simp [decode, ha]

theorem output_unsigned_numerator_range (c : Config) (xs : Nat → Input) (t : Nat)
    (ha : c.arithmetic = .unsigned) :
    0 ≤ (observe c (run c xs t)).data.numerator ∧
      (observe c (run c xs t)).data.numerator < (2 : Int) ^ c.width := by
  change 0 ≤ (decode c (outputBits c (run c xs t))).numerator ∧
    (decode c (outputBits c (run c xs t))).numerator < (2 : Int) ^ c.width
  rw [decode_unsigned_numerator c _ ha]
  refine ⟨Int.natCast_nonneg _, ?_⟩
  exact Int.ofNat_lt.mpr (trunc_bound c.width (outputBits c (run c xs t)))

theorem output_signed_numerator_range (c : Config) (xs : Nat → Input) (t : Nat)
    (ha : c.arithmetic = .signed) :
    -((2 ^ (c.width - 1) : Nat) : Int) ≤ (observe c (run c xs t)).data.numerator ∧
      (observe c (run c xs t)).data.numerator < ((2 ^ (c.width - 1) : Nat) : Int) := by
  change -((2 ^ (c.width - 1) : Nat) : Int) ≤
      (decode c (outputBits c (run c xs t))).numerator ∧
    (decode c (outputBits c (run c xs t))).numerator < ((2 ^ (c.width - 1) : Nat) : Int)
  rw [decode_signed_numerator c _ ha]
  exact signed_numerator_range c.width (outputBits c (run c xs t)) c.width_pos

/-- The output fixed-point scale is always well-defined, including the legal
extreme binary point equal to the full output width. -/
theorem output_scale_positive (c : Config) (xs : Nat → Input) (t : Nat) :
    0 < (observe c (run c xs t)).data.denominator := by
  change 0 < 2 ^ c.binaryPoint
  exact Nat.pow_pos (by decide)

end Casper.Dsp48eBramVacc
