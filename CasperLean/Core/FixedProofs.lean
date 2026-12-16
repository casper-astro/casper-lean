/- Encoding and bit-level facts for the actual fixed-point representation. -/
import CasperLean.Core.Fixed

namespace Casper.Fixed

theorem pow_width (w : ℕ) (hw : 0 < w) :
    (2 : ℤ)^w = 2 * (2 : ℤ)^(w-1) := by
  conv_lhs => rw [show w = (w-1)+1 by omega, pow_succ]
  ring

theorem toBits_lt (w : ℕ) (z : ℤ) : toBits w z < 2^w := by
  have hp : (0 : ℤ) < 2^w := by positivity
  have hn := Int.emod_nonneg z (ne_of_gt hp)
  have hl := Int.emod_lt_of_pos z hp
  unfold toBits
  have : ((z % (2 : ℤ)^w).toNat : ℤ) < (2 : ℤ)^w := by
    simpa [Int.toNat_of_nonneg hn] using hl
  exact_mod_cast this

theorem ofBits_signed_bounds (w b : ℕ) (hw : 0 < w) (hb : b < 2^w) :
    -(2 : ℤ)^(w-1) ≤ ofBits true w b ∧
    ofBits true w b < (2 : ℤ)^(w-1) := by
  have hb' : (b : ℤ) < 2^w := by exact_mod_cast hb
  have hp := pow_width w hw
  unfold ofBits
  by_cases hs : 2^(w-1) ≤ b
  · have hs' : (2 : ℤ)^(w-1) ≤ b := by exact_mod_cast hs
    simp only [hs, hw, and_self, ↓reduceIte]
    omega
  · have hs' : (b : ℤ) < 2^(w-1) := by exact_mod_cast (Nat.lt_of_not_ge hs)
    simp only [hs, false_and, and_false, ↓reduceIte]
    constructor
    · have : (0 : ℤ) ≤ 2^(w-1) := by positivity
      omega
    · exact hs'

theorem ofBits_toBits_unsigned (w : ℕ) (z : ℤ)
    (hlo : 0 ≤ z) (hhi : z < (2 : ℤ)^w) :
    ofBits false w (toBits w z) = z := by
  simp [ofBits, toBits, Int.emod_eq_of_lt hlo hhi, Int.toNat_of_nonneg hlo]

theorem ofBits_toBits_signed (w : ℕ) (z : ℤ) (hw : 0 < w)
    (hlo : -(2 : ℤ)^(w-1) ≤ z) (hhi : z < (2 : ℤ)^(w-1)) :
    ofBits true w (toBits w z) = z := by
  have hp := pow_width w hw
  have hhalf : (0 : ℤ) < 2^(w-1) := by positivity
  by_cases hz : 0 ≤ z
  · have hzfull : z < (2 : ℤ)^w := by omega
    have hbits : toBits w z = z.toNat := by simp [toBits, Int.emod_eq_of_lt hz hzfull]
    have hsmall : ¬ 2^(w-1) ≤ z.toNat := by
      have : (z.toNat : ℤ) < (2 : ℤ)^(w-1) := by simpa [Int.toNat_of_nonneg hz] using hhi
      exact_mod_cast (not_le.mpr this)
    simp [ofBits, hbits, hsmall, Int.toNat_of_nonneg hz]
  · have hn : 0 ≤ z + (2 : ℤ)^w := by omega
    have hl : z + (2 : ℤ)^w < (2 : ℤ)^w := by omega
    have hmod : z % (2 : ℤ)^w = z + (2 : ℤ)^w := by
      calc
        z % (2 : ℤ)^w = (z + (2 : ℤ)^w) % (2 : ℤ)^w := by simp
        _ = z + (2 : ℤ)^w := Int.emod_eq_of_lt hn hl
    have hlarge : 2^(w-1) ≤ (z + (2 : ℤ)^w).toNat := by
      have : (2 : ℤ)^(w-1) ≤ ((z + (2 : ℤ)^w).toNat : ℤ) := by
        rw [Int.toNat_of_nonneg hn]
        omega
      exact_mod_cast this
    simp [ofBits, toBits, hmod, hlarge, hw, Int.toNat_of_nonneg hn]

theorem ofBits_append_bit (w x b : ℕ) (hw : 0 < w)
    (_hx : x < 2^w) (hb : b < 2) :
    ofBits true (w+1) (x*2+b) = 2 * ofBits true w x + (b : ℤ) := by
  have hp : (2 : ℕ)^w = 2 * 2^(w-1) := by
    exact_mod_cast pow_width w hw
  have hs : 2^w ≤ x*2+b ↔ 2^(w-1) ≤ x := by omega
  have hp' : (2 : ℤ)^(w+1) = 2 * 2^w := by rw [pow_succ]; ring
  simp only [ofBits, Nat.add_sub_cancel, Nat.add_pos_left hw, and_true, hs]
  by_cases h : 2^(w-1) ≤ x
  · simp [h, hw, hp']; ring
  · simp [h]; ring

theorem ofBits_kept_bit (w x c : ℕ) (_hw : 0 < w)
    (_hx : x < 2^w) (hc : c < w) :
    (↑(x / 2^c % 2) : ℤ) = ofBits true w x / (2 : ℤ)^c % 2 := by
  have hd : (2 : ℤ)^c ∣ (2 : ℤ)^w := pow_dvd_pow 2 (Nat.le_of_lt hc)
  have hp : (2 : ℤ)^w / (2 : ℤ)^c = (2 : ℤ)^(w-c) := by
    conv_lhs => rw [show w = (w-c)+c by omega, pow_add]
    exact Int.mul_ediv_cancel _ (by positivity)
  have he : (2 : ℤ)^(w-c) % 2 = 0 := by
    rw [show w-c = (w-c-1)+1 by omega, pow_succ]
    simp
  have hcast : (↑(x / 2^c % 2) : ℤ) = (x : ℤ) / (2 : ℤ)^c % 2 := by
    push_cast
    rfl
  unfold ofBits
  split_ifs
  · rw [Int.sub_ediv_of_dvd _ hd, hp, Int.sub_emod, he]
    simp
  · exact hcast

theorem ofBits_sign_bit (w x : ℕ) (hw : 0 < w) (hx : x < 2^w) :
    (x / 2^(w-1) % 2 = 1) ↔ ofBits true w x < 0 := by
  have hp : (2 : ℕ)^w = 2 * 2^(w-1) := by
    exact_mod_cast pow_width w hw
  have hpos : (0 : ℕ) < 2^(w-1) := by positivity
  have hdiv : x / 2^(w-1) < 2 := (Nat.div_lt_iff_lt_mul hpos).2 (by omega)
  rw [Nat.mod_eq_of_lt hdiv]
  have hsgn : x / 2^(w-1) = 1 ↔ 2^(w-1) ≤ x := by
    have hle : 1 ≤ x / 2^(w-1) ↔ 1 * 2^(w-1) ≤ x := Nat.le_div_iff_mul_le hpos
    omega
  rw [hsgn]
  have hx' : (x : ℤ) < 2^w := by exact_mod_cast hx
  by_cases hs : 2^(w-1) ≤ x
  · simp [ofBits, hs, hw, sub_neg.mpr hx']
  · simp [ofBits, hs]

/-- Re-encoding a decoded word preserves precisely its low declared-width bits. -/
theorem toBits_ofBits (signed : Bool) (w b : ℕ) :
    toBits w (ofBits signed w b) = b % 2^w := by
  unfold ofBits toBits
  split_ifs
  · rw [Int.sub_emod_right]
    norm_cast
  · norm_cast

/-- Both overflow modes return an integer in the signed output range. -/
theorem fit_signed_bounds (o : Ovf) (w : ℕ) (z : ℤ) (hw : 0 < w) :
    -(2 : ℤ)^(w-1) ≤ fit o true w z ∧
    fit o true w z < (2 : ℤ)^(w-1) := by
  have hpos : (0 : ℤ) < 2^(w-1) := by positivity
  cases o with
  | saturate =>
    simp only [fit, lo, hi, ↓reduceIte]
    omega
  | wrap =>
    have hp := pow_width w hw
    have hz0 := Int.emod_nonneg z (show (2 : ℤ)^w ≠ 0 by positivity)
    have hz1 := Int.emod_lt_of_pos z (show (0 : ℤ) < 2^w by positivity)
    simp only [fit, true_and]
    split_ifs <;> omega

/-- Decoding a quantized signed output gives exactly the specified overflow result. -/
theorem ofBits_toBits_fit_signed (o : Ovf) (w : ℕ) (z : ℤ) (hw : 0 < w) :
    ofBits true w (toBits w (fit o true w z)) = fit o true w z := by
  obtain ⟨hlo, hhi⟩ := fit_signed_bounds o w z hw
  exact ofBits_toBits_signed w _ hw hlo hhi

end Casper.Fixed
