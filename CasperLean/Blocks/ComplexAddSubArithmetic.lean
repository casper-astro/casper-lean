/-
  Scalar arithmetic and packing for the pinned complex_addsub subsystem.

  The executable conversion uses the repository's fixed-point primitives.  The
  public arithmetic specification is an independent residue-class formula for
  nearest-even division by two, followed by signed modular reduction.
-/
import CasperLean.Core.FixedProofs

namespace Casper.ComplexAddSub

/-- Independent nearest-even quotient of an integer by two.  Euclidean division
    makes the same four residue classes cover positive and negative integers. -/
def halfEven (z : ℤ) : ℤ :=
  2 * (z / 4) + if z % 4 = 3 then 2 else if z % 4 = 2 then 1 else 0

/-- Independent signed modular output code. -/
def signedWrap (w : ℕ) (z : ℤ) : ℤ :=
  let r := z % (2 : ℤ)^w
  if r < (2 : ℤ)^(w - 1) then r else r - (2 : ℤ)^w

/-- Executable Convert primitive: one discarded fractional bit, unbiased-even
    rounding, signed output and wrap overflow.  Register latency is modeled by
    the surrounding circuit, not this scalar operation. -/
def convertCode (w : ℕ) (z : ℤ) : ℤ :=
  Fixed.fit .wrap true w (Fixed.round .roundEven z 1)

/-- Unsigned wire bits emitted by the executable Convert primitive. -/
def convertBits (w : ℕ) (z : ℤ) : ℕ :=
  Fixed.toBits w (convertCode w z)

/-- Real occupies the high word and imaginary the low word. -/
def pack (w re im : ℕ) : ℕ := re * 2^w + im

def unpackLo (w bits : ℕ) : ℕ := bits % 2^w

def unpackHi (w bits : ℕ) : ℕ := bits / 2^w

theorem round_halfEven (z : ℤ) :
    Fixed.round .roundEven z 1 = halfEven z := by
  simp only [Fixed.round, pow_one, reduceCtorEq, ↓reduceIte]
  unfold halfEven
  split_ifs <;> omega

/-- The error is at most half a code unit before modular overflow. -/
theorem halfEven_error (z : ℤ) : |2 * halfEven z - z| ≤ 1 := by
  rw [abs_le]
  unfold halfEven
  split_ifs <;> omega

theorem halfEven_exact_even (z : ℤ) (hz : z % 2 = 0) :
    2 * halfEven z = z := by
  unfold halfEven
  split_ifs <;> omega

theorem halfEven_double (z : ℤ) : halfEven (2 * z) = z := by
  unfold halfEven
  split_ifs <;> omega

/-- Every half-integer tie is resolved to an even output integer. -/
theorem halfEven_tie_even (z : ℤ) (hz : z % 2 = 1) :
    halfEven z % 2 = 0 := by
  unfold halfEven
  split_ifs <;> omega

/-- The error/parity specification uniquely determines nearest-even rounding. -/
theorem halfEven_unique (z r : ℤ) (herr : |2 * r - z| ≤ 1)
    (htie : z % 2 = 1 → r % 2 = 0) : r = halfEven z := by
  have hs := halfEven_error z
  rw [abs_le] at herr hs
  by_cases hz : z % 2 = 1
  · have hr := htie hz
    have he := halfEven_tie_even z hz
    omega
  · have heven : z % 2 = 0 := by omega
    have he := halfEven_exact_even z heven
    omega

theorem round_nearest_even (z : ℤ) :
    |2 * Fixed.round .roundEven z 1 - z| ≤ 1 ∧
      (z % 2 = 1 → Fixed.round .roundEven z 1 % 2 = 0) := by
  rw [round_halfEven]
  exact ⟨halfEven_error z, halfEven_tie_even z⟩

theorem halfEven_mono {x y : ℤ} (hxy : x ≤ y) :
    halfEven x ≤ halfEven y := by
  unfold halfEven
  split_ifs <;> omega

theorem halfEven_before_even (z : ℤ) (hz : z % 2 = 0) :
    halfEven (2 * z - 1) = z := by
  unfold halfEven
  split_ifs <;> omega

/-- Executable scalar conversion refines the independent arithmetic contract. -/
theorem convertCode_eq (w : ℕ) (z : ℤ) :
    convertCode w z = signedWrap w (halfEven z) := by
  unfold convertCode
  rw [round_halfEven]
  simp only [Fixed.fit, true_and]
  dsimp only [signedWrap]
  split_ifs <;> omega

/-- Packing is modular: the sign adjustment cannot change the raw residue. -/
theorem convertBits_eq (w : ℕ) (z : ℤ) :
    convertBits w z = ((halfEven z % (2 : ℤ)^w).toNat) := by
  unfold convertBits convertCode
  rw [round_halfEven]
  simp only [Fixed.fit, true_and]
  unfold Fixed.toBits
  split_ifs
  · rw [Int.sub_emod_right, Int.emod_emod]
  · rw [Int.emod_emod]

theorem convertBits_lt (w : ℕ) (z : ℤ) : convertBits w z < 2^w :=
  Fixed.toBits_lt w (convertCode w z)

theorem convert_decode (w : ℕ) (z : ℤ) (hw : 0 < w) :
    Fixed.ofBits true w (convertBits w z) = convertCode w z := by
  exact Fixed.ofBits_toBits_fit_signed .wrap w (Fixed.round .roundEven z 1) hw

theorem convert_bounds (w : ℕ) (z : ℤ) (hw : 0 < w) :
    -(2 : ℤ)^(w - 1) ≤ convertCode w z ∧
      convertCode w z < (2 : ℤ)^(w - 1) :=
  Fixed.fit_signed_bounds .wrap w (Fixed.round .roundEven z 1) hw

theorem signedWrap_bounds (w : ℕ) (z : ℤ) (hw : 0 < w) :
    -(2 : ℤ)^(w - 1) ≤ signedWrap w z ∧
      signedWrap w z < (2 : ℤ)^(w - 1) := by
  have he : Fixed.fit .wrap true w z = signedWrap w z := by
    simp only [Fixed.fit, true_and]
    dsimp only [signedWrap]
    split_ifs <;> omega
  rw [← he]
  exact Fixed.fit_signed_bounds .wrap w z hw

theorem signedWrap_eq_self (w : ℕ) (z : ℤ) (hw : 0 < w)
    (hlo : -(2 : ℤ)^(w - 1) ≤ z) (hhi : z < (2 : ℤ)^(w - 1)) :
    signedWrap w z = z := by
  have hp := Fixed.pow_width w hw
  have hhalf : (0 : ℤ) < 2^(w - 1) := by positivity
  dsimp only [signedWrap]
  by_cases hz : 0 ≤ z
  · have hzfull : z < (2 : ℤ)^w := by omega
    rw [Int.emod_eq_of_lt hz hzfull]
    simp [hhi]
  · have hn : 0 ≤ z + (2 : ℤ)^w := by omega
    have hl : z + (2 : ℤ)^w < (2 : ℤ)^w := by omega
    have hm : z % (2 : ℤ)^w = z + (2 : ℤ)^w := by
      calc
        z % (2 : ℤ)^w = (z + (2 : ℤ)^w) % (2 : ℤ)^w := by simp
        _ = z + (2 : ℤ)^w := Int.emod_eq_of_lt hn hl
    rw [hm]
    split_ifs <;> omega

/-- A small rounding-error conclusion is valid without a wrap only when the
    rounded code itself lies in the signed output interval. -/
theorem convert_no_wrap (w : ℕ) (z : ℤ) (hw : 0 < w)
    (hlo : -(2 : ℤ)^(w - 1) ≤ halfEven z)
    (hhi : halfEven z < (2 : ℤ)^(w - 1)) :
    convertCode w z = halfEven z ∧ |2 * convertCode w z - z| ≤ 1 := by
  have he : convertCode w z = halfEven z := by
    rw [convertCode_eq, signedWrap_eq_self w (halfEven z) hw hlo hhi]
  exact ⟨he, by rw [he]; exact halfEven_error z⟩

/-- Full precision addition and subtraction require no more than W+1 signed
    bits for W-bit signed inputs, independently of their binary point. -/
theorem full_precision_bounds (w : ℕ) (hw : 0 < w) (a b : ℤ)
    (ha : -(2 : ℤ)^(w - 1) ≤ a ∧ a < (2 : ℤ)^(w - 1))
    (hb : -(2 : ℤ)^(w - 1) ≤ b ∧ b < (2 : ℤ)^(w - 1)) :
    (-(2 : ℤ)^w ≤ a + b ∧ a + b < (2 : ℤ)^w) ∧
      (-(2 : ℤ)^w ≤ a - b ∧ a - b < (2 : ℤ)^w) := by
  have hp := Fixed.pow_width w hw
  omega

theorem pack_bound (w re im : ℕ) (hre : re < 2^w) (him : im < 2^w) :
    pack w re im < 2^(2 * w) := by
  have hp : 0 < (2 : ℕ)^w := by positivity
  have he : (2 : ℕ)^(2 * w) = 2^w * 2^w := by rw [two_mul, pow_add]
  rw [he]
  unfold pack
  nlinarith

theorem pack_low (w re im : ℕ) (him : im < 2^w) :
    unpackLo w (pack w re im) = im := by
  simp [unpackLo, pack, Nat.add_mod, Nat.mod_eq_of_lt him]

theorem pack_high (w re im : ℕ) (him : im < 2^w) :
    unpackHi w (pack w re im) = re := by
  have hp : 0 < (2 : ℕ)^w := by positivity
  simp [unpackHi, pack, Nat.add_div, Nat.div_eq_of_lt him,
    Nat.mod_eq_of_lt him, hp, him]

theorem pack_injective (w re₁ im₁ re₂ im₂ : ℕ)
    (h₁ : im₁ < 2^w) (h₂ : im₂ < 2^w)
    (he : pack w re₁ im₁ = pack w re₂ im₂) : re₁ = re₂ ∧ im₁ = im₂ := by
  constructor
  · have h := congrArg (unpackHi w) he
    simpa only [pack_high w re₁ im₁ h₁, pack_high w re₂ im₂ h₂] using h
  · have h := congrArg (unpackLo w) he
    simpa only [pack_low w re₁ im₁ h₁, pack_low w re₂ im₂ h₂] using h

theorem pack_converted_bound (w : ℕ) (re im : ℤ) :
    pack w (convertBits w re) (convertBits w im) < 2^(2 * w) :=
  pack_bound w _ _ (convertBits_lt w re) (convertBits_lt w im)

theorem packed_real_decode (w : ℕ) (re im : ℤ) (hw : 0 < w) :
    Fixed.ofBits true w (unpackHi w (pack w (convertBits w re) (convertBits w im))) =
      convertCode w re := by
  rw [pack_high w _ _ (convertBits_lt w im), convert_decode w re hw]

theorem packed_imag_decode (w : ℕ) (re im : ℤ) (hw : 0 < w) :
    Fixed.ofBits true w (unpackLo w (pack w (convertBits w re) (convertBits w im))) =
      convertCode w im := by
  rw [pack_low w _ _ (convertBits_lt w im), convert_decode w im hw]

/-- A positive difference endpoint may round up and wrap to the most negative
    code.  This holds for every width at least two, not just a fixed example. -/
theorem positive_endpoint_wrap (w : ℕ) (hw : 2 ≤ w) :
    convertCode w (2 * (2 : ℤ)^(w - 1) - 1) = -(2 : ℤ)^(w - 1) := by
  have heven : (2 : ℤ)^(w - 1) % 2 = 0 := by
    rw [show w - 1 = (w - 2) + 1 by omega, pow_succ]
    simp
  have hp := Fixed.pow_width w (by omega)
  have hhalf : (0 : ℤ) < 2^(w - 1) := by positivity
  have hfull : (2 : ℤ)^(w - 1) < (2 : ℤ)^w := by omega
  rw [convertCode_eq, halfEven_before_even _ heven]
  dsimp only [signedWrap]
  rw [Int.emod_eq_of_lt (le_of_lt hhalf) hfull]
  simp only [lt_self_iff_false, ↓reduceIte]
  omega

/-- Sign-sensitive ties distinguish unbiased rounding from truncation. -/
theorem rounding_witnesses :
    halfEven 1 = 0 ∧ halfEven 3 = 2 ∧ halfEven (-1) = 0 ∧ halfEven (-3) = -2 := by
  norm_num [halfEven]

theorem wrap_witness : convertCode 2 3 = -2 ∧ convertBits 2 3 = 2 := by
  norm_num [convertCode, convertBits, Fixed.round, Fixed.fit, Fixed.toBits]

theorem one_bit_witness : convertCode 1 1 = 0 ∧ convertCode 1 (-1) = 0 := by
  norm_num [convertCode, Fixed.round, Fixed.fit]

end Casper.ComplexAddSub
