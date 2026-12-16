import CasperLean.Mathlib
import CasperLean.Core.FixedProofs

/-!
Exact arithmetic for the resolved `casper_library_sources/u2n` model.

Memory images are explicit words, not assumed evaluations of MATLAB expressions.
The radial word is unsigned; the phase word is signed eight-bit two's complement.
Their full-width product has `width + 8` bits and binary point `bp + 7`.
-/
namespace Casper.U2n

/-- The source memories have 2048 addresses. -/
def addr (a : Nat) : Nat := a % 2048

/-- The resolved radial memory output, normalized to its declared unsigned width. -/
def radialRaw (width : Nat) (image : Nat → Nat) (a : Nat) : Nat :=
  image (a % 2048) % 2 ^ width

/-- The resolved phase memory output, normalized to its fixed eight-bit width. -/
def sineRaw (image : Nat → Nat) (a : Nat) : Nat := image (a % 2048) % 256

/-- Signed interpretation of the low eight bits, including the negative endpoint. -/
def signed8 (raw : Nat) : Int :=
  if raw % 256 < 128 then ((raw % 256 : Nat) : Int) else ((raw % 256 : Nat) : Int) - 256

/-- Actual full-width multiplication and output-word encoding. -/
def fullProduct (width : Nat) (r s : Nat) : Nat :=
  Int.toNat ((((r % 2 ^ width : Nat) : Int) * signed8 s) % (2 ^ (width + 8) : Int))

/-- Signed decoding after width normalization. Width zero is defined, too. -/
def signedDecode (width : Nat) (raw : Nat) : Int :=
  if raw % 2 ^ width < 2 ^ (width - 1) then ((raw % 2 ^ width : Nat) : Int)
  else ((raw % 2 ^ width : Nat) : Int) - (2 ^ width : Int)

/-- Exact rational interpretation for any integer binary point, including negative ones. -/
def fixedValue (bp : Int) (integer : Int) : Rat :=
  (integer : Rat) * (2 : Rat) ^ (-bp)

theorem addr_lt (a : Nat) : addr a < 2048 := by
  exact Nat.mod_lt _ (by decide)

@[simp] theorem addr_idempotent (a : Nat) : addr (addr a) = addr a := by
  simp [addr]

theorem radialRaw_lt (width : Nat) (image : Nat → Nat) (a : Nat) :
    radialRaw width image a < 2 ^ width := by
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem sineRaw_lt (image : Nat → Nat) (a : Nat) : sineRaw image a < 256 := by
  exact Nat.mod_lt _ (by decide)

theorem signed8_range (raw : Nat) : -128 ≤ signed8 raw ∧ signed8 raw < 128 := by
  have hm : raw % 256 < 256 := Nat.mod_lt _ (by decide)
  unfold signed8
  split_ifs <;> omega

@[simp] theorem signed8_mod (raw : Nat) : signed8 (raw % 256) = signed8 raw := by
  simp [signed8]

@[simp] theorem signed8_127 : signed8 127 = 127 := by norm_num [signed8]

/-- The unrepresentable positive endpoint wraps to the negative endpoint if its
resolved word is 128; no vendor choice of wrapping versus saturation is assumed. -/
@[simp] theorem signed8_128 : signed8 128 = -128 := by norm_num [signed8]

@[simp] theorem signed8_255 : signed8 255 = -1 := by norm_num [signed8]

@[simp] theorem signed8_zero : signed8 0 = 0 := by norm_num [signed8]

theorem signed8_ne_positive_endpoint (raw : Nat) : signed8 raw ≠ 128 := by
  have h := signed8_range raw
  omega

/-- Bridge to the independently established core two's-complement decoder. -/
theorem signedDecode_eq_ofBits (width raw : Nat) (hw : 0 < width) :
    signedDecode width raw = Casper.Fixed.ofBits true width (raw % 2 ^ width) := by
  unfold signedDecode Casper.Fixed.ofBits
  by_cases h : raw % 2 ^ width < 2 ^ (width - 1)
  · have hn : ¬ 2 ^ (width - 1) ≤ raw % 2 ^ width := by omega
    simp [h, hn]
  · have hg : 2 ^ (width - 1) ≤ raw % 2 ^ width := by omega
    simp [h, hg, hw]

@[simp] theorem signedDecode_zero (width : Nat) : signedDecode width 0 = 0 := by
  simp [signedDecode, Nat.two_pow_pos]

/-- Mixed unsigned-radial and signed-phase multiplication fits the full signed
output width. This includes the degenerate zero-width radial model. -/
theorem product_range (width r s : Nat) :
    -(2 : Int) ^ (width + 8 - 1) ≤ ((r % 2 ^ width : Nat) : Int) * signed8 s ∧
      ((r % 2 ^ width : Nat) : Int) * signed8 s < (2 : Int) ^ (width + 8 - 1) := by
  have hrN := Nat.mod_lt r (Nat.two_pow_pos width)
  have hr0 : (0 : Int) ≤ ((r % 2 ^ width : Nat) : Int) := by positivity
  have hr1 : ((r % 2 ^ width : Nat) : Int) < (2 : Int) ^ width := by exact_mod_cast hrN
  obtain ⟨hs0, hs1⟩ := signed8_range s
  have hl := mul_le_mul_of_nonneg_left hs0 hr0
  have hu := mul_le_mul_of_nonneg_left (le_of_lt hs1) hr0
  have hp : (2 : Int) ^ (width + 8 - 1) = (2 : Int) ^ width * 128 := by
    rw [show width + 8 - 1 = width + 7 by omega, pow_add]
    norm_num
  rw [hp]
  constructor <;> nlinarith

theorem fullProduct_lt (width r s : Nat) : fullProduct width r s < 2 ^ (width + 8) := by
  exact Casper.Fixed.toBits_lt (width + 8) (((r % 2 ^ width : Nat) : Int) * signed8 s)

/-- Decoding the executable multiplier output yields the exact integer product.
There is no product rounding, truncation, saturation, or arithmetic overflow. -/
theorem fullProduct_decode (width r s : Nat) :
    signedDecode (width + 8) (fullProduct width r s) =
      ((r % 2 ^ width : Nat) : Int) * signed8 s := by
  rw [signedDecode_eq_ofBits (width + 8) _ (by omega),
    Nat.mod_eq_of_lt (fullProduct_lt width r s)]
  obtain ⟨hlo, hhi⟩ := product_range width r s
  exact Casper.Fixed.ofBits_toBits_signed (width + 8)
    (((r % 2 ^ width : Nat) : Int) * signed8 s) (by omega) hlo hhi

theorem fullProduct_signed_range (width r s : Nat) :
    -(2 : Int) ^ (width + 8 - 1) ≤
        signedDecode (width + 8) (fullProduct width r s) ∧
      signedDecode (width + 8) (fullProduct width r s) <
        (2 : Int) ^ (width + 8 - 1) := by
  rw [fullProduct_decode]
  exact product_range width r s

/-- Exact numerical multiplication at the source's binary point for every
integer radial binary point, without any distributional assumption on images. -/
theorem fullProduct_value (width r s : Nat) (bp : Int) :
    fixedValue (bp + 7) (signedDecode (width + 8) (fullProduct width r s)) =
      fixedValue bp ((r % 2 ^ width : Nat) : Int) * fixedValue 7 (signed8 s) := by
  rw [fullProduct_decode]
  simp only [fixedValue, Int.cast_mul]
  rw [show -(bp + 7) = -bp + -(7 : Int) by omega,
    zpow_add₀ (by norm_num : (2 : Rat) ≠ 0)]
  ring

theorem fixedValue_phase (s : Nat) : fixedValue 7 (signed8 s) = (signed8 s : Rat) / 128 := by
  norm_num [fixedValue, div_eq_mul_inv]

@[simp] theorem radialRaw_zero_width (image : Nat → Nat) (a : Nat) :
    radialRaw 0 image a = 0 := by simp [radialRaw, Nat.mod_one]

@[simp] theorem zero_width (r s : Nat) : fullProduct 0 r s = 0 := by
  simp [fullProduct]

@[simp] theorem fullProduct_zero_left (width s : Nat) : fullProduct width 0 s = 0 := by
  simp [fullProduct]

@[simp] theorem fullProduct_zero_right (width r : Nat) : fullProduct width r 0 = 0 := by
  simp [fullProduct]

/-- Every positive radial width admits an actually negative, nonzero result. -/
theorem negative_witness (width : Nat) (hw : 0 < width) :
    signedDecode (width + 8) (fullProduct width 1 255) = -1 ∧
      fullProduct width 1 255 ≠ 0 := by
  have hr : 1 % 2 ^ width = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (Nat.ne_of_gt hw))
  have hd : signedDecode (width + 8) (fullProduct width 1 255) = -1 := by
    rw [fullProduct_decode, hr, signed8_255]
    norm_num
  refine ⟨hd, ?_⟩
  intro hz
  rw [hz, signedDecode_zero] at hd
  norm_num at hd

/-- Every positive radial width also admits the largest positive phase value. -/
theorem positive_witness (width : Nat) (hw : 0 < width) :
    signedDecode (width + 8) (fullProduct width 1 127) = 127 ∧
      fullProduct width 1 127 ≠ 0 := by
  have hr : 1 % 2 ^ width = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (Nat.ne_of_gt hw))
  have hd : signedDecode (width + 8) (fullProduct width 1 127) = 127 := by
    rw [fullProduct_decode, hr, signed8_127]
    norm_num
  refine ⟨hd, ?_⟩
  intro hz
  rw [hz, signedDecode_zero] at hd
  norm_num at hd

/-- Legal constant resolved images realize the negative witness at every address. -/
theorem negative_image_witness (width a : Nat) (hw : 0 < width) :
    signedDecode (width + 8)
      (fullProduct width (radialRaw width (fun _ => 1) a)
        (sineRaw (fun _ => 255) a)) = -1 := by
  have hr : 1 % 2 ^ width = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (Nat.ne_of_gt hw))
  simpa [radialRaw, sineRaw, hr] using (negative_witness width hw).1

end Casper.U2n
