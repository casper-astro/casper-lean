import CasperLean.Blocks.FirDblTapArithmetic

/-! Internal headroom proofs: full precision does not wrap, for arbitrary input
word widths, signedness, binary points, and noncanonical raw input words. -/

namespace Casper.FirDblTap

private theorem pow2_half (width : Nat) (h : 0 < width) :
    pow2 width = 2 * pow2 (width - 1) := by
  cases width with
  | zero => omega
  | succ n => simpa using pow2_succ n

theorem wrap_bounds (format : Format) (code : Int) :
    lower format ≤ wrap format code ∧ wrap format code ≤ upper format := by
  by_cases hz : format.width = 0
  · simp [wrap, lower, upper, hz]
  · have hp := pow2_pos format.width
    have hh := pow2_pos (format.width - 1)
    have hm := pow2_half format.width (by omega)
    have hn := Int.emod_nonneg code (by omega : pow2 format.width ≠ 0)
    have hl := Int.emod_lt_of_pos code hp
    cases hs : format.signed <;>
      by_cases hr : code % pow2 format.width < pow2 (format.width - 1) <;>
      simp only [wrap, lower, upper, hz, hs, hr, ite_false, ite_true, Bool.false_eq_true] <;>
      constructor <;> omega

theorem decode_bounds (word : Word) :
    lower word.format ≤ decode word ∧ decode word ≤ upper word.format :=
  wrap_bounds word.format (word.bits : Int)

theorem wrap_of_bounds (format : Format) (code : Int)
    (lo : lower format ≤ code) (hi : code ≤ upper format) :
    wrap format code = code := by
  by_cases hw : format.width = 0
  · have hc : code = 0 := by simp [lower, upper, hw] at lo hi; omega
    simp [wrap, hw, hc]
  · have hp := pow2_pos format.width
    have hh := pow2_pos (format.width - 1)
    have hm := pow2_half format.width (by omega)
    cases hs : format.signed with
    | false =>
      have hl : 0 ≤ code := by simpa [lower, hw, hs] using lo
      have hu : code < pow2 format.width := by
        simp [upper, hw, hs] at hi
        omega
      have hr := Int.emod_eq_of_lt hl hu
      simp [wrap, hw, hs, hr]
    | true =>
      have hl : -pow2 (format.width - 1) ≤ code := by simpa [lower, hw, hs] using lo
      have hu : code < pow2 (format.width - 1) := by
        simp [upper, hw, hs] at hi
        omega
      by_cases hc : 0 ≤ code
      · have hr := Int.emod_eq_of_lt hc (by omega : code < pow2 format.width)
        simp [wrap, hw, hs, hr, hu]
      · have hr : code % pow2 format.width = code + pow2 format.width := by
          calc
            code % pow2 format.width = (code + pow2 format.width) % pow2 format.width :=
              (Int.add_emod_right code (pow2 format.width)).symm
            _ = code + pow2 format.width := Int.emod_eq_of_lt (by omega) (by omega)
        have hrh : ¬ code + pow2 format.width < pow2 (format.width - 1) := by omega
        simp [wrap, hw, hs, hr, hrh]

theorem fit_of_bounds (format : Format) (overflow : Overflow) (code : Int)
    (lo : lower format ≤ code) (hi : code ≤ upper format) :
    fit format overflow code = code := by
  cases overflow with
  | wrap => rfl
  | saturate => simp [fit, Int.min_eq_right hi, Int.max_eq_right lo]

theorem decode_encode_exact (format : Format) (overflow : Overflow) (code : Int)
    (lo : lower format ≤ code) (hi : code ≤ upper format) :
    decode (encode format overflow code) = code := by
  rw [decode_encode, fit_of_bounds format overflow code lo hi]
  exact wrap_of_bounds format code lo hi

/-- Twice a decoded value fits in the power-of-two bound after one-bit
unsigned sign extension. This form avoids an exceptional zero-width half. -/
theorem decode_headroom (word : Word) :
    -pow2 (word.format.width + (if word.format.signed then 0 else 1)) ≤ 2 * decode word ∧
    2 * decode word < pow2 (word.format.width + (if word.format.signed then 0 else 1)) := by
  have hb := decode_bounds word
  by_cases hw : word.format.width = 0
  · have hd : decode word = 0 := by simp [decode, wrap, hw]
    cases word.format.signed <;> simp [hw, hd, pow2]
  · have hm := pow2_half word.format.width (by omega)
    cases hs : word.format.signed with
    | false =>
      simp [lower, upper, hw, hs] at hb
      simp only [Bool.false_eq_true, ite_false]
      rw [pow2_succ]
      omega
    | true =>
      simp [lower, upper, hw, hs] at hb
      simp only [ite_true, Nat.add_zero]
      omega

private theorem scaled_headroom (code : Int) (width shift : Nat)
    (lo : -pow2 width ≤ 2 * code) (hi : 2 * code < pow2 width) :
    -pow2 (width + shift) ≤ 2 * (code * pow2 shift) ∧
    2 * (code * pow2 shift) < pow2 (width + shift) := by
  induction shift with
  | zero => simpa [pow2] using And.intro lo hi
  | succ n ih =>
    have hm : 2 * (code * (2 * pow2 n)) = 2 * (2 * (code * pow2 n)) := by
      simp [Int.mul_left_comm]
    simp only [Nat.add_succ, pow2_succ]
    rw [hm]
    omega

theorem aligned_headroom (word : Word) (bp : Int) :
    -pow2 (alignedWidth word bp) ≤ 2 * alignedCode word bp ∧
    2 * alignedCode word bp < pow2 (alignedWidth word bp) := by
  have hb := decode_headroom word
  have hs := scaled_headroom (decode word)
    (word.format.width + (if word.format.signed then 0 else 1))
    (bp - word.format.bp).toNat hb.1 hb.2
  have he : word.format.width + (bp - word.format.bp).toNat +
      (if word.format.signed then 0 else 1) =
      (word.format.width + (if word.format.signed then 0 else 1)) +
      (bp - word.format.bp).toNat := by omega
  simpa [alignedWidth, alignedCode, he] using hs

/-- The exact declared full-adder width has sufficient headroom for addition
and subtraction, even when the two inputs use different binary points. -/
theorem fullAdd_headroom (sub : Bool) (x y : Word) :
    lower (fullAddFormat x y) ≤
      (if sub then alignedCode x (fullAddFormat x y).bp - alignedCode y (fullAddFormat x y).bp
        else alignedCode x (fullAddFormat x y).bp + alignedCode y (fullAddFormat x y).bp) ∧
    (if sub then alignedCode x (fullAddFormat x y).bp - alignedCode y (fullAddFormat x y).bp
        else alignedCode x (fullAddFormat x y).bp + alignedCode y (fullAddFormat x y).bp)
      ≤ upper (fullAddFormat x y) := by
  let bp := max x.format.bp y.format.bp
  let width := max (alignedWidth x bp) (alignedWidth y bp)
  have hx := aligned_headroom x bp
  have hy := aligned_headroom y bp
  have hpx : pow2 (alignedWidth x bp) ≤ pow2 width :=
    pow2_mono (Nat.le_max_left _ _)
  have hpy : pow2 (alignedWidth y bp) ≤ pow2 width :=
    pow2_mono (Nat.le_max_right _ _)
  have hlo : lower (fullAddFormat x y) = -pow2 width := by
    simp [fullAddFormat, lower, width, bp]
  have hhi : upper (fullAddFormat x y) = pow2 width - 1 := by
    simp [fullAddFormat, upper, width, bp]
  rw [hlo, hhi]
  change -pow2 width ≤ (if sub then alignedCode x bp - alignedCode y bp
      else alignedCode x bp + alignedCode y bp) ∧
    (if sub then alignedCode x bp - alignedCode y bp
      else alignedCode x bp + alignedCode y bp) ≤ pow2 width - 1
  cases sub <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

/-- Unconditional no-loss full addition/subtraction, for all raw Word inputs. -/
theorem addValue_full_exact (sub : Bool) (x y : Word) :
    decode (addValue sub .full x y) =
      (if sub then alignedCode x (max x.format.bp y.format.bp) - alignedCode y (max x.format.bp y.format.bp)
        else alignedCode x (max x.format.bp y.format.bp) + alignedCode y (max x.format.bp y.format.bp)) := by
  have hb := fullAdd_headroom sub x y
  rw [addValue_full_decode]
  exact wrap_of_bounds _ _ hb.1 hb.2

private theorem decode_coarse_bounds (word : Word) :
    -pow2 word.format.width < decode word ∧ decode word < pow2 word.format.width := by
  have hb := decode_bounds word
  have hp := pow2_pos word.format.width
  by_cases hw : word.format.width = 0
  · have hd : decode word = 0 := by simp [decode, wrap, hw]
    simp [hw, hd, pow2]
  · have hh := pow2_pos (word.format.width - 1)
    have hm := pow2_half word.format.width (by omega)
    cases hs : word.format.signed <;> simp [lower, upper, hw, hs] at hb <;> omega

private theorem decode_natAbs_bound (word : Word) :
    (decode word).natAbs < 2 ^ word.format.width := by
  have hb := decode_coarse_bounds word
  change -((2 ^ word.format.width : Nat) : Int) < decode word ∧
    decode word < ((2 ^ word.format.width : Nat) : Int) at hb
  cases he : decode word with
  | ofNat n =>
    rw [he] at hb
    change n < 2 ^ word.format.width
    exact Int.ofNat_lt.mp hb.2
  | negSucc n =>
    rw [he] at hb
    change n + 1 < 2 ^ word.format.width
    have hneg : -((2 ^ word.format.width : Nat) : Int) < -((n + 1 : Nat) : Int) := hb.1
    exact Int.ofNat_lt.mp (Int.neg_lt_neg_iff.mp hneg)

private theorem int_bounds_of_natAbs_le (code : Int) (bound : Nat)
    (h : code.natAbs ≤ bound) : -(bound : Int) ≤ code ∧ code ≤ (bound : Int) := by
  cases code with
  | ofNat n =>
    change n ≤ bound at h
    change -(bound : Int) ≤ (n : Int) ∧ (n : Int) ≤ (bound : Int)
    constructor <;> omega
  | negSucc n =>
    change n + 1 ≤ bound at h
    change -(bound : Int) ≤ -((n + 1 : Nat) : Int) ∧ -((n + 1 : Nat) : Int) ≤ (bound : Int)
    constructor <;> omega

/-- Full multiplication's conservative signed width has sufficient headroom
for all signed/unsigned/zero-width input pairs. -/
theorem fullMul_headroom (x y : Word) :
    lower (fullMulFormat x y) ≤ decode x * decode y ∧
    decode x * decode y ≤ upper (fullMulFormat x y) := by
  have hx := decode_natAbs_bound x
  have hy := decode_natAbs_bound y
  have hab : (decode x * decode y).natAbs ≤ 2 ^ (x.format.width + y.format.width) := by
    rw [Int.natAbs_mul, Nat.pow_add]
    exact Nat.mul_le_mul (Nat.le_of_lt hx) (Nat.le_of_lt hy)
  have hb := int_bounds_of_natAbs_le (decode x * decode y)
    (2 ^ (x.format.width + y.format.width)) hab
  have hp := pow2_pos (x.format.width + y.format.width)
  have he : x.format.width + y.format.width + 2 - 1 =
      (x.format.width + y.format.width) + 1 := by omega
  have hlo : lower (fullMulFormat x y) = - (2 * pow2 (x.format.width + y.format.width)) := by
    simp [fullMulFormat, lower, he, pow2_succ]
  have hhi : upper (fullMulFormat x y) = 2 * pow2 (x.format.width + y.format.width) - 1 := by
    simp [fullMulFormat, upper, he, pow2_succ]
  rw [hlo, hhi]
  change -pow2 (x.format.width + y.format.width) ≤ _ ∧ _ ≤ pow2 (x.format.width + y.format.width) at hb
  omega

/-- Unconditional no-loss full multiplication, for every raw Word input. -/
theorem mulValue_full_exact (x y : Word) :
    decode (mulValue .full x y) = decode x * decode y := by
  have hb := fullMul_headroom x y
  rw [mulValue_full_decode]
  exact wrap_of_bounds _ _ hb.1 hb.2

end Casper.FirDblTap
