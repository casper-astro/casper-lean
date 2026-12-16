/-
  Independent full-word arithmetic specification for the pinned static
  `casper_library_multipliers/cmult_4bit_hdl` drawing.

  Full-precision `AddSub` rules follow Xilinx System Generator (`precision=Full`):
  - `UFix_N_B + UFix_N_B -> UFix_(N+1)_B`
  - `UFix_N_B - UFix_N_B -> Fix_(N+1)_B` (subtraction of two unsigned values is signed)
  - `Fix_N_B ± Fix_N_B -> Fix_(N+1)_B`
  - Mixed `Fix`/`UFix`: the unsigned operand is sign-padded by 1 bit before adding the
    headroom bit, producing a signed output.

  Exact version-specific vendor type-inference equivalence remains an external
  correspondence boundary, not proved from proprietary vendor binaries.
-/
import CasperLean.Core.ArithmeticProofs

namespace Casper.Blocks.Cmult4BitHdl

open Casper.Fixed Casper.HW

/-- Output metadata of a full product. No stored custom precision is active. -/
def productTy (x y : TV) : Ty :=
  { w := x.ty.w + y.ty.w,
    arith := if x.ty.arith = .signed ∨ y.ty.arith = .signed then .signed else .unsigned,
    bp := x.ty.bp + y.ty.bp }

/-- Independently encoded mathematical product. -/
def productWord (x y : TV) : TV :=
  ⟨productTy x y, toBits (x.ty.w + y.ty.w) (x.val * y.val)⟩

/-- Full precision aligns operands to the finer binary point. -/
def sumCode (sub : Bool) (x y : TV) : ℤ :=
  let b := max x.ty.bp y.ty.bp
  let u := x.val * 2 ^ (b - x.ty.bp).toNat
  let v := y.val * 2 ^ (b - y.ty.bp).toNat
  if sub then u - v else u + v

/-- In a mixed-signedness operation, an unsigned operand reserves one sign bit to
align with the signed operand. In pure unsigned subtraction (`UFix - UFix -> Fix`),
no extra sign pad beyond the single headroom/sign bit is required because
`-(2^M - 1) ≤ u - v ≤ 2^M - 1` already fits in signed width `M + 1` (`[-2^M, 2^M - 1]`). -/
def signPad (x y : TV) (t : Ty) : ℤ :=
  if (x.ty.arith = .signed ∨ y.ty.arith = .signed) ∧ t.arith = .unsigned then 1 else 0

/-- Mathematical full-precision `AddSub` output metadata, including carry/sign bit.
Subtraction (`sub = true`) always produces a signed two's-complement type so
unsigned subtraction never wraps negative differences. -/
def sumTy (sub : Bool) (x y : TV) : Ty :=
  let b := max x.ty.bp y.ty.bp
  { w := (max ((x.ty.w : ℤ) - x.ty.bp + signPad x y x.ty)
        ((y.ty.w : ℤ) - y.ty.bp + signPad x y y.ty) + 1 + b).toNat,
    arith := if sub ∨ x.ty.arith = .signed ∨ y.ty.arith = .signed then .signed else .unsigned,
    bp := b }

/-- The complete raw-word formula, with no interpreter or primitive call. -/
def sumWord (sub : Bool) (x y : TV) : TV :=
  ⟨sumTy sub x y, toBits (sumTy sub x y).w (sumCode sub x y)⟩

def realWord (a b c d : TV) : TV := sumWord true (productWord a c) (productWord b d)

def imagWord (a b c d : TV) : TV := sumWord false (productWord b c) (productWord a d)

/-- Exact residue decoding, even at width zero or for noncanonical source words. -/
def decodeCode (s : Bool) (w : ℕ) (z : ℤ) : ℤ :=
  let r := z % (2 : ℤ)^w
  if s ∧ 0 < w ∧ (2 : ℤ)^(w-1) ≤ r then r - (2 : ℤ)^w else r

theorem product_metadata (x y : TV) :
    (productWord x y).ty.w = x.ty.w + y.ty.w ∧
    (productWord x y).ty.bp = x.ty.bp + y.ty.bp ∧
    (productWord x y).ty.arith =
      (if x.ty.arith = .signed ∨ y.ty.arith = .signed then .signed else .unsigned) ∧
    (productWord x y).ty.bool = false := ⟨rfl, rfl, rfl, rfl⟩

theorem sum_metadata (sub : Bool) (x y : TV) :
    (sumWord sub x y).ty = sumTy sub x y ∧
    (sumWord sub x y).ty.bp = max x.ty.bp y.ty.bp ∧
    (sumWord sub x y).ty.arith =
      (if sub ∨ x.ty.arith = .signed ∨ y.ty.arith = .signed then .signed else .unsigned) ∧
    (sumWord sub x y).ty.bool = false := ⟨rfl, rfl, rfl, rfl⟩

theorem product_bits_fit (x y : TV) :
    (productWord x y).bits < 2 ^ (productWord x y).ty.w :=
  toBits_lt _ _

theorem sum_bits_fit (sub : Bool) (x y : TV) :
    (sumWord sub x y).bits < 2 ^ (sumWord sub x y).ty.w :=
  toBits_lt _ _

/-- Width stays positive for every pair of represented operands, including width zero. -/
theorem sum_width_pos (sub : Bool) (x y : TV) : 0 < (sumTy sub x y).w := by
  have hx : x.ty.bp ≤ max x.ty.bp y.ty.bp := le_max_left _ _
  have hy : y.ty.bp ≤ max x.ty.bp y.ty.bp := le_max_right _ _
  have hpadx : 0 ≤ signPad x y x.ty := by unfold signPad; split_ifs <;> omega
  have hpady : 0 ≤ signPad x y y.ty := by unfold signPad; split_ifs <;> omega
  dsimp [sumTy]
  omega

/-- Agreement with `Casper.HW.Prim.addFullEval` outside the legacy unsigned-subtraction
wrap case (whenever addition is selected or at least one operand is signed). -/
theorem sum_core_agree (sub : Bool) (x y : TV)
    (h : sub = false ∨ x.ty.arith = .signed ∨ y.ty.arith = .signed) :
    sumWord sub x y = Prim.addFullEval sub x y := by
  rcases h with rfl | hx | hy
  · simp [sumWord, sumTy, signPad, sumCode, Prim.addFullEval]
  · simp [sumWord, sumTy, signPad, sumCode, Prim.addFullEval, hx]
  · simp [sumWord, sumTy, signPad, sumCode, Prim.addFullEval, hy]

theorem decode_toBits (s : Bool) (w : ℕ) (z : ℤ) :
    ofBits s w (toBits w z) = decodeCode s w z := by
  have hn : 0 ≤ z % (2 : ℤ)^w := Int.emod_nonneg _ (by positivity)
  have hc : ((z % (2 : ℤ)^w).toNat : ℤ) = z % (2 : ℤ)^w :=
    Int.toNat_of_nonneg hn
  have hp : ((2^(w-1) : ℕ) : ℤ) = (2 : ℤ)^(w-1) := by norm_cast
  have hcmp : 2^(w-1) ≤ (z % (2 : ℤ)^w).toNat ↔
      (2 : ℤ)^(w-1) ≤ z % (2 : ℤ)^w := by omega
  simp only [ofBits, toBits, decodeCode, hcmp, hc]
  simp only [and_comm]

/-- Total quantified numerical contract for every represented product. -/
theorem product_decoded (x y : TV) :
    (productWord x y).val =
      decodeCode (x.ty.arith = .signed ∨ y.ty.arith = .signed)
        (x.ty.w + y.ty.w) (x.val * y.val) := by
  by_cases h : x.ty.arith = .signed ∨ y.ty.arith = .signed <;>
    simp [productWord, productTy, TV.val, h, decode_toBits]

/-- Total quantified numerical contract for every represented addition/subtraction. -/
theorem sum_decoded (sub : Bool) (x y : TV) :
    (sumWord sub x y).val =
      decodeCode (sub ∨ x.ty.arith = .signed ∨ y.ty.arith = .signed)
        (sumTy sub x y).w (sumCode sub x y) := by
  by_cases h : sub = true ∨ x.ty.arith = .signed ∨ y.ty.arith = .signed <;>
    simp [sumWord, sumTy, TV.val, h, decode_toBits]

/-- Source-level fixed-point inputs with actual bits in their declared positive width. -/
structure Fitted (x : TV) : Prop where
  width_pos : 0 < x.ty.w
  notBool : x.ty.bool = false
  bits_lt : x.bits < 2 ^ x.ty.w

theorem Fitted.signed {x : TV} (hx : Fitted x) (h : x.ty.arith = .signed) :
    SignedFitted x := ⟨hx.width_pos, h, hx.notBool, hx.bits_lt⟩

theorem Fitted.unsigned_bounds {x : TV} (hx : Fitted x) (h : x.ty.arith = .unsigned) :
    0 ≤ x.val ∧ x.val < (2 : ℤ)^x.ty.w := by
  have hb : (x.bits : ℤ) < (2 : ℤ)^x.ty.w := by exact_mod_cast hx.bits_lt
  simpa [TV.val, h, ofBits] using And.intro (Int.natCast_nonneg x.bits) hb

/-- Existing positive signed full-precision primitive theorem, specialized to the independent word. -/
theorem product_signed (x y : TV) (hx : SignedFitted x) (hy : SignedFitted y) :
    SignedFitted (productWord x y) ∧ (productWord x y).val = x.val * y.val := by
  obtain ⟨z, he, _, _, hz, hv⟩ := evalComb_mult_signed x y hx hy 0 true false
  have hp : Prim.evalComb (.mult 0 true false) [x, y] = some (productWord x y) := rfl
  rw [hp] at he
  cases Option.some.inj he
  exact ⟨hz, hv⟩

private theorem mixed_product_bounds {wa wb : ℕ} {x y : ℤ}
    (hwa : 0 < wa)
    (hx : -(2 : ℤ)^(wa-1) ≤ x ∧ x < (2 : ℤ)^(wa-1))
    (hy : 0 ≤ y ∧ y < (2 : ℤ)^wb) :
    -(2 : ℤ)^(wa+wb-1) ≤ x*y ∧ x*y < (2 : ℤ)^(wa+wb-1) := by
  let A : ℤ := (2 : ℤ)^(wa-1)
  let B : ℤ := (2 : ℤ)^wb
  have hA : 0 < A := by dsimp [A]; positivity
  have hxabs : |x| ≤ A := abs_le.mpr ⟨hx.1, le_of_lt hx.2⟩
  have hbound : |x*y| < A*B := by
    rw [abs_mul, abs_of_nonneg hy.1]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hxabs hy.1)
      (mul_lt_mul_of_pos_left hy.2 hA)
  have hp : (2 : ℤ)^(wa+wb-1) = A*B := by
    rw [show wa+wb-1 = wa-1+wb by omega, pow_add]
  rw [hp]
  obtain ⟨hl, hu⟩ := abs_lt.mp hbound
  exact ⟨le_of_lt hl, hu⟩

theorem product_unsigned (x y : TV) (hx : Fitted x) (hy : Fitted y)
    (hsx : x.ty.arith = .unsigned) (hsy : y.ty.arith = .unsigned) :
    (productWord x y).val = x.val*y.val := by
  have xb := hx.unsigned_bounds hsx
  have yb := hy.unsigned_bounds hsy
  have hp : (0 : ℤ) < 2^x.ty.w := by positivity
  have hb : x.val*y.val < (2 : ℤ)^(x.ty.w+y.ty.w) := by
    rw [pow_add]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (le_of_lt xb.2) yb.1)
      (mul_lt_mul_of_pos_left yb.2 hp)
  change ofBits _ _ (toBits _ _) = _
  simpa [productWord, productTy, hsx, hsy] using
    ofBits_toBits_unsigned (x.ty.w+y.ty.w) (x.val*y.val) (mul_nonneg xb.1 yb.1) hb

theorem product_signed_unsigned (x y : TV) (hx : SignedFitted x) (hy : Fitted y)
    (hsy : y.ty.arith = .unsigned) :
    SignedFitted (productWord x y) ∧ (productWord x y).val = x.val*y.val := by
  have hb := mixed_product_bounds hx.width_pos hx.val_bounds (hy.unsigned_bounds hsy)
  constructor
  · exact ⟨by dsimp [productWord, productTy]; have := hx.width_pos; omega,
      by simp [productWord, productTy, hx.signed], rfl, product_bits_fit x y⟩
  · simpa [productWord, productTy, hx.signed, TV.val] using
      ofBits_toBits_signed (x.ty.w+y.ty.w) (x.val*y.val)
        (by have := hx.width_pos; omega) hb.1 hb.2

theorem productWord_comm (x y : TV) : productWord x y = productWord y x := by
  simp [productWord, productTy, Nat.add_comm, Int.add_comm, Int.mul_comm, or_comm]

/-- All four combinations of input signedness multiply without overflow. -/
theorem product_exact (x y : TV) (hx : Fitted x) (hy : Fitted y) :
    (productWord x y).val = x.val*y.val := by
  cases hsx : x.ty.arith <;> cases hsy : y.ty.arith
  · exact product_unsigned x y hx hy hsx hsy
  · rw [productWord_comm]
    simpa [Int.mul_comm] using
      (product_signed_unsigned y x (hy.signed hsy) hx hsx).2
  · exact (product_signed_unsigned x y (hx.signed hsx) hy hsy).2
  · exact (product_signed x y (hx.signed hsx) (hy.signed hsy)).2

theorem product_fitted (x y : TV) (hx : Fitted x) (_hy : Fitted y) :
    Fitted (productWord x y) :=
  ⟨by dsimp [productWord, productTy]; have := hx.width_pos; omega, rfl, product_bits_fit x y⟩

theorem sum_fitted (sub : Bool) (x y : TV) : Fitted (sumWord sub x y) :=
  ⟨sum_width_pos sub x y, rfl, sum_bits_fit sub x y⟩

/-- Natural-number form of the output width: alignment bits, optional sign extension
for mixed-signedness operands, then one carry/sign headroom bit. No fractional bits
are dropped. -/
theorem sum_width_aligned (sub : Bool) (x y : TV) :
    (sumTy sub x y).w =
      max (x.ty.w + (max x.ty.bp y.ty.bp - x.ty.bp).toNat + (signPad x y x.ty).toNat)
        (y.ty.w + (max x.ty.bp y.ty.bp - y.ty.bp).toNat + (signPad x y y.ty).toNat) + 1 := by
  have hx : x.ty.bp ≤ max x.ty.bp y.ty.bp := le_max_left _ _
  have hy : y.ty.bp ≤ max x.ty.bp y.ty.bp := le_max_right _ _
  have hpadx : 0 ≤ signPad x y x.ty := by unfold signPad; split_ifs <;> omega
  have hpady : 0 ≤ signPad x y y.ty := by unfold signPad; split_ifs <;> omega
  dsimp [sumTy]
  omega

private theorem aligned_signed_bounds (x y : TV) (hx : Fitted x)
    (hs : x.ty.arith = .signed ∨ y.ty.arith = .signed) :
    let k := (max x.ty.bp y.ty.bp - x.ty.bp).toNat
    let w := x.ty.w + k + (signPad x y x.ty).toNat;
    -(2 : ℤ)^(w-1) ≤ x.val * 2^k ∧ x.val * 2^k < (2 : ℤ)^(w-1) := by
  dsimp only
  let k := (max x.ty.bp y.ty.bp - x.ty.bp).toNat
  have hk : (0 : ℤ) < 2^k := by positivity
  cases h : x.ty.arith with
  | unsigned =>
    have hb := hx.unsigned_bounds h
    have hys : y.ty.arith = .signed := hs.resolve_left (by simp [h])
    have hpad : signPad x y x.ty = 1 := by simp [signPad, hys, h]
    rw [hpad]
    simp only [Int.toNat_one, Nat.add_sub_cancel]
    change -(2 : ℤ)^(x.ty.w+k) ≤ x.val*2^k ∧ x.val*2^k < (2 : ℤ)^(x.ty.w+k)
    rw [pow_add]
    constructor
    · have hz := mul_nonneg hb.1 (le_of_lt hk)
      have hp : (0 : ℤ) ≤ 2^x.ty.w*2^k := by positivity
      omega
    · exact mul_lt_mul_of_pos_right hb.2 hk
  | signed =>
    have hb := (hx.signed h).val_bounds
    have hpad : signPad x y x.ty = 0 := by simp [signPad, h]
    rw [hpad]
    simp only [Int.toNat_zero, Nat.add_zero]
    change -(2 : ℤ)^(x.ty.w+k-1) ≤ x.val*2^k ∧ x.val*2^k < (2 : ℤ)^(x.ty.w+k-1)
    have he : x.ty.w+k-1 = x.ty.w-1+k := by have := hx.width_pos; omega
    rw [he, pow_add]
    exact ⟨by simpa only [neg_mul] using mul_le_mul_of_nonneg_right hb.1 (le_of_lt hk),
      mul_lt_mul_of_pos_right hb.2 hk⟩

private theorem signed_sum_bounds {wa wb : ℕ} {a b : ℤ}
    (hwa : 0 < wa) (hwb : 0 < wb)
    (ha : -(2 : ℤ)^(wa-1) ≤ a ∧ a < (2 : ℤ)^(wa-1))
    (hb : -(2 : ℤ)^(wb-1) ≤ b ∧ b < (2 : ℤ)^(wb-1)) (sub : Bool) :
    -(2 : ℤ)^max wa wb ≤ (if sub then a-b else a+b) ∧
      (if sub then a-b else a+b) < (2 : ℤ)^max wa wb := by
  let m := max wa wb
  let A : ℤ := (2 : ℤ)^(m-1)
  have hpa : (2 : ℤ)^(wa-1) ≤ A :=
    pow_le_pow_right₀ (by norm_num) (by dsimp [m]; omega)
  have hpb : (2 : ℤ)^(wb-1) ≤ A :=
    pow_le_pow_right₀ (by norm_num) (by dsimp [m]; omega)
  have hm : 0 < m := by dsimp [m]; omega
  have hp : (2 : ℤ)^m = 2*A := by
    rw [show m = m-1+1 by omega, pow_succ]
    dsimp [A]
    ring
  change -(2 : ℤ)^m ≤ (if sub then a-b else a+b) ∧
    (if sub then a-b else a+b) < (2 : ℤ)^m
  rw [hp]
  cases sub <;> omega

/-- Signed or mixed-signedness addition/subtraction is exact at every pair of
binary points. The input format and canonical-word conditions discharge headroom. -/
theorem sum_exact_signed (sub : Bool) (x y : TV) (hx : Fitted x) (hy : Fitted y)
    (hs : x.ty.arith = .signed ∨ y.ty.arith = .signed) :
    (sumWord sub x y).val = sumCode sub x y := by
  have xb := aligned_signed_bounds x y hx hs
  have yb := aligned_signed_bounds y x hy (Or.symm hs)
  have hpad : signPad y x y.ty = signPad x y y.ty := by simp [signPad, or_comm]
  simp only [max_comm y.ty.bp x.ty.bp, hpad] at yb
  have hr := signed_sum_bounds
    (show 0 < x.ty.w + (max x.ty.bp y.ty.bp-x.ty.bp).toNat + (signPad x y x.ty).toNat by
      have := hx.width_pos; omega)
    (show 0 < y.ty.w + (max x.ty.bp y.ty.bp-y.ty.bp).toNat + (signPad x y y.ty).toNat by
      have := hy.width_pos; omega) xb yb sub
  have hlo : -(2 : ℤ)^((sumTy sub x y).w-1) ≤ sumCode sub x y := by
    simpa [sum_width_aligned, sumCode] using hr.1
  have hhi : sumCode sub x y < (2 : ℤ)^((sumTy sub x y).w-1) := by
    simpa [sum_width_aligned, sumCode] using hr.2
  have hs' : sub = true ∨ x.ty.arith = .signed ∨ y.ty.arith = .signed := Or.inr hs
  simpa [sumWord, sumTy, TV.val, hs'] using
    ofBits_toBits_signed (sumTy sub x y).w (sumCode sub x y) (sum_width_pos sub x y) hlo hhi

/-- Pure unsigned addition is exact, producing an unsigned result with one carry bit
for arbitrary widths and binary points. -/
theorem sum_exact_unsigned_add (x y : TV) (hx : Fitted x) (hy : Fitted y)
    (hsx : x.ty.arith = .unsigned) (hsy : y.ty.arith = .unsigned) :
    (sumWord false x y).val = sumCode false x y := by
  let kx := (max x.ty.bp y.ty.bp - x.ty.bp).toNat
  let ky := (max x.ty.bp y.ty.bp - y.ty.bp).toNat
  let wx := x.ty.w + kx
  let wy := y.ty.w + ky
  let m := max wx wy
  have scaled (z : TV) (hz : Fitted z) (hs : z.ty.arith = .unsigned) (k : ℕ) :
      0 ≤ z.val * 2^k ∧ z.val * 2^k < (2 : ℤ)^(z.ty.w+k) := by
    have hzv := hz.unsigned_bounds hs
    constructor
    · exact mul_nonneg hzv.1 (by positivity)
    · rw [pow_add]
      exact mul_lt_mul_of_pos_right hzv.2 (by positivity)
  have xb := scaled x hx hsx kx
  have yb := scaled y hy hsy ky
  have hxpow : (2 : ℤ)^wx ≤ (2 : ℤ)^m :=
    pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
  have hypow : (2 : ℤ)^wy ≤ (2 : ℤ)^m :=
    pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
  have hxu : x.val * 2^kx < (2 : ℤ)^m := lt_of_lt_of_le xb.2 hxpow
  have hyu : y.val * 2^ky < (2 : ℤ)^m := lt_of_lt_of_le yb.2 hypow
  have hw : (sumTy false x y).w = m+1 := by
    rw [sum_width_aligned]
    simp [m, wx, wy, kx, ky, signPad, hsx, hsy]
  have hlo : 0 ≤ sumCode false x y := by
    change 0 ≤ x.val * 2^kx + y.val * 2^ky
    exact add_nonneg xb.1 yb.1
  have hhi : sumCode false x y < (2 : ℤ)^(sumTy false x y).w := by
    rw [hw, pow_succ]
    change x.val * 2^kx + y.val * 2^ky < (2 : ℤ)^m * 2
    omega
  rw [sum_decoded]
  simp only [Bool.false_eq_true, hsx, hsy, reduceCtorEq, or_self, decodeCode, decide_false]
  exact Int.emod_eq_of_lt hlo hhi

/-- Full-precision subtraction of two unsigned words produces a signed two's-complement
word of width `max wx wy + 1` at the finer binary point, and never wraps or overflows. -/
theorem sum_exact_unsigned_sub (x y : TV) (hx : Fitted x) (hy : Fitted y)
    (hsx : x.ty.arith = .unsigned) (hsy : y.ty.arith = .unsigned) :
    (sumWord true x y).ty.arith = .signed ∧
    (sumWord true x y).ty.w =
      max (x.ty.w + (max x.ty.bp y.ty.bp - x.ty.bp).toNat)
          (y.ty.w + (max x.ty.bp y.ty.bp - y.ty.bp).toNat) + 1 ∧
    (sumWord true x y).ty.bp = max x.ty.bp y.ty.bp ∧
    SignedFitted (sumWord true x y) ∧
    (sumWord true x y).val = sumCode true x y := by
  let kx := (max x.ty.bp y.ty.bp - x.ty.bp).toNat
  let ky := (max x.ty.bp y.ty.bp - y.ty.bp).toNat
  let wx := x.ty.w + kx
  let wy := y.ty.w + ky
  let m := max wx wy
  have scaled (z : TV) (hz : Fitted z) (hs : z.ty.arith = .unsigned) (k : ℕ) :
      0 ≤ z.val * 2^k ∧ z.val * 2^k < (2 : ℤ)^(z.ty.w+k) := by
    have hzv := hz.unsigned_bounds hs
    constructor
    · exact mul_nonneg hzv.1 (by positivity)
    · rw [pow_add]
      exact mul_lt_mul_of_pos_right hzv.2 (by positivity)
  have xb := scaled x hx hsx kx
  have yb := scaled y hy hsy ky
  have hxpow : (2 : ℤ)^wx ≤ (2 : ℤ)^m :=
    pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
  have hypow : (2 : ℤ)^wy ≤ (2 : ℤ)^m :=
    pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
  have hxu : x.val * 2^kx < (2 : ℤ)^m := lt_of_lt_of_le xb.2 hxpow
  have hyu : y.val * 2^ky < (2 : ℤ)^m := lt_of_lt_of_le yb.2 hypow
  have hw : (sumTy true x y).w = m + 1 := by
    rw [sum_width_aligned]
    simp [m, wx, wy, kx, ky, signPad, hsx, hsy]
  have hlo : -(2 : ℤ)^((sumTy true x y).w - 1) ≤ sumCode true x y := by
    rw [hw, Nat.add_sub_cancel]
    change -(2 : ℤ)^m ≤ x.val * 2^kx - y.val * 2^ky
    omega
  have hhi : sumCode true x y < (2 : ℤ)^((sumTy true x y).w - 1) := by
    rw [hw, Nat.add_sub_cancel]
    change x.val * 2^kx - y.val * 2^ky < (2 : ℤ)^m
    omega
  refine ⟨rfl, hw, rfl, ⟨sum_width_pos true x y, rfl, rfl, sum_bits_fit true x y⟩, ?_⟩
  simpa [sumWord, sumTy, TV.val] using
    ofBits_toBits_signed (sumTy true x y).w (sumCode true x y) (sum_width_pos true x y) hlo hhi

/-- Full-precision addition and subtraction are exact for ALL canonical `Fitted` inputs,
across every width, binary point, and signedness combination. -/
theorem sum_exact (sub : Bool) (x y : TV) (hx : Fitted x) (hy : Fitted y) :
    (sumWord sub x y).val = sumCode sub x y := by
  cases hsx : x.ty.arith <;> cases hsy : y.ty.arith
  · cases sub
    · exact sum_exact_unsigned_add x y hx hy hsx hsy
    · exact (sum_exact_unsigned_sub x y hx hy hsx hsy).2.2.2.2
  · exact sum_exact_signed sub x y hx hy (Or.inr hsy)
  · exact sum_exact_signed sub x y hx hy (Or.inl hsx)
  · exact sum_exact_signed sub x y hx hy (Or.inl hsx)

/-- Explicit Xilinx System Generator full-precision `AddSub` equal-metadata type rules:
- `UFix_N_B + UFix_N_B -> UFix_(N+1)_B`
- `UFix_N_B - UFix_N_B -> Fix_(N+1)_B`
- `Fix_N_B ± Fix_N_B -> Fix_(N+1)_B` -/
theorem sum_xsg_width_rules (x y : TV) (hw : x.ty.w = y.ty.w) (hbp : x.ty.bp = y.ty.bp) :
    (x.ty.arith = .unsigned → y.ty.arith = .unsigned →
      sumTy false x y = { w := x.ty.w + 1, arith := .unsigned, bp := x.ty.bp } ∧
      sumTy true x y = { w := x.ty.w + 1, arith := .signed, bp := x.ty.bp }) ∧
    (x.ty.arith = .signed → y.ty.arith = .signed →
      ∀ sub : Bool, sumTy sub x y = { w := x.ty.w + 1, arith := .signed, bp := x.ty.bp }) := by
  constructor
  · intro hsx hsy
    have hw_f : (sumTy false x y).w = x.ty.w + 1 := by
      rw [sum_width_aligned]; simp [hw, hbp, signPad, hsx, hsy]
    have hw_t : (sumTy true x y).w = x.ty.w + 1 := by
      rw [sum_width_aligned]; simp [hw, hbp, signPad, hsx, hsy]
    constructor
    · cases ht : sumTy false x y with
      | mk w a bp b =>
        have hw' : w = x.ty.w + 1 := by simpa [ht] using hw_f
        have ha' : a = .unsigned := by
          have := congrArg Ty.arith ht; simpa [sumTy, hsx, hsy] using this.symm
        have hbp' : bp = x.ty.bp := by
          have := congrArg Ty.bp ht; simpa [sumTy, hbp] using this.symm
        have hb' : b = false := by
          have := congrArg Ty.bool ht; simpa [sumTy] using this.symm
        subst hw' ha' hbp' hb'; rfl
    · cases ht : sumTy true x y with
      | mk w a bp b =>
        have hw' : w = x.ty.w + 1 := by simpa [ht] using hw_t
        have ha' : a = .signed := by
          have := congrArg Ty.arith ht; simpa [sumTy] using this.symm
        have hbp' : bp = x.ty.bp := by
          have := congrArg Ty.bp ht; simpa [sumTy, hbp] using this.symm
        have hb' : b = false := by
          have := congrArg Ty.bool ht; simpa [sumTy] using this.symm
        subst hw' ha' hbp' hb'; rfl
  · intro hsx hsy sub
    have hw_s : (sumTy sub x y).w = x.ty.w + 1 := by
      rw [sum_width_aligned]; simp [hw, hbp, signPad, hsx, hsy]
    cases ht : sumTy sub x y with
    | mk w a bp b =>
      have hw' : w = x.ty.w + 1 := by simpa [ht] using hw_s
      have ha' : a = .signed := by
        have := congrArg Ty.arith ht; simpa [sumTy, hsx] using this.symm
      have hbp' : bp = x.ty.bp := by
        have := congrArg Ty.bp ht; simpa [sumTy, hbp] using this.symm
      have hb' : b = false := by
        have := congrArg Ty.bool ht; simpa [sumTy] using this.symm
      subst hw' ha' hbp' hb'; rfl

/-- Equal-binary-point signed operands need exactly one additional headroom bit. -/
theorem sum_signed (sub : Bool) (x y : TV) (hx : SignedFitted x) (hy : SignedFitted y)
    (hbp : x.ty.bp = y.ty.bp) :
    (sumWord sub x y).ty.w = max x.ty.w y.ty.w + 1 ∧
    (sumWord sub x y).ty.bp = x.ty.bp ∧
    SignedFitted (sumWord sub x y) ∧
    (sumWord sub x y).val = (if sub then x.val-y.val else x.val+y.val) := by
  obtain ⟨z, he, hw, hb, hf, hv⟩ := evalComb_addFull_signed x y hx hy hbp sub 0
  have hagree : Prim.evalComb (.addFull sub 0) [x, y] = some (sumWord sub x y) := by
    simpa [Prim.evalComb] using (sum_core_agree sub x y (Or.inr (Or.inl hx.signed))).symm
  rw [hagree] at he
  cases Option.some.inj he
  exact ⟨hw, hb, hf, hv⟩

/-- Exact complex multiplication for positive-width signed complex operands with paired metadata. -/
theorem signed_complex_exact (a b c d : TV)
    (ha : SignedFitted a) (hb : SignedFitted b) (hc : SignedFitted c) (hd : SignedFitted d)
    (hab : a.ty = b.ty) (hcd : c.ty = d.ty) :
    (realWord a b c d).ty.w = a.ty.w+c.ty.w+1 ∧
    (imagWord a b c d).ty.w = a.ty.w+c.ty.w+1 ∧
    (realWord a b c d).ty.bp = a.ty.bp+c.ty.bp ∧
    (imagWord a b c d).ty.bp = a.ty.bp+c.ty.bp ∧
    SignedFitted (realWord a b c d) ∧ SignedFitted (imagWord a b c d) ∧
    (realWord a b c d).val = a.val*c.val-b.val*d.val ∧
    (imagWord a b c d).val = b.val*c.val+a.val*d.val := by
  have hac := product_signed a c ha hc
  have hbd := product_signed b d hb hd
  have hbc := product_signed b c hb hc
  have had := product_signed a d ha hd
  have hr := sum_signed true (productWord a c) (productWord b d) hac.1 hbd.1
    (by simp [productWord, productTy, hab, hcd])
  have hi := sum_signed false (productWord b c) (productWord a d) hbc.1 had.1
    (by simp [productWord, productTy, hab, hcd])
  dsimp [realWord, imagWord]
  refine ⟨?_, ?_, ?_, ?_, hr.2.2.1, hi.2.2.1, ?_, ?_⟩
  · simpa [productWord, productTy, hab, hcd] using hr.1
  · simpa [productWord, productTy, hab, hcd] using hi.1
  · simpa [productWord, productTy] using hr.2.1
  · simpa [productWord, productTy, hab, hcd] using hi.2.1
  · simpa [hac.2, hbd.2] using hr.2.2.2
  · simpa [hbc.2, had.2] using hi.2.2.2

/-- Exact complex multiplication for positive-width unsigned complex operands with paired metadata:
real output `ac - bd` is signed `Fix_(wa+wc+1)_(bpa+bpc)` (never wrapping negatives), while
imaginary output `bc + ad` is unsigned `UFix_(wa+wc+1)_(bpa+bpc)`. -/
theorem unsigned_complex_exact (a b c d : TV)
    (ha : Fitted a) (hb : Fitted b) (hc : Fitted c) (hd : Fitted d)
    (hua : a.ty.arith = .unsigned) (huc : c.ty.arith = .unsigned)
    (hab : a.ty = b.ty) (hcd : c.ty = d.ty) :
    (realWord a b c d).ty = { w := a.ty.w + c.ty.w + 1, arith := .signed, bp := a.ty.bp + c.ty.bp } ∧
    (imagWord a b c d).ty = { w := a.ty.w + c.ty.w + 1, arith := .unsigned, bp := a.ty.bp + c.ty.bp } ∧
    SignedFitted (realWord a b c d) ∧ Fitted (imagWord a b c d) ∧
    (realWord a b c d).val = a.val * c.val - b.val * d.val ∧
    (imagWord a b c d).val = b.val * c.val + a.val * d.val := by
  have hub : b.ty.arith = .unsigned := by rw [← hab]; exact hua
  have hud : d.ty.arith = .unsigned := by rw [← hcd]; exact huc
  have hac := product_unsigned a c ha hc hua huc
  have hbd := product_unsigned b d hb hd hub hud
  have hbc := product_unsigned b c hb hc hub huc
  have had := product_unsigned a d ha hd hua hud
  have hpac_u : (productWord a c).ty.arith = .unsigned := by simp [productWord, productTy, hua, huc]
  have hpbd_u : (productWord b d).ty.arith = .unsigned := by simp [productWord, productTy, hub, hud]
  have hpbc_u : (productWord b c).ty.arith = .unsigned := by simp [productWord, productTy, hub, huc]
  have hpad_u : (productWord a d).ty.arith = .unsigned := by simp [productWord, productTy, hua, hud]
  have hrules_re := (sum_xsg_width_rules (productWord a c) (productWord b d)
    (by simp [productWord, productTy, hab, hcd])
    (by simp [productWord, productTy, hab, hcd])).1 hpac_u hpbd_u
  have hrules_im := (sum_xsg_width_rules (productWord b c) (productWord a d)
    (by simp [productWord, productTy, hab, hcd])
    (by simp [productWord, productTy, hab, hcd])).1 hpbc_u hpad_u
  have hsub := sum_exact_unsigned_sub (productWord a c) (productWord b d)
    (product_fitted a c ha hc) (product_fitted b d hb hd) hpac_u hpbd_u
  have hadd := sum_exact_unsigned_add (productWord b c) (productWord a d)
    (product_fitted b c hb hc) (product_fitted a d ha hd) hpbc_u hpad_u
  dsimp [realWord, imagWord]
  refine ⟨?_, ?_, hsub.2.2.2.1, sum_fitted false _ _, ?_, ?_⟩
  · simpa [sumWord, productWord, productTy] using hrules_re.2
  · simpa [sumWord, productWord, productTy, hab, hcd] using hrules_im.1
  · have hcode : sumCode true (productWord a c) (productWord b d) = a.val * c.val - b.val * d.val := by
      simp only [sumCode, hac, hbd]
      simp [productWord, productTy, hab, hcd]
    rw [hsub.2.2.2.2, hcode]
  · have hcode : sumCode false (productWord b c) (productWord a d) = b.val * c.val + a.val * d.val := by
      simp only [sumCode, hbc, had]
      simp [productWord, productTy, hab, hcd]
    rw [hadd, hcode]

/-- Mathematical real component at the finer of the two product binary points. -/
def realCode (a b c d : TV) : ℤ :=
  let bp := max (a.ty.bp+c.ty.bp) (b.ty.bp+d.ty.bp)
  (a.val*c.val) * 2^(bp-(a.ty.bp+c.ty.bp)).toNat -
    (b.val*d.val) * 2^(bp-(b.ty.bp+d.ty.bp)).toNat

/-- Mathematical imaginary component at the finer of the two product binary points. -/
def imagCode (a b c d : TV) : ℤ :=
  let bp := max (b.ty.bp+c.ty.bp) (a.ty.bp+d.ty.bp)
  (b.val*c.val) * 2^(bp-(b.ty.bp+c.ty.bp)).toNat +
    (a.val*d.val) * 2^(bp-(a.ty.bp+d.ty.bp)).toNat

/-- The entire canonical arithmetic family, allowing four different positive widths,
binary points, and arbitrary signedness combinations. Every combination is exact with
no rounding, truncation, modular wrap, or saturation. -/
theorem arithmetic_complete (a b c d : TV)
    (ha : Fitted a) (hb : Fitted b) (hc : Fitted c) (hd : Fitted d) :
    (realWord a b c d).val = realCode a b c d ∧
    (imagWord a b c d).val = imagCode a b c d ∧
    (realWord a b c d).ty.arith = .signed ∧
    (imagWord a b c d).ty.arith =
      (if (productTy b c).arith = .signed ∨ (productTy a d).arith = .signed
       then .signed else .unsigned) ∧
    (realWord a b c d).bits < 2^(realWord a b c d).ty.w ∧
    (imagWord a b c d).bits < 2^(imagWord a b c d).ty.w := by
  have hac := product_exact a c ha hc
  have hbd := product_exact b d hb hd
  have hbc := product_exact b c hb hc
  have had := product_exact a d ha hd
  have hr : sumCode true (productWord a c) (productWord b d) = realCode a b c d := by
    simp only [sumCode, hac, hbd]; rfl
  have hi : sumCode false (productWord b c) (productWord a d) = imagCode a b c d := by
    simp only [sumCode, hbc, had]; rfl
  refine ⟨?_, ?_, rfl, ?_, sum_bits_fit _ _ _, sum_bits_fit _ _ _⟩
  · rw [realWord, sum_exact true _ _ (product_fitted a c ha hc) (product_fitted b d hb hd), hr]
  · rw [imagWord, sum_exact false _ _ (product_fitted b c hb hc) (product_fitted a d ha hd), hi]
  · simp [imagWord, sumWord, sumTy, productWord]

/-- Raw-word residue decoding for arbitrary represented `TV` inputs, including zero-width
or noncanonical words outside `Fitted`. -/
theorem arithmetic_raw_decoded (a b c d : TV) :
    (realWord a b c d).val = decodeCode true
      (sumTy true (productWord a c) (productWord b d)).w
      (sumCode true (productWord a c) (productWord b d)) ∧
    (imagWord a b c d).val = decodeCode
      ((productTy b c).arith = .signed ∨ (productTy a d).arith = .signed)
      (sumTy false (productWord b c) (productWord a d)).w
      (sumCode false (productWord b c) (productWord a d)) := by
  constructor
  · simpa [realWord] using sum_decoded true (productWord a c) (productWord b d)
  · simpa [imagWord, productWord] using sum_decoded false (productWord b c) (productWord a d)

/-- Multiplication and full-precision addition/subtraction preserve zero bits at arbitrary types. -/
theorem product_zero (x y : TV) :
    (productWord {x with bits := 0} {y with bits := 0}).bits = 0 := by
  simp [productWord, TV.val, ofBits, toBits]

theorem sum_zero (sub : Bool) (x y : TV) :
    (sumWord sub {x with bits := 0} {y with bits := 0}).bits = 0 := by
  cases sub <;> simp [sumWord, sumCode, TV.val, ofBits, toBits]

theorem zero_word_val (x : TV) : ({x with bits := 0} : TV).val = 0 := by
  simp [TV.val, ofBits]

theorem productWord_type_congr (x y x' y' : TV)
    (hx : x.ty = x'.ty) (hy : y.ty = y'.ty) :
    (productWord x y).ty = (productWord x' y').ty := by
  simp only [productWord, productTy, hx, hy]

theorem sumWord_type_congr (sub : Bool) (x y x' y' : TV)
    (hx : x.ty = x'.ty) (hy : y.ty = y'.ty) :
    (sumWord sub x y).ty = (sumWord sub x' y').ty := by
  simp only [sumWord, sumTy, signPad, hx, hy]

theorem productWord_zero (x y : TV) :
    productWord {x with bits := 0} {y with bits := 0} =
      {productWord x y with bits := 0} := by
  simp [productWord, productTy, TV.val, ofBits, toBits]

theorem sumWord_zero (sub : Bool) (x y : TV) :
    sumWord sub {x with bits := 0} {y with bits := 0} =
      {sumWord sub x y with bits := 0} := by
  cases sub <;> simp [sumWord, sumTy, signPad, sumCode, TV.val, ofBits, toBits]

/-- Raw test words; the validity of each concrete witness is kernel checked. -/
def signedWord (w : ℕ) (bp z : ℤ) : TV := ⟨{w := w, arith := .signed, bp := bp}, toBits w z⟩

def unsignedWord (w : ℕ) (bp : ℤ) (z : ℕ) : TV := ⟨{w := w, bp := bp}, z⟩

/-- Exact physical value of a fixed-point word, including negative binary points. -/
def fixedValue (x : TV) : ℚ := (x.val : ℚ) * 2 ^ (-x.ty.bp)

theorem fixedValue_grid (x : TV) :
    fixedValue x = (x.val : ℚ) / 2 ^ x.ty.bp := by
  rw [fixedValue, zpow_neg, div_eq_mul_inv]

/-- Shifting the integer code to any finer grid preserves the represented value. -/
theorem align_value (x : TV) (b : ℤ) (h : x.ty.bp ≤ b) :
    ((↑(x.val * 2 ^ (b - x.ty.bp).toNat) : ℚ) * 2 ^ (-b)) = fixedValue x := by
  rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_assoc, ← zpow_natCast,
      ← zpow_add₀ (by decide : (2 : ℚ) ≠ 0), Int.toNat_of_nonneg (sub_nonneg.mpr h),
      show b - x.ty.bp + -b = -x.ty.bp by omega]
  rfl

theorem product_value (x y : TV) (hx : Fitted x) (hy : Fitted y) :
    fixedValue (productWord x y) = fixedValue x * fixedValue y := by
  unfold fixedValue
  rw [product_exact x y hx hy, (product_metadata x y).2.1, Int.cast_mul,
      neg_add, zpow_add₀ (by decide : (2 : ℚ) ≠ 0)]
  ring

theorem sum_value (sub : Bool) (x y : TV) (hx : Fitted x) (hy : Fitted y) :
    fixedValue (sumWord sub x y) =
      if sub then fixedValue x - fixedValue y else fixedValue x + fixedValue y := by
  rw [fixedValue, sum_exact sub x y hx hy, (sum_metadata sub x y).2.1]
  cases sub
  · simp only [sumCode, Bool.false_eq_true, ↓reduceIte, Int.cast_add, add_mul,
      align_value x _ (le_max_left _ _), align_value y _ (le_max_right _ _)]
  · simp only [sumCode, ↓reduceIte, Int.cast_sub, sub_mul,
      align_value x _ (le_max_left _ _), align_value y _ (le_max_right _ _)]

/-- Ordinary complex multiplication on four independent signed or unsigned grids. -/
theorem ordinary_complex_exact (a b c d : TV)
    (ha : Fitted a) (hb : Fitted b) (hc : Fitted c) (hd : Fitted d) :
    fixedValue (realWord a b c d) = fixedValue a * fixedValue c - fixedValue b * fixedValue d ∧
    fixedValue (imagWord a b c d) = fixedValue a * fixedValue d + fixedValue b * fixedValue c := by
  rw [realWord, imagWord, sum_value true _ _ (product_fitted a c ha hc) (product_fitted b d hb hd),
      sum_value false _ _ (product_fitted b c hb hc) (product_fitted a d ha hd),
      product_value a c ha hc, product_value b d hb hd, product_value b c hb hc,
      product_value a d ha hd, add_comm (fixedValue b * fixedValue c)]
  exact ⟨rfl, rfl⟩

/-- The mixed-sign extension rule and both full-width constructors, even for raw words. -/
theorem precision_contract (x y : TV) (sub : Bool) (t : Ty) :
    let signed := x.ty.arith = .signed ∨ y.ty.arith = .signed
    let pad := fun u : Ty => if signed ∧ u.arith = .unsigned then (1 : ℤ) else 0
    let b := max x.ty.bp y.ty.bp
    signPad x y t = pad t ∧
    productTy x y = { w := x.ty.w + y.ty.w, bp := x.ty.bp + y.ty.bp,
                      arith := if signed then .signed else .unsigned, bool := false } ∧
    sumTy sub x y = { w := (max ((x.ty.w : ℤ) - x.ty.bp + pad x.ty)
                            ((y.ty.w : ℤ) - y.ty.bp + pad y.ty) + 1 + b).toNat,
                      bp := b, arith := if sub ∨ signed then .signed else .unsigned, bool := false } :=
  ⟨rfl, rfl, rfl⟩

/-- Four signed four-bit minima produce an imaginary result needing nine signed bits. -/
theorem headroom_witness :
    let v := signedWord 4 3 (-8)
    (realWord v v v v).val = 0 ∧ (imagWord v v v v).val = 128 ∧
    (imagWord v v v v).ty.w = 9 ∧ (imagWord v v v v).ty.bp = 6 := by decide

/-- Full-precision unsigned subtraction infers signed `Fix_9_0` (no modular wrap:
`1*3 - 2*4 = -5`), while unsigned addition infers `UFix_9_0` (`2*3 + 1*4 = 10`). -/
theorem unsigned_subtraction_witness :
    let r := realWord (unsignedWord 4 0 1) (unsignedWord 4 0 2)
               (unsignedWord 4 0 3) (unsignedWord 4 0 4)
    let i := imagWord (unsignedWord 4 0 1) (unsignedWord 4 0 2)
               (unsignedWord 4 0 3) (unsignedWord 4 0 4)
    r.ty = { w := 9, arith := .signed, bp := 0 } ∧ r.val = -5 ∧
    i.ty = { w := 9, arith := .unsigned, bp := 0 } ∧ i.val = 10 := by decide

/-- Unsigned 4-bit extreme products (`[0, 225]`) fit tightly in `Fix_9_0` (`[-256, 255]`)
for `ac - bd` and `UFix_9_0` (`[0, 511]`) for `bc + ad`. -/
theorem unsigned_extremes_witness :
    let u0 := unsignedWord 4 0 0
    let u15 := unsignedWord 4 0 15
    (realWord u0 u15 u0 u15).ty = { w := 9, arith := .signed, bp := 0 } ∧
    (realWord u0 u15 u0 u15).val = -225 ∧
    (realWord u15 u0 u15 u0).val = 225 ∧
    (imagWord u15 u15 u15 u15).ty = { w := 9, arith := .unsigned, bp := 0 } ∧
    (imagWord u15 u15 u15 u15).val = 450 := by decide

/-- Mixed signed/unsigned operands sign-pad the unsigned product before adding the headroom
bit, inferring `Fix_10_0` so `-56 - 225 = -281` does not overflow 9 signed bits. -/
theorem mixed_signedness_witness :
    let a := signedWord 4 0 (-8)
    let b := unsignedWord 4 0 15
    let c := signedWord 4 0 7
    let d := unsignedWord 4 0 15
    (realWord a b c d).ty = { w := 10, arith := .signed, bp := 0 } ∧
    (realWord a b c d).val = -281 ∧
    (imagWord a b c d).ty = { w := 9, arith := .signed, bp := 0 } ∧
    (imagWord a b c d).val = -15 := by decide

end Casper.Blocks.Cmult4BitHdl
