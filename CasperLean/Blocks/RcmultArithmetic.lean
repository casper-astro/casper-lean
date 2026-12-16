/-
Resolved arithmetic for casper_library_downconverter/rcmult at m2025a.

The initializer fixes the user-precision controls to 8 bits and binary point 2,
but leaves the precision mode inherited from each vendor child.  The full and
user-defined modes are therefore both explicit in this model.  These numerical
specifications do not call the primitive interpreter that they verify.
-/
import CasperLean.Core.ArithmeticProofs
import CasperLean.Blocks.BusMultArithmetic

namespace Casper.Rcmult

open HW Fixed

/-- Resolved inherited precision for either multiplier child. -/
inductive Precision where
  | full
  | user (arith : Arith) (q : Quant) (o : Ovf)
  deriving DecidableEq, Repr

/-- Resolution of the child settings not assigned by `rcmult_init.m`.
Both implementation flags have identical numerical semantics in the Lean model. -/
structure ChildConfig where
  precision : Precision := .full
  behavioral : Bool := false
  embedded : Bool := true
  deriving DecidableEq, Repr

/-- The concrete repository primitive used for one multiplier child. -/
def primitive (c : ChildConfig) (L : ℕ) : Prim :=
  match c.precision with
  | .full => .mult L c.behavioral c.embedded
  | .user a q o => .multUser a 8 2 q o L c.behavioral c.embedded

/-- Independent full-precision encoded product. Widths and binary points add;
either signed input makes the output signed. -/
def fullProduct (x y : TV) : TV :=
  ⟨{ w := x.ty.w + y.ty.w,
     arith := if x.ty.arith = .signed ∨ y.ty.arith = .signed then .signed else .unsigned,
     bp := x.ty.bp + y.ty.bp },
   toBits (x.ty.w + y.ty.w) (x.val * y.val)⟩

/-- Independent user-defined product: exact decoded multiplication, requantization
to binary point 2, then selected 8-bit overflow policy, then raw encoding. -/
def userProduct (a : Arith) (q : Quant) (o : Ovf) (x y : TV) : TV :=
  ⟨{ w := 8, arith := a, bp := 2 },
   toBits 8 (fit o (a = .signed) 8
     (requant q (x.val * y.val) (x.ty.bp + y.ty.bp) 2))⟩

/-- Public independent arithmetic specification, including noncanonical and
zero-width raw inputs. Decoded full-precision exactness has explicit legality
hypotheses below; this total raw-word formula does not silently discard them. -/
def product (c : ChildConfig) (x y : TV) : TV :=
  match c.precision with
  | .full => fullProduct x y
  | .user a q o => userProduct a q o x y

/-- Exact rational interpretation of a decoded integer and its signed binary
point. Negative binary points are represented without a natural-number cast. -/
def decode (v : TV) : ℚ := (v.val : ℚ) * (2 : ℚ)^(-v.ty.bp)

/-- The actual primitive combinational interpreter implements the independently
defined arithmetic formula for every input raw word and every resolved mode. -/
theorem primitive_eval (c : ChildConfig) (L : ℕ) (x y : TV) :
    (primitive c L).evalComb [x,y] = some (product c x y) := by
  cases h : c.precision <;>
    simp [primitive, product, h, Prim.evalComb, fullProduct, userProduct]

theorem primitive_arity (c : ChildConfig) (L : ℕ) :
    (primitive c L).arity = 2 := by
  cases h : c.precision <;> simp [primitive, h, Prim.arity]

theorem primitive_latency (c : ChildConfig) (L : ℕ) :
    (primitive c L).latency = L := by
  cases h : c.precision <;> simp [primitive, h, Prim.latency]

theorem primitive_stateful (c : ChildConfig) (L : ℕ) :
    (primitive c L).stateful = false := by
  cases h : c.precision <;> simp [primitive, h, Prim.stateful]

theorem primitive_outPorts (c : ChildConfig) (L : ℕ) :
    (primitive c L).outPorts = 1 := by
  cases h : c.precision <;> simp [primitive, h, Prim.outPorts]

theorem primitive_kind (c : ChildConfig) (L : ℕ) :
    (primitive c L).kind = "xbsIndex_r4/Mult" := by
  cases h : c.precision <;> simp [primitive, h, Prim.kind]

theorem product_full_metadata (c : ChildConfig) (hc : c.precision = .full)
    (x y : TV) :
    (product c x y).ty =
      { w := x.ty.w + y.ty.w,
        arith := if x.ty.arith = .signed ∨ y.ty.arith = .signed then .signed else .unsigned,
        bp := x.ty.bp + y.ty.bp } ∧
    (product c x y).bits = toBits (x.ty.w + y.ty.w) (x.val * y.val) := by
  simp [product, hc, fullProduct]

theorem product_user_metadata (c : ChildConfig) (a : Arith) (q : Quant) (o : Ovf)
    (hc : c.precision = .user a q o) (x y : TV) :
    (product c x y).ty = { w := 8, arith := a, bp := 2 } ∧
    (product c x y).bits = toBits 8
      (fit o (a = .signed) 8 (requant q (x.val * y.val) (x.ty.bp + y.ty.bp) 2)) := by
  simp [product, hc, userProduct]

/-- Encoding always fits the declared width, even when an input or the full
output has zero width or the input bits are not canonical. -/
theorem product_bits_lt (c : ChildConfig) (x y : TV) :
    (product c x y).bits < 2 ^ (product c x y).ty.w := by
  cases h : c.precision <;>
    simp only [product, h, fullProduct, userProduct] <;> exact toBits_lt _ _

theorem product_notBool (c : ChildConfig) (x y : TV) :
    (product c x y).ty.bool = false := by
  cases h : c.precision <;> simp [product, h, fullProduct, userProduct]

/-- A canonical positive-width non-Boolean fixed-point input. Signedness and
binary point are unrestricted, and there is no bound hypothesis on the desired
product. -/
structure Canonical (v : TV) : Prop where
  width_pos : 0 < v.ty.w
  notBool : v.ty.bool = false
  bits_lt : v.bits < 2 ^ v.ty.w

theorem Canonical.unsigned_bounds {v : TV} (hv : Canonical v)
    (ha : v.ty.arith = .unsigned) : 0 ≤ v.val ∧ v.val < (2 : ℤ) ^ v.ty.w := by
  have hb : (v.bits : ℤ) < (2 : ℤ) ^ v.ty.w := by exact_mod_cast hv.bits_lt
  simpa [TV.val, ha, ofBits] using And.intro (Int.natCast_nonneg v.bits) hb

theorem Canonical.signed_bounds {v : TV} (hv : Canonical v)
    (ha : v.ty.arith = .signed) :
    -(2 : ℤ) ^ (v.ty.w - 1) ≤ v.val ∧ v.val < (2 : ℤ) ^ (v.ty.w - 1) := by
  simpa [TV.val, ha, hv.notBool] using
    ofBits_signed_bounds v.ty.w v.bits hv.width_pos hv.bits_lt

private theorem unsigned_mul_bounds {wa wb : ℕ} {a b : ℤ}
    (ha : 0 ≤ a ∧ a < (2 : ℤ)^wa)
    (hb : 0 ≤ b ∧ b < (2 : ℤ)^wb) :
    0 ≤ a*b ∧ a*b < (2 : ℤ)^(wa+wb) := by
  constructor
  · exact mul_nonneg ha.1 hb.1
  · rw [pow_add]
    have h₁ : 0 ≤ a * ((2 : ℤ)^wb-b) :=
      mul_nonneg ha.1 (by omega)
    have h₂ : 0 < ((2 : ℤ)^wa-a) * (2 : ℤ)^wb :=
      mul_pos (by omega) (by positivity)
    nlinarith

private theorem signed_unsigned_mul_bounds {wa wb : ℕ} {a b : ℤ}
    (hwa : 0 < wa)
    (ha : -(2 : ℤ)^(wa-1) ≤ a ∧ a < (2 : ℤ)^(wa-1))
    (hb : 0 ≤ b ∧ b < (2 : ℤ)^wb) :
    -(2 : ℤ)^(wa+wb-1) ≤ a*b ∧ a*b < (2 : ℤ)^(wa+wb-1) := by
  have hpow : (2 : ℤ)^(wa+wb-1) = (2 : ℤ)^(wa-1) * (2 : ℤ)^wb := by
    rw [show wa+wb-1 = (wa-1)+wb by omega, pow_add]
  have haabs : |a| ≤ (2 : ℤ)^(wa-1) := abs_le.mpr ⟨ha.1, le_of_lt ha.2⟩
  have hp : |a*b| ≤ (2 : ℤ)^(wa-1)*b := by
    rw [abs_mul, abs_of_nonneg hb.1]
    exact mul_le_mul_of_nonneg_right haabs hb.1
  have hlt : (2 : ℤ)^(wa-1)*b < (2 : ℤ)^(wa-1)*(2 : ℤ)^wb :=
    mul_lt_mul_of_pos_left hb.2 (by positivity)
  have h := abs_lt.mp (lt_of_le_of_lt hp hlt)
  rw [hpow]
  exact ⟨le_of_lt h.1, h.2⟩

/-- Full-precision multiplication is exact for every combination of signed and
unsigned canonical operands, all positive widths, and arbitrary binary points.
The range of the product is proved internally rather than assumed. -/
theorem fullProduct_val (x y : TV) (hx : Canonical x) (hy : Canonical y) :
    (fullProduct x y).val = x.val * y.val := by
  cases hxa : x.ty.arith with
  | unsigned =>
    cases hya : y.ty.arith with
    | unsigned =>
      have hr := unsigned_mul_bounds (hx.unsigned_bounds hxa) (hy.unsigned_bounds hya)
      simpa [fullProduct, TV.val, hxa, hya] using
        ofBits_toBits_unsigned (x.ty.w+y.ty.w) (x.val*y.val) hr.1 hr.2
    | signed =>
      have hr := signed_unsigned_mul_bounds hy.width_pos
        (hy.signed_bounds hya) (hx.unsigned_bounds hxa)
      have hr' : -(2 : ℤ)^(x.ty.w+y.ty.w-1) ≤ x.val*y.val ∧
          x.val*y.val < (2 : ℤ)^(x.ty.w+y.ty.w-1) := by
        simpa [Nat.add_comm, mul_comm] using hr
      simpa [fullProduct, TV.val, hxa, hya] using
        ofBits_toBits_signed (x.ty.w+y.ty.w) (x.val*y.val)
          (by have := hx.width_pos; omega) hr'.1 hr'.2
  | signed =>
    cases hya : y.ty.arith with
    | unsigned =>
      have hr := signed_unsigned_mul_bounds hx.width_pos
        (hx.signed_bounds hxa) (hy.unsigned_bounds hya)
      simpa [fullProduct, TV.val, hxa, hya] using
        ofBits_toBits_signed (x.ty.w+y.ty.w) (x.val*y.val)
          (by have := hx.width_pos; omega) hr.1 hr.2
    | signed =>
      obtain ⟨z, he, _, _, _, hv⟩ := HW.evalComb_mult_signed x y
        ⟨hx.width_pos, hxa, hx.notBool, hx.bits_lt⟩
        ⟨hy.width_pos, hya, hy.notBool, hy.bits_lt⟩ 0 false true
      have hz : fullProduct x y = z := by
        simpa [Prim.evalComb, fullProduct, hxa, hya] using he
      rw [hz]
      exact hv

theorem product_full_val (c : ChildConfig) (hc : c.precision = .full)
    (x y : TV) (hx : Canonical x) (hy : Canonical y) :
    (product c x y).val = x.val*y.val := by
  simpa [product, hc] using fullProduct_val x y hx hy

/-- Exact rational multiplication, including arbitrary signed binary points.
This is the numerical bridge from raw integer products to represented values. -/
theorem fullProduct_decode (x y : TV) (hx : Canonical x) (hy : Canonical y) :
    decode (fullProduct x y) = decode x * decode y := by
  unfold decode
  rw [fullProduct_val x y hx hy]
  change ((x.val*y.val : ℤ) : ℚ) * (2 : ℚ)^(-(x.ty.bp+y.ty.bp)) =
    ((x.val : ℚ) * (2 : ℚ)^(-x.ty.bp)) * ((y.val : ℚ) * (2 : ℚ)^(-y.ty.bp))
  rw [neg_add_rev, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  push_cast
  ring

theorem product_full_decode (c : ChildConfig) (hc : c.precision = .full)
    (x y : TV) (hx : Canonical x) (hy : Canonical y) :
    decode (product c x y) = decode x * decode y := by
  simpa [product, hc] using fullProduct_decode x y hx hy

/-- Every resolved user precision, rounding mode and overflow policy decodes to
the explicit requantized and fitted integer. Input canonicality is unnecessary
for this total model-level claim. -/
theorem userProduct_val (a : Arith) (q : Quant) (o : Ovf) (x y : TV) :
    (userProduct a q o x y).val =
      fit o (a = .signed) 8 (requant q (x.val*y.val) (x.ty.bp+y.ty.bp) 2) := by
  simpa [userProduct, HW.multUserValue] using
    HW.multUserValue_val a 8 2 q o x y (by decide)

theorem product_user_val (c : ChildConfig) (a : Arith) (q : Quant) (o : Ovf)
    (hc : c.precision = .user a q o) (x y : TV) :
    (product c x y).val =
      fit o (a = .signed) 8 (requant q (x.val*y.val) (x.ty.bp+y.ty.bp) 2) := by
  simpa [product, hc] using userProduct_val a q o x y

/-- User-defined output has binary point two, so its represented rational value
is precisely one quarter of the selected rounded and overflow-fitted integer. -/
theorem userProduct_decode (a : Arith) (q : Quant) (o : Ovf) (x y : TV) :
    decode (userProduct a q o x y) =
      (fit o (a = .signed) 8 (requant q (x.val*y.val) (x.ty.bp+y.ty.bp) 2) : ℚ)/4 := by
  unfold decode
  rw [userProduct_val]
  change (fit o (a = .signed) 8
      (requant q (x.val*y.val) (x.ty.bp+y.ty.bp) 2) : ℚ) * (2 : ℚ)^(-2 : ℤ) = _
  norm_num [div_eq_mul_inv]

theorem product_user_decode (c : ChildConfig) (a : Arith) (q : Quant) (o : Ovf)
    (hc : c.precision = .user a q o) (x y : TV) :
    decode (product c x y) =
      (fit o (a = .signed) 8 (requant q (x.val*y.val) (x.ty.bp+y.ty.bp) 2) : ℚ)/4 := by
  simpa [product, hc] using userProduct_decode a q o x y

theorem product_signed_bounds (c : ChildConfig) (x y : TV)
    (hs : (product c x y).ty.arith = .signed)
    (hw : 0 < (product c x y).ty.w) :
    -(2 : ℤ)^((product c x y).ty.w-1) ≤ (product c x y).val ∧
    (product c x y).val < (2 : ℤ)^((product c x y).ty.w-1) := by
  simpa [TV.val, hs, product_notBool] using
    ofBits_signed_bounds (product c x y).ty.w (product c x y).bits hw
      (product_bits_lt c x y)

theorem product_unsigned_bounds (c : ChildConfig) (x y : TV)
    (hu : (product c x y).ty.arith = .unsigned) :
    0 ≤ (product c x y).val ∧
    (product c x y).val < (2 : ℤ)^(product c x y).ty.w := by
  have hb : ((product c x y).bits : ℤ) < (2 : ℤ)^(product c x y).ty.w := by
    exact_mod_cast product_bits_lt c x y
  simpa [TV.val, hu, ofBits] using And.intro (Int.natCast_nonneg (product c x y).bits) hb

/-- Hardware selection flags are semantically inert in the represented
arithmetic; the precision resolution remains explicit. -/
theorem product_implementation_independent (c d : ChildConfig)
    (h : c.precision = d.precision) (x y : TV) : product c x y = product d x y := by
  simp only [product, h]

end Casper.Rcmult
