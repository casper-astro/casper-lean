/-
Exact full-precision arithmetic for the `Mult` and `AddSub` primitives.

The output integer is decoded from the actual raw bits produced by `Prim.evalComb`.
-/
import CasperLean.Core.FixedProofs
import CasperLean.Core.Netlist

namespace Casper.HW

private theorem signed_mul_in_range {wa wb : ℕ} {a b : ℤ}
    (hwa : 0 < wa) (hwb : 0 < wb)
    (ha : -(2 : ℤ) ^ (wa - 1) ≤ a ∧ a < (2 : ℤ) ^ (wa - 1))
    (hb : -(2 : ℤ) ^ (wb - 1) ≤ b ∧ b < (2 : ℤ) ^ (wb - 1)) :
    -(2 : ℤ) ^ (wa + wb - 1) ≤ a * b ∧
      a * b < (2 : ℤ) ^ (wa + wb - 1) := by
  let A : ℤ := (2 : ℤ) ^ (wa - 1)
  let B : ℤ := (2 : ℤ) ^ (wb - 1)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have habs_a : |a| ≤ A := abs_le.mpr ⟨ha.1, le_of_lt ha.2⟩
  have habs_b : |b| ≤ B := abs_le.mpr ⟨hb.1, le_of_lt hb.2⟩
  have habs : |a * b| ≤ A * B := by
    rw [abs_mul]
    exact mul_le_mul habs_a habs_b (abs_nonneg _) (le_of_lt hA)
  have hpow : (2 : ℤ) ^ (wa + wb - 1) = 2 * (A * B) := by
    have he : wa + wb - 1 = (wa - 1) + (wb - 1) + 1 := by omega
    rw [he, pow_succ, pow_add]
    dsimp [A, B]
    ring
  rw [hpow]
  have hprod : 0 < A * B := mul_pos hA hB
  have ⟨hlo, hhi⟩ := abs_le.mp habs
  constructor <;> nlinarith

private theorem signed_addsub_in_range {wa wb : ℕ} {a b : ℤ}
    (hwa : 0 < wa) (hwb : 0 < wb)
    (ha : -(2 : ℤ) ^ (wa - 1) ≤ a ∧ a < (2 : ℤ) ^ (wa - 1))
    (hb : -(2 : ℤ) ^ (wb - 1) ≤ b ∧ b < (2 : ℤ) ^ (wb - 1))
    (sub : Bool) :
    -(2 : ℤ) ^ (max wa wb) ≤ (if sub then a - b else a + b) ∧
      (if sub then a - b else a + b) < (2 : ℤ) ^ (max wa wb) := by
  let m := max wa wb
  let A : ℤ := (2 : ℤ) ^ (m - 1)
  have hm : 0 < m := by dsimp [m]; omega
  have hpa : (2 : ℤ) ^ (wa - 1) ≤ A :=
    pow_le_pow_right₀ (by norm_num) (by dsimp [m]; omega)
  have hpb : (2 : ℤ) ^ (wb - 1) ≤ A :=
    pow_le_pow_right₀ (by norm_num) (by dsimp [m]; omega)
  have hpow : (2 : ℤ) ^ m = 2 * A := by
    have he : m = (m - 1) + 1 := by omega
    rw [he, pow_succ]
    dsimp [A]
    ring
  change -(2 : ℤ) ^ m ≤ (if sub then a - b else a + b) ∧
    (if sub then a - b else a + b) < (2 : ℤ) ^ m
  rw [hpow]
  cases sub <;> omega

/-- A raw signed fixed-point value with a positive width. -/
structure SignedFitted (v : TV) : Prop where
  width_pos : 0 < v.ty.w
  signed : v.ty.arith = .signed
  notBool : v.ty.bool = false
  bits_lt : v.bits < 2 ^ v.ty.w

theorem SignedFitted.val_bounds {v : TV} (hv : SignedFitted v) :
    -(2 : ℤ) ^ (v.ty.w - 1) ≤ v.val ∧
      v.val < (2 : ℤ) ^ (v.ty.w - 1) := by
  have h := Casper.Fixed.ofBits_signed_bounds v.ty.w v.bits hv.width_pos hv.bits_lt
  simpa [TV.val, hv.signed, hv.notBool] using h

/-- The actual `Mult` primitive produces a fitted signed value, at the sum of the input
widths and binary points, whose decoded integer is the exact product. -/
theorem evalComb_mult_signed (x y : TV) (hx : SignedFitted x) (hy : SignedFitted y)
    (latency : ℕ) (behavioral embedded : Bool) :
    ∃ z : TV, Prim.evalComb (.mult latency behavioral embedded) [x, y] = some z ∧
      z.ty.w = x.ty.w + y.ty.w ∧ z.ty.bp = x.ty.bp + y.ty.bp ∧
      SignedFitted z ∧ z.val = x.val * y.val := by
  let w := x.ty.w + y.ty.w
  let z : TV := ⟨{ w := w, arith := .signed, bp := x.ty.bp + y.ty.bp },
    Casper.Fixed.toBits w (x.val * y.val)⟩
  refine ⟨z, ?_, rfl, rfl, ?_, ?_⟩
  · simp [Prim.evalComb, z, w, hx.signed, hy.signed]
  · exact ⟨by dsimp [z, w]; have := hx.width_pos; have := hy.width_pos; omega, rfl, rfl,
      by simpa [z] using Casper.Fixed.toBits_lt w (x.val * y.val)⟩
  · change Casper.Fixed.ofBits true w (Casper.Fixed.toBits w (x.val * y.val)) =
      x.val * y.val
    have hr := signed_mul_in_range hx.width_pos hy.width_pos hx.val_bounds hy.val_bounds
    exact Casper.Fixed.ofBits_toBits_signed w (x.val * y.val)
      (by dsimp [w]; have := hx.width_pos; have := hy.width_pos; omega)
      (by simpa [w] using hr.1) (by simpa [w] using hr.2)

private theorem addFullEval_signed_shape (x y : TV) (hx : SignedFitted x)
    (hy : SignedFitted y) (hbp : x.ty.bp = y.ty.bp) (sub : Bool) :
    Prim.addFullEval sub x y =
      ⟨{ w := max x.ty.w y.ty.w + 1, arith := .signed, bp := x.ty.bp },
        Casper.Fixed.toBits (max x.ty.w y.ty.w + 1)
          (if sub then x.val - y.val else x.val + y.val)⟩ := by
  have hw :
      (max ((x.ty.w : ℤ) - x.ty.bp) ((y.ty.w : ℤ) - x.ty.bp) +
        1 + x.ty.bp).toNat = max x.ty.w y.ty.w + 1 := by omega
  simp [Prim.addFullEval, hx.signed, hy.signed, ← hbp, hw]

/-- The full-precision `AddSub` primitive, for equal binary points, encodes the exact sum or
difference in one extra signed bit. -/
theorem evalComb_addFull_signed (x y : TV) (hx : SignedFitted x) (hy : SignedFitted y)
    (hbp : x.ty.bp = y.ty.bp) (sub : Bool) (latency : ℕ) :
    ∃ z : TV, Prim.evalComb (.addFull sub latency) [x, y] = some z ∧
      z.ty.w = max x.ty.w y.ty.w + 1 ∧ z.ty.bp = x.ty.bp ∧
      SignedFitted z ∧ z.val = (if sub then x.val - y.val else x.val + y.val) := by
  let w := max x.ty.w y.ty.w + 1
  let r := if sub then x.val - y.val else x.val + y.val
  let z : TV := ⟨{ w := w, arith := .signed, bp := x.ty.bp }, Casper.Fixed.toBits w r⟩
  refine ⟨z, ?_, rfl, rfl, ?_, ?_⟩
  · simpa [Prim.evalComb, z, w, r] using addFullEval_signed_shape x y hx hy hbp sub
  · exact ⟨by dsimp [z, w]; omega, rfl, rfl,
      by simpa [z] using Casper.Fixed.toBits_lt w r⟩
  · change Casper.Fixed.ofBits true w (Casper.Fixed.toBits w r) = r
    have hr := signed_addsub_in_range hx.width_pos hy.width_pos hx.val_bounds
      hy.val_bounds sub
    exact Casper.Fixed.ofBits_toBits_signed w r (by dsimp [w]; omega)
      (by simpa [w, r] using hr.1) (by simpa [w, r] using hr.2)

/-- Direct form for callers that use `addFullEval` without going through `evalComb`. -/
theorem addFullEval_signed (x y : TV) (hx : SignedFitted x) (hy : SignedFitted y)
    (hbp : x.ty.bp = y.ty.bp) (sub : Bool) :
    (Prim.addFullEval sub x y).ty.w = max x.ty.w y.ty.w + 1 ∧
    (Prim.addFullEval sub x y).ty.bp = x.ty.bp ∧
    SignedFitted (Prim.addFullEval sub x y) ∧
    (Prim.addFullEval sub x y).val =
      (if sub then x.val - y.val else x.val + y.val) := by
  obtain ⟨z, he, hw, hbpz, hfit, hval⟩ :=
    evalComb_addFull_signed x y hx hy hbp sub 0
  have h : Prim.addFullEval sub x y = z := by simpa [Prim.evalComb] using he
  rw [h]
  exact ⟨hw, hbpz, hfit, hval⟩

/-- Subtracting fitted unsigned words gives the exact signed difference, even
when the operands must first be aligned to different binary points. -/
theorem addFullEval_unsigned_sub (x y : TV)
    (hsx : x.ty.arith = .unsigned) (hsy : y.ty.arith = .unsigned)
    (hx : x.bits < 2 ^ x.ty.w) (hy : y.bits < 2 ^ y.ty.w) :
    (Prim.addFullEval true x y).val =
      x.val * 2 ^ (max x.ty.bp y.ty.bp - x.ty.bp).toNat -
      y.val * 2 ^ (max x.ty.bp y.ty.bp - y.ty.bp).toNat := by
  let b := max x.ty.bp y.ty.bp
  let k (z : TV) := (b - z.ty.bp).toNat
  let m := max (x.ty.w + k x) (y.ty.w + k y)
  have scaled (z : TV) (hs : z.ty.arith = .unsigned) (hz : z.bits < 2 ^ z.ty.w)
      (hw : z.ty.w + k z ≤ m) :
      0 ≤ z.val * 2 ^ k z ∧ z.val * 2 ^ k z < (2 : ℤ) ^ m := by
    have hv : z.val = (z.bits : ℤ) := by simp [TV.val, hs, Casper.Fixed.ofBits]
    rw [hv]
    constructor
    · positivity
    · refine lt_of_lt_of_le ?_ (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hw)
      rw [pow_add]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hz) (by positivity)
  have xb := scaled x hsx hx (le_max_left _ _)
  have yb := scaled y hsy hy (le_max_right _ _)
  have hw : (Prim.addFullEval true x y).ty.w = m + 1 := by
    simp [Prim.addFullEval, hsx, hsy, m, k, b]
    omega
  let d := x.val * 2 ^ k x - y.val * 2 ^ k y
  change Casper.Fixed.ofBits true (Prim.addFullEval true x y).ty.w
    (Casper.Fixed.toBits (Prim.addFullEval true x y).ty.w d) = d
  rw [hw]
  exact Casper.Fixed.ofBits_toBits_signed (m + 1) d (by omega)
    (by dsimp [d]; omega) (by dsimp [d]; omega)

/-- `AddTree` uses the same full-precision addition rule. -/
theorem evalComb_addTree_signed (x y : TV) (hx : SignedFitted x) (hy : SignedFitted y)
    (hbp : x.ty.bp = y.ty.bp) (latency : ℕ) (behavioral : Bool) (hw : String) :
    ∃ z : TV, Prim.evalComb (.addTree latency behavioral hw) [x, y] = some z ∧
      z.ty.w = max x.ty.w y.ty.w + 1 ∧ z.ty.bp = x.ty.bp ∧
      SignedFitted z ∧ z.val = x.val + y.val := by
  obtain ⟨z, he, hwidth, hbin, hfit, hval⟩ :=
    evalComb_addFull_signed x y hx hy hbp false latency
  refine ⟨z, ?_, hwidth, hbin, hfit, ?_⟩
  · simpa [Prim.evalComb] using he
  · simpa using hval

/-- A signed `Convert` output decodes to exactly the requested requantized and overflow-fitted
integer. Its raw bits and declared type satisfy the output width and binary point. -/
theorem evalComb_xconvert_signed (x : TV) (w : ℕ) (bp : ℤ)
    (q : Casper.Fixed.Quant) (o : Casper.Fixed.Ovf) (latency : ℕ) (hw : 0 < w) :
    ∃ z : TV, Prim.evalComb (.xconvert .signed w bp q o latency) [x] = some z ∧
      z.ty.w = w ∧ z.ty.bp = bp ∧ SignedFitted z ∧
      z.val = Casper.Fixed.fit o true w
        (Casper.Fixed.requant q x.val x.ty.bp bp) := by
  let input := Casper.Fixed.requant q x.val x.ty.bp bp
  let z : TV := ⟨{ w := w, arith := .signed, bp := bp },
    Casper.Fixed.toBits w (Casper.Fixed.fit o true w input)⟩
  refine ⟨z, ?_, rfl, rfl, ?_, ?_⟩
  · simp [Prim.evalComb, z, input]
  · exact ⟨by simpa [z] using hw, rfl, rfl,
      by simpa [z] using Casper.Fixed.toBits_lt w (Casper.Fixed.fit o true w input)⟩
  · change Casper.Fixed.ofBits true w
      (Casper.Fixed.toBits w (Casper.Fixed.fit o true w input)) =
      Casper.Fixed.fit o true w input
    exact Casper.Fixed.ofBits_toBits_fit_signed o w input hw

end Casper.HW
