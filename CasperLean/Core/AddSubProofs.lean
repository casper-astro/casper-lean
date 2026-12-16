/- Exact value, bit encoding, and decoded range for user-precision AddSub. -/
import CasperLean.Core.FixedProofs
import CasperLean.Core.Netlist

namespace Casper.Fixed

/-- Both overflow policies return an integer in the unsigned output range. -/
theorem fit_unsigned_bounds (o : Ovf) (w : ℕ) (z : ℤ) :
    0 ≤ fit o false w z ∧ fit o false w z < (2 : ℤ)^w := by
  have hp : (0 : ℤ) < 2^w := by positivity
  cases o with
  | saturate => simp [fit, lo, hi]
  | wrap =>
    simp only [fit, Bool.false_eq_true, false_and, ↓reduceIte]
    exact ⟨Int.emod_nonneg z (ne_of_gt hp), Int.emod_lt_of_pos z hp⟩

/-- Decoding an unsigned fitted value returns that value. -/
theorem ofBits_toBits_fit_unsigned (o : Ovf) (w : ℕ) (z : ℤ) :
    ofBits false w (toBits w (fit o false w z)) = fit o false w z := by
  obtain ⟨hlo,hhi⟩ := fit_unsigned_bounds o w z
  exact ofBits_toBits_unsigned w _ hlo hhi

/-- Decoding the fitted value works for either signedness at positive widths. -/
theorem ofBits_toBits_fit (o : Ovf) (s : Bool) (w : ℕ) (z : ℤ) (hw : 0 < w) :
    ofBits s w (toBits w (fit o s w z)) = fit o s w z := by
  cases s
  · exact ofBits_toBits_fit_unsigned o w z
  · exact ofBits_toBits_fit_signed o w z hw

end Casper.Fixed

namespace Casper.HW
open Casper.Fixed

/-- Exact sum or difference at the finer operand binary point. -/
def addSubExact (sub : Bool) (x y : TV) : ℤ :=
  let b := max x.ty.bp y.ty.bp
  let xv := x.val * 2^(b-x.ty.bp).toNat
  let yv := y.val * 2^(b-y.ty.bp).toNat
  if sub then xv-yv else xv+yv

/-- The actual user-precision AddSub result before register latency. -/
def addSubValue (sub : Bool) (a : Arith) (w : ℕ) (bp : ℤ) (q : Quant) (o : Ovf)
    (x y : TV) : TV :=
  ⟨{w := w, arith := a, bp := bp},
    toBits w (fit o (a = .signed) w (requant q (addSubExact sub x y) (max x.ty.bp y.ty.bp) bp))⟩

/-- The actual primitive implements this exact fixed-point result. -/
theorem Prim.evalComb_addSub (sub : Bool) (a : Arith) (w : ℕ) (bp : ℤ)
    (q : Quant) (o : Ovf) (L : ℕ) (x y : TV) :
    (Prim.addSub sub a w bp q o L).evalComb [x,y] = some (addSubValue sub a w bp q o x y) := rfl

/-- The raw result fits its declared output width. -/
theorem addSubValue_bits_lt (sub : Bool) (a : Arith) (w : ℕ) (bp : ℤ)
    (q : Quant) (o : Ovf) (x y : TV) : (addSubValue sub a w bp q o x y).bits < 2^w :=
  toBits_lt _ _

/-- Decoding gives the exact aligned, quantized and overflow-fitted integer. -/
theorem addSubValue_val (sub : Bool) (a : Arith) (w : ℕ) (bp : ℤ)
    (q : Quant) (o : Ovf) (x y : TV) (hw : 0 < w) :
    (addSubValue sub a w bp q o x y).val =
      fit o (a = .signed) w (requant q (addSubExact sub x y) (max x.ty.bp y.ty.bp) bp) := by
  cases a <;> simp [addSubValue, TV.val, ofBits_toBits_fit_unsigned, ofBits_toBits_fit_signed, hw]

end Casper.HW
