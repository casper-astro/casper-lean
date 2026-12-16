/- Exact arithmetic and encoded/decoded values of a user-precision Mult. -/
import CasperLean.Core.AddSubProofs

namespace Casper.HW
open Casper.Fixed

/-- Product at the sum of the operand binary points, then output quantization and fitting. -/
def multUserValue (a : Arith) (w : ℕ) (bp : ℤ) (q : Quant) (o : Ovf) (x y : TV) : TV :=
  ⟨{w := w, arith := a, bp := bp},
    toBits w (fit o (a = .signed) w (requant q (x.val * y.val) (x.ty.bp + y.ty.bp) bp))⟩

theorem Prim.evalComb_multUser (a : Arith) (w : ℕ) (bp : ℤ) (q : Quant) (o : Ovf)
    (L : ℕ) (behavioral embedded : Bool) (x y : TV) :
    (Prim.multUser a w bp q o L behavioral embedded).evalComb [x,y] =
      some (multUserValue a w bp q o x y) := rfl

theorem multUserValue_bits_lt (a : Arith) (w : ℕ) (bp : ℤ) (q : Quant) (o : Ovf) (x y : TV) :
    (multUserValue a w bp q o x y).bits < 2^w := toBits_lt _ _

theorem multUserValue_val (a : Arith) (w : ℕ) (bp : ℤ) (q : Quant) (o : Ovf) (x y : TV)
    (hw : 0 < w) : (multUserValue a w bp q o x y).val =
      fit o (a = .signed) w (requant q (x.val * y.val) (x.ty.bp + y.ty.bp) bp) := by
  cases a <;> simp [multUserValue,TV.val,ofBits_toBits_fit_signed,ofBits_toBits_fit_unsigned,hw]

end Casper.HW
