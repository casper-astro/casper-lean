/- Exact bit encoding and decoded range for the user-precision negate primitive. -/
import CasperLean.Core.Netlist
import CasperLean.Core.FixedProofs

namespace Casper.Fixed

/-- Changing a binary point to itself preserves the integer under every quantizer. -/
theorem requant_same (q : Quant) (z bp : ℤ) : requant q z bp bp = z := by
  simp [requant]

end Casper.Fixed

namespace Casper.HW
open Casper.Fixed

/-- The actual combinational result of a user-precision negate. Latency is applied
by the netlist evaluator separately from this primitive's combinational function. -/
def negateValue (w : ℕ) (bp : ℤ) (o : Ovf) (x : TV) : TV :=
  ⟨{w := w, arith := .signed, bp := bp},
    toBits w (fit o true w (requant .truncate (-x.val) x.ty.bp bp))⟩

/-- Exact actual `evalComb` result, for arbitrary input type and raw bits. -/
theorem Prim.evalComb_negate (w : ℕ) (bp : ℤ) (o : Ovf) (latency : ℕ) (x : TV) :
    (Prim.negate w bp o latency).evalComb [x] = some (negateValue w bp o x) := rfl

/-- Output raw bits fit the declared width, including zero-width primitives. -/
theorem negateValue_bits_lt (w : ℕ) (bp : ℤ) (o : Ovf) (x : TV) :
    (negateValue w bp o x).bits < 2^w :=
  toBits_lt w _

/-- With positive output width, decoding gives exactly the requested overflow
result after truncating to the requested binary point. -/
theorem negateValue_val (w : ℕ) (bp : ℤ) (o : Ovf) (x : TV) (hw : 0 < w) :
    (negateValue w bp o x).val = fit o true w (requant .truncate (-x.val) x.ty.bp bp) := by
  simpa [negateValue,TV.val] using
    ofBits_toBits_fit_signed o w (requant .truncate (-x.val) x.ty.bp bp) hw

/-- The decoded output lies in the signed output range for either overflow mode. -/
theorem negateValue_val_bounds (w : ℕ) (bp : ℤ) (o : Ovf) (x : TV) (hw : 0 < w) :
    -(2 : ℤ)^(w-1) ≤ (negateValue w bp o x).val ∧
      (negateValue w bp o x).val < (2 : ℤ)^(w-1) := by
  rw [negateValue_val w bp o x hw]
  exact fit_signed_bounds o w _ hw

/-- When the binary point is unchanged, negation requires no requantization. -/
theorem negateValue_same_bp (w : ℕ) (o : Ovf) (x : TV) :
    negateValue w x.ty.bp o x =
      ⟨{w := w, arith := .signed, bp := x.ty.bp}, toBits w (fit o true w (-x.val))⟩ := by
  simp [negateValue,requant_same]

/-- Direct decoded contract for the actual primitive output. -/
theorem Prim.evalComb_negate_decoded (w : ℕ) (bp : ℤ) (o : Ovf) (latency : ℕ)
    (x : TV) (hw : 0 < w) :
    ((Prim.negate w bp o latency).evalComb [x]).map TV.val =
      some (fit o true w (requant .truncate (-x.val) x.ty.bp bp)) := by
  rw [Prim.evalComb_negate,Option.map_some,negateValue_val w bp o x hw]

end Casper.HW
