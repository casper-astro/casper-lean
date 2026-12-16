/-! Lightweight fixed-point bit decode and wire-type definitions shared by
`CasperLean.Core.Fixed`, `CasperLean.Core.Netlist`, and `CasperLean.Core.Ports`
without importing Mathlib. -/
namespace Casper.Fixed

/-- Integer value of raw bits. -/
def ofBits (signed : Bool) (n : Nat) (b : Nat) : Int :=
  if signed ∧ 2 ^ (n - 1) ≤ b ∧ 0 < n then (b : Int) - 2 ^ n else b

end Casper.Fixed

namespace Casper.HW

/-- SysGen arithmetic type. -/
inductive Arith | unsigned | signed
  deriving DecidableEq, Repr

/-- A SysGen type: width, arithmetic type, binary point; `bool` for 1-bit Boolean wires. -/
structure Ty where
  w : Nat
  arith : Arith := .unsigned
  bp : Int := 0
  bool : Bool := false
  deriving DecidableEq, Repr

/-- A typed value on a wire: the raw bits (as a natural number below `2^w`) and the type. -/
structure TV where
  ty : Ty
  bits : Nat
  deriving DecidableEq, Repr

/-- Integer value of a typed value (two's complement when signed); `X / 2^bp` is the number. -/
def TV.val (v : TV) : Int := Casper.Fixed.ofBits (v.ty.arith = .signed ∧ ¬ v.ty.bool) v.ty.w v.bits

end Casper.HW
