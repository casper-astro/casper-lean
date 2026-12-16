/-
  Fixed-point arithmetic as System Generator does it.

  A value is an integer `X` with a binary point `bp`: it means `X / 2^bp`. Quantizing to fewer
  fractional bits is `round q X c` (drop `c` bits); overflow handling then maps the result into
  `n` bits, wrapping or saturating.
-/
import CasperLean.Mathlib
import CasperLean.Core.WireType

namespace Casper.Fixed

/-- SysGen quantization modes (Xilinx primitives use Truncate, ±Inf and Even; CASPER's
`convert` adds the rest). -/
inductive Quant | truncate | roundInf | roundEven | roundZero | roundOdd | roundUp | roundDown
  deriving DecidableEq, Repr

/-- **Specification.** Divide by `2^c`, rounding as the mode's name says. `k` is the floor and
`r` the remainder; ties (`2r = 2^c`) are broken by the mode. -/
def round (q : Quant) (X : ℤ) (c : ℕ) : ℤ :=
  let k := X / 2 ^ c
  let r := X % 2 ^ c
  if q = .truncate then k
  else if 2 * r < 2 ^ c then k
  else if 2 ^ c < 2 * r then k + 1
  else match q with
    | .truncate | .roundDown => k
    | .roundUp => k + 1
    | .roundEven => k + k % 2
    | .roundOdd => k + 1 - k % 2
    | .roundInf => if 0 ≤ X then k + 1 else k
    | .roundZero => if X < 0 then k + 1 else k

/-- Overflow handling. -/
inductive Ovf | wrap | saturate
  deriving DecidableEq, Repr

/-- Range of an `n`-bit integer. -/
def lo (signed : Bool) (n : ℕ) : ℤ := if signed then -2 ^ (n - 1) else 0
def hi (signed : Bool) (n : ℕ) : ℤ := if signed then 2 ^ (n - 1) - 1 else 2 ^ n - 1

/-- Fit an integer into `n` bits. -/
def fit (o : Ovf) (signed : Bool) (n : ℕ) (Y : ℤ) : ℤ :=
  match o with
  | .saturate => max (lo signed n) (min (hi signed n) Y)
  | .wrap => let m := Y % 2 ^ n; if signed ∧ 2 ^ (n - 1) ≤ m then m - 2 ^ n else m

/-- Change binary point from `bpIn` to `bpOut`, quantizing if bits are dropped. -/
def requant (q : Quant) (X : ℤ) (bpIn bpOut : ℤ) : ℤ :=
  if bpOut ≥ bpIn then X * 2 ^ (bpOut - bpIn).toNat else round q X (bpIn - bpOut).toNat

/-- Raw bits (`n`-bit two's complement) of an integer that fits. -/
def toBits (n : ℕ) (Y : ℤ) : ℕ := (Y % 2 ^ n).toNat

end Casper.Fixed
