/- Independent arithmetic and trace specification for the static conv block.
This module imports no drawing, runner implementation, or family proof. -/
import CasperLean.Core.Netlist

namespace Casper.Blocks.Conv
open Casper.HW

def outputTy : Ty := { w := 8, arith := .signed, bp := 7 }

/-- Input most-significant bit, with the model's natural-width convention.
Only widths at least seven reach the public output. -/
def highBit (v : TV) : ℕ := v.bits / 2 ^ (v.ty.w - 1) % 2

/-- Independent bit-word contract: low seven input bits and complemented MSB.
It is meaningful for arbitrary raw natural representatives and all metadata. -/
def word (v : TV) : TV :=
  ⟨outputTy, v.bits % 128 + 128 * (1 - highBit v)⟩

/-- Total resolved-model partition: absence propagates; widths below seven
fail the fixed low slice; every other typed input produces the specified word.
This is model behavior, not a claim about vendor acceptance of these types. -/
def sample : Option TV → Option TV
  | none => none
  | some v => if 7 ≤ v.ty.w then some (word v) else none

/-- Zero-based array input lookup. Missing ports and short streams mean none. -/
def inputAt (ins : Array (Array (Option TV))) (t : ℕ) : Option TV :=
  (ins[0]?.bind (·[t]?)).getD none

/-- The independent contract specifies every sample, including absence, and
the exact single-port shape for an arbitrary finite prefix 0..T. -/
def trace (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) :=
  #[(List.range (T + 1)).toArray.map fun t => sample (inputAt ins t)]

/-- Documented intended source usage, separately from the larger total TV
domain. Binary-point zero makes the input's integer interpretation explicit. -/
def Intended (v : TV) : Prop :=
  v.ty = { w := 8 } ∧ v.bits < 256

/-- Physical value represented by the fixed output format Q1.7. -/
def decode (v : TV) : ℚ := (v.val : ℚ) / 128

/-- Definitional reading of the independent specification at an absent sample. -/
theorem sample_none : sample none = none := rfl

/-- Definitional reading of the independent specification at a present sample:
the width guard is the only case split; no runner or primitive is mentioned. -/
theorem sample_some (v : TV) :
    sample (some v) = if 7 ≤ v.ty.w then some (word v) else none := rfl

end Casper.Blocks.Conv
