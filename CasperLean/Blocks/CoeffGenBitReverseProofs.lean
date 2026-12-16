/- Actual bit_reverse child used by in-order coeff_gen tables. -/
import CasperLean.Blocks.BitReverseRunProofs
import CasperLean.Blocks.CoeffGen

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- The source table-index bit reversal is the same finite fold as the proved
bit_reverse result, including integer inputs represented by `Int.toNat`. -/
theorem cgBitRev_eq_reverseBits (n : ℕ) (k : ℤ) :
    cgBitRev n k = (reverseBits n k.toNat : ℤ) := by
  simp [cgBitRev,reverseBits,Nat.mul_comm]

/-- The actual child output at a present fitted unsigned slice, including the
source's width-one bypass. -/
theorem coeffGen_bitReverse_sem_value (n : ℕ) (hn : 0<n) (fuel T t : ℕ)
    (ins : Array BRStream) (x : ℕ) (ht : t≤T) (hfit : x<2^n)
    (hx : (ins[0]?.bind (·[t]?)).getD none = some ⟨{w:=n},x⟩) :
    ((Netlist.sem fuel (bitReverse (n : ℤ)) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=n},(cgBitRev n (x : ℤ)).toNat⟩ := by
  simpa [cgBitRev_eq_reverseBits] using bitReverse_sem_unsigned n hn fuel T t ins x ht hfit hx

end Casper.Blocks
