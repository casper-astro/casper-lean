/- Address bounds and free-running consequences for table coefficient lookup. -/
import CasperLean.Blocks.CoeffGenTableAddress

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Every actual table address fits its table_bits-wide unsigned type. -/
theorem cgtAddressIndex_lt (c : CGTableContext) (rst en : ℕ → Bool) (t : ℕ) :
    cgtAddressIndex c rst en t < 2^c.plan.tableBits := by
  unfold cgtAddressIndex
  split
  · simpa [cgBitRev_eq_reverseBits] using reverseBits_lt c.plan.tableBits (cgtTableIndex c rst en t)
  · exact Nat.mod_lt _ (by positivity)

/-- The free-running address is the source's optional bit reversal of the held phase index. -/
theorem cgtAddressIndex_free (c : CGTableContext) (t : ℕ) :
    cgtAddressIndex c (fun _ => false) (fun _ => true) t =
      if c.plan.inorder then
        (cgBitRev c.plan.tableBits ((t / 2^c.p.stepPeriod % 2^c.plan.tableBits : ℕ) : ℤ)).toNat
      else t / 2^c.p.stepPeriod % 2^c.plan.tableBits := by
  simp [cgtAddressIndex,cgtTableIndex_free]

end Casper.Blocks
