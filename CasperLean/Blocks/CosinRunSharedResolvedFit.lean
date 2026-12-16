/- Range of a resolved cosine output when its declared raw image fits storage. -/
import CasperLean.Blocks.CosinRunSharedResolvedTiming

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

theorem cosinRunSharedResolvedData_fitted (p : CosinP) (words : Array ℕ)
    (hwords : ∀ a, cosinRunSharedResolvedWord words a < 2^p.nBits)
    (q : Bool) (theta : ℕ → ℕ) (t : ℕ) :
    cosinRunSharedResolvedData p words q theta t < 2^p.nBits := by
  unfold cosinRunSharedResolvedData delayed
  split_ifs
  · unfold cosinRunInvertSelected
    split_ifs
    · unfold cosinRunSharedResolvedWordTrace delayed
      split_ifs
      · exact hwords _
      · positivity
    · exact negateValue_bits_lt _ _ _ _
  · positivity

end Casper.Blocks
