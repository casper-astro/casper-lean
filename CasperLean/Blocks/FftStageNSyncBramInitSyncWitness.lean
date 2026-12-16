/- Concrete raw packed-word witness in the formal generated-drawing model. -/
import CasperLean.Blocks.FftStageNSyncBramInitSyncUnified

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- An unbounded A word can change a false sync field to one in the model's
actual source packing. This is a model-domain witness, not a claim about the
values produced by the original numerical initialization toolchain. -/
theorem fsbTableRawSync_carry_witness (p : TwiddleP) (ha : p.async=false) (t : ℕ) :
    fsbTableRawSync p (fun _ => 2^(tgDataWidth p)) (fun _ => 0) (fun _ => false) t=1 := by
  have hp : 2^(tgDataWidth p) < 2^(1+tgDataWidth p) := by
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  simp [Nat.mod_eq_of_lt hp,fsbTableRawSync,fsbTableRawSide,fsbTableRawFrame,tgFrameBits,tgSideWidths,
    Casper.field,Casper.concat,twiddleStageTwoControl,ha]

end Casper.Blocks
