/- Physical stage-two BRAM commutator inputs, with no raw-word fit assumption. -/
import CasperLean.Blocks.FftStageNSyncBramTwoDomain
import CasperLean.Blocks.FftStageNSyncBramPassInputs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Stage two requires the same present packed words and Boolean reset as the
pass-through path; its own lane splitters accept unrestricted raw values. -/
abbrev FftStageNSyncBramTwoPrefix (p : FftStageNP) (ins : Array FSBStream) (T : ℕ)
    (x y : ℕ → ℕ) (rst : ℕ → Bool) := FftStageNSyncBramPassPrefix p ins T x y rst

/-- Exact values at the real nested stage-two butterfly ports, after the two
RAMs, commutating muxes, source registers, and cyclic sync-delay child. -/
theorem fsbTwo_input_values (p : FftStageNP) (word : ℕ) (d : FftStageNSyncBramTwoDomain p word)
    (ins : Array FSBStream) (T : ℕ) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftStageNSyncBramTwoPrefix p ins T x y rst) (t : ℕ) (ht : t≤T) :
    ((fsbButterflyInputs p ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},fsbDataA p x y rst t⟩ ∧
    ((fsbButterflyInputs p ins T)[1]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},fsbDataB p x y rst t⟩ ∧
    ((fsbButterflyInputs p ins T)[2]?.bind (·[t]?)).getD none=some (syncTV (fsbSync p rst t)) := by
  refine ⟨?_,?_,fsbButterflyInputs_sync p ins T rst H.resetPresent t ht⟩
  · simpa [fsbButterflyInputs] using fsbDelay1_value p word d.data ins T x y rst
      H.aPresent H.bPresent H.resetPresent t ht
  · simpa [fsbButterflyInputs] using fsbDmux0_value p word d.data ins T x y rst
      H.aPresent H.bPresent H.resetPresent t ht

end Casper.Blocks
