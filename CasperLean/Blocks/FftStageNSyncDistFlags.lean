/- The original registered, word-wise stage flag accumulation. -/
import CasperLean.Blocks.FftStageNSyncDistTableInputs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Literal bitwise OR used by the original Logical primitive, over its declared
packed width; this is a bus of flags rather than one Boolean reduction. -/
def fsdFlagOr (w x y : ℕ) : ℕ :=
  (List.range w).foldl (fun a i => a + if x/2^i%2=1 ∨ y/2^i%2=1 then 2^i else 0) 0

theorem fsdFlagOr_eval (w x y L : ℕ) :
    Prim.evalComb (.logical .or 2 L) [⟨{w:=w},x⟩,⟨{w:=w},y⟩]=some ⟨{w:=w},fsdFlagOr w x y⟩ := by
  simp [Prim.evalComb,fsdFlagOr]

/-- Actual current-input gated register after the bitwise flag merge. -/
theorem fsdLogical_value (p : FftStageNP) (ins : Array FSDStream) (T : ℕ) (flags incoming : ℕ → ℕ)
    (hf : ∀ s ≤ T, ((fsdButterfly (fftStageNSyncDistResolved p) ins T)[2]?.bind (·[s]?)).getD none=
      some ⟨{w:=p.nInputs},flags s⟩)
    (hi : ∀ s ≤ T, (ins[2]?.bind (·[s]?)).getD none=some ⟨{w:=p.nInputs},incoming s⟩)
    (t : ℕ) (ht : t ≤ T) :
    ((fsdLogical (fftStageNSyncDistResolved p) ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=p.nInputs},delayed 1 0 (fun s => fsdFlagOr p.nInputs (flags s) (incoming s)) t⟩ := by
  unfold fsdLogical fsdStep
  simp only [fsdPrim,fftStageNSyncDistResolved]
  apply run_comb_delayed ins T (.logical .or 2 1) _ rfl rfl (by intro n h; cases h)
    (fun s => [⟨{w:=p.nInputs},flags s⟩,⟨{w:=p.nInputs},incoming s⟩]) {w:=p.nInputs} _
  · intro s hs
    have hfs := hf s hs
    unfold fftStageNSyncDistResolved at hfs
    simp [fsdAt_sample,hfs,fsdInput_sample _ _ _ _ hs,hi s hs]
  · intro s _
    exact fsdFlagOr_eval _ _ _ _
  · exact ht

end Casper.Blocks
