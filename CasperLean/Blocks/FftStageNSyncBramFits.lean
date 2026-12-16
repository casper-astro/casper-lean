/- Fitted physical butterfly-input words for the real BRAM commutator. -/
import CasperLean.Blocks.FftStageNSyncBramData
import CasperLean.Blocks.FftStageNSyncDistFits

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- The second source RAM masks all raw input words to the packed width. -/
theorem fsbDataA_fit (p : FftStageNP) (x y : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ) :
    fsbDataA p x y rst t<2^(fsdPackedWidth p) := by
  unfold fsbDataA fsbRamDelay
  apply fsdDelayed_fit _ _ t t _ (by omega)
  intro s _
  exact Nat.mod_lt _ (pow_pos (by omega) _)

/-- The opposite mux path can bypass the RAM; its source A must therefore fit. -/
theorem fsbDataB_fit (p : FftStageNP) (x y : ℕ → ℕ) (rst : ℕ → Bool) (T t : ℕ)
    (ht : t≤T) (hx : ∀ s≤T, x s<2^(fsdPackedWidth p)) :
    fsbDataB p x y rst t<2^(fsdPackedWidth p) := by
  apply fsdDelayed_fit _ _ T t _ ht
  intro s hs
  apply fsdDelayed_fit _ _ T s _ hs
  intro u hu
  dsimp
  split
  · apply fsdDelayed_fit _ _ T u _ hu
    intro v _
    exact Nat.mod_lt _ (pow_pos (by omega) _)
  · exact fsdDelayed_fit _ _ T u x hu hx

/-- Both physical butterfly data inputs and their actual finite-prefix bounds. -/
theorem fsbButterflyInputs_data (p : FftStageNP) (word : ℕ) (h : FftStageNSyncBramDataDomain p word)
    (ins : Array FSBStream) (T : ℕ) (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=fsdPackedWidth p},x s⟩)
    (hy : ∀ s≤T, (ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=fsdPackedWidth p},y s⟩)
    (hr : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
    (hfit : ∀ s≤T, x s<2^(fsdPackedWidth p)) (t : ℕ) (ht : t≤T) :
    ((fsbButterflyInputs p ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},fsbDataA p x y rst t⟩ ∧
    ((fsbButterflyInputs p ins T)[1]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},fsbDataB p x y rst t⟩ ∧
    fsbDataA p x y rst t<2^(fsdPackedWidth p) ∧ fsbDataB p x y rst t<2^(fsdPackedWidth p) := by
  refine ⟨?_,?_,fsbDataA_fit p x y rst t,fsbDataB_fit p x y rst T t ht hfit⟩
  · simpa [fsbButterflyInputs] using fsbDelay1_value p word h ins T x y rst hx hy hr t ht
  · simpa [fsbButterflyInputs] using fsbDmux0_value p word h ins T x y rst hx hy hr t ht

end Casper.Blocks
