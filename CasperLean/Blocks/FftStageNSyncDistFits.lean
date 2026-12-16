/- Finite-prefix packed bounds of the actual distributed commutator. -/
import CasperLean.Blocks.FftStageNSyncDistData
import CasperLean.Blocks.FftStageNSyncDistControls

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- A registered word remains fitted under finite-prefix input bounds. -/
theorem fsdDelayed_fit (L w T t : ℕ) (x : ℕ → ℕ) (ht : t ≤ T)
    (hx : ∀ s ≤ T, x s<2^w) : delayed L 0 x t<2^w := by
  by_cases h : L ≤ t
  · simpa [delayed,h] using hx (t-L) (by omega)
  · simp [delayed,h]

/-- The second actual bus_delay masks A regardless of its source raw words. -/
theorem fsdDataA_fit (p : FftStageNP) (x y : ℕ → ℕ) (rst : ℕ → Bool) (t : ℕ) :
    fsdDataA p x y rst t<2^(fsdPackedWidth p) := by
  apply fsdDelayed_fit _ _ t t _ (by omega)
  intro s _
  exact Nat.mod_lt _ (pow_pos (by omega) _)

/-- B can bypass masking through the A side of the mux; its prefix therefore
retains a fitted-A premise. The delayed B side is masked by the first child. -/
theorem fsdDataB_fit (p : FftStageNP) (x y : ℕ → ℕ) (rst : ℕ → Bool) (T t : ℕ)
    (ht : t ≤ T) (hx : ∀ s ≤ T, x s<2^(fsdPackedWidth p)) :
    fsdDataB p x y rst t<2^(fsdPackedWidth p) := by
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

/-- The four real child inputs: present fitted data after all source commutator
registers, with no ideal-permutation or universal pulse-delay assumption. -/
theorem fsdButterflyInputs_data (p : FftStageNP) (ha : p.async=false)
    (hn : 0<p.nInputs) (hw : 0<p.inputBitWidth) (ins : Array FSDStream) (T : ℕ)
    (x y : ℕ → ℕ) (rst : ℕ → Bool)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none=some ⟨{w:=fsdPackedWidth p},x s⟩)
    (hy : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none=some ⟨{w:=fsdPackedWidth p},y s⟩)
    (hr : ∀ s ≤ T, (ins[3]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
    (hfit : ∀ s ≤ T, x s<2^(fsdPackedWidth p)) (t : ℕ) (ht : t ≤ T) :
    ((fsdButterflyInputs p ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},fsdDataA p x y rst t⟩ ∧
    ((fsdButterflyInputs p ins T)[1]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth p},fsdDataB p x y rst t⟩ ∧
    fsdDataA p x y rst t<2^(fsdPackedWidth p) ∧ fsdDataB p x y rst t<2^(fsdPackedWidth p) := by
  refine ⟨?_,?_,fsdDataA_fit p x y rst t,fsdDataB_fit p x y rst T t ht hfit⟩
  · simpa [fsdButterflyInputs] using fsdDelay1_value p ha hn hw ins T x y rst hx hy hr t ht
  · simpa [fsdButterflyInputs] using fsdDmux0_value p ha hn hw ins T x y rst hx hy hr t ht

end Casper.Blocks
