/- Timing algebra for the exact primitive stage values of synchronous cmult. -/
import CasperLean.Blocks.CmultTimedArithmetic

namespace Casper.Blocks
open Casper.HW

/-- A fixed-type operation preserving four zero inputs commutes with shared delay. -/
theorem cmult_delay_four (ty : Ty) (f : ℕ → ℕ → ℕ → ℕ → TV)
    (hTy : ∀ a b c d, (f a b c d).ty = ty) (hzero : f 0 0 0 0 = ⟨ty,0⟩)
    (J L : ℕ) (ar ai br bi : ℕ → ℕ) (t : ℕ) :
    (⟨ty,delayed L 0 (fun s =>
      (f (delayed J 0 ar s) (delayed J 0 ai s) (delayed J 0 br s) (delayed J 0 bi s)).bits) t⟩ : TV) =
      f (delayed (J+L) 0 ar t) (delayed (J+L) 0 ai t)
        (delayed (J+L) 0 br t) (delayed (J+L) 0 bi t) := by
  have hsingle (x₁ x₂ x₃ x₄ : ℕ → ℕ) :
      (⟨ty,delayed L 0 (fun s => (f (x₁ s) (x₂ s) (x₃ s) (x₄ s)).bits) t⟩ : TV) =
      f (delayed L 0 x₁ t) (delayed L 0 x₂ t) (delayed L 0 x₃ t) (delayed L 0 x₄ t) := by
    by_cases ht : L ≤ t
    · simp only [delayed,ht,↓reduceIte]
      rw [← hTy]
    · simp [delayed,ht,hzero]
  rw [hsingle, delayed_delayed, delayed_delayed, delayed_delayed, delayed_delayed, Nat.add_comm L J]

/-- Delaying a fitted raw component with zero startup preserves its finite-prefix bound. -/
theorem cmult_delayed_fit (w L T : ℕ) (x : ℕ → ℕ)
    (hx : ∀ s ≤ T, x s < 2^w) (t : ℕ) (ht : t ≤ T) : delayed L 0 x t < 2^w := by
  by_cases hL : L ≤ t
  · simpa [delayed,hL] using hx (t-L) (by omega)
  · simp [delayed,hL]

end Casper.Blocks
