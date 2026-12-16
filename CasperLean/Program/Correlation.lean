import CasperLean.Program.Composition
namespace Casper.Program
open Casper.Generated
open scoped ComplexConjugate

def vis (a b : IQ) : IQ := (a.1*b.1+a.2*b.2,a.2*b.1-a.1*b.2)

theorem vis_orientation (a b : IQ) : iq (vis a b) = iq a * conj (iq b) := by
  apply Complex.ext <;> simp [vis,iq,Complex.mul_re,Complex.mul_im]; ring

theorem baseline_swap (a b : IQ) : vis b a = ((vis a b).1,-(vis a b).2) := by
  apply Prod.ext <;> simp [vis] <;> ring

/-- Any eight signed four-bit pairs, including -8: all local sums fit the
signed twelve-bit fields. Forwarded acc_in words have their own validity. -/
theorem cmac_sum_fits (a b : ℕ → IQ)
    (bounds : ∀ t<8, ∀ z ∈ [(a t).1,(a t).2,(b t).1,(b t).2], |z| ≤ 8)
    (imag : Bool) :
    |∑ t ∈ Finset.range 8, (if imag then (vis (a t) (b t)).2 else (vis (a t) (b t)).1)| ≤ 1024 := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _t ∈ Finset.range 8, (128:ℤ) := by
      apply Finset.sum_le_sum
      intro t ht
      have bound := bounds t (Finset.mem_range.mp ht)
      have ar := bound (a t).1 (by simp)
      have ai := bound (a t).2 (by simp)
      have br := bound (b t).1 (by simp)
      have bi := bound (b t).2 (by simp)
      have prod (x y : ℤ) (hx : |x|≤8) (hy : |y|≤8) : |x*y| ≤ 64 := by
        rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) (by decide)
      cases imag
      · simp only [vis,Bool.false_eq_true,↓reduceIte]
        have h := abs_add_le ((a t).1*(b t).1) ((a t).2*(b t).2)
        linarith [prod _ _ ar br,prod _ _ ai bi]
      · simp only [vis,↓reduceIte]
        have h := abs_sub ((a t).2*(b t).1) ((a t).1*(b t).2)
        linarith [prod _ _ ai br,prod _ _ ar bi]
    _ = _ := by decide
end Casper.Program
