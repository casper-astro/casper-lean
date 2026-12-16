import CasperLean.Generated.SixteenTwiddle

namespace Casper.Generated
open Casper.FFT

/-- Complete a forward root table from the eight certified phases by a half-turn. -/
noncomputable def approxRoot16 (k : ℕ) : ℂ :=
  let pos : Fin 8 := ⟨k % 8, Nat.mod_lt _ (by decide)⟩
  if k % 16 < 8 then sixteenEmittedPhase pos else -sixteenEmittedPhase pos

private theorem root16_phase (a : Fin 8) : biplexForwardRoot 4 ^ a.val =
    (⟨Real.cos (a.val*Real.pi/8), -Real.sin (a.val*Real.pi/8)⟩ : ℂ) := by
  unfold biplexForwardRoot
  rw [← Complex.exp_nat_mul]
  have h : (a.val : ℂ) * (((-(2:ℝ)*Real.pi/(2:ℝ)^4 : ℝ) : ℂ)*Complex.I) =
      ((-(a.val*Real.pi/8) : ℝ) : ℂ)*Complex.I := by push_cast; ring
  rw [h, Complex.exp_mul_I]
  apply Complex.ext
  · simp only [Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.cos_ofReal_re,
      Complex.sin_ofReal_re,Complex.sin_ofReal_im,mul_zero,zero_mul,sub_zero,add_zero,Real.cos_neg]
  · simp only [Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.cos_ofReal_im,
      Complex.sin_ofReal_re,Complex.sin_ofReal_im,mul_one,mul_zero,zero_add,add_zero,Real.sin_neg]

theorem approxRoot16_correct (k : ℕ) :
    ‖approxRoot16 k - biplexForwardRoot 4 ^ k‖ ≤ (2/131072:ℝ) := by
  have h16 : biplexForwardRoot 4 ^ 16 = 1 := (biplexForwardRoot_primitive 4).pow_eq_one
  have h8 : biplexForwardRoot 4 ^ 8 = -1 :=
    (biplexForwardRoot_halfNeg 4).resolve_left (by decide)
  have per : biplexForwardRoot 4 ^ k = biplexForwardRoot 4 ^ (k%16) := by
    conv_lhs => rw [← Nat.mod_add_div k 16, pow_add, pow_mul, h16, one_pow, mul_one]
  let a : Fin 8 := ⟨k%8,by omega⟩
  have hb := sixteen_phase_error a
  rw [← root16_phase a] at hb
  rw [per]
  unfold approxRoot16
  split_ifs with h
  · simpa [a,show k%16=k%8 by omega] using hb
  · rw [show k%16=k%8+8 by omega, pow_add, h8]
    rw [mul_neg_one, neg_sub_neg, norm_sub_rev]
    exact hb

theorem root8_via_sixteen : biplexForwardRoot 3 = biplexForwardRoot 4 ^ 2 := by
  unfold biplexForwardRoot
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- In integer-LSB units, use a numerical enclosure of the Fourier weights.
This certificate applies to arbitrary frames and arbitrary candidate outputs. -/
theorem frameDft_bound (N : ℕ) (hN : 0<N) (root : ℂ) (x : ℕ → ℂ)
    (w : ℕ → ℂ) (k : ℕ) (y : ℂ) (R E D : ℝ)
    (hx : ∀ i < N, ‖x i‖ ≤ R)
    (hw : ∀ i < N, ‖w i - root^(i*k)‖ ≤ E)
    (residual : ‖y - (∑ i ∈ Finset.range N, x i*w i)/(N:ℂ)‖ ≤ D) :
    ‖y - dft N root x k/(N:ℂ)‖ ≤ D+R*E := by
  let z := (∑ i ∈ Finset.range N, x i*w i)/(N:ℂ)
  calc
    _ ≤ ‖y-z‖ + ‖z-dft N root x k/(N:ℂ)‖ := by simpa only [dist_eq_norm] using dist_triangle y z (dft N root x k/(N:ℂ))
    _ ≤ D + R*E := by
      apply add_le_add residual
      dsimp [z, dft]
      rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast]
      apply (div_le_iff₀ (show 0<(N:ℝ) by exact_mod_cast hN)).2
      calc
        _ ≤ ∑ i ∈ Finset.range N, ‖x i*w i-x i*root^(i*k)‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ Finset.range N, R*E := by
          apply Finset.sum_le_sum
          intro i hi
          rw [← mul_sub, norm_mul]
          exact mul_le_mul (hx _ (Finset.mem_range.mp hi)) (hw _ (Finset.mem_range.mp hi))
            (norm_nonneg _) ((norm_nonneg _).trans (hx _ (Finset.mem_range.mp hi)))
        _ = _ := by simp [mul_comm]
end Casper.Generated
