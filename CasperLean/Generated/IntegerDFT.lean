import CasperLean.Generated.FrameDFT
import Mathlib.Algebra.BigOperators.Field

namespace Casper.Generated
open Casper.FFT
open scoped BigOperators

abbrev IQ := ℤ × ℤ
def iq (a : IQ) : ℂ := ⟨a.1,a.2⟩
def l1 (a : IQ) : ℤ := |a.1|+|a.2|

/-- Signed numerical weights at scale 131072, completed by an exact half-turn. -/
def rootInt (k : ℕ) : IQ :=
  let v := sixteenComponents ⟨k%8,by omega⟩
  if k%16 < 8 then v else (-v.1,-v.2)

theorem rootInt_value (k : ℕ) : iq (rootInt k)/(131072:ℂ) = approxRoot16 k := by
  unfold rootInt approxRoot16 sixteenEmittedPhase
  split_ifs <;> apply Complex.ext <;>
    norm_num [iq,Complex.div_re,Complex.div_im, Complex.normSq_apply] <;> ring

def certWeights : Array IQ :=
  #[(131071,0),(121095,-50159),(92682,-92682),(50159,-121095),(0,-131071),(-50159,-121095),
    (-92682,-92682),(-121095,-50159),(-131071,0),(-121095,50159),(-92682,92682),
    (-50159,121095),(0,131071),(50159,121095),(92682,92682),(121095,50159)]

theorem rootInt_table (k : ℕ) : rootInt k = certWeights.getD (k%16) (0,0) := by
  unfold rootInt
  rw [sixteenComponents_table]
  have hm : k%8 = (k%16)%8 := by omega
  simp only [hm]
  have hj : k%16<16 := Nat.mod_lt _ (by decide)
  generalize k%16 = j at *
  interval_cases j <;> decide

def prodRe (a b : IQ) := a.1*b.1-a.2*b.2
def prodIm (a b : IQ) := a.1*b.2+a.2*b.1

def residualInt (N : ℕ) (x : ℕ → IQ) (w : ℕ → IQ) (y : IQ) : IQ :=
  (N*131072*y.1 - ∑ i ∈ Finset.range N, prodRe (x i) (w i),
   N*131072*y.2 - ∑ i ∈ Finset.range N, prodIm (x i) (w i))

private theorem l1_bound (a : IQ) : ‖iq a‖ ≤ (l1 a : ℝ) := by
  simpa [iq,l1] using Complex.norm_le_abs_re_add_abs_im (iq a)

private theorem scaled_residual (N : ℕ) (h : 0<N) (x w : ℕ → IQ) (y : IQ) :
    iq y - (∑ i ∈ Finset.range N, iq (x i)*(iq (w i)/131072))/(N:ℂ) =
      iq (residualInt N x w y)/((N:ℂ)*131072) := by
  have hn : (N:ℂ)≠0 := by exact_mod_cast (Nat.ne_of_gt h)
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div]
  field_simp [hn]
  apply Complex.ext <;> simp [iq,residualInt,prodRe,prodIm,Complex.mul_re,Complex.mul_im,
    Complex.sub_re,Complex.sub_im,Complex.re_sum,Complex.im_sum] <;> ring

/-- A sufficient test using only integers. Inputs and outputs are in integer LSB
units. R bounds input L1 magnitude and D bounds the integer Fourier residual. -/
theorem checked_frame_dft (R D : ℤ) (N step : ℕ) (domain : (N=8 ∧ step=2) ∨ (N=16 ∧ step=1))
    (x : ℕ → IQ) (y : IQ) (k : ℕ)
    (size : ∀ i<N, l1 (x i) ≤ R)
    (ok : l1 (residualInt N x (fun i => rootInt (step*(i*k))) y) ≤ D) :
    ‖iq y - dft N (if N=8 then biplexForwardRoot 3 else biplexForwardRoot 4)
        (fun i => iq (x i)) k/(N:ℂ)‖ ≤ (D:ℝ)/((N:ℝ)*131072) + (R:ℝ)*(2/131072) := by
  have hN : 0<N := by rcases domain with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  let w := fun i => rootInt (step*(i*k))
  have hroot (i : ℕ) : ‖iq (w i)/131072 -
      (if N=8 then biplexForwardRoot 3 else biplexForwardRoot 4)^(i*k)‖ ≤ (2/131072:ℝ) := by
    dsimp [w]
    rw [rootInt_value]
    rcases domain with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa [root8_via_sixteen,pow_mul] using approxRoot16_correct (2*(i*k))
    · simpa using approxRoot16_correct (i*k)
  have hr : ‖iq y-(∑ i ∈ Finset.range N, iq (x i)*(iq (w i)/131072))/(N:ℂ)‖ ≤ (D:ℝ)/((N:ℝ)*131072) := by
    rw [scaled_residual N hN, norm_div, norm_mul, Complex.norm_natCast]
    norm_num only [Complex.norm_ofNat]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (l1_bound _).trans
    exact_mod_cast ok
  exact frameDft_bound N hN _ (fun i => iq (x i)) (fun i => iq (w i)/131072)
    k (iq y) R (2/131072) _ (fun i h => (l1_bound _).trans (by exact_mod_cast size i h))
    (fun i _ => hroot i) hr

structure CatalogFrame where
  input : Array IQ
  output : Array IQ
  deriving Inhabited

def sumInt (x w : ℕ → IQ) : ℕ → IQ
  | 0 => (0,0)
  | i+1 => let z := sumInt x w i
           (z.1+prodRe (x i) (w i),z.2+prodIm (x i) (w i))

theorem sumInt_eq (x w : ℕ → IQ) (N : ℕ) : sumInt x w N =
    (∑ i ∈ Finset.range N, prodRe (x i) (w i), ∑ i ∈ Finset.range N, prodIm (x i) (w i)) := by
  induction N with
  | zero => simp [sumInt]
  | succ i ih => simp [sumInt, ih, Finset.sum_range_succ]

def fastResidual (N : ℕ) (x w : ℕ → IQ) (y : IQ) : IQ :=
  let z := sumInt x w N
  (N*131072*y.1-z.1,N*131072*y.2-z.2)

def CatalogFrame.check (r : CatalogFrame) (N step : ℕ) (R D : ℤ) : Bool :=
  let x := fun i => r.input.getD i (0,0)
  r.input.size == N && r.output.size == N &&
    (List.range N).all (fun i => decide (l1 (x i) ≤ R)) &&
    (List.range N).all (fun k => decide (l1 (fastResidual N x
      (fun i => certWeights.getD ((step*(i*k))%16) (0,0)) (r.output.getD k (0,0))) ≤ D))

theorem frame_certificate (r : CatalogFrame) (R D : ℤ) (N step : ℕ) (domain : (N=8 ∧ step=2) ∨ (N=16 ∧ step=1))
    (h : r.check N step R D = true) (k : Fin N) :
    ‖iq (r.output.getD k.val (0,0)) - dft N
      (if N=8 then biplexForwardRoot 3 else biplexForwardRoot 4)
      (fun i => iq (r.input.getD i (0,0))) k.val/(N:ℂ)‖ ≤ (D:ℝ)/((N:ℝ)*131072) + (R:ℝ)*(2/131072) := by
  simp only [CatalogFrame.check, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  apply checked_frame_dft R D N step domain _ _ _ h.1.2
  simpa only [fastResidual,residualInt,sumInt_eq,rootInt_table] using h.2 k.val k.isLt

def CatalogFrame.test (r : CatalogFrame) (N step : ℕ) : Bool :=
  r.check N step 4096 (4*(N:ℤ)*131072)

theorem catalog_correct (r : CatalogFrame) (N step : ℕ) (domain : (N=8 ∧ step=2) ∨ (N=16 ∧ step=1))
    (h : r.test N step = true) (k : Fin N) :
    ‖iq (r.output.getD k.val (0,0)) - dft N
      (if N=8 then biplexForwardRoot 3 else biplexForwardRoot 4)
      (fun i => iq (r.input.getD i (0,0))) k.val/(N:ℂ)‖ ≤ 5 := by
  apply (frame_certificate _ _ _ _ _ domain h k).trans
  rcases domain with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num

end Casper.Generated
