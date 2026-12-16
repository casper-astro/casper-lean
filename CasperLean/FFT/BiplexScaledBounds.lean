/- Residual bounds that retain stage attenuation/amplification. -/
import CasperLean.FFT.BiplexScaledError

namespace Casper.FFT
open Casper.Blocks

/-- Stage k multiplies inherited residuals by at most two gain bounds, then
adds its own local residual. -/
def biplexScaledBudget (γ ε : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => 2*γ (k+1)*biplexScaledBudget γ ε k+ε (k+1)

variable {R : Type*} [NormedCommRing R] [NormOneClass R]

/-- An output's finite source cone bounds the actual scaled residual trace. -/
theorem biplexScaledResidualTrace_norm_cone (s : ℕ) (ω : R) (gain : ℕ → R)
    (residual : ℕ → ℕ → ℕ → R) (γ ε : ℕ → ℝ) (hω : ‖ω‖≤1)
    (D time port : ℕ)
    (hgain : ∀ k, 1 ≤ k → k ≤ s → ‖gain k‖≤γ k)
    (hres : ∀ k t r, (k,t,r)∈biplexResidualCone s D time port → ‖residual k t r‖≤ε k) :
    ‖biplexScaledResidualTrace s D ω gain residual time port‖≤biplexScaledBudget γ ε s := by
  induction s generalizing D time port with
  | zero => simp [biplexScaledResidualTrace,biplexScaledBudget]
  | succ s ih =>
    let a := biplexSwap D time 0
    let b := biplexSwap D time 1
    let A := biplexScaledResidualTrace s (2*D) ω gain residual a.1 a.2
    let B := biplexScaledResidualTrace s (2*D) ω gain residual b.1 b.2
    let W := ω^(D*reverseBits s (time/D%2^s))
    have hg' : ∀ k, 1 ≤ k → k ≤ s → ‖gain k‖≤γ k := by
      intro k hk hk'
      exact hgain k hk (by omega)
    have hleft : ∀ k t r, (k,t,r)∈biplexResidualCone s (2*D) a.1 a.2 → ‖residual k t r‖≤ε k := by
      intro k t r hm
      apply hres
      change (k,t,r) ∈ {(s+1,time,port)} ∪ biplexResidualCone s (2*D) a.1 a.2 ∪
        biplexResidualCone s (2*D) b.1 b.2
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hm)
    have hright : ∀ k t r, (k,t,r)∈biplexResidualCone s (2*D) b.1 b.2 → ‖residual k t r‖≤ε k := by
      intro k t r hm
      apply hres
      change (k,t,r) ∈ {(s+1,time,port)} ∪ biplexResidualCone s (2*D) a.1 a.2 ∪
        biplexResidualCone s (2*D) b.1 b.2
      exact Finset.mem_union_right _ hm
    have hA : ‖A‖≤biplexScaledBudget γ ε s := ih (2*D) a.1 a.2 hg' hleft
    have hB : ‖B‖≤biplexScaledBudget γ ε s := ih (2*D) b.1 b.2 hg' hright
    have hW : ‖W‖≤1 := by
      calc
        ‖W‖ ≤ ‖ω‖^(D*reverseBits s (time/D%2^s)) := by exact norm_pow_le ω _
        _ ≤ 1 := pow_le_one₀ (norm_nonneg ω) hω
    have hmul : ‖W*B‖≤biplexScaledBudget γ ε s := by
      calc
        ‖W*B‖ ≤ ‖W‖*‖B‖ := norm_mul_le _ _
        _ ≤ 1*biplexScaledBudget γ ε s := mul_le_mul hW hB (norm_nonneg _) (by norm_num)
        _ = _ := by simp
    let inner : R := if port=0 then A+W*B else A-W*B
    have hinner : ‖inner‖≤2*biplexScaledBudget γ ε s := by
      have hh : ‖inner‖≤‖A‖+‖W*B‖ := by
        dsimp [inner]
        split_ifs
        · exact norm_add_le _ _
        · exact norm_sub_le _ _
      linarith
    have hg := hgain (s+1) (by omega) (by omega)
    have hg0 : 0≤γ (s+1) := le_trans (norm_nonneg _) hg
    have hscaled : ‖gain (s+1)*inner‖≤γ (s+1)*(2*biplexScaledBudget γ ε s) := by
      calc
        _ ≤ ‖gain (s+1)‖*‖inner‖ := norm_mul_le _ _
        _ ≤ γ (s+1)*(2*biplexScaledBudget γ ε s) := mul_le_mul hg hinner (norm_nonneg _) hg0
    have hlocal := hres (s+1) time port (by simp [biplexResidualCone])
    change ‖gain (s+1)*inner+residual (s+1) time port‖ ≤
      2*γ (s+1)*biplexScaledBudget γ ε s+ε (s+1)
    calc
      _ ≤ ‖gain (s+1)*inner‖ + ‖residual (s+1) time port‖ := norm_add_le _ _
      _ ≤ γ (s+1)*(2*biplexScaledBudget γ ε s)+ε (s+1) := add_le_add hscaled hlocal
      _ = _ := by ring

/-- Actual source-order output differs from the reference scaled DFT by no
more than the gain-weighted finite-cone residual budget. -/
theorem biplexScaledObserved_dft_error_cone_norm (s : ℕ) (ω : R) (gain : ℕ → R)
    (observed : ℕ → ℕ → ℕ → R) (frame pol time port : ℕ)
    (hω : HalfNeg (s+1) ω) (hωnorm : ‖ω‖≤1) (hl : pol<2) (ht : time<2^s) (hp : port<2)
    (γ ε : ℕ → ℝ) (hgain : ∀ k, 1 ≤ k → k ≤ s+1 → ‖gain k‖≤γ k)
    (hres : ∀ k t r, (k,t,r)∈biplexResidualCone (s+1) 1
        (2^(s+1)*frame+2^s*pol+time) port →
      ‖biplexScaledObservedResidual (s+1) ω gain observed k t r‖≤ε k) :
    ‖observed (s+1) (2^(s+1)*frame+2^s*pol+time) port -
      biplexGainProduct gain (s+1)*
        dft (2^(s+1)) ω (fun n => observed 0 (2^(s+1)*frame+n) pol)
          (biplexOutputBin s time port)‖≤biplexScaledBudget γ ε (s+1) := by
  rw [biplexScaledObserved_dft_error s ω gain observed frame pol time port hω hl ht hp]
  simpa using biplexScaledResidualTrace_norm_cone (s+1) ω gain
    (biplexScaledObservedResidual (s+1) ω gain observed) γ ε hωnorm 1
    (2^(s+1)*frame+2^s*pol+time) port hgain hres

end Casper.FFT
