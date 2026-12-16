/- Worst-case amplification of explicit butterfly residuals. -/
import CasperLean.FFT.BiplexErrorPropagation

namespace Casper.FFT
open Casper.Blocks

/-- One layer can add two previous residual contributions and its own error. -/
def biplexResidualBudget (ε : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => 2*biplexResidualBudget ε k+ε (k+1)

/-- A stage-k residual is weighted by 2^(N-k) at the final stage. -/
theorem biplexResidualBudget_closed (ε : ℕ → ℝ) (N : ℕ) :
    biplexResidualBudget ε N =
      ∑ k ∈ Finset.range N, (2:ℝ)^(N-(k+1))*ε (k+1) := by
  induction N with
  | zero => simp [biplexResidualBudget]
  | succ N ih =>
    rw [biplexResidualBudget,ih,Finset.sum_range_succ]
    try simp only [Nat.sub_self,pow_zero,one_mul]
    have hsum : 2*(∑ k ∈ Finset.range N, (2:ℝ)^(N-(k+1))*ε (k+1)) =
        ∑ k ∈ Finset.range N, (2:ℝ)^((N+1)-(k+1))*ε (k+1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k<N := Finset.mem_range.mp hk
      have he : (N+1)-(k+1)=(N-(k+1))+1 := by omega
      rw [he,pow_succ]
      ring
    rw [hsum]

variable {R : Type*} [NormedCommRing R] [NormOneClass R]

/-- If the reference twiddle has norm at most one, a per-stage local residual
bound propagates through the real source commutator without amplification at
an individual multiplication. No hypothesis says the residual is zero. -/
theorem biplexResidualTrace_norm (s : ℕ) (ω : R) (residual : ℕ → ℕ → ℕ → R)
    (ε : ℕ → ℝ) (hω : ‖ω‖≤1) (D time port : ℕ) (hp : port<2)
    (hres : ∀ k, 1 ≤ k → k ≤ s → ∀ t r, r < 2 → ‖residual k t r‖ ≤ ε k) :
    ‖biplexResidualTrace s D ω residual time port‖≤biplexResidualBudget ε s := by
  induction s generalizing D time port with
  | zero => simp [biplexResidualTrace,biplexResidualBudget]
  | succ s ih =>
    let a := biplexSwap D time 0
    let b := biplexSwap D time 1
    let A := biplexResidualTrace s (2*D) ω residual a.1 a.2
    let B := biplexResidualTrace s (2*D) ω residual b.1 b.2
    let W := ω^(D*reverseBits s (time/D%2^s))
    have ha : a.2<2 := by dsimp [a,biplexSwap]; exact Nat.mod_lt _ (by omega)
    have hb : b.2<2 := by dsimp [b,biplexSwap]; exact Nat.mod_lt _ (by omega)
    have hres' : ∀ k, 1 ≤ k → k ≤ s → ∀ t r, r < 2 → ‖residual k t r‖ ≤ ε k := by
      intro k hk hk' t r hr
      exact hres k hk (by omega) t r hr
    have hA : ‖A‖≤biplexResidualBudget ε s := ih (2*D) a.1 a.2 ha hres'
    have hB : ‖B‖≤biplexResidualBudget ε s := ih (2*D) b.1 b.2 hb hres'
    have hW : ‖W‖≤1 := by
      calc
        ‖W‖ ≤ ‖ω‖^(D*reverseBits s (time/D%2^s)) := by exact norm_pow_le ω _
        _ ≤ 1 := pow_le_one₀ (norm_nonneg ω) hω
    have hmul : ‖W*B‖≤biplexResidualBudget ε s := by
      calc
        ‖W*B‖ ≤ ‖W‖*‖B‖ := norm_mul_le _ _
        _ ≤ 1*biplexResidualBudget ε s :=
          mul_le_mul hW hB (norm_nonneg _) (by norm_num)
        _ = _ := by simp
    have hlocal := hres (s+1) (by omega) (by omega) time port hp
    change ‖(if port=0 then A+W*B else A-W*B)+residual (s+1) time port‖ ≤
      2*biplexResidualBudget ε s+ε (s+1)
    calc
      _ ≤ ‖if port=0 then A+W*B else A-W*B‖ + ‖residual (s+1) time port‖ := norm_add_le _ _
      _ ≤ (‖A‖+‖W*B‖)+ε (s+1) := by
        gcongr
        split_ifs
        · exact norm_add_le _ _
        · exact norm_sub_le _ _
      _ ≤ _ := by linarith

/-- A uniform per-stage bound E gives (2^s−1)E at the output. -/
theorem biplexResidualBudget_uniform (ε : ℕ → ℝ) (s : ℕ) (E : ℝ)
    (hε : ∀ k, 1 ≤ k → k ≤ s → ε k ≤ E) :
    biplexResidualBudget ε s≤((2:ℝ)^s-1)*E := by
  induction s with
  | zero => simp [biplexResidualBudget]
  | succ s ih =>
    have hprev : biplexResidualBudget ε s≤((2:ℝ)^s-1)*E :=
      ih (fun k hk hks => hε k hk (by omega))
    have hlast := hε (s+1) (by omega) (by omega)
    calc
      biplexResidualBudget ε (s+1) = 2*biplexResidualBudget ε s+ε (s+1) := rfl
      _ ≤ 2*(((2:ℝ)^s-1)*E)+E := by linarith
      _ = ((2:ℝ)^(s+1)-1)*E := by rw [pow_succ]; ring

/-- Ideal DFT error is bounded by the propagated local residual budget. -/
theorem biplexObserved_dft_error_norm (s : ℕ) (ω : R) (observed : ℕ → ℕ → ℕ → R)
    (frame pol time port : ℕ) (hω : HalfNeg (s+1) ω) (hωnorm : ‖ω‖≤1)
    (hl : pol<2) (ht : time<2^s) (hp : port<2) (ε : ℕ → ℝ)
    (hres : ∀ k, 1 ≤ k → k ≤ s+1 → ∀ t r, r < 2 →
      ‖biplexObservedResidual (s+1) ω observed k t r‖≤ε k) :
    ‖observed (s+1) (2^(s+1)*frame+2^s*pol+time) port -
      dft (2^(s+1)) ω (fun n => observed 0 (2^(s+1)*frame+n) pol)
        (biplexOutputBin s time port)‖≤biplexResidualBudget ε (s+1) := by
  rw [biplexObserved_dft_error s ω observed frame pol time port hω hl ht hp]
  simpa using biplexResidualTrace_norm (s+1) ω
    (biplexObservedResidual (s+1) ω observed) ε hωnorm 1
    (2^(s+1)*frame+2^s*pol+time) port hp hres

/-- A uniform local error bound yields the explicit worst-case factor 2^N−1. -/
theorem biplexObserved_dft_error_uniform (s : ℕ) (ω : R) (observed : ℕ → ℕ → ℕ → R)
    (frame pol time port : ℕ) (hω : HalfNeg (s+1) ω) (hωnorm : ‖ω‖≤1)
    (hl : pol<2) (ht : time<2^s) (hp : port<2) (E : ℝ)
    (hres : ∀ k, 1 ≤ k → k ≤ s+1 → ∀ t r, r < 2 →
      ‖biplexObservedResidual (s+1) ω observed k t r‖≤E) :
    ‖observed (s+1) (2^(s+1)*frame+2^s*pol+time) port -
      dft (2^(s+1)) ω (fun n => observed 0 (2^(s+1)*frame+n) pol)
        (biplexOutputBin s time port)‖≤((2:ℝ)^(s+1)-1)*E := by
  exact le_trans (biplexObserved_dft_error_norm s ω observed frame pol time port
    hω hωnorm hl ht hp (fun _ => E) hres)
    (biplexResidualBudget_uniform (fun _ => E) (s+1) E (by simp))

/-- Natural-order bins retain the same explicit local-residual bound. -/
theorem biplexObserved_dft_natural_error_norm (s : ℕ) (ω : R) (observed : ℕ → ℕ → ℕ → R)
    (frame pol bin : ℕ) (hω : HalfNeg (s+1) ω) (hωnorm : ‖ω‖≤1)
    (hl : pol<2) (hb : bin<2^(s+1)) (ε : ℕ → ℝ)
    (hres : ∀ k, 1 ≤ k → k ≤ s+1 → ∀ t r, r < 2 →
      ‖biplexObservedResidual (s+1) ω observed k t r‖≤ε k) :
    ‖observed (s+1) (2^(s+1)*frame+2^s*pol+reverseBits s (bin%2^s)) (bin/2^s) -
      dft (2^(s+1)) ω (fun n => observed 0 (2^(s+1)*frame+n) pol) bin‖≤
        biplexResidualBudget ε (s+1) := by
  have hp : bin/2^s<2 := Nat.div_lt_of_lt_mul (by simpa [pow_succ] using hb)
  rw [biplexObserved_dft_natural_error s ω observed frame pol bin hω hl hb]
  simpa using biplexResidualTrace_norm (s+1) ω
    (biplexObservedResidual (s+1) ω observed) ε hωnorm 1
    (2^(s+1)*frame+2^s*pol+reverseBits s (bin%2^s)) (bin/2^s) hp hres

end Casper.FFT
