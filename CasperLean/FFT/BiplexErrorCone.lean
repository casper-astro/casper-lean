/- Finite dependency cone for one source FFT output's residual bound. -/
import CasperLean.FFT.BiplexErrorBounds

namespace Casper.FFT
open Casper.Blocks

/-- Exactly the stage/time/port residual sites that can affect one output
through the source's two-predecessor commutator topology. -/
def biplexResidualCone : ℕ → ℕ → ℕ → ℕ → Finset (ℕ × ℕ × ℕ)
  | 0, _, _, _ => ∅
  | s+1, D, time, port =>
    let a := biplexSwap D time 0
    let b := biplexSwap D time 1
    {(s+1,time,port)} ∪ biplexResidualCone s (2*D) a.1 a.2 ∪
      biplexResidualCone s (2*D) b.1 b.2

/-- Every site of a physical output's cone belongs to a real stage and lane. -/
theorem biplexResidualCone_bounds (s D time port k t r : ℕ) (hp : port<2)
    (hm : (k,t,r)∈biplexResidualCone s D time port) :
    1 ≤ k ∧ k ≤ s ∧ r<2 := by
  induction s generalizing D time port with
  | zero => simp [biplexResidualCone] at hm
  | succ s ih =>
    simp only [biplexResidualCone,Finset.mem_union,Finset.mem_singleton,Prod.mk.injEq] at hm
    rcases hm with (⟨rfl,rfl,rfl⟩ | ha) | hb
    · omega
    · have hr : (biplexSwap D time 0).2<2 := by
        simp only [biplexSwap]
        exact Nat.mod_lt _ (by omega)
      have h := ih (2*D) _ _ hr ha
      omega
    · have hr : (biplexSwap D time 1).2<2 := by
        simp only [biplexSwap]
        exact Nat.mod_lt _ (by omega)
      have h := ih (2*D) _ _ hr hb
      omega

/-- At most 2^s−1 local sites need checking for one output. -/
theorem biplexResidualCone_card (s D time port : ℕ) :
    (biplexResidualCone s D time port).card≤2^s-1 := by
  induction s generalizing D time port with
  | zero => simp [biplexResidualCone]
  | succ s ih =>
    let a := biplexSwap D time 0
    let b := biplexSwap D time 1
    have ha := ih (2*D) a.1 a.2
    have hb := ih (2*D) b.1 b.2
    change ({(s+1,time,port)} ∪ biplexResidualCone s (2*D) a.1 a.2 ∪
      biplexResidualCone s (2*D) b.1 b.2).card≤2^(s+1)-1
    have h1 := Finset.card_union_le ({(s+1,time,port)} : Finset (ℕ × ℕ × ℕ))
      (biplexResidualCone s (2*D) a.1 a.2)
    have h2 := Finset.card_union_le
      ({(s+1,time,port)} ∪ biplexResidualCone s (2*D) a.1 a.2)
      (biplexResidualCone s (2*D) b.1 b.2)
    have hp : 0<2^s := by positivity
    simp only [Finset.card_singleton] at h1
    rw [pow_succ]
    omega

variable {R : Type*} [NormedCommRing R] [NormOneClass R]

/-- The residual bound needs only the finite predecessor cone of this output,
not an assumption about every stage sample in the infinite trace. -/
theorem biplexResidualTrace_norm_cone (s : ℕ) (ω : R) (residual : ℕ → ℕ → ℕ → R)
    (ε : ℕ → ℝ) (hω : ‖ω‖≤1) (D time port : ℕ)
    (hres : ∀ k t r, (k,t,r)∈biplexResidualCone s D time port → ‖residual k t r‖≤ε k) :
    ‖biplexResidualTrace s D ω residual time port‖≤biplexResidualBudget ε s := by
  induction s generalizing D time port with
  | zero => simp [biplexResidualTrace,biplexResidualBudget]
  | succ s ih =>
    let a := biplexSwap D time 0
    let b := biplexSwap D time 1
    let A := biplexResidualTrace s (2*D) ω residual a.1 a.2
    let B := biplexResidualTrace s (2*D) ω residual b.1 b.2
    let W := ω^(D*reverseBits s (time/D%2^s))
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
    have hA : ‖A‖≤biplexResidualBudget ε s := ih (2*D) a.1 a.2 hleft
    have hB : ‖B‖≤biplexResidualBudget ε s := ih (2*D) b.1 b.2 hright
    have hW : ‖W‖≤1 := by
      calc
        ‖W‖ ≤ ‖ω‖^(D*reverseBits s (time/D%2^s)) := by exact norm_pow_le ω _
        _ ≤ 1 := pow_le_one₀ (norm_nonneg ω) hω
    have hmul : ‖W*B‖≤biplexResidualBudget ε s := by
      calc
        ‖W*B‖ ≤ ‖W‖*‖B‖ := norm_mul_le _ _
        _ ≤ 1*biplexResidualBudget ε s := mul_le_mul hW hB (norm_nonneg _) (by norm_num)
        _ = _ := by simp
    have hlocal := hres (s+1) time port (by simp [biplexResidualCone])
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

/-- A single source-order DFT sample only requires residual bounds at its own
finite actual predecessor sites. -/
theorem biplexObserved_dft_error_cone_norm (s : ℕ) (ω : R) (observed : ℕ → ℕ → ℕ → R)
    (frame pol time port : ℕ) (hω : HalfNeg (s+1) ω) (hωnorm : ‖ω‖≤1)
    (hl : pol<2) (ht : time<2^s) (hp : port<2) (ε : ℕ → ℝ)
    (hres : ∀ k t r, (k,t,r)∈biplexResidualCone (s+1) 1
        (2^(s+1)*frame+2^s*pol+time) port →
      ‖biplexObservedResidual (s+1) ω observed k t r‖≤ε k) :
    ‖observed (s+1) (2^(s+1)*frame+2^s*pol+time) port -
      dft (2^(s+1)) ω (fun n => observed 0 (2^(s+1)*frame+n) pol)
        (biplexOutputBin s time port)‖≤biplexResidualBudget ε (s+1) := by
  rw [biplexObserved_dft_error s ω observed frame pol time port hω hl ht hp]
  simpa using biplexResidualTrace_norm_cone (s+1) ω
    (biplexObservedResidual (s+1) ω observed) ε hωnorm 1
    (2^(s+1)*frame+2^s*pol+time) port hres

end Casper.FFT
