/- Explicit stage gains separate intended scaling from numerical residuals. -/
import CasperLean.FFT.BiplexErrorCone

namespace Casper.FFT
open Casper.Blocks
variable {R : Type*} [CommRing R]

/-- Product of source-selected reference gains through k stages. -/
def biplexGainProduct (gain : ℕ → R) : ℕ → R
  | 0 => 1
  | k+1 => gain (k+1)*biplexGainProduct gain k

/-- Ideal butterfly with a gain constant over each stage. -/
def biplexScaledTemporal : ℕ → ℕ → R → (ℕ → R) → (ℕ → ℕ → R) → ℕ → ℕ → R
  | 0, _, _, _, input, time, port => input port time
  | s+1, D, ω, gain, input, time, port =>
    let a := biplexSwap D time 0
    let b := biplexSwap D time 1
    let A := biplexScaledTemporal s (2*D) ω gain input a.1 a.2
    let B := biplexScaledTemporal s (2*D) ω gain input b.1 b.2
    let W := ω^(D*reverseBits s (time/D%2^s))
    gain (s+1)*(if port=0 then A+W*B else A-W*B)

/-- Actual-minus-scaled-reference residual at each source stage and sample.
A variable physical shift remains here if it differs from the chosen gain. -/
def biplexScaledObservedResidual (N : ℕ) (ω : R) (gain : ℕ → R)
    (observed : ℕ → ℕ → ℕ → R) (k time port : ℕ) : R :=
  let D := 2^(N-k)
  let a := biplexSwap D time 0
  let b := biplexSwap D time 1
  let A := observed (k-1) a.1 a.2
  let B := observed (k-1) b.1 b.2
  let W := ω^(D*reverseBits (k-1) (time/D%2^(k-1)))
  observed k time port-gain k*(if port=0 then A+W*B else A-W*B)

/-- Propagation of local errors through the same stage gains and twiddles. -/
def biplexScaledResidualTrace : ℕ → ℕ → R → (ℕ → R) →
    (ℕ → ℕ → ℕ → R) → ℕ → ℕ → R
  | 0, _, _, _, _, _, _ => 0
  | s+1, D, ω, gain, residual, time, port =>
    let a := biplexSwap D time 0
    let b := biplexSwap D time 1
    let A := biplexScaledResidualTrace s (2*D) ω gain residual a.1 a.2
    let B := biplexScaledResidualTrace s (2*D) ω gain residual b.1 b.2
    let W := ω^(D*reverseBits s (time/D%2^s))
    gain (s+1)*(if port=0 then A+W*B else A-W*B)+residual (s+1) time port

/-- Constant per-stage gains factor out as their product, without a numeric or
coefficient assumption on the actual implementation. -/
theorem biplexScaledTemporal_factor (s D : ℕ) (ω : R) (gain : ℕ → R)
    (input : ℕ → ℕ → R) (time port : ℕ) :
    biplexScaledTemporal s D ω gain input time port=
      biplexGainProduct gain s*biplexTemporal s D ω input time port := by
  induction s generalizing D time port with
  | zero => simp [biplexScaledTemporal,biplexGainProduct,biplexTemporal]
  | succ s ih =>
    simp only [biplexScaledTemporal,biplexGainProduct,biplexTemporal]
    rw [ih (2*D),ih (2*D)]
    split_ifs <;> ring

/-- Any observed machine trace is a scaled ideal trace plus its exact
actual-minus-reference residual propagated through the source topology. -/
theorem biplexScaledObserved_error_stage (N k : ℕ) (ω : R) (gain : ℕ → R)
    (observed : ℕ → ℕ → ℕ → R) (hk : k≤N) (time port : ℕ) :
    observed k time port =
      biplexScaledTemporal k (2^(N-k)) ω gain (fun lane t => observed 0 t lane) time port+
      biplexScaledResidualTrace k (2^(N-k)) ω gain
        (biplexScaledObservedResidual N ω gain observed) time port := by
  induction k generalizing time port with
  | zero => simp [biplexScaledTemporal,biplexScaledResidualTrace]
  | succ k ih =>
    have hd : 2*2^(N-(k+1))=2^(N-k) := by
      rw [show N-k=(N-(k+1))+1 by omega,pow_succ]
      ring
    simp only [biplexScaledTemporal,biplexScaledResidualTrace,biplexScaledObservedResidual,
      Nat.add_sub_cancel]
    rw [hd]
    split_ifs <;> rw [ih (by omega),ih (by omega)] <;> ring

/-- Exact source-order DFT with an explicit product of stage gains and actual
propagated local residuals. This does not assert that a source shift is constant. -/
theorem biplexScaledObserved_dft_error (s : ℕ) (ω : R) (gain : ℕ → R)
    (observed : ℕ → ℕ → ℕ → R) (frame pol time port : ℕ)
    (hω : HalfNeg (s+1) ω) (hl : pol<2) (ht : time<2^s) (hp : port<2) :
    observed (s+1) (2^(s+1)*frame+2^s*pol+time) port =
      biplexGainProduct gain (s+1)*
        dft (2^(s+1)) ω (fun n => observed 0 (2^(s+1)*frame+n) pol)
          (biplexOutputBin s time port) +
      biplexScaledResidualTrace (s+1) 1 ω gain
        (biplexScaledObservedResidual (s+1) ω gain observed)
        (2^(s+1)*frame+2^s*pol+time) port := by
  have h := biplexScaledObserved_error_stage (s+1) (s+1) ω gain observed
    (Nat.le_refl _) (2^(s+1)*frame+2^s*pol+time) port
  simp only [Nat.sub_self,pow_zero] at h
  rw [biplexScaledTemporal_factor,biplexTemporal_dft s ω _ frame pol time port hω hl ht hp] at h
  exact h

/-- Natural-bin version is mathematical reindexing; it does not replace the
actual unscrambler's still-separate runner proof. -/
theorem biplexScaledObserved_dft_natural_error (s : ℕ) (ω : R) (gain : ℕ → R)
    (observed : ℕ → ℕ → ℕ → R) (frame pol bin : ℕ)
    (hω : HalfNeg (s+1) ω) (hl : pol<2) (hb : bin<2^(s+1)) :
    observed (s+1) (2^(s+1)*frame+2^s*pol+reverseBits s (bin%2^s)) (bin/2^s) =
      biplexGainProduct gain (s+1)*
        dft (2^(s+1)) ω (fun n => observed 0 (2^(s+1)*frame+n) pol) bin +
      biplexScaledResidualTrace (s+1) 1 ω gain
        (biplexScaledObservedResidual (s+1) ω gain observed)
        (2^(s+1)*frame+2^s*pol+reverseBits s (bin%2^s)) (bin/2^s) := by
  have h := biplexScaledObserved_error_stage (s+1) (s+1) ω gain observed
    (Nat.le_refl _) (2^(s+1)*frame+2^s*pol+reverseBits s (bin%2^s)) (bin/2^s)
  simp only [Nat.sub_self,pow_zero] at h
  rw [biplexScaledTemporal_factor,biplexTemporal_dft_natural s ω _ frame pol bin hω hl hb] at h
  exact h

end Casper.FFT
