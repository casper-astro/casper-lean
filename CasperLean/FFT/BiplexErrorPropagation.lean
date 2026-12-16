/- Additive butterfly residuals propagated through the source temporal topology.
These statements do not assume exact coefficients or exact machine arithmetic. -/
import CasperLean.FFT.BiplexTemporal

namespace Casper.FFT
open Casper.Blocks
variable {R : Type*} [CommRing R]

/-- A temporal source stage with an explicit additive residual at each output. -/
def biplexTemporalPerturbed : ℕ → ℕ → R → (ℕ → ℕ → R) →
    (ℕ → ℕ → ℕ → R) → ℕ → ℕ → R
  | 0, _, _, input, _, time, port => input port time
  | s+1, D, ω, input, residual, time, port =>
    let a := biplexSwap D time 0
    let b := biplexSwap D time 1
    let A := biplexTemporalPerturbed s (2*D) ω input residual a.1 a.2
    let B := biplexTemporalPerturbed s (2*D) ω input residual b.1 b.2
    let W := ω^(D*reverseBits s (time/D%2^s))
    (if port=0 then A+W*B else A-W*B)+residual (s+1) time port

/-- The exact propagation of only the local residuals through the same source
commutators and twiddle multiplications. -/
def biplexResidualTrace : ℕ → ℕ → R → (ℕ → ℕ → ℕ → R) → ℕ → ℕ → R
  | 0, _, _, _, _, _ => 0
  | s+1, D, ω, residual, time, port =>
    let a := biplexSwap D time 0
    let b := biplexSwap D time 1
    let A := biplexResidualTrace s (2*D) ω residual a.1 a.2
    let B := biplexResidualTrace s (2*D) ω residual b.1 b.2
    let W := ω^(D*reverseBits s (time/D%2^s))
    (if port=0 then A+W*B else A-W*B)+residual (s+1) time port

/-- Exact superposition of ideal input propagation and all local residuals. -/
theorem biplexTemporalPerturbed_eq (s D : ℕ) (ω : R) (input : ℕ → ℕ → R)
    (residual : ℕ → ℕ → ℕ → R) (time port : ℕ) :
    biplexTemporalPerturbed s D ω input residual time port =
      biplexTemporal s D ω input time port+biplexResidualTrace s D ω residual time port := by
  induction s generalizing D time port with
  | zero => simp [biplexTemporalPerturbed,biplexTemporal,biplexResidualTrace]
  | succ s ih =>
    simp only [biplexTemporalPerturbed,biplexTemporal,biplexResidualTrace]
    rw [ih (2*D),ih (2*D)]
    split_ifs <;> ring

/-- Residual of an observed stage trace relative to the ideal source butterfly.
The source depth at stage k is 2^(N-k); this definition retains the actual
observed outputs rather than assuming any arithmetic or ROM equality. -/
def biplexObservedResidual (N : ℕ) (ω : R) (observed : ℕ → ℕ → ℕ → R)
    (k time port : ℕ) : R :=
  let D := 2^(N-k)
  let a := biplexSwap D time 0
  let b := biplexSwap D time 1
  let A := observed (k-1) a.1 a.2
  let B := observed (k-1) b.1 b.2
  let W := ω^(D*reverseBits (k-1) (time/D%2^(k-1)))
  observed k time port-(if port=0 then A+W*B else A-W*B)

/-- Any observed trace equals the perturbed source recursion when its residuals
are defined by the actual per-stage differences above. -/
theorem biplexObserved_as_perturbed (N k : ℕ) (ω : R)
    (observed : ℕ → ℕ → ℕ → R) (hk : k≤N) (time port : ℕ) :
    biplexTemporalPerturbed k (2^(N-k)) ω (fun lane t => observed 0 t lane)
      (biplexObservedResidual N ω observed) time port = observed k time port := by
  induction k generalizing time port with
  | zero => rfl
  | succ k ih =>
    have hd : 2*2^(N-(k+1))=2^(N-k) := by
      rw [show N-k=(N-(k+1))+1 by omega,pow_succ]
      ring
    simp only [biplexTemporalPerturbed]
    rw [hd,ih (by omega),ih (by omega)]
    simp only [biplexObservedResidual,Nat.add_sub_cancel]
    split_ifs <;> ring

/-- Exact, unconditional ideal-plus-residual identity for any observed trace. -/
theorem biplexObserved_error (N : ℕ) (ω : R) (observed : ℕ → ℕ → ℕ → R)
    (time port : ℕ) :
    observed N time port = biplexTemporal N 1 ω (fun lane t => observed 0 t lane) time port+
      biplexResidualTrace N 1 ω (biplexObservedResidual N ω observed) time port := by
  have h := biplexObserved_as_perturbed N N ω observed (Nat.le_refl N) time port
  simp only [Nat.sub_self,pow_zero] at h
  rw [biplexTemporalPerturbed_eq] at h
  exact h.symm

/-- Final source-order sample equals the ideal DFT plus the exact propagated
local residual; no bound or zero-residual assumption is used. -/
theorem biplexObserved_dft_error (s : ℕ) (ω : R) (observed : ℕ → ℕ → ℕ → R)
    (frame pol time port : ℕ) (hω : HalfNeg (s+1) ω)
    (hl : pol<2) (ht : time<2^s) (hp : port<2) :
    observed (s+1) (2^(s+1)*frame+2^s*pol+time) port =
      dft (2^(s+1)) ω (fun n => observed 0 (2^(s+1)*frame+n) pol)
        (biplexOutputBin s time port) +
      biplexResidualTrace (s+1) 1 ω (biplexObservedResidual (s+1) ω observed)
        (2^(s+1)*frame+2^s*pol+time) port := by
  rw [biplexObserved_error (s+1) ω observed _ _,
    biplexTemporal_dft s ω _ frame pol time port hω hl ht hp]

/-- The same identity in natural frequency order, with the exact source inverse
coordinate map. -/
theorem biplexObserved_dft_natural_error (s : ℕ) (ω : R) (observed : ℕ → ℕ → ℕ → R)
    (frame pol bin : ℕ) (hω : HalfNeg (s+1) ω) (hl : pol<2) (hb : bin<2^(s+1)) :
    observed (s+1)
      (2^(s+1)*frame+2^s*pol+reverseBits s (bin%2^s)) (bin/2^s) =
      dft (2^(s+1)) ω (fun n => observed 0 (2^(s+1)*frame+n) pol) bin +
      biplexResidualTrace (s+1) 1 ω (biplexObservedResidual (s+1) ω observed)
        (2^(s+1)*frame+2^s*pol+reverseBits s (bin%2^s)) (bin/2^s) := by
  rw [biplexObserved_error (s+1) ω observed _ _,
    biplexTemporal_dft_natural s ω _ frame pol bin hω hl hb]

end Casper.FFT
