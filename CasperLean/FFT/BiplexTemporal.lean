/- The ideal stage chain in the actual commutator's temporal coordinates.
The coordinate swap is source-proved in BiplexSource. Coefficients and numeric
operations here are explicit ideal-ring replacements, not circuit axioms. -/
import CasperLean.FFT.BiplexLayout

namespace Casper.FFT
open Casper.Blocks
variable {R : Type*} [CommRing R]

/-- Time-domain ideal interpretation of successive source commutators and
butterflies. Going to a preceding stage doubles the commutator depth. -/
def biplexTemporal : ℕ → ℕ → R → (ℕ → ℕ → R) → ℕ → ℕ → R
  | 0, _, _, input, time, port => input port time
  | s+1, D, ω, input, time, port =>
    let a := biplexSwap D time 0
    let b := biplexSwap D time 1
    let A := biplexTemporal s (2*D) ω input a.1 a.2
    let B := biplexTemporal s (2*D) ω input b.1 b.2
    let W := ω^(D*reverseBits s (time/D%2^s))
    if port=0 then A+W*B else A-W*B

private theorem group_index (s D frame pol group j : ℕ) (hD : 0<D)
    (hg : group<2^s) (hj : j<D) :
    (2^(s+1)*D*frame+2^s*D*pol+D*group+j)/D%2^s=group := by
  rw [show 2^(s+1)*D*frame+2^s*D*pol+D*group+j=
    D*(2^s*(2*frame+pol)+group)+j by ring,
    Nat.mul_add_div hD,Nat.div_eq_of_lt hj,Nat.add_zero]
  simp [Nat.mod_eq_of_lt hg]

/-- Exact reindexing of the whole ideal temporal chain. The two original
physical input streams never mix; every stage keeps their independent frame
and sample offset while exchanging a time bit with the preceding output port. -/
theorem biplexTemporal_coordinates (s D : ℕ) (ω : R) (input : ℕ → ℕ → R)
    (frame pol group j port : ℕ) (hD : 0<D) (hl : pol<2)
    (hg : group<2^s) (hj : j<D) :
    biplexTemporal (s+1) D ω input
      (2^(s+1)*D*frame+2^s*D*pol+D*group+j) port=
      biplexIdealStage (s+1) D ω (input pol) (2^(s+1)*D*frame+j) group port := by
  induction s generalizing D group j port with
  | zero =>
    have hg0 : group=0 := by simpa using hg
    subst group
    simp only [Nat.zero_add,pow_zero,pow_one,Nat.one_mul,Nat.mul_zero,Nat.add_zero]
    rw [biplexTemporal,biplexSwap_block D frame pol j 0 hD hl hj,
      biplexSwap_block D frame pol j 1 hD hl hj]
    simp [biplexIdealStage,biplexTemporal,reverseBits,Nat.add_assoc,Nat.add_comm D j]
  | succ s ih =>
    have hg' := biplex_stage_group_lt s group hg
    have hd : 0<2*D := by omega
    have hj0 : j<2*D := by omega
    have hj1 : D+j<2*D := by omega
    have hta := biplexSwap_stage s D frame pol group j 0 hD hj
    have htb := biplexSwap_stage s D frame pol group j 1 hD hj
    simp only [Nat.mul_zero,Nat.zero_add,Nat.mul_one] at hta htb
    rw [biplexTemporal,hta,htb,group_index (s+1) D frame pol group j hD hg hj]
    have he : 2^(s+1)*(2*D)*frame=2^(s+2)*D*frame := by ring
    have he' : 2^s*(2*D)*pol=2^(s+1)*D*pol := by ring
    have ha := ih (2*D) (group/2) j (group%2) hd hg' hj0
    have hb := ih (2*D) (group/2) (D+j) (group%2) hd hg' hj1
    rw [he,he'] at ha hb
    rw [ha,hb]
    conv_rhs => rw [biplexIdealStage]
    rw [show 2^(s+2)*D*frame+(D+j)=(2^(s+2)*D*frame+j)+D by omega]

/-- The entire ideal temporal biplex chain is two independent DFTs. Over each
N-cycle output frame, input lane 0 occupies the first N/2 cycles and lane 1 the
second; physical outputs are the low/high bins in half-wise bit-reversed order. -/
theorem biplexTemporal_dft (s : ℕ) (ω : R) (input : ℕ → ℕ → R)
    (frame pol time port : ℕ) (hω : HalfNeg (s+1) ω)
    (hl : pol<2) (ht : time<2^s) (hp : port<2) :
    biplexTemporal (s+1) 1 ω input (2^(s+1)*frame+2^s*pol+time) port=
      dft (2^(s+1)) ω (fun n => input pol (2^(s+1)*frame+n))
        (biplexOutputBin s time port) := by
  have h := biplexTemporal_coordinates s 1 ω input frame pol time 0 port (by omega) hl ht (by omega)
  simp only [Nat.mul_one,Nat.one_mul,Nat.add_zero] at h
  rw [h,biplexIdealStage_dft s ω (input pol) (2^(s+1)*frame) time port hω ht hp]

/-- Natural frequency order follows by the exact inverse output coordinate map.
This proves the mathematical permutation only; the original unscrambler RAM
scheduler and machine numeric errors remain separate obligations. -/
theorem biplexTemporal_dft_natural (s : ℕ) (ω : R) (input : ℕ → ℕ → R)
    (frame pol bin : ℕ) (hω : HalfNeg (s+1) ω) (hl : pol<2) (hb : bin<2^(s+1)) :
    biplexTemporal (s+1) 1 ω input
      (2^(s+1)*frame+2^s*pol+reverseBits s (bin%2^s)) (bin/2^s)=
      dft (2^(s+1)) ω (fun n => input pol (2^(s+1)*frame+n)) bin := by
  rw [biplexTemporal_dft s ω input frame pol _ _ hω hl (reverseBits_lt _ _)
    (Nat.div_lt_of_lt_mul (by simpa [pow_succ] using hb)),biplexOutputBin_inverse]

end Casper.FFT
