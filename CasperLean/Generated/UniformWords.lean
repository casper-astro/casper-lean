import CasperLean.Generated.UniformFFT
import CasperLean.Generated.ButterflyProgram

namespace Casper.Generated
open Casper.FFT Casper.Fixed

/-- Tree exported for comparison to the actual wired tree at both ports. -/
inductive FrameTree where
  | sample (index : ℕ)
  | butterfly (level phase : ℕ) (add : Bool) (even odd : FrameTree)

def FrameTree.eval (x : ℕ → IQ) : FrameTree → IQ
  | .sample i => x i
  | .butterfly l j add a b => intButterfly l j add (a.eval x) (b.eval x)

def frameTree : ℕ → (ℕ → ℕ) → ℕ → FrameTree
  | 0,index,_ => .sample (index 0)
  | m+1,index,k =>
    let j := k%2^m
    .butterfly (m+1) j (decide (k%2^(m+1)<2^m))
      (frameTree m (fun i => index (2*i)) j)
      (frameTree m (fun i => index (2*i+1)) j)

theorem frameTree_eval (m : ℕ) (index : ℕ → ℕ) (k : ℕ) (x : ℕ → IQ) :
    (frameTree m index k).eval x = uniformFFT m (fun i => x (index i)) k := by
  induction m generalizing index k with
  | zero => rfl
  | succ m ih => simp only [frameTree,FrameTree.eval,uniformFFT,ih]

/-- The 36-bit physical word with signed real in its high field and imaginary in its low. -/
def unpackIQ (w : ℕ) : IQ :=
  (ofBits true 18 (Casper.field [18,18] w 0),ofBits true 18 (Casper.field [18,18] w 1))

theorem unpackIQ_physical (w : ℕ) : iq (unpackIQ w)/(131072:ℂ) = fftBiplexEightDecode w := by
  apply Complex.ext <;> norm_num [unpackIQ, iq, fftBiplexEightDecode, biplexPackedComplex,
    biplexRatComplex, biplexComponent,biplexDyadic,Complex.div_re,Complex.div_im,Complex.normSq_apply] <;> ring

/-- One decoded physical output for the integer implementation recurrence. The
external bit-DAG certificate is the bridge from the emitted pins to this result. -/
theorem uniform_physical_five_lsb (m : ℕ) (size : m=3 ∨ m=4) (x : ℕ → ℕ) (k : Fin (2^m))
    (hx : ∀ i<2^m, ‖fftBiplexEightDecode (x i)‖ ≤ 1/4) :
    ‖iq (uniformFFT m (fun i => unpackIQ (x i)) k)/131072 -
      dft (2^m) (biplexForwardRoot m) (fun i => fftBiplexEightDecode (x i)) k/(2:ℂ)^m‖
      ≤ 5/131072 := by
  have hd i (hi : i<2^m) : ‖iq (unpackIQ (x i))‖ ≤ 32768 := by
    have h := hx i hi
    rw [← unpackIQ_physical,norm_div] at h
    norm_num at h
    linarith
  have e := uniformFFT_forward m size _ k hd
  have eqn : dft (2^m) (biplexForwardRoot m) (fun i => fftBiplexEightDecode (x i)) k =
      dft (2^m) (biplexForwardRoot m) (fun i => iq (unpackIQ (x i))) k / 131072 := by
    unfold dft
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only
    rw [← unpackIQ_physical]
    ring
  rw [eqn, div_right_comm, ← sub_div,norm_div]
  norm_num only [Complex.norm_ofNat]
  rcases size with rfl|rfl <;> norm_num at e <;> linarith
/-- Physical input/output formulation. The premise on the output word is
discharged for the scheduled generated pins by the external cut certificates. -/
theorem uniform_word_contract (m : ℕ) (size : m=3 ∨ m=4) (x : ℕ → ℕ)
    (k : Fin (2^m)) (out : ℕ)
    (pins : unpackIQ out = (frameTree m id k).eval (fun i => unpackIQ (x i)))
    (hx : ∀ i<2^m, ‖fftBiplexEightDecode (x i)‖ ≤ 1/4) :
    ‖fftBiplexEightDecode out -
      dft (2^m) (biplexForwardRoot m) (fun i => fftBiplexEightDecode (x i)) k/(2:ℂ)^m‖
      ≤ 5/131072 := by
  rw [← unpackIQ_physical out,pins,frameTree_eval]
  exact uniform_physical_five_lsb m size x k hx

end Casper.Generated
