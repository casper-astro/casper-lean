/- Bit-reversed frequency coordinates of the biplex's source stage order. -/
import CasperLean.Blocks.BitReverseProofs
import CasperLean.FFT.BiplexIndices

namespace Casper.FFT
open Casper.Blocks

private theorem reverse_succ (n x : ℕ) :
    reverseBits (n+1) x=2*reverseBits n x+x/2^n%2 := by
  simp [reverseBits,List.range_succ,List.foldl_append]

/-- A new low-order time-window bit becomes the next high-order frequency bit.
This is exactly the previous physical-output lane selected by the commutator. -/
theorem biplex_reverse_append (n b lane : ℕ) (hl : lane<2) :
    reverseBits (n+1) (2*b+lane)=reverseBits n b+lane*2^n := by
  induction n with
  | zero => simp [reverseBits,Nat.add_mod,Nat.mod_eq_of_lt hl]
  | succ n ih =>
    rw [reverse_succ,ih,reverse_succ]
    have hd : (2*b+lane)/2^(n+1)=b/2^n := by
      rw [pow_succ',←Nat.div_div_eq_div_mul]
      congr 1
      omega
    rw [hd,pow_succ]
    ring

/-- Frequency label at the last stage: low half in bit-reversed time order,
high half on the other physical port at the same time. -/
def biplexOutputBin (s time port : ℕ) : ℕ := reverseBits s time+port*2^s

theorem biplexOutputBin_lt (s time port : ℕ) (hp : port<2) :
    biplexOutputBin s time port<2^(s+1) := by
  have h := reverseBits_lt s time
  simp only [biplexOutputBin,pow_succ]
  nlinarith

/-- Exact inverse used by the two half-wise bit-reversal maps in the pinned
biplex_cplx_unscrambler initializer. This is its index algebra, not its RAM runner. -/
theorem biplexOutputBin_inverse (s bin : ℕ) :
    biplexOutputBin s (reverseBits s (bin%2^s)) (bin/2^s)=bin := by
  rw [biplexOutputBin,reverseBits_involutive s _ (Nat.mod_lt _ (pow_pos (by omega) _))]
  simpa [Nat.mul_comm] using Nat.mod_add_div bin (2^s)

/-- Reversing a source bin recovers the core time within its half-frame. -/
theorem biplexOutputBin_time (s time port : ℕ) (ht : time<2^s) :
    reverseBits s (biplexOutputBin s time port%2^s)=time := by
  have hr := reverseBits_lt s time
  simp only [biplexOutputBin,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr]
  exact reverseBits_involutive s time ht

/-- The high frequency half is exactly the core's physical output port. -/
theorem biplexOutputBin_port (s time port : ℕ) :
    biplexOutputBin s time port/2^s=port := by
  rw [biplexOutputBin,Nat.mul_comm port,Nat.add_mul_div_left _ _ (pow_pos (by omega) _),
    Nat.div_eq_of_lt (reverseBits_lt s time),Nat.zero_add]

end Casper.FFT
