/- Algebra of the two pinned biplex_cplx_unscrambler map vectors.
This module proves index permutation/order only, not reorder execution. -/
import CasperLean.FFT.BiplexOrder

namespace Casper.FFT
open Casper.Blocks

/-- `[bitrev,bitrev+half]`, or its swapped-half counterpart. -/
def biplexReorderIndex (s : ℕ) (swap : Bool) (index : ℕ) : ℕ :=
  biplexOutputBin s (index%2^s) ((index/2^s+(if swap then 1 else 0))%2)

theorem biplexReorderIndex_lt (s : ℕ) (swap : Bool) (index : ℕ) :
    biplexReorderIndex s swap index<2^(s+1) :=
  biplexOutputBin_lt s _ _ (Nat.mod_lt _ (by omega))

/-- Both actual mask-index patterns square to identity on their source domain. -/
theorem biplexReorderIndex_involutive (s : ℕ) (swap : Bool) (index : ℕ)
    (hi : index<2^(s+1)) :
    biplexReorderIndex s swap (biplexReorderIndex s swap index)=index := by
  have hp : index/2^s<2 := Nat.div_lt_of_lt_mul (by simpa [pow_succ] using hi)
  have hlow : index%2^s<2^s := Nat.mod_lt _ (pow_pos (by omega) _)
  have hrev := reverseBits_lt s (index%2^s)
  have hport : ((index/2^s+(if swap then 1 else 0))%2+(if swap then 1 else 0))%2=index/2^s := by
    generalize index/2^s=q at hp ⊢
    interval_cases q <;> cases swap <;> decide
  simp only [biplexReorderIndex,biplexOutputBin_port,hport]
  simp only [biplexOutputBin,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hrev]
  rw [reverseBits_involutive s _ hlow]
  simpa [Nat.mul_comm] using Nat.mod_add_div index (2^s)

/-- The mask indices form a permutation, rather than merely staying in range. -/
theorem biplexReorderIndex_injective (s : ℕ) (swap : Bool) (a b : ℕ)
    (ha : a<2^(s+1)) (hb : b<2^(s+1))
    (he : biplexReorderIndex s swap a=biplexReorderIndex s swap b) : a=b := by
  have h := congrArg (biplexReorderIndex s swap) he
  simpa only [biplexReorderIndex_involutive s swap a ha,biplexReorderIndex_involutive s swap b hb] using h

/-- At FFTSize two, the non-swapped source map is the identity. -/
theorem biplexReorderIndex_two_identity (index : ℕ) (hi : index<4) :
    biplexReorderIndex 1 false index=index := by
  interval_cases index <;> decide

/-- The swapped FFTSize-two map is not the identity, though its square is. -/
theorem biplexReorderIndex_two_swap : biplexReorderIndex 1 true 0=2 := by decide

end Casper.FFT
