/- The actual source maps pass compute_order, including the small identity case. -/
import CasperLean.Blocks.BiplexCplxUnscramblerMaps
import CasperLean.Blocks.ReorderOrderProofs

namespace Casper.Blocks
open Casper.FFT

private theorem natMap_get (p : BiplexCplxUnscramblerP) (swap : Bool) (i : ℕ)
    (hn : 0 < p.FFTSize) (hi : i < 2^p.FFTSize) :
    ((bcuMap p swap).map Int.toNat).getD i 0=biplexReorderIndex (p.FFTSize-1) swap i := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map,bcuMap_get p swap i hn hi]
  simp

private theorem index_small (s i : ℕ) (hs : s ≤ 1) (hi : i < 2^(s+1)) :
    biplexReorderIndex s false i=i := by
  interval_cases s
  · have hi' : i < 2 := by simpa using hi
    interval_cases i <;> decide
  · exact biplexReorderIndex_two_identity i hi

private theorem index_swap_ne (s : ℕ) : biplexReorderIndex s true 0 ≠ 0 := by
  have hp : 0 < 2^s := pow_pos (by omega) _
  simp only [biplexReorderIndex,biplexOutputBin,Nat.zero_mod,Nat.zero_div,
    ↓reduceIte,Nat.zero_add,Nat.mod_succ,Nat.one_mul]
  omega

private theorem index_reverse_ne (s : ℕ) (hs : 2 ≤ s) : biplexReorderIndex s false 1 ≠ 1 := by
  have hp : 2 ≤ 2^s := le_trans (by decide : 2 ≤ 2^1) (Nat.pow_le_pow_right (by omega) (by omega))
  have hq : 2 ≤ 2^(s-1) := le_trans (by decide : 2 ≤ 2^1) (Nat.pow_le_pow_right (by omega) (by omega))
  have hb := reverseBits_bit s 1 0 (by omega)
  have hm : reverseBits s 1%2=0 := by
    simpa [Nat.div_eq_of_lt (by omega : 1 < 2^(s-1))] using hb
  have hi : biplexReorderIndex s false 1=reverseBits s 1 := by
    simp [biplexReorderIndex,biplexOutputBin,
      Nat.mod_eq_of_lt (by omega : 1 < 2^s),Nat.div_eq_of_lt (by omega : 1 < 2^s)]
  rw [hi]
  intro he
  rw [he] at hm
  omega

/-- The non-swapped map is the identity only for the two smallest positive FFT sizes;
all other source map vectors have exact order two in the original initializer. -/
theorem bcuMap_computeOrder (p : BiplexCplxUnscramblerP) (swap : Bool) (hn : 0 < p.FFTSize) :
    computeOrder ((bcuMap p swap).map Int.toNat)=
      some (if swap=false ∧ p.FFTSize ≤ 2 then 1 else 2) := by
  have hlen : ((bcuMap p swap).map Int.toNat).length=2^p.FFTSize := by
    simp [bcuMap_length p swap hn]
  have hs : p.FFTSize-1+1=p.FFTSize := by omega
  have hiInv (i : ℕ) (hi : i < ((bcuMap p swap).map Int.toNat).length) :
      ((bcuMap p swap).map Int.toNat).getD
        (((bcuMap p swap).map Int.toNat).getD i 0) 0=i := by
    have hi' : i < 2^p.FFTSize := by simpa [hlen] using hi
    rw [natMap_get p swap i hn hi',natMap_get p swap _ hn
      (by simpa [hs] using biplexReorderIndex_lt (p.FFTSize-1) swap i)]
    exact biplexReorderIndex_involutive (p.FFTSize-1) swap i (by simpa [hs] using hi')
  by_cases h : swap=false ∧ p.FFTSize ≤ 2
  · rw [ite_eq_left h]
    apply computeOrder_identity
    intro i hi
    rw [natMap_get p swap i hn (by simpa [hlen] using hi),h.1]
    exact index_small _ _ (by omega) (by simpa [hs,hlen] using hi)
  · rw [ite_eq_right h]
    apply computeOrder_involution _ hiInv
    cases he : swap
    · have hn3 : 3 ≤ p.FFTSize := by simp only [he,true_and] at h; omega
      have hp : 2 ≤ 2^p.FFTSize := le_trans (by decide : 2 ≤ 2^1) (Nat.pow_le_pow_right (by omega) hn)
      refine ⟨1,by simpa only [List.length_map,bcuMap_length p false hn] using (show 1 < 2^p.FFTSize by omega),?_⟩
      rw [natMap_get p false 1 hn (by omega)]
      exact index_reverse_ne _ (by omega)
    · refine ⟨0,by simpa only [List.length_map,bcuMap_length p true hn] using (pow_pos (by omega : 0 < (2:ℕ)) p.FFTSize),?_⟩
      rw [natMap_get p true 0 hn (pow_pos (by omega) _)]
      exact index_swap_ne _

/-- Exact ceil-log width of the source power-of-two map length. -/
theorem bcuMap_address_width (p : BiplexCplxUnscramblerP) (swap : Bool) (hn : 0 < p.FFTSize) :
    Nat.log2 ((bcuMap p swap).length-1)+1=p.FFTSize := by
  rw [bcuMap_length p swap hn]
  have hpow : 2^p.FFTSize=2^(p.FFTSize-1)*2 := by
    calc
      2^p.FFTSize=2^(p.FFTSize-1+1) := by congr 1; omega
      _=2^(p.FFTSize-1)*2 := pow_succ _ _
  have hp : 0 < 2^(p.FFTSize-1) := pow_pos (by omega) _
  have hz : 2^p.FFTSize-1 ≠ 0 := by omega
  have hlo : p.FFTSize-1 ≤ Nat.log2 (2^p.FFTSize-1) :=
    (Nat.le_log2 hz).2 (by omega)
  have hhi : Nat.log2 (2^p.FFTSize-1) < p.FFTSize :=
    (Nat.log2_lt hz).2 (by omega)
  omega

end Casper.Blocks
