/- Exact connection between the source map vectors and their bit-reversal algebra. -/
import CasperLean.Blocks.BiplexCplxUnscramblerProofs
import CasperLean.FFT.BiplexReorder

namespace Casper.Blocks
open Casper.FFT

private theorem bcuPow (p : BiplexCplxUnscramblerP) (hn : 0<p.FFTSize) :
    2^p.FFTSize=2^(p.FFTSize-1)*2 := by
  calc
    2^p.FFTSize=2^(p.FFTSize-1+1) := by congr 1; omega
    _=2^(p.FFTSize-1)*2 := pow_succ _ _

/-- Each source map has one address per complex FFT sample. -/
theorem bcuMap_length (p : BiplexCplxUnscramblerP) (swap : Bool) (hn : 0<p.FFTSize) :
    (bcuMap p swap).length=2^p.FFTSize := by
  cases swap <;> simp only [bcuMap,Bool.false_eq_true,↓reduceIte,
    List.length_append,List.length_map,bcuHalfMap,List.length_range] <;>
    rw [bcuPow p hn] <;> omega

private theorem bcuHalfMap_get (p : BiplexCplxUnscramblerP) (i : ℕ)
    (hi : i<2^(p.FFTSize-1)) :
    (bcuHalfMap p)[i]?=some (reverseBits (p.FFTSize-1) i : ℤ) := by
  simp [bcuHalfMap,hi]

/-- Every source-list element is the half-wise bit-reversal permutation,
with an optional swap of the two halves. -/
theorem bcuMap_get (p : BiplexCplxUnscramblerP) (swap : Bool) (i : ℕ)
    (hn : 0<p.FFTSize) (hi : i<2^p.FFTSize) :
    (bcuMap p swap)[i]?=some (biplexReorderIndex (p.FFTSize-1) swap i : ℤ) := by
  let h := 2^(p.FFTSize-1)
  let m := bcuHalfMap p
  have hh : 0<h := pow_pos (by omega) _
  have he : 2^p.FFTSize=2*h := by simpa [h,Nat.mul_comm] using bcuPow p hn
  have hi' : i<2*h := by omega
  have hmLen : m.length=h := by simp [m,bcuHalfMap,h]
  have hre (q : ℕ) (hq : q<h) : m[q]?=some (reverseBits (p.FFTSize-1) q : ℤ) := by
    exact bcuHalfMap_get p q hq
  by_cases hl : i<h
  · have hd : i/h=0 := Nat.div_eq_of_lt hl
    have hm : i%h=i := Nat.mod_eq_of_lt hl
    have hindex : biplexReorderIndex (p.FFTSize-1) swap i =
        reverseBits (p.FFTSize-1) i+(if swap then h else 0) := by
      change reverseBits (p.FFTSize-1) (i%h)+((i/h+(if swap then 1 else 0))%2)*h=_
      rw [hd,hm]
      cases swap <;> simp
    rw [hindex]
    cases swap
    · change (m ++ m.map (fun x => x+(h : ℤ)))[i]?=_
      rw [List.getElem?_append_left (by simpa [hmLen] using hl),hre i hl]
      simp
    · change (m.map (fun x => x+(h : ℤ)) ++ m)[i]?=_
      rw [List.getElem?_append_left (by simpa [hmLen] using hl)]
      simp [hre i hl]
  · have hd : i/h=1 := by
      apply (Nat.div_eq_iff hh).2
      omega
    have hm : i%h=i-h := by
      have hv := Nat.mod_add_div i h
      rw [hd,Nat.mul_one] at hv
      omega
    have hk : i-h<h := by omega
    have hindex : biplexReorderIndex (p.FFTSize-1) swap i =
        reverseBits (p.FFTSize-1) (i-h)+(if swap then 0 else h) := by
      change reverseBits (p.FFTSize-1) (i%h)+((i/h+(if swap then 1 else 0))%2)*h=_
      rw [hd,hm]
      cases swap <;> simp
    rw [hindex]
    cases swap
    · change (m ++ m.map (fun x => x+(h : ℤ)))[i]?=_
      rw [List.getElem?_append_right (by simpa [hmLen] using Nat.le_of_not_gt hl)]
      simp [hmLen,hre (i-h) hk]
    · change (m.map (fun x => x+(h : ℤ)) ++ m)[i]?=_
      rw [List.getElem?_append_right (by simpa [hmLen] using Nat.le_of_not_gt hl)]
      simp [hmLen,hre (i-h) hk]

/-- Reading the selected map twice restores the original address. -/
theorem bcuMap_involutive (p : BiplexCplxUnscramblerP) (swap : Bool) (i : ℕ)
    (hn : 0<p.FFTSize) (hi : i<2^p.FFTSize) :
    ∃ j : ℕ, (bcuMap p swap)[i]?=some (j : ℤ) ∧
      (bcuMap p swap)[j]?=some (i : ℤ) := by
  let j := biplexReorderIndex (p.FFTSize-1) swap i
  have he : p.FFTSize-1+1=p.FFTSize := by omega
  have hj : j<2^p.FFTSize := by
    simpa [j,he] using biplexReorderIndex_lt (p.FFTSize-1) swap i
  exact ⟨j,bcuMap_get p swap i hn hi,by
    simpa [j,he,biplexReorderIndex_involutive (p.FFTSize-1) swap i (by simpa [he] using hi)] using
      bcuMap_get p swap j hn hj⟩

end Casper.Blocks
