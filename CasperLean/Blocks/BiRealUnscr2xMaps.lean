import Std
import CasperLean.Blocks.ReorderFamilyConfig

/-!
The two source maps, including the singleton and identity-map boundaries.
The bit-index theorem binds `BitVec.reverse` to the bitget/bitset loop in the
pinned bit_reverse.m; natural indices are retained exactly inside the map range.
-/
namespace Casper.BiRealUnscr2x

def reverseBits (k n : Nat) : Nat := (BitVec.ofNat k n).reverse.toNat

def oddIndex (k n : Nat) : Nat := reverseBits k (2 ^ k - 1 - n)

def evenMap (k : Nat) : List Int :=
  (List.range (2 ^ k)).map (fun n => Int.ofNat (reverseBits k n))

def oddMap (k : Nat) : List Int :=
  (List.range (2 ^ k)).map (fun n => Int.ofNat (oddIndex k n))

theorem reverseBits_bound (k n : Nat) : reverseBits k n < 2 ^ k :=
  (BitVec.ofNat k n).reverse.isLt

theorem oddIndex_bound (k n : Nat) : oddIndex k n < 2 ^ k :=
  reverseBits_bound k _

theorem reverseBits_bit (k n i : Nat) (hi : i < k) :
    (reverseBits k n).testBit i = n.testBit (k - 1 - i) := by
  have hj : k - 1 - i < k := by omega
  change (BitVec.ofNat k n).reverse.getLsbD i = _
  rw [BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD]
  simp only [hi, decide_true, Bool.true_and, BitVec.getLsbD_ofNat, hj]

theorem reverseBits_involutive (k n : Nat) (hn : n < 2 ^ k) :
    reverseBits k (reverseBits k n) = n := by
  simp [reverseBits, Nat.mod_eq_of_lt hn]

theorem reverse_not (x : BitVec k) : (~~~x).reverse = ~~~(x.reverse) := by
  ext i hi
  simp [BitVec.getElem_reverse, BitVec.getMsbD_not, hi]

theorem reverseBits_complement (k n : Nat) (hn : n < 2 ^ k) :
    reverseBits k (2 ^ k - 1 - n) = 2 ^ k - 1 - reverseBits k n := by
  have hp := Nat.two_pow_pos k
  have hc : 2 ^ k - 1 - n < 2 ^ k := by omega
  have hv : BitVec.ofNat k (2 ^ k - 1 - n) = ~~~(BitVec.ofNat k n) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_not, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hc]
  unfold reverseBits
  rw [hv, reverse_not, BitVec.toNat_not]

theorem oddIndex_involutive (k n : Nat) (hn : n < 2 ^ k) :
    oddIndex k (oddIndex k n) = n := by
  have hp := Nat.two_pow_pos k
  have hc : 2 ^ k - 1 - n < 2 ^ k := by omega
  unfold oddIndex
  rw [reverseBits_complement k _ (reverseBits_bound k _),
    reverseBits_involutive k _ hc]
  omega

theorem reverseBits_injective (k n m : Nat) (hn : n < 2 ^ k)
    (hm : m < 2 ^ k) (h : reverseBits k n = reverseBits k m) : n = m := by
  have hh := congrArg (reverseBits k) h
  simpa [reverseBits_involutive k n hn, reverseBits_involutive k m hm] using hh

theorem oddIndex_injective (k n m : Nat) (hn : n < 2 ^ k)
    (hm : m < 2 ^ k) (h : oddIndex k n = oddIndex k m) : n = m := by
  have hh := congrArg (oddIndex k) h
  simpa [oddIndex_involutive k n hn, oddIndex_involutive k m hm] using hh

theorem even_map_no_loss_or_duplication (k target : Nat) (ht : target < 2 ^ k) :
    ∃ index, index < 2 ^ k ∧ reverseBits k index = target ∧
      ∀ other, other < 2 ^ k → reverseBits k other = target → other = index := by
  refine ⟨reverseBits k target, reverseBits_bound k target,
    reverseBits_involutive k target ht, ?_⟩
  intro other ho hm
  apply reverseBits_injective k other (reverseBits k target) ho (reverseBits_bound k target)
  rw [hm, reverseBits_involutive k target ht]

theorem odd_map_no_loss_or_duplication (k target : Nat) (ht : target < 2 ^ k) :
    ∃ index, index < 2 ^ k ∧ oddIndex k index = target ∧
      ∀ other, other < 2 ^ k → oddIndex k other = target → other = index := by
  refine ⟨oddIndex k target, oddIndex_bound k target,
    oddIndex_involutive k target ht, ?_⟩
  intro other ho hm
  apply oddIndex_injective k other (oddIndex k target) ho (oddIndex_bound k target)
  rw [hm, oddIndex_involutive k target ht]

theorem evenMap_length (k : Nat) : (evenMap k).length = 2 ^ k := by
  simp [evenMap]

theorem oddMap_length (k : Nat) : (oddMap k).length = 2 ^ k := by
  simp [oddMap]

theorem evenMap_getD (k i : Nat) (hi : i < 2 ^ k) :
    (evenMap k).getD i (-1) = Int.ofNat (reverseBits k i) := by
  simp [evenMap, List.getD, hi]

theorem oddMap_getD (k i : Nat) (hi : i < 2 ^ k) :
    (oddMap k).getD i (-1) = Int.ofNat (oddIndex k i) := by
  simp [oddMap, List.getD, hi]

theorem reverseBits_zero (k : Nat) : reverseBits k 0 = 0 := by
  unfold reverseBits
  have h : (BitVec.ofNat k 0).reverse = BitVec.ofNat k 0 := by
    apply BitVec.reverse_eq_zero_iff.mpr
    simp
  rw [h]
  simp

theorem oddIndex_zero (k : Nat) : oddIndex k 0 = 2 ^ k - 1 := by
  simpa [oddIndex, reverseBits_zero] using reverseBits_complement k 0 (Nat.two_pow_pos k)

theorem two_pow_gt_one (k : Nat) (hk : 0 < k) : 1 < 2 ^ k := by
  cases k with
  | zero => omega
  | succ k =>
    have hp := Nat.two_pow_pos k
    simp only [Nat.pow_succ]
    omega

theorem reverseBits_one_moves (k : Nat) (hk : 2 ≤ k) : reverseBits k 1 ≠ 1 := by
  intro h
  have hb := reverseBits_bit k 1 0 (by omega)
  rw [h] at hb
  have hz : (1 : Nat).testBit 0 = true := by decide
  have hp : (1 : Nat).testBit (k - 1) = true := hb.symm.trans hz
  have hi := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hp
  omega

namespace MapOrder

theorem cycle_involution (values : List Int) (f : Nat → Nat)
    (bound : ∀ i, i < values.length → f i < values.length)
    (contents : ∀ i, i < values.length → values.getD i (-1) = Int.ofNat (f i))
    (inverse : ∀ i, i < values.length → f (f i) = i)
    (i : Nat) (hi : i < values.length) :
    Casper.ReorderFamily.cycleOrder values i =
      .found (if f i = i then 1 else 2) := by
  have hlen : 0 < values.length := by omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : values.length ≠ 0)
  have hget := contents i hi
  have hget2 := contents (f i) (bound i hi)
  simp only [List.getD] at hget hget2
  have hbound : ¬m + 1 ≤ f i := by have := bound i hi; omega
  by_cases hf : f i = i
  · simp [Casper.ReorderFamily.cycleOrder, Casper.ReorderFamily.cycleWalk,
      hget, hf]
  · have hne : (f i : Int) ≠ (i : Int) := by omega
    have hnonneg : ¬(f i : Int) < 0 := by omega
    simp [Casper.ReorderFamily.cycleOrder, hm, Casper.ReorderFamily.cycleWalk,
      hget, hget2, inverse i hi, hne, hnonneg, hf, hbound]

theorem fold_two (values : List Int) (starts : List Nat) :
    (∀ i ∈ starts, Casper.ReorderFamily.cycleOrder values i = .found 1 ∨
      Casper.ReorderFamily.cycleOrder values i = .found 2) →
    Casper.ReorderFamily.orderFold values starts 2 = .found 2 := by
  induction starts with
  | nil => intro _; rfl
  | cons i rest ih =>
    intro cycles
    have tail : ∀ j ∈ rest, Casper.ReorderFamily.cycleOrder values j = .found 1 ∨
        Casper.ReorderFamily.cycleOrder values j = .found 2 := by
      intro j hj
      exact cycles j (List.mem_cons_of_mem i hj)
    rcases cycles i (by simp) with hc | hc
    · simpa [Casper.ReorderFamily.orderFold, hc] using ih tail
    · simpa [Casper.ReorderFamily.orderFold, hc] using ih tail

theorem fold_one_moved (values : List Int) (starts : List Nat) :
    (∀ i ∈ starts, Casper.ReorderFamily.cycleOrder values i = .found 1 ∨
      Casper.ReorderFamily.cycleOrder values i = .found 2) →
    (∃ i ∈ starts, Casper.ReorderFamily.cycleOrder values i = .found 2) →
    Casper.ReorderFamily.orderFold values starts 1 = .found 2 := by
  induction starts with
  | nil => intro _ h; simp at h
  | cons i rest ih =>
    intro cycles moved
    have tail : ∀ j ∈ rest, Casper.ReorderFamily.cycleOrder values j = .found 1 ∨
        Casper.ReorderFamily.cycleOrder values j = .found 2 := by
      intro j hj
      exact cycles j (List.mem_cons_of_mem i hj)
    rcases cycles i (by simp) with hc | hc
    · obtain ⟨j, hj, hmove⟩ := moved
      have hjrest : j ∈ rest := by
        rcases List.mem_cons.mp hj with heq | hjrest
        · subst j
          simp [hc] at hmove
        · exact hjrest
      simpa [Casper.ReorderFamily.orderFold, hc] using ih tail ⟨j, hjrest, hmove⟩
    · simpa [Casper.ReorderFamily.orderFold, hc] using fold_two values rest tail

theorem permutation_of_involution (values : List Int) (f : Nat → Nat)
    (bound : ∀ i, i < values.length → f i < values.length)
    (contents : ∀ i, i < values.length → values.getD i (-1) = Int.ofNat (f i))
    (inverse : ∀ i, i < values.length → f (f i) = i) :
    Casper.ReorderFamily.permutation values = true := by
  unfold Casper.ReorderFamily.permutation
  rw [List.all_eq_true]
  intro i hi
  have hi' : i < values.length := List.mem_range.mp hi
  have hfi : f i < values.length := bound i hi'
  have hget := contents (f i) hfi
  rw [inverse i hi'] at hget
  have hmem : Int.ofNat i ∈ values := by
    rw [← hget]
    simp [List.getD, hfi]
  exact List.contains_iff_mem.mpr hmem

theorem compute_involution_two (values : List Int) (f : Nat → Nat)
    (bound : ∀ i, i < values.length → f i < values.length)
    (contents : ∀ i, i < values.length → values.getD i (-1) = Int.ofNat (f i))
    (inverse : ∀ i, i < values.length → f (f i) = i)
    (moved : ∃ i, i < values.length ∧ f i ≠ i) :
    Casper.ReorderFamily.computeOrder values = .found 2 := by
  unfold Casper.ReorderFamily.computeOrder
  rw [permutation_of_involution values f bound contents inverse]
  simp only [↓reduceIte]
  apply fold_one_moved
  · intro i hi
    have hs : i < values.length := List.mem_range.mp hi
    have hc := cycle_involution values f bound contents inverse i hs
    by_cases hf : f i = i
    · exact Or.inl (by simpa [hf] using hc)
    · exact Or.inr (by simpa [hf] using hc)
  · obtain ⟨i, hi, hm⟩ := moved
    refine ⟨i, List.mem_range.mpr hi, ?_⟩
    simpa [hm] using cycle_involution values f bound contents inverse i hi

end MapOrder

theorem evenMap_order (k : Nat) :
    Casper.ReorderFamily.computeOrder (evenMap k) = .found (if k ≤ 1 then 1 else 2) := by
  by_cases hk : k ≤ 1
  · have hcases : k = 0 ∨ k = 1 := by omega
    rcases hcases with rfl | rfl <;> decide
  · have hk2 : 2 ≤ k := by omega
    simp only [hk, ↓reduceIte]
    apply MapOrder.compute_involution_two (evenMap k) (reverseBits k)
    · intro i _
      simpa [evenMap_length] using reverseBits_bound k i
    · intro i hi
      exact evenMap_getD k i (by simpa [evenMap_length] using hi)
    · intro i hi
      exact reverseBits_involutive k i (by simpa [evenMap_length] using hi)
    · refine ⟨1, ?_, reverseBits_one_moves k hk2⟩
      simpa [evenMap_length] using two_pow_gt_one k (by omega)

theorem oddMap_order (k : Nat) :
    Casper.ReorderFamily.computeOrder (oddMap k) = .found (if k = 0 then 1 else 2) := by
  by_cases hk : k = 0
  · subst k; decide
  · simp only [hk, ↓reduceIte]
    apply MapOrder.compute_involution_two (oddMap k) (oddIndex k)
    · intro i _
      simpa [oddMap_length] using oddIndex_bound k i
    · intro i hi
      exact oddMap_getD k i (by simpa [oddMap_length] using hi)
    · intro i hi
      exact oddIndex_involutive k i (by simpa [oddMap_length] using hi)
    · refine ⟨0, ?_, ?_⟩
      · simpa [oddMap_length] using Nat.two_pow_pos k
      · rw [oddIndex_zero]
        have hp := two_pow_gt_one k (by omega)
        omega

theorem evenMap_zero : evenMap 0 = [0] := by decide
theorem oddMap_zero : oddMap 0 = [0] := by decide
theorem evenMap_one : evenMap 1 = [0, 1] := by decide
theorem oddMap_one : oddMap 1 = [1, 0] := by decide
theorem evenMap_two : evenMap 2 = [0, 2, 1, 3] := by decide
theorem oddMap_two : oddMap 2 = [3, 1, 2, 0] := by decide

end Casper.BiRealUnscr2x
