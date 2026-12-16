/- Arbitrary initialized RAM contents disappear only after actual writes.
No numerical assumption about the source initializer is used. -/
import CasperLean.Blocks.ReorderRunOrder2InitMemHW

namespace Reorder.HW

/-- A written location no longer depends on the initial contents, even if later
writes revisit it. The observation is before the current cycle's write. -/
theorem mem_initial_independent {N : ℕ} {β : Type}
    (m₁ m₂ : Fin N → β) (we : ℕ → Bool) (addr : ℕ → Fin N) (din : ℕ → β)
    (t : ℕ) (a : Fin N) (hw : ∃ s < t, we s = true ∧ addr s = a) :
    mem m₁ we addr din t a = mem m₂ we addr din t a := by
  induction t with
  | zero => obtain ⟨s, hs, _⟩ := hw; omega
  | succ t ih =>
    rw [mem_succ, mem_succ]
    by_cases hwe : we t = true
    · simp only [hwe, ↓reduceIte]
      by_cases ha : a = addr t
      · subst a; simp
      · rw [Function.update_of_ne ha, Function.update_of_ne ha]
        apply ih
        obtain ⟨s, hs, he, had⟩ := hw
        refine ⟨s, ?_, he, had⟩
        by_contra hn
        have : s = t := by omega
        subst s
        exact ha had.symm
    · simp only [hwe, Bool.false_eq_true, ↓reduceIte]
      apply ih
      obtain ⟨s, hs, he, had⟩ := hw
      refine ⟨s, ?_, he, had⟩
      by_contra hn
      have : s = t := by omega
      subst s
      exact hwe he

/-- A last write determines the exact value, with arbitrary initial RAM. -/
theorem mem_last_write {N : ℕ} {β : Type}
    (m₀ : Fin N → β) (we : ℕ → Bool) (addr : ℕ → Fin N) (din : ℕ → β)
    (s t : ℕ) (hst : s < t) (hw : we s = true)
    (hn : ∀ u, s < u → u < t → we u = true → addr u ≠ addr s) :
    mem m₀ we addr din t (addr s) = din s := by
  rw [mem_stable m₀ we addr din (addr s) (s+1) t (by omega)
    (fun u hu hut => hn u (by omega) hut), mem_succ]
  simp [hw]

private theorem mod_next_ne (N s k : ℕ) (hN : 0 < N) (hk : 0 < k) (hkn : k < N) :
    (s+k)%N ≠ s%N := by
  have hb := Nat.mod_lt s hN
  rw [← Nat.mod_add_mod]
  by_cases h : s%N+k < N
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod (by omega : N ≤ s%N+k),
      Nat.mod_eq_of_lt (by omega : s%N+k-N < N)]
    omega

/-- After one full tour, an always-writing cyclic RAM returns the previous
tour's data. This is read-before-write, so the threshold is `N`, not `N-1`. -/
theorem mem_cyclic_after {N : ℕ} [NeZero N] {β : Type}
    (m₀ : Fin N → β) (din : ℕ → β) (t : ℕ) (ht : N ≤ t) :
    mem m₀ (fun _ => true) (fun s => ⟨s%N, Nat.mod_lt _ (NeZero.pos N)⟩)
      din t ⟨t%N, Nat.mod_lt _ (NeZero.pos N)⟩ = din (t-N) := by
  let addr : ℕ → Fin N := fun s => ⟨s%N, Nat.mod_lt _ (NeZero.pos N)⟩
  have ha : addr (t-N) = addr t := by
    apply Fin.ext
    change (t-N)%N = t%N
    conv_rhs => rw [← Nat.sub_add_cancel ht]
    simp
  change mem m₀ (fun _ => true) addr din t (addr t) = _
  rw [← ha]
  apply mem_last_write m₀ (fun _ => true) addr din (t-N) t (by have := NeZero.pos N; omega) rfl
  intro u hu hut _ he
  have hev := congrArg Fin.val he
  change u%N = (t-N)%N at hev
  have hm := mod_next_ne N (t-N) (u-(t-N)) (NeZero.pos N) (by omega) (by omega)
  rw [Nat.add_sub_of_le (by omega : t-N ≤ u)] at hm
  exact hm hev

/-- Front registers and a registered read port add to the washout threshold. -/
theorem spram_cyclic_fan_after {N : ℕ} [NeZero N] {β : Type}
    (m₀ : Fin N → β) (din : ℕ → β) (z : β) (F L t : ℕ)
    (ht : N+F+L ≤ t) :
    spram L z m₀ (dly F false (fun _ => true))
      (dly F 0 (fun s => ⟨s%N, Nat.mod_lt _ (NeZero.pos N)⟩))
      (dly F z din) t = din (t-(N+F+L)) := by
  rw [spram_fan L F z m₀ _ _ din 0 t (by omega)]
  unfold spram
  rw [dly_of_le _ _ (by omega : L+F ≤ t), mem_cyclic_after m₀ din (t-(L+F)) (by omega)]
  congr 1
  omega

end Reorder.HW

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Actual initialized SPRAM is independent of its initializer at a read whose
address has already been written. Optional-stream behavior outside the stated
finite typed prefix is unrestricted. -/
theorem spramInitSem_initial_independent {N : ℕ} [NeZero N]
    (init₁ init₂ : Ty → List ℕ) (ins : Array (Array (Option TV)))
    (T L t : ℕ) (ty aty wty : Ty)
    (addr : ℕ → Fin N) (data : ℕ → ℕ) (we : ℕ → Bool)
    (ha : ∀ s ≤ T, spramInput ins 0 s = some ⟨aty,(addr s).val⟩)
    (hd : ∀ s ≤ T, spramInput ins 1 s = some ⟨ty,data s⟩)
    (hw : ∀ s ≤ T, spramInput ins 2 s = some ⟨wty,reorderBit (we s)⟩)
    (ht : t ≤ T) (hL : L ≤ t)
    (hwrite : ∃ s < t-L, we s = true ∧ addr s = addr (t-L)) :
    ((spramInitSem N L init₁ ins T)[0]?.bind (·[t]?)).getD none =
      ((spramInitSem N L init₂ ins T)[0]?.bind (·[t]?)).getD none := by
  rw [spramInitSem_hw init₁ ins T L t ty aty wty
      (fun a => (init₁ ty).getD a.val 0) addr data we (fun _ => rfl) ha hd hw ht,
    spramInitSem_hw init₂ ins T L t ty aty wty
      (fun a => (init₂ ty).getD a.val 0) addr data we (fun _ => rfl) ha hd hw ht]
  simp only [Reorder.HW.spram, Reorder.HW.dly, hL, ↓reduceIte]
  rw [Reorder.HW.mem_initial_independent _ _ we addr data (t-L) (addr (t-L)) hwrite]

/-- Actual read-before-write RAM returns the last word written at the sampled
address. The initial contents are wholly arbitrary. -/
theorem spramInitSem_last_write {N : ℕ} [NeZero N]
    (init : Ty → List ℕ) (ins : Array (Array (Option TV)))
    (T L t s : ℕ) (ty aty wty : Ty)
    (addr : ℕ → Fin N) (data : ℕ → ℕ) (we : ℕ → Bool)
    (ha : ∀ u ≤ T, spramInput ins 0 u = some ⟨aty,(addr u).val⟩)
    (hd : ∀ u ≤ T, spramInput ins 1 u = some ⟨ty,data u⟩)
    (hw : ∀ u ≤ T, spramInput ins 2 u = some ⟨wty,reorderBit (we u)⟩)
    (ht : t ≤ T) (hL : L ≤ t) (hst : s < t-L)
    (hwrite : we s = true) (haddr : addr s = addr (t-L))
    (hlast : ∀ u, s < u → u < t-L → we u = true → addr u ≠ addr s) :
    ((spramInitSem N L init ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨ty,data s⟩ := by
  rw [spramInitSem_hw init ins T L t ty aty wty
    (fun a => (init ty).getD a.val 0) addr data we (fun _ => rfl) ha hd hw ht]
  simp only [Reorder.HW.spram, Reorder.HW.dly, hL, ↓reduceIte]
  rw [← haddr, Reorder.HW.mem_last_write _ we addr data s (t-L) hst hwrite hlast]

/-- The actual initialized RAM fold with source-aligned address/data/write
registers washes out after depth + front latency + read latency. This theorem
makes no claim about the initializer's numerical value, or about a banked
initializer's source translation. -/
theorem spramInitSem_cyclic_fan_after {N : ℕ} [NeZero N]
    (init : Ty → List ℕ) (ins : Array (Array (Option TV)))
    (F L T t : ℕ) (ty aty wty : Ty) (data : ℕ → ℕ)
    (ha : ∀ s ≤ T, spramInput ins 0 s =
      some ⟨aty,delayed F 0 (fun u => u%N) s⟩)
    (hd : ∀ s ≤ T, spramInput ins 1 s = some ⟨ty,delayed F 0 data s⟩)
    (hw : ∀ s ≤ T, spramInput ins 2 s =
      some ⟨wty,delayed F 0 (fun _ => 1) s⟩)
    (ht : t ≤ T) (hsettled : N+F+L ≤ t) :
    ((spramInitSem N L init ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨ty,data (t-(N+F+L))⟩ := by
  let addr : ℕ → Fin N := fun s => ⟨s%N,Nat.mod_lt _ (NeZero.pos N)⟩
  have ha' : ∀ s ≤ T, spramInput ins 0 s =
      some ⟨aty,(Reorder.HW.dly F 0 addr s).val⟩ := by
    intro s hs
    rw [ha s hs]
    by_cases hf : F ≤ s <;> simp [Reorder.HW.dly,delayed,hf,addr]
  have hd' : ∀ s ≤ T, spramInput ins 1 s =
      some ⟨ty,Reorder.HW.dly F 0 data s⟩ := by
    intro s hs; simpa [Reorder.HW.dly,delayed] using hd s hs
  have hw' : ∀ s ≤ T, spramInput ins 2 s =
      some ⟨wty,reorderBit (Reorder.HW.dly F false (fun _ => true) s)⟩ := by
    intro s hs
    rw [hw s hs]
    by_cases hf : F ≤ s <;> simp [Reorder.HW.dly,delayed,hf,reorderBit]
  rw [spramInitSem_hw init ins T L t ty aty wty
    (fun a => (init ty).getD a.val 0) (Reorder.HW.dly F 0 addr)
    (Reorder.HW.dly F 0 data) (Reorder.HW.dly F false (fun _ => true))
    (fun _ => rfl) ha' hd' hw' ht]
  rw [Reorder.HW.spram_cyclic_fan_after _ data 0 F L t hsettled]

end Casper.Blocks
