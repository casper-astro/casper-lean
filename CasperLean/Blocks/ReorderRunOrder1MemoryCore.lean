import CasperLean.Blocks.ReorderRunOrder1Counter
import CasperLean.Blocks.SpramProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

private theorem spramState_memory_size (N : ℕ) (ins : Array (Array (Option TV))) (t : ℕ) :
    (spramState N false ins t).1.size=N := by
  induction t with
  | zero => simp [spramState]
  | succ t ih =>
    simp only [spramState,spramAdvance]
    split <;> try { simp [ih] }
    split_ifs <;> simp [Array.size_setIfInBounds,ih]

theorem spramState_hwMem {N : ℕ} [NeZero N]
    (ins : Array (Array (Option TV))) (T : ℕ) (ty aty wty : Ty)
    (addr : ℕ → Fin N) (data : ℕ → ℕ) (we : ℕ → Bool)
    (ha : ∀ s≤T, spramInput ins 0 s=some ⟨aty,(addr s).val⟩)
    (hd : ∀ s≤T, spramInput ins 1 s=some ⟨ty,data s⟩)
    (hw : ∀ s≤T, spramInput ins 2 s=some ⟨wty,reorderBit (we s)⟩)
    (t : ℕ) (ht : t≤T+1) (a : Fin N) :
    (spramState N false ins t).1[a.val]! =
      Reorder.HW.mem (fun _ : Fin N => 0) we addr data t a := by
  induction t with
  | zero =>
    simp [spramState,Reorder.HW.mem,show a.val<N from a.isLt]
  | succ t ih =>
    have ht' : t≤T := by omega
    rw [spramState,Reorder.HW.mem_succ]
    simp only [spramAdvance,spramEnabled,spramInput_eq_sample]
    rw [← spramInput_eq_sample ins 0 t,← spramInput_eq_sample ins 1 t,
      ← spramInput_eq_sample ins 2 t]
    rw [ha t ht',hd t ht',hw t ht']
    simp only [Bool.not_false,Bool.true_or,↓reduceIte]
    rw [Nat.mod_eq_of_lt (addr t).isLt]
    cases he : we t
    · simp [reorderBit,ih (by omega)]
    · simp [reorderBit]
      by_cases haddr : addr t = a
      · subst a
        change ((spramState N false ins t).1.set! (addr t).val (data t))[(addr t).val]! = _
        rw [Array.getElem!_set!_self _ _ _
          (by rw [spramState_memory_size]; exact (addr t).isLt)]
        simp [Function.update_self]
      · have hne : (addr t).val ≠ a.val := by intro hh; exact haddr (Fin.ext hh)
        change ((spramState N false ins t).1.set! (addr t).val (data t))[a.val]! = _
        rw [Array.getElem!_set!_ne _ _ _ _ hne]
        simp [Function.update_of_ne (Ne.symm haddr),ih (by omega)]

theorem spramState_hwRead {N : ℕ} [NeZero N]
    (ins : Array (Array (Option TV))) (T : ℕ) (ty aty wty : Ty)
    (addr : ℕ → Fin N) (data : ℕ → ℕ) (we : ℕ → Bool)
    (ha : ∀ s≤T, spramInput ins 0 s=some ⟨aty,(addr s).val⟩)
    (hd : ∀ s≤T, spramInput ins 1 s=some ⟨ty,data s⟩)
    (hw : ∀ s≤T, spramInput ins 2 s=some ⟨wty,reorderBit (we s)⟩)
    (t : ℕ) (ht : t≤T) :
    (spramState N false ins (t+1)).2 =
      some ⟨ty,Reorder.HW.mem (fun _ : Fin N => 0) we addr data t (addr t)⟩ := by
  have hty : spramInitialTy ins=ty := by
    simp [spramInitialTy,hd 0 (by omega)]
  rw [spramState]
  simp only [spramAdvance]
  rw [ha t ht,hd t ht,hw t ht]
  simp [reorderBit,hty,Nat.mod_eq_of_lt (addr t).isLt,
    show (addr t).val < (spramState N false ins t).1.size by
      rw [spramState_memory_size]; exact (addr t).isLt]
  rw [← spramState_hwMem ins T ty aty wty addr data we ha hd hw t (by omega) (addr t)]
  exact (getElem!_pos _ _ (by
    rw [spramState_memory_size]; exact (addr t).isLt)).symm

theorem spramSem_hw {N : ℕ} [NeZero N]
    (ins : Array (Array (Option TV))) (T L t : ℕ) (ty aty wty : Ty)
    (addr : ℕ → Fin N) (data : ℕ → ℕ) (we : ℕ → Bool)
    (ha : ∀ s≤T, spramInput ins 0 s=some ⟨aty,(addr s).val⟩)
    (hd : ∀ s≤T, spramInput ins 1 s=some ⟨ty,data s⟩)
    (hw : ∀ s≤T, spramInput ins 2 s=some ⟨wty,reorderBit (we s)⟩)
    (ht : t≤T) :
    ((spramSem N L false ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨ty,Reorder.HW.spram L 0 (fun _ : Fin N => 0) we addr data t⟩ := by
  have hty : spramInitialTy ins=ty := by
    simp [spramInitialTy,hd 0 (by omega)]
  rw [spramSem_no_en_trace_value N L T t ins ht]
  by_cases h : t<L
  · simp [h,hty,Reorder.HW.spram,Reorder.HW.dly,show ¬ L≤t by omega]
  · simp only [h,↓reduceIte]
    rw [spramState_hwRead ins T ty aty wty addr data we ha hd hw (t-L) (by omega)]
    simp [Reorder.HW.spram,Reorder.HW.dly,show L≤t by omega]

end Casper.Blocks
