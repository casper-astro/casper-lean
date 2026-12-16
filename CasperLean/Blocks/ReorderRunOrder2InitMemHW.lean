/- The initialized source SPRAM trace refines the hardware memory recurrence. -/
import CasperLean.Blocks.ReorderRunOrder2InitMemCore

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

theorem rdoInitState_memory_size (N : ℕ) (init : Ty → List ℕ)
    (ins : Array (Array (Option TV))) (t : ℕ) :
    (rdoInitState N init ins t).1.size=N := by
  induction t with
  | zero => simp [rdoInitState]
  | succ t ih =>
    simp only [rdoInitState,rdoInitStep]
    split <;> try { simp [ih] }
    split_ifs <;> simp [Array.size_setIfInBounds,ih]

theorem rdoInitState_hwMem {N : ℕ} [NeZero N]
    (init : Ty → List ℕ) (ins : Array (Array (Option TV)))
    (T : ℕ) (ty aty wty : Ty)
    (ram0 : Fin N → ℕ) (addr : ℕ → Fin N) (data : ℕ → ℕ) (we : ℕ → Bool)
    (hinit : ∀ a : Fin N, (init ty).getD a.val 0=ram0 a)
    (ha : ∀ s≤T, spramInput ins 0 s=some ⟨aty,(addr s).val⟩)
    (hd : ∀ s≤T, spramInput ins 1 s=some ⟨ty,data s⟩)
    (hw : ∀ s≤T, spramInput ins 2 s=some ⟨wty,reorderBit (we s)⟩)
    (t : ℕ) (ht : t≤T+1) (a : Fin N) :
    (rdoInitState N init ins t).1[a.val]! =
      Reorder.HW.mem ram0 we addr data t a := by
  have hty : spramInitialTy ins=ty := by
    simp [spramInitialTy,hd 0 (by omega)]
  induction t with
  | zero =>
    simpa [rdoInitState,Reorder.HW.mem,show a.val<N from a.isLt,hty] using hinit a
  | succ t ih =>
    have ht' : t≤T := by omega
    rw [rdoInitState,Reorder.HW.mem_succ]
    simp only [rdoInitStep]
    rw [ha t ht',hd t ht',hw t ht']
    dsimp
    rw [Nat.mod_eq_of_lt (addr t).isLt]
    cases he : we t
    · simp [reorderBit,ih (by omega)]
    · simp [reorderBit]
      by_cases haddr : addr t=a
      · subst a
        change ((rdoInitState N init ins t).1.set! (addr t).val (data t))[(addr t).val]! = _
        rw [Array.getElem!_set!_self _ _ _
          (by rw [rdoInitState_memory_size]; exact (addr t).isLt)]
        simp [Function.update_self]
      · have hne : (addr t).val≠a.val := by intro hh; exact haddr (Fin.ext hh)
        change ((rdoInitState N init ins t).1.set! (addr t).val (data t))[a.val]! = _
        rw [Array.getElem!_set!_ne _ _ _ _ hne]
        simp [Function.update_of_ne (Ne.symm haddr),ih (by omega)]

theorem rdoInitState_hwRead {N : ℕ} [NeZero N]
    (init : Ty → List ℕ) (ins : Array (Array (Option TV)))
    (T : ℕ) (ty aty wty : Ty)
    (ram0 : Fin N → ℕ) (addr : ℕ → Fin N) (data : ℕ → ℕ) (we : ℕ → Bool)
    (hinit : ∀ a : Fin N, (init ty).getD a.val 0=ram0 a)
    (ha : ∀ s≤T, spramInput ins 0 s=some ⟨aty,(addr s).val⟩)
    (hd : ∀ s≤T, spramInput ins 1 s=some ⟨ty,data s⟩)
    (hw : ∀ s≤T, spramInput ins 2 s=some ⟨wty,reorderBit (we s)⟩)
    (t : ℕ) (ht : t≤T) :
    (rdoInitState N init ins (t+1)).2[t]?.getD none =
      some ⟨ty,Reorder.HW.mem ram0 we addr data t (addr t)⟩ := by
  have hty : spramInitialTy ins=ty := by
    simp [spramInitialTy,hd 0 (by omega)]
  rw [rdoInitState]
  simp only [rdoInitStep]
  rw [ha t ht,hd t ht,hw t ht]
  dsimp
  simp [hty,Nat.mod_eq_of_lt (addr t).isLt, rdoInitState_reads_size]
  rw [← rdoInitState_hwMem init ins T ty aty wty ram0 addr data we hinit ha hd hw t
    (by omega) (addr t)]
  rw [Array.getElem_push]
  simp only [rdoInitState_reads_size,lt_self_iff_false,↓reduceDIte]
  simp [getElem!_pos, rdoInitState_memory_size]

theorem spramInitSem_hw {N : ℕ} [NeZero N]
    (init : Ty → List ℕ) (ins : Array (Array (Option TV)))
    (T L t : ℕ) (ty aty wty : Ty)
    (ram0 : Fin N → ℕ) (addr : ℕ → Fin N) (data : ℕ → ℕ) (we : ℕ → Bool)
    (hinit : ∀ a : Fin N, (init ty).getD a.val 0=ram0 a)
    (ha : ∀ s≤T, spramInput ins 0 s=some ⟨aty,(addr s).val⟩)
    (hd : ∀ s≤T, spramInput ins 1 s=some ⟨ty,data s⟩)
    (hw : ∀ s≤T, spramInput ins 2 s=some ⟨wty,reorderBit (we s)⟩)
    (ht : t≤T) :
    ((spramInitSem N L init ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨ty,Reorder.HW.spram L 0 ram0 we addr data t⟩ := by
  have hty : spramInitialTy ins=ty := by
    simp [spramInitialTy,hd 0 (by omega)]
  rw [rdoInitSem_sample N L T t init ins ht]
  by_cases h : t<L
  · simp [h,hty,Reorder.HW.spram,Reorder.HW.dly,show ¬ L≤t by omega]
  · simp only [h,↓reduceIte]
    rw [rdoInitState_hwRead init ins T ty aty wty ram0 addr data we hinit ha hd hw (t-L) (by omega)]
    simp [Reorder.HW.spram,Reorder.HW.dly,show L≤t by omega]

end Casper.Blocks
