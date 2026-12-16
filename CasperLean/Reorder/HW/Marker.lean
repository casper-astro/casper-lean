/-
  `sync_out` per drawing, T1 (stock = patched on `sync_out`), and the contract reading of a
  marker (C3.3, C3.3c).
-/
import CasperLean.Reorder.HW.SyncOut

namespace Reorder
namespace HW

/-! ### Contract position after a sync -/
section contract
variable {N : ℕ} [NeZero N] {α : Type}

theorem crun_pos_succ (hb : ℕ → Bool) (c0 : CS N α) (inp : ℕ → Inp α) (t : ℕ) :
    (crun hb c0 inp (t + 1)).pos =
      if (crun hb c0 inp t).kind (inp t) (hb t) = .epochStart then 0
      else (crun hb c0 inp t).posA (inp t) := by
  show ((crun hb c0 inp t).step (inp t) (hb t)).pos = _
  split_ifs with hk
  · rw [CS.step_of_epoch _ _ _ hk]
  · rw [CS.step_of_not_epoch _ _ _ hk]

theorem kind_of_nosync (cs : CS N α) (i : Inp α) (hb : Bool) (h : i.sync = false) :
    cs.kind i hb = .none := by simp [CS.kind, h]

/-- Without epoch starts the contract position counts enabled cycles modulo `N`. -/
theorem pos_count (hb : ℕ → Bool) (c0 : CS N α) (inp : ℕ → Inp α) (a : ℕ) :
    ∀ b, a ≤ b → (∀ x, a ≤ x → x < b → (crun hb c0 inp x).kind (inp x) (hb x) ≠ .epochStart) →
      (crun hb c0 inp b).pos.val = ((crun hb c0 inp a).pos.val + nen inp a b) % N := by
  intro b
  induction b with
  | zero =>
    intro h _; obtain rfl : a = 0 := by omega
    rw [nen_self, Nat.add_zero, Nat.mod_eq_of_lt (Fin.isLt _)]
  | succ b ih =>
    intro hab hno
    rcases Nat.eq_or_lt_of_le hab with h | h
    · rw [← h, nen_self, Nat.add_zero, Nat.mod_eq_of_lt (Fin.isLt _)]
    · rw [crun_pos_succ, if_neg (hno b (by omega) (by omega)), nen_succ _ (by omega)]
      have ih' := ih (by omega) (fun x h1 h2 => hno x h1 (by omega))
      unfold CS.posA
      have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
      split_ifs with he
      · rw [incr_val, ih', ← Nat.add_assoc, succ_mod _ _ hN0]
      · simp [ih']

/-- Position right after a sync, by the contract's reading of it. -/
theorem pos_after_sync (hb : ℕ → Bool) (c0 : CS N α) (inp : ℕ → Inp α) (t0 : ℕ) :
    ((crun hb c0 inp t0).kind (inp t0) (hb t0) = .aligned ∨
      (crun hb c0 inp t0).kind (inp t0) (hb t0) = .epochStart →
        (crun hb c0 inp (t0 + 1)).pos.val = 0) ∧
    ((crun hb c0 inp t0).kind (inp t0) (hb t0) = .gapBeforeLast →
        (crun hb c0 inp (t0 + 1)).pos.val = N - 1) := by
  constructor
  · rintro (hk | hk)
    · rw [crun_pos_succ, if_neg (by rw [hk]; decide)]
      unfold CS.kind at hk
      split_ifs at hk with h1 h2 h3 h4
      all_goals try cases hk
      all_goals (simp only [Bool.and_eq_true, decide_eq_true_eq] at h4; exact h4.2)
    · rw [crun_pos_succ, if_pos hk]; rfl
  · intro hk
    rw [crun_pos_succ, if_neg (by rw [hk]; decide)]
    unfold CS.kind at hk
    split_ifs at hk with h1 h2 h3
    all_goals try cases hk
    all_goals (simp only [Bool.and_eq_true, decide_eq_true_eq] at h3; exact h3.2)

end contract

namespace Cfg

variable {N ni : ℕ} {β : Type} [NeZero N] (c : Cfg N ni β)

/-! ### `sync_out` of each drawing (latency-matched to `valid`) -/

def ipSyncOut : ℕ → Bool := c.syncOut c.P (c.bl + c.fl)
def o2SyncOut : ℕ → Bool := c.syncOut c.o2P (c.bl + c.fl)
def dbSyncOut : ℕ → Bool := c.syncOut c.dbP (c.bl + 2 + c.fl)
def o1SyncOut : ℕ → Bool := c.syncOut c.o1P (c.bl + c.fl)

theorem syncOut_latency_matched :
    c.P + (c.bl + c.fl) = c.ipD ∧ c.o2P + (c.bl + c.fl) = c.o2D ∧
      c.dbP + (c.bl + 2 + c.fl) = c.dbD ∧ c.o1P + (c.bl + c.fl) = c.o1D := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  unfold dbD csp; omega

/-- **T1 (sync_out): stock and patched are identical**, for every drawing, every input. -/
theorem syncOut_variant (v' : Variant) (Pd L2 : ℕ) :
    ({ c with v := v' } : Cfg N ni β).syncOut Pd L2 = c.syncOut Pd L2 := by
  have h : ∀ s, ({ c with v := v' } : Cfg N ni β).sdeCnt Pd s = c.sdeCnt Pd s := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih => simp only [sdeCnt, ih]; rfl
  unfold syncOut
  funext t
  unfold dly
  split_ifs
  · simp only [h]
  · rfl

/-- **C3.3 (marker reading).** Let `t0` be a sync the contract reads as a boundary (aligned
  or an epoch start) and `e` the `N`-th enabled cycle after it, with no sync in between.
  Then the `sync_out` run attributed to `t0` ends exactly at the output of cycle `e`
  (`D` later, where `valid` is high), the first valid output at or after any cycle of the run
  is that of `e`, and `e` is the **last** element (position `N-1`) of its vector. -/
theorem C3_3 (hN : 2 ≤ N) (Pd L2 : ℕ) (hb : ℕ → Bool) (cur0 : Fin N → Fin ni → β)
    (t0 e : ℕ) (hs : c.sync t0 = true) (he : t0 < e) (hen : c.en e = true)
    (hcnt : nen c.inp (t0 + 1) e = N - 1) (hno : ∀ w, t0 < w → w < e → c.sync w = false)
    (hk : (crun hb (CS.init cur0) c.inp t0).kind (c.inp t0) (hb t0) = .aligned ∨
      (crun hb (CS.init cur0) c.inp t0).kind (c.inp t0) (hb t0) = .epochStart) :
    c.syncOut Pd L2 (e + (Pd + L2)) = true ∧ c.syncOut Pd L2 (e + 1 + (Pd + L2)) = false ∧
      (∀ u, t0 < u → u ≤ e → c.syncOut Pd L2 (u + (Pd + L2)) = true →
        ∀ w, u ≤ w → w < e → c.en w = false) ∧
      (crun hb (CS.init cur0) c.inp e).pos.val = N - 1 := by
  obtain ⟨h1, h2, h3⟩ := c.marker_end Pd L2 hN t0 e hs he hen hcnt hno
  refine ⟨h1, h2, h3, ?_⟩
  have hp0 := (pos_after_sync hb (CS.init cur0) c.inp t0).1 hk
  rw [pos_count hb (CS.init cur0) c.inp (t0 + 1) e (by omega)
    (fun x h1 h2 => by rw [kind_of_nosync _ _ _ (hno x (by omega) h2)]; decide), hp0, hcnt,
    Nat.zero_add, Nat.mod_eq_of_lt (by omega)]

/-- **C3.3c.** For a sync the contract reads as gap-before-last (C1.2c / C2.6) the same run
  ends on position `N-2`: `sync_out` announces one sample before the data boundary. -/
theorem C3_3c (hN : 2 ≤ N) (Pd L2 : ℕ) (hb : ℕ → Bool) (cur0 : Fin N → Fin ni → β)
    (t0 e : ℕ) (hs : c.sync t0 = true) (he : t0 < e) (hen : c.en e = true)
    (hcnt : nen c.inp (t0 + 1) e = N - 1) (hno : ∀ w, t0 < w → w < e → c.sync w = false)
    (hk : (crun hb (CS.init cur0) c.inp t0).kind (c.inp t0) (hb t0) = .gapBeforeLast) :
    c.syncOut Pd L2 (e + (Pd + L2)) = true ∧ c.syncOut Pd L2 (e + 1 + (Pd + L2)) = false ∧
      (crun hb (CS.init cur0) c.inp e).pos.val = N - 2 := by
  obtain ⟨h1, h2, -⟩ := c.marker_end Pd L2 hN t0 e hs he hen hcnt hno
  refine ⟨h1, h2, ?_⟩
  have hp0 := (pos_after_sync hb (CS.init cur0) c.inp t0).2 hk
  rw [pos_count hb (CS.init cur0) c.inp (t0 + 1) e (by omega)
    (fun x h1 h2 => by rw [kind_of_nosync _ _ _ (hno x (by omega) h2)]; decide), hp0, hcnt]
  rw [show N - 1 + (N - 1) = (N - 2) + N by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

end Cfg
end HW
end Reorder
