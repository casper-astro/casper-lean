/- Exact marker timing for an isolated sync with continuous enable. -/
import CasperLean.Reorder.HW.Marker

namespace Casper.Blocks

/-- The real sync-delay counter loads on the isolated marker and counts down
on every following cycle, independently of data and initial RAM contents. -/
theorem reorderImpulse_sync_count {N ni : ℕ} [NeZero N] {α : Type}
    (c : Reorder.HW.Cfg N ni α) (t0 Pd : ℕ)
    (hs : ∀ t, c.sync t=decide (t=t0)) (he : ∀ t, c.en t=true) (t : ℕ) :
    c.cc Pd t=if t ≤ t0 then 0 else N-(t-(t0+1)) := by
  induction t with
  | zero => simp [Reorder.HW.Cfg.cc_zero]
  | succ t ih =>
    rw [c.cc_succ,hs,he,ih]
    by_cases ht : t=t0
    · subst t
      simp
    · by_cases hlt : t<t0
      · simp [show t ≤ t0 by omega,show t+1 ≤ t0 by omega,ht]
      · simp only [show ¬t ≤ t0 by omega,show ¬t+1 ≤ t0 by omega,
          ↓reduceIte,ht,decide_false,Bool.false_eq_true,Bool.and_true]
        split_ifs <;> simp_all <;> omega

/-- Exact output impulse, including startup and the complete source sync path.
The marker is one cycle before the next frame's first data sample. -/
theorem reorderImpulse_syncOut {N ni : ℕ} [NeZero N] {α : Type}
    (c : Reorder.HW.Cfg N ni α) (t0 Pd L2 : ℕ)
    (hs : ∀ t, c.sync t=decide (t=t0)) (he : ∀ t, c.en t=true) (t : ℕ) :
    c.syncOut Pd L2 t=decide (t=t0+N+Pd+L2) := by
  have hN : 0<N := Nat.pos_of_ne_zero (NeZero.ne N)
  by_cases ht : t<Pd+L2
  · rw [c.syncOut_fill Pd L2 t ht]
    simp [show t≠t0+N+Pd+L2 by omega]
  · have h := c.syncOut_at Pd L2 (t-(Pd+L2))
    rw [show t-(Pd+L2)+(Pd+L2)=t by omega,
      reorderImpulse_sync_count c t0 Pd hs he] at h
    rw [h]
    split_ifs <;> simp_all <;> omega

end Casper.Blocks
