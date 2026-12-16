/- Enabled transition-count law of the actual Count-Limited library. -/
import CasperLean.Blocks.CountLimitedProofs
import CasperLean.Blocks.DelayEnableLemmas

namespace Casper.Blocks
open Casper.HW

/-- The finite-width state counts enabled transitions, wrapping at the configured limit. -/
theorem countLimitedState_enabled (w lim T : ℕ) (hlim : lim < 2^w)
    (ins : Array (Array (Option TV))) (en : ℕ → Bool)
    (he : ∀ s ≤ T, countLimitedEnabled true ins s = en s) (t : ℕ) (ht : t ≤ T+1) :
    countLimitedState w lim true ins t = enabledCount en t % (lim+1) := by
  induction t with
  | zero => simp [countLimitedState,enabledCount]
  | succ t ih =>
    have ht' : t ≤ T := by omega
    rw [countLimitedState,he t ht',ih (by omega)]
    cases hen : en t
    · simp [enabledCount,hen]
    · simp only [↓reduceIte,enabledCount,hen]
      have hb := Nat.mod_lt (enabledCount en t) (by omega : 0 < lim+1)
      rw [show (enabledCount en t+1)%(lim+1) =
        (enabledCount en t%(lim+1)+1)%(lim+1) from (Nat.mod_add_mod _ _ _).symm]
      by_cases hh : enabledCount en t%(lim+1) = lim
      · simp [hh]
      · rw [ite_eq_right hh,Nat.mod_eq_of_lt (by omega : enabledCount en t%(lim+1)+1 < 2^w),
          Nat.mod_eq_of_lt (by omega : enabledCount en t%(lim+1)+1 < lim+1)]

/-- Actual counter output with a present Boolean enable prefix. -/
theorem countLimitedSem_enabled_value (w lim T t : ℕ) (hlim : lim < 2^w)
    (ins : Array (Array (Option TV))) (en : ℕ → Bool)
    (he : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none =
      some ⟨{w:=1,bool:=true},if en s then 1 else 0⟩) (ht : t ≤ T) :
    ((countLimitedSem w lim true ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=w},enabledCount en t%(lim+1)⟩ := by
  have hen : ∀ s ≤ T, countLimitedEnabled true ins s = en s := by
    intro s hs
    have hh : (ins.getD 0 #[]).getD s none = (ins[0]?.bind (·[s]?)).getD none := by
      cases h : ins[0]? <;> simp [Array.getD_eq_getD_getElem?,h]
    simp only [countLimitedEnabled,hh,he s hs]
    cases en s <;> rfl
  rw [countLimitedSem_eq]
  simp [show t < T+1 by omega,countLimitedState_enabled w lim T hlim ins en hen t (by omega)]

end Casper.Blocks
