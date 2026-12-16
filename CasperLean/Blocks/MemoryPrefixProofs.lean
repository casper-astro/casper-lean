/- Finite-prefix congruence for the actual Count-Limited and SPRAM primitive semantics.
Used to discharge inport clipping when composing the static enabled RAM delay. -/
import CasperLean.Blocks.CountLimitedProofs
import CasperLean.Blocks.SpramProofs

namespace Casper.Blocks
open Casper.HW

theorem countLimitedState_prefix (w lim T : ℕ) (en : Bool)
    (ins other : Array (Array (Option TV)))
    (H : ∀ s≤T, spramInput ins 0 s=spramInput other 0 s)
    (t : ℕ) (ht : t≤T+1) :
    countLimitedState w lim en ins t=countLimitedState w lim en other t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have he : countLimitedEnabled en ins t=countLimitedEnabled en other t := by
      change (!en || (match spramInput ins 0 t with | some v => v.bits != 0 | none => false))=_
      rw [H t (by omega)]
      rfl
    simp only [countLimitedState,he,ih (by omega)]

theorem countLimitedSem_prefix (w lim T : ℕ) (en : Bool)
    (ins other : Array (Array (Option TV)))
    (H : ∀ s≤T, spramInput ins 0 s=spramInput other 0 s) :
    countLimitedSem w lim en ins T=countLimitedSem w lim en other T := by
  rw [countLimitedSem_eq,countLimitedSem_eq]
  apply congrArg (fun stream : Array (Option TV) => #[stream])
  apply Array.map_congr_left
  intro t ht
  have ht' : t<T+1 := by simpa using ht
  rw [countLimitedState_prefix w lim T en ins other H t (by omega)]

theorem spramState_prefix (depth T : ℕ) (en : Bool)
    (ins other : Array (Array (Option TV)))
    (H : ∀ j<4, ∀ s≤T, spramInput ins j s=spramInput other j s)
    (t : ℕ) (ht : t≤T+1) :
    spramState depth en ins t=spramState depth en other t := by
  have hty : spramInitialTy ins=spramInitialTy other := by
    unfold spramInitialTy
    rw [H 1 (by omega) 0 (by omega)]
  induction t with
  | zero => simp [spramState,hty]
  | succ t ih =>
    rw [spramState,spramState,ih (by omega)]
    simp only [spramAdvance,H 0 (by omega) t (by omega),H 1 (by omega) t (by omega),
      H 2 (by omega) t (by omega),H 3 (by omega) t (by omega),hty]

theorem spramSem_prefix (depth L T : ℕ) (en : Bool)
    (ins other : Array (Array (Option TV)))
    (H : ∀ j<4, ∀ s≤T, spramInput ins j s=spramInput other j s) :
    spramSem depth L en ins T=spramSem depth L en other T := by
  have hty : spramInitialTy ins=spramInitialTy other := by
    unfold spramInitialTy
    rw [H 1 (by omega) 0 (by omega)]
  rw [spramSem_trace,spramSem_trace]
  apply congrArg (fun stream : Array (Option TV) => #[stream])
  apply Array.map_congr_left
  intro t ht
  have ht' : t<T+1 := by simpa using ht
  by_cases hl : t<L
  · simp [hl,hty]
  · simp only [hl,↓reduceIte,Array.getD_eq_getD_getElem?,Array.getElem?_map,
      List.getElem?_toArray,List.getElem?_range (show t-L<T+1 by omega),Option.map_some,
      Option.getD_some]
    rw [spramState_prefix depth T en ins other H (t-L+1) (by omega)]

end Casper.Blocks
