/- Exact state trace and synchronous wrap law of the actual Count-Limited library. -/
import CasperLean.Blocks.Delay

namespace Casper.Blocks
open Casper.HW

/-- The enable test used by the actual counter, including missing enables. -/
def countLimitedEnabled (en : Bool) (ins : Array (Array (Option TV))) (t : ℕ) : Bool :=
  !en || (match (ins.getD 0 #[]).getD t none with
    | some v => v.bits != 0 | none => false)

/-- Counter state before cycle t, preserving the original finite-width transition. -/
def countLimitedState (w lim : ℕ) (en : Bool) (ins : Array (Array (Option TV))) : ℕ → ℕ
  | 0 => 0
  | t+1 => if countLimitedEnabled en ins t then
      if countLimitedState w lim en ins t = lim then 0
      else (countLimitedState w lim en ins t + 1) % 2^w
    else countLimitedState w lim en ins t

private theorem countLimited_fold (w lim : ℕ) (en : Bool)
    (ins : Array (Array (Option TV))) (n : ℕ) :
    (List.range n).foldl (fun st t =>
      (if countLimitedEnabled en ins t then
        if st.1 = lim then 0 else (st.1+1)%2^w else st.1,
       st.2.push (some (⟨{w:=w},st.1⟩ : TV)))) (0,#[]) =
    (countLimitedState w lim en ins n,
     (List.range n).toArray.map fun t => some (⟨{w:=w},countLimitedState w lim en ins t⟩ : TV)) := by
  induction n with
  | zero => simp [countLimitedState]
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,ih]
    simp only [List.foldl_cons,List.foldl_nil,countLimitedState]
    congr 1
    apply Array.toList_inj.mp
    simp

/-- Complete output of the original fold, including enabled or missing-input operation. -/
theorem countLimitedSem_eq (w lim : ℕ) (en : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    countLimitedSem w lim en ins T =
      #[(List.range (T+1)).toArray.map fun t =>
        some ⟨{w:=w},countLimitedState w lim en ins t⟩] := by
  exact congrArg (fun p : ℕ × Array (Option TV) => #[p.2])
    (countLimited_fold w lim en ins (T+1))

/-- With a fitting limit and no enable port, the original counter wraps at lim+1. -/
theorem countLimitedState_sync (w lim : ℕ) (hlim : lim < 2^w)
    (ins : Array (Array (Option TV))) (t : ℕ) :
    countLimitedState w lim false ins t = t%(lim+1) := by
  induction t with
  | zero => simp [countLimitedState]
  | succ t ih =>
    simp only [countLimitedState,countLimitedEnabled,Bool.not_false,Bool.true_or,↓reduceIte,ih]
    have hb := Nat.mod_lt t (by omega : 0 < lim+1)
    have hsucc : (t+1)%(lim+1) = (t%(lim+1)+1)%(lim+1) :=
      (Nat.mod_add_mod t (lim+1) 1).symm
    rw [hsucc]
    by_cases he : t%(lim+1) = lim
    · simp [he]
    · have hlt : t%(lim+1)+1 < 2^w := by omega
      have hnlt : t%(lim+1)+1 < lim+1 := by omega
      rw [ite_eq_right he,Nat.mod_eq_of_lt hlt,Nat.mod_eq_of_lt hnlt]

/-- Full synchronous output array of the actual counter library. -/
theorem countLimitedSem_sync (w lim : ℕ) (hlim : lim < 2^w)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    countLimitedSem w lim false ins T =
      #[(List.range (T+1)).toArray.map fun t => some ⟨{w:=w},t%(lim+1)⟩] := by
  rw [countLimitedSem_eq]
  simp only [countLimitedState_sync w lim hlim ins]

/-- Finite-prefix sample interface for composing the actual synchronous counter. -/
theorem countLimitedSem_sync_value (w lim T t : ℕ) (hlim : lim < 2^w)
    (ins : Array (Array (Option TV))) (ht : t ≤ T) :
    ((countLimitedSem w lim false ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w:=w},t%(lim+1)⟩ := by
  rw [countLimitedSem_sync w lim hlim ins T]
  simp [show t < T+1 by omega]

end Casper.Blocks
