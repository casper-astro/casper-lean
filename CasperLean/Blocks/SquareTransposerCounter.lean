import CasperLean.Blocks.SquareTransposerArithmetic
import CasperLean.Blocks.SquareTransposerHistory

/-!
The represented down counter uses the repository's explicit reset-before-enable
primitive convention. The source does not prove vendor priority; that bridge is
separate. Its contract counts input service clocks after the last reset.
-/

namespace Casper.Blocks.SquareTransposer

/-- Input-side clock history after the last reset; the reset clock is excluded. -/
def epochClocks (enable reset : Nat → Bool) (t : Nat) : List Nat :=
  (((List.range t).reverse).takeWhile (fun s => !(reset s))).filter enable

def epochCount (enable reset : Nat → Bool) (t : Nat) : Nat :=
  (epochClocks enable reset t).length

/-- Executable counter state before the current clock. -/
def counterRun (N : Nat) (enable reset : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 =>
      if reset t then 0
      else if enable t then (counterRun N enable reset t + N - 1) % N
      else counterRun N enable reset t

theorem epochClocks_succ (enable reset : Nat → Bool) (t : Nat) :
    epochClocks enable reset (t + 1) =
      if reset t then [] else
        if enable t then t :: epochClocks enable reset t else epochClocks enable reset t := by
  cases hr : reset t <;> cases he : enable t <;>
    simp [epochClocks, List.range_succ, hr, he]

theorem epochCount_succ (enable reset : Nat → Bool) (t : Nat) :
    epochCount enable reset (t + 1) =
      if reset t then 0 else
        if enable t then epochCount enable reset t + 1 else epochCount enable reset t := by
  unfold epochCount
  rw [epochClocks_succ]
  cases reset t <;> cases enable t <;> simp

/-- A closed input-history specification, independent of the counter recurrence. -/
theorem counterRun_history {N : Nat} (hN : 0 < N)
    (enable reset : Nat → Bool) (t : Nat) :
    counterRun N enable reset t = negResidue N (epochCount enable reset t) := by
  induction t with
  | zero => simp [counterRun, epochCount, epochClocks, negResidue_zero]
  | succ t ih =>
      rw [counterRun, epochCount_succ]
      cases hr : reset t <;> cases he : enable t <;>
        simp [ih, negResidue_zero, negResidue_succ_mod hN]

theorem counterRun_bounded {N : Nat} (hN : 0 < N)
    (enable reset : Nat → Bool) (t : Nat) : counterRun N enable reset t < N := by
  rw [counterRun_history hN]
  exact negResidue_lt hN

theorem counter_reset_priority (N : Nat) (enable reset : Nat → Bool)
    (t : Nat) (hr : reset t = true) : counterRun N enable reset (t + 1) = 0 := by
  simp [counterRun, hr]

theorem counter_stall (N : Nat) (enable reset : Nat → Bool)
    (t : Nat) (hr : reset t = false) (he : enable t = false) :
    counterRun N enable reset (t + 1) = counterRun N enable reset t := by
  simp [counterRun, hr, he]

theorem epochCount_no_reset (enable : Nat → Bool) (t : Nat) :
    epochCount enable (fun _ => false) t = (acceptedBefore enable t).length := by
  induction t with
  | zero => simp [epochCount, epochClocks, acceptedBefore]
  | succ t ih =>
      rw [epochCount_succ, acceptedBefore_succ]
      cases enable t <;> simp [ih]

theorem counter_no_reset {N : Nat} (hN : 0 < N) (enable : Nat → Bool) (t : Nat) :
    counterRun N enable (fun _ => false) t =
      negResidue N (acceptedBefore enable t).length := by
  rw [counterRun_history hN, epochCount_no_reset]

theorem counter_continuous {N : Nat} (hN : 0 < N) (t : Nat) :
    counterRun N (fun _ => true) (fun _ => false) t = negResidue N t := by
  rw [counter_no_reset hN]
  have hcount : ∀ t, (acceptedBefore (fun _ => true) t).length = t := by
    intro s
    induction s with
    | zero => simp [acceptedBefore_zero]
    | succ s ih => simp [acceptedBefore_succ, ih]
  rw [hcount]

/-- Reset while stalled changes phase: this distinguishes reset priority from
an enable-first counter and is not a never-enabled witness. -/
theorem reset_while_stalled_witness :
    counterRun 4 (fun t => decide (t = 0)) (fun t => decide (t = 1)) 1 = 3 ∧
    counterRun 4 (fun t => decide (t = 0)) (fun t => decide (t = 1)) 2 = 0 := by
  decide

end Casper.Blocks.SquareTransposer
