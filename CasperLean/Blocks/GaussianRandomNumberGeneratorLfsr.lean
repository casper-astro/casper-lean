import Std

/-!
Exact four-bit-parallel register semantics for the Gaussian source's LFSRs.

The executable state is the vector of physical register bits.  The independent
specification is a scalar linear recurrence, addressed by the number of clocks
since the latest synchronous reset.  No distributional or independence premise
is used.  Source configuration and the downstream adder trees are separate.
-/

namespace Casper.GaussianRandomNumberGenerator

structure LfsrConfig where
  length : Nat
  tap0 : Nat
  tap1 : Nat
  tap2 : Nat
  tap3 : Nat
  tap0_bound : tap0 + 3 < length
  tap1_bound : tap1 + 3 < length
  tap2_bound : tap2 + 3 < length
  tap3_bound : tap3 + 3 < length
  seed : Fin length → Bool

abbrev LfsrState (c : LfsrConfig) := Fin c.length → Bool

def xor4 (a b c d : Bool) : Bool := (a.xor b).xor (c.xor d)

def feedback (c : LfsrConfig) (q : LfsrState c) (j : Fin 4) : Bool :=
  xor4
    (q ⟨c.tap0 + j.val, by have := c.tap0_bound; have := j.isLt; omega⟩)
    (q ⟨c.tap1 + j.val, by have := c.tap1_bound; have := j.isLt; omega⟩)
    (q ⟨c.tap2 + j.val, by have := c.tap2_bound; have := j.isLt; omega⟩)
    (q ⟨c.tap3 + j.val, by have := c.tap3_bound; have := j.isLt; omega⟩)

/-- One synchronous clock. Reset replaces every register; feedback is evaluated
from the old register vector and shifts four positions in a non-reset clock. -/
def lfsrStep (c : LfsrConfig) (reset : Bool) (q : LfsrState c) : LfsrState c :=
  fun i => if reset then c.seed i
    else if h : i.val + 4 < c.length then q ⟨i.val + 4, h⟩
    else feedback c q ⟨i.val + 4 - c.length, by have := i.isLt; omega⟩

def lfsrRun (c : LfsrConfig) (reset : Nat → Bool) : Nat → LfsrState c
  | 0 => c.seed
  | t + 1 => lfsrStep c (reset t) (lfsrRun c reset t)

def bitNat (b : Bool) : Nat := if b then 1 else 0

def pack4 (a b c d : Bool) : Nat :=
  bitNat a + 2 * bitNat b + 4 * bitNat c + 8 * bitNat d

def word4 (c : LfsrConfig) (q : LfsrState c) : Nat :=
  pack4 (feedback c q 0) (feedback c q 1) (feedback c q 2) (feedback c q 3)

/-- Scalar recurrence: its first `length` bits are the resolved seed; each
subsequent bit is the parity of four earlier scalar bits.  This specification
does not invoke the parallel register transition or its execution function. -/
def serialBit (c : LfsrConfig) (k : Nat) : Bool :=
  if h : k < c.length then c.seed ⟨k, h⟩
  else xor4
    (serialBit c (k - c.length + c.tap0))
    (serialBit c (k - c.length + c.tap1))
    (serialBit c (k - c.length + c.tap2))
    (serialBit c (k - c.length + c.tap3))
termination_by k
decreasing_by
  all_goals
    have := c.tap0_bound
    have := c.tap1_bound
    have := c.tap2_bound
    have := c.tap3_bound
    omega

/-- Number of completed non-reset clocks following the latest reset, with the
initial seed regarded as the reset epoch at time zero. -/
def resetAge (reset : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => if reset t then 0 else resetAge reset t + 1

def serialWord (c : LfsrConfig) (age : Nat) : Nat :=
  pack4
    (serialBit c (c.length + 4 * age + 0))
    (serialBit c (c.length + 4 * age + 1))
    (serialBit c (c.length + 4 * age + 2))
    (serialBit c (c.length + 4 * age + 3))

theorem pack4_bound (a b c d : Bool) : pack4 a b c d ≤ 15 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem word4_bound (c : LfsrConfig) (q : LfsrState c) : word4 c q ≤ 15 :=
  pack4_bound _ _ _ _

theorem serialWord_bound (c : LfsrConfig) (age : Nat) : serialWord c age ≤ 15 :=
  pack4_bound _ _ _ _

theorem serialBit_seed (c : LfsrConfig) (i : Fin c.length) :
    serialBit c i.val = c.seed i := by
  rw [serialBit]
  simp only [i.isLt, dite_true]

theorem serialBit_recurrence (c : LfsrConfig) (k : Nat) :
    serialBit c (c.length + k) =
      xor4 (serialBit c (k + c.tap0)) (serialBit c (k + c.tap1))
        (serialBit c (k + c.tap2)) (serialBit c (k + c.tap3)) := by
  have h : ¬c.length + k < c.length := by omega
  rw [serialBit]
  simp only [h, dite_false, Nat.add_sub_cancel_left]

theorem feedback_refines_serial (c : LfsrConfig) (k : Nat) (j : Fin 4) :
    feedback c (fun i => serialBit c (k + i.val)) j =
      serialBit c (c.length + k + j.val) := by
  rw [show c.length + k + j.val = c.length + (k + j.val) by omega,
    serialBit_recurrence]
  simp only [feedback, Nat.add_left_comm, Nat.add_comm]

theorem lfsrStep_refines_serial (c : LfsrConfig) (k : Nat) (i : Fin c.length) :
    lfsrStep c false (fun j => serialBit c (k + j.val)) i =
      serialBit c (k + 4 + i.val) := by
  change (if h : i.val + 4 < c.length then serialBit c (k + (i.val + 4))
    else feedback c (fun j => serialBit c (k + j.val))
      ⟨i.val + 4 - c.length, by have := i.isLt; omega⟩) = _
  split
  next h => congr 1 <;> omega
  next h =>
    rw [feedback_refines_serial]
    congr 1
    change c.length + k + (i.val + 4 - c.length) = k + 4 + i.val
    omega

/-- All represented registers, at every finite time and for an arbitrary reset
history, agree with the independently specified scalar recurrence. -/
theorem lfsr_state_refines_serial (c : LfsrConfig) (reset : Nat → Bool) (t : Nat) :
    ∀ i : Fin c.length,
      lfsrRun c reset t i = serialBit c (4 * resetAge reset t + i.val) := by
  induction t with
  | zero =>
    intro i
    simpa [lfsrRun, resetAge] using (serialBit_seed c i).symm
  | succ t ih =>
    intro i
    have hstate : lfsrRun c reset t =
        (fun j => serialBit c (4 * resetAge reset t + j.val)) := funext ih
    rw [lfsrRun, hstate]
    cases hreset : reset t with
    | false =>
      simpa [resetAge, hreset, Nat.mul_add, Nat.add_assoc] using
        lfsrStep_refines_serial c (4 * resetAge reset t) i
    | true =>
      simpa [hreset, lfsrStep, resetAge] using (serialBit_seed c i).symm

/-- Exact four-bit output, including bit significance, under arbitrary resets. -/
theorem lfsr_word_refines_serial (c : LfsrConfig) (reset : Nat → Bool) (t : Nat) :
    word4 c (lfsrRun c reset t) = serialWord c (resetAge reset t) := by
  have hstate : lfsrRun c reset t =
      (fun j => serialBit c (4 * resetAge reset t + j.val)) :=
    funext (lfsr_state_refines_serial c reset t)
  rw [hstate]
  simp only [word4, serialWord, feedback_refines_serial]
  rfl

theorem lfsr_reset_priority (c : LfsrConfig) (q : LfsrState c) :
    lfsrStep c true q = c.seed := rfl

theorem lfsr_run_reset (c : LfsrConfig) (reset : Nat → Bool) (t : Nat)
    (h : reset t = true) : lfsrRun c reset (t + 1) = c.seed := by
  simp only [lfsrRun, h, lfsr_reset_priority]

theorem lfsr_initial (c : LfsrConfig) : lfsrRun c (fun _ => false) 0 = c.seed := rfl

theorem resetAge_no_reset (t : Nat) : resetAge (fun _ => false) t = t := by
  induction t with
  | zero => rfl
  | succ t ih => simpa [resetAge] using congrArg Nat.succ ih

theorem lfsr_no_reset_word (c : LfsrConfig) (t : Nat) :
    word4 c (lfsrRun c (fun _ => false) t) = serialWord c t := by
  simpa only [resetAge_no_reset] using lfsr_word_refines_serial c (fun _ => false) t

theorem resetAge_le_time (reset : Nat → Bool) (t : Nat) : resetAge reset t ≤ t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    simp only [resetAge]
    split <;> omega

/-- Changing future reset events cannot change the current register state. -/
theorem lfsr_prefix_consistency (c : LfsrConfig) (r s : Nat → Bool) (t : Nat)
    (h : ∀ k, k < t → r k = s k) : lfsrRun c r t = lfsrRun c s t := by
  revert h
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro h
    have ht : r t = s t := h t (by omega)
    have hp : ∀ k, k < t → r k = s k := by
      intro k hk
      exact h k (by omega)
    simp only [lfsrRun, ht, ih hp]

end Casper.GaussianRandomNumberGenerator
