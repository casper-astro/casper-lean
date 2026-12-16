import Std

/-!
# Bounded shift-register execution and an independent clock-history specification

The executable state below contains at most `d` samples and updates by a
read-before-write enabled shift. The specification enumerates input clocks;
it does not call the register implementation. Startup has an explicit value.
-/

namespace Casper.Blocks.SquareTransposer

/-- Clock indices of accepted events, newest first, strictly before `t`. -/
def acceptedBefore (enable : Nat → Bool) (t : Nat) : List Nat :=
  ((List.range t).filter enable).reverse

/-- The `d`th previous accepted clock. Zero delay is a combinational bypass. -/
def previousClock (d : Nat) (enable : Nat → Bool) (t : Nat) : Option Nat :=
  if d = 0 then some t else (acceptedBefore enable t)[d - 1]?

/-- A bounded executable register bank. Entries not yet written have `initial`
at observation; no input event is invented for an unwritten register. -/
def registerState {α : Type u} (d : Nat) (enable : Nat → Bool)
    (input : Nat → α) : Nat → List α
  | 0 => []
  | t + 1 =>
      if enable t then (input t :: registerState d enable input t).take d
      else registerState d enable input t

/-- Registered output is read before the current clock updates the state. -/
def registerOutput {α : Type u} (d : Nat) (initial : α)
    (enable : Nat → Bool) (input : Nat → α) (t : Nat) : α :=
  if d = 0 then input t
  else ((registerState d enable input t)[d - 1]?).getD initial

theorem acceptedBefore_zero (enable : Nat → Bool) : acceptedBefore enable 0 = [] := by
  simp [acceptedBefore]

theorem acceptedBefore_succ (enable : Nat → Bool) (t : Nat) :
    acceptedBefore enable (t + 1) =
      if enable t then t :: acceptedBefore enable t else acceptedBefore enable t := by
  cases h : enable t <;> simp [acceptedBefore, List.range_succ, h]

theorem take_cons_take {α : Type u} (x : α) (xs : List α) (d : Nat) :
    (x :: xs.take d).take d = (x :: xs).take d := by
  cases d with
  | zero => simp
  | succ d => simp [List.take_take, Nat.min_eq_left (Nat.le_succ d)]

/-- Full state refinement, including startup, arbitrary stalls and every depth. -/
theorem registerState_history {α : Type u} (d : Nat) (enable : Nat → Bool)
    (input : Nat → α) (t : Nat) :
    registerState d enable input t = ((acceptedBefore enable t).map input).take d := by
  induction t with
  | zero => simp [registerState, acceptedBefore_zero]
  | succ t ih =>
      rw [registerState, acceptedBefore_succ]
      cases h : enable t <;> simp [ih, take_cons_take]

theorem registerState_bounded {α : Type u} (d : Nat) (enable : Nat → Bool)
    (input : Nat → α) (t : Nat) : (registerState d enable input t).length ≤ d := by
  rw [registerState_history]
  simp only [List.length_take]
  exact Nat.min_le_left _ _

/-- The primitive's public history contract. Its right side is an independent
enumeration of original input clocks, not a register execution. -/
theorem registerOutput_history {α : Type u} (d : Nat) (initial : α)
    (enable : Nat → Bool) (input : Nat → α) (t : Nat) :
    registerOutput d initial enable input t =
      ((previousClock d enable t).map input).getD initial := by
  by_cases hd : d = 0
  · simp [registerOutput, previousClock, hd]
  · have hlt : d - 1 < d := by omega
    simp only [registerOutput, previousClock, hd, ↓reduceIte, registerState_history,
      List.getElem?_take_of_lt hlt, List.getElem?_map]

theorem registerOutput_zero {α : Type u} (initial : α) (enable : Nat → Bool)
    (input : Nat → α) (t : Nat) : registerOutput 0 initial enable input t = input t := by
  simp [registerOutput]

theorem registerOutput_initial {α : Type u} {d : Nat} (hd : 0 < d)
    (initial : α) (enable : Nat → Bool) (input : Nat → α) :
    registerOutput d initial enable input 0 = initial := by
  simp [registerOutput, registerState, show d ≠ 0 by omega]

theorem registerState_stall {α : Type u} (d : Nat) (enable : Nat → Bool)
    (input : Nat → α) (t : Nat) (h : enable t = false) :
    registerState d enable input (t + 1) = registerState d enable input t := by
  simp [registerState, h]

theorem registerOutput_stall {α : Type u} {d : Nat} (hd : 0 < d) (initial : α)
    (enable : Nat → Bool) (input : Nat → α) (t : Nat) (h : enable t = false) :
    registerOutput d initial enable input (t + 1) = registerOutput d initial enable input t := by
  simp [registerOutput, show d ≠ 0 by omega, registerState, h]

theorem acceptedBefore_member {enable : Nat → Bool} {t s : Nat}
    (h : s ∈ acceptedBefore enable t) : s < t ∧ enable s = true := by
  simpa [acceptedBefore] using h

theorem previousClock_member {d t s : Nat} {enable : Nat → Bool}
    (hd : 0 < d) (h : previousClock d enable t = some s) : s < t ∧ enable s = true := by
  simp only [previousClock, show d ≠ 0 by omega, ↓reduceIte] at h
  exact acceptedBefore_member (List.mem_of_getElem? h)

/-- Input-side service guarantees production by a positive delay. -/
theorem previousClock_productive {d t : Nat} {enable : Nat → Bool}
    (hd : 0 < d) (hservice : d ≤ (acceptedBefore enable t).length) :
    ∃ s, previousClock d enable t = some s ∧ s < t ∧ enable s = true := by
  have hi : d - 1 < (acceptedBefore enable t).length := by omega
  let s := (acceptedBefore enable t)[d - 1]
  have hs : previousClock d enable t = some s := by
    simp [previousClock, show d ≠ 0 by omega, hi, s]
  exact ⟨s, hs, previousClock_member hd hs⟩

theorem previousClock_zero (enable : Nat → Bool) (t : Nat) :
    previousClock 0 enable t = some t := by simp [previousClock]

theorem registerOutput_map {α : Type u} {β : Type v} (f : α → β)
    (d : Nat) (initial : α) (enable : Nat → Bool) (input : Nat → α) (t : Nat) :
    registerOutput d (f initial) enable (fun s => f (input s)) t =
      f (registerOutput d initial enable input t) := by
  rw [registerOutput_history, registerOutput_history]
  cases previousClock d enable t <;> rfl

/-- Enumerating source clocks, payload copying and register execution commute.
This includes arbitrary metadata and exact bit-vector payloads. -/
theorem registerOutput_lineage {α : Type u} (d : Nat) (initial : α)
    (enable : Nat → Bool) (input : Nat → α) (t s : Nat)
    (h : previousClock d enable t = some s) :
    registerOutput d initial enable input t = input s := by
  rw [registerOutput_history, h]
  rfl

end Casper.Blocks.SquareTransposer
