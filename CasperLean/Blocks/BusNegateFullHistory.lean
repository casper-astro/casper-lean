import CasperLean.Blocks.BusNegateFullTypes

/-! Clocked register semantics, independent of arithmetic and payload equality.
Every stage loads simultaneously. There is no enable, reset, or backpressure.
-/
namespace Casper.BusNegateFull

/-- State after `t` clock transitions. Only stages below the selected latency
are observable; this total representation avoids a dependent array index. -/
def registers {α : Type} (initial : α) (input : Nat → α) : Nat → Nat → α
  | 0, _ => initial
  | t + 1, 0 => input t
  | t + 1, j + 1 => registers initial input t j

theorem registers_initial {α : Type} (z : α) (x : Nat → α) (j : Nat) :
    registers z x 0 j = z := rfl

theorem registers_load {α : Type} (z : α) (x : Nat → α) (t : Nat) :
    registers z x (t + 1) 0 = x t := rfl

theorem registers_shift {α : Type} (z : α) (x : Nat → α) (t j : Nat) :
    registers z x (t + 1) (j + 1) = registers z x t j := rfl

/-- Every stage contains the correct input event, for unbounded operation. -/
theorem registers_history {α : Type} (z : α) (x : Nat → α) (t j : Nat) :
    registers z x t j = if j < t then x (t - (j + 1)) else z := by
  induction t generalizing j with
  | zero => simp [registers]
  | succ t ih =>
    cases j with
    | zero => simp [registers]
    | succ j =>
      simpa [registers, Nat.succ_lt_succ_iff, Nat.succ_sub_succ_eq_sub] using ih j

/-- Zero latency is a combinational bypass; otherwise read the last register. -/
def tap {α : Type} (latency : Nat) (initial : α) (input : Nat → α) (t : Nat) : α :=
  if latency = 0 then input t else registers initial input t (latency - 1)

/-- Closed form is a specification of the operational shift recurrence. -/
theorem tap_history {α : Type} (L : Nat) (z : α) (x : Nat → α) (t : Nat) :
    tap L z x t = if L ≤ t then x (t - L) else z := by
  cases L with
  | zero => simp [tap]
  | succ L =>
    by_cases h : L < t
    · have h' : L + 1 ≤ t := by omega
      simp [tap, registers_history, h, h']
    · have h' : ¬ L + 1 ≤ t := by omega
      simp [tap, registers_history, h, h']

theorem tap_delivery {α : Type} (L : Nat) (z : α) (x : Nat → α) (s : Nat) :
    tap L z x (s + L) = x s := by
  simp [tap_history]

theorem tap_startup {α : Type} (L : Nat) (z : α) (x : Nat → α) (t : Nat)
    (ht : t < L) : tap L z x t = z := by
  simp [tap_history, Nat.not_le.mpr ht]

/-- Register-state mapping commutes with combinational functions. -/
theorem registers_map {α β : Type} (f : α → β) (z : α) (x : Nat → α) (t j : Nat) :
    registers (f z) (fun s => f (x s)) t j = f (registers z x t j) := by
  simp only [registers_history]
  split <;> rfl

theorem tap_map {α β : Type} (f : α → β) (L : Nat) (z : α) (x : Nat → α) (t : Nat) :
    tap L (f z) (fun s => f (x s)) t = f (tap L z x t) := by
  simp only [tap_history]
  split <;> rfl

/-- A modeled absent current value suppresses observation; it never stalls the
register transition. This is an Option convention, not a hardware valid pin. -/
def presentGate {α β : Type} (current : Option α) (value : Option β) : Option β :=
  match current with | none => none | some _ => value

@[simp] theorem presentGate_some {α β : Type} (a : α) (b : Option β) :
    presentGate (some a) b = b := rfl

@[simp] theorem presentGate_none {α β : Type} (b : Option β) :
    presentGate (none : Option α) b = none := rfl

/-- Optional payload plus a ghost input-clock identity. The origin is not a
public hardware output; it distinguishes equal-valued events in proofs. -/
structure Event (α : Type) where
  origin : Option Nat
  value : α
  deriving DecidableEq, Repr

def admit {α : Type} (x : Nat → Option α) (t : Nat) : Option (Event α) :=
  (x t).map (fun value => ⟨some t, value⟩)

def eventPipe {α : Type} (L : Nat) (z : α) (x : Nat → Option α) (t : Nat) :
    Option (Event α) :=
  presentGate (x t) (tap L (some ⟨none, z⟩) (admit x) t)

theorem eventPipe_history {α : Type} (L : Nat) (z : α) (x : Nat → Option α) (t : Nat) :
    eventPipe L z x t = presentGate (x t)
      (if L ≤ t then (x (t - L)).map (fun a => ⟨some (t - L), a⟩)
       else some ⟨none, z⟩) := by
  simp [eventPipe, tap_history, admit]

/-- Input-side service only: presence at admission and at observation suffices. -/
theorem eventPipe_delivery {α : Type} (L : Nat) (z : α) (x : Nat → Option α)
    (s : Nat) (v now : α) (hs : x s = some v) (hn : x (s + L) = some now) :
    eventPipe L z x (s + L) = some ⟨some s, v⟩ := by
  simp [eventPipe_history, hs, hn]

theorem eventPipe_origin {α : Type} (L : Nat) (z : α) (x : Nat → Option α)
    (t s : Nat) (v : α) (h : eventPipe L z x t = some ⟨some s, v⟩) :
    t = s + L ∧ x s = some v := by
  rw [eventPipe_history] at h
  cases hc : x t with
  | none => simp [hc] at h
  | some current =>
    simp only [hc, presentGate_some] at h
    split at h
    next hLt =>
      cases hx : x (t - L) with
      | none => simp [hx] at h
      | some a =>
        simp only [hx, Option.map_some, Option.some.injEq, Event.mk.injEq,
          Option.some.injEq] at h
        rcases h with ⟨hclock, rfl⟩
        constructor
        · omega
        · simpa [hclock] using hx
    next hLt => simp at h

/-- Distinct observations cannot report one contributing input event twice. -/
theorem eventPipe_no_duplication {α : Type} (L : Nat) (z : α) (x : Nat → Option α)
    (t u s : Nat) (a b : α)
    (ht : eventPipe L z x t = some ⟨some s, a⟩)
    (hu : eventPipe L z x u = some ⟨some s, b⟩) : t = u := by
  have ht' := (eventPipe_origin L z x t s a ht).1
  have hu' := (eventPipe_origin L z x u s b hu).1
  omega

theorem eventPipe_order {α : Type} (L : Nat) (z : α) (x : Nat → Option α)
    (t u s r : Nat) (a b : α)
    (ht : eventPipe L z x t = some ⟨some s, a⟩)
    (hu : eventPipe L z x u = some ⟨some r, b⟩) : (t < u ↔ s < r) := by
  have ht' := (eventPipe_origin L z x t s a ht).1
  have hu' := (eventPipe_origin L z x u r b hu).1
  omega

theorem eventPipe_prefix {α : Type} (L : Nat) (z : α) (x y : Nat → Option α)
    (T t : Nat) (ht : t ≤ T) (h : ∀ s ≤ T, x s = y s) :
    eventPipe L z x t = eventPipe L z y t := by
  simp only [eventPipe_history, h t ht]
  split
  · rw [h (t - L) (by omega)]
  · rfl

theorem eventPipe_equal_payload_origins (L a b : Nat) :
    eventPipe L 0 (fun _ => some 7) (a + L) = some ⟨some a, 7⟩ ∧
    eventPipe L 0 (fun _ => some 7) (b + L) = some ⟨some b, 7⟩ := by
  constructor <;> exact eventPipe_delivery L 0 (fun _ => some 7) _ 7 7 rfl rfl

theorem eventPipe_missing_current :
    eventPipe 1 0 (fun t => if t = 0 then some 9 else none) 1 = none := by
  simp [eventPipe_history]

theorem eventPipe_missing_does_not_stall :
    eventPipe 1 0 (fun t => if t = 1 then none else some t) 3 = some ⟨some 2, 2⟩ := by
  simp [eventPipe_history]

end Casper.BusNegateFull
