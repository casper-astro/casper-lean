import Std

/-! Clocked register semantics for the represented butterfly circuit.
The recursive circuit consists of one register per stage. The public
specification uses clock subtraction and does not invoke the circuit. -/
namespace Casper.ButterflyDirectFamily

def pipeline {α : Type} : Nat → (Nat → α) → α → Nat → α
  | 0, input, _, t => input t
  | _ + 1, _, initial, 0 => initial
  | n + 1, input, initial, t + 1 => pipeline n input initial t

def clockSpecification {α : Type} (n : Nat) (input : Nat → α)
    (initial : α) (t : Nat) : α :=
  if n ≤ t then input (t - n) else initial

theorem pipeline_contract {α : Type} (n : Nat) (input : Nat → α)
    (initial : α) (t : Nat) :
    pipeline n input initial t = clockSpecification n input initial t := by
  induction n generalizing t with
  | zero => simp [pipeline, clockSpecification]
  | succ n ih =>
    cases t with
    | zero => simp [pipeline, clockSpecification]
    | succ t => simpa [pipeline, clockSpecification] using ih t

theorem register_initial {α : Type} (n : Nat) (input : Nat → α)
    (initial : α) : pipeline (n + 1) input initial 0 = initial := rfl

theorem register_step {α : Type} (n : Nat) (input : Nat → α)
    (initial : α) (t : Nat) :
    pipeline (n + 1) input initial (t + 1) = pipeline n input initial t := rfl

theorem pipeline_delivery {α : Type} (n : Nat) (input : Nat → α)
    (initial : α) (k : Nat) : pipeline n input initial (k + n) = input k := by
  rw [pipeline_contract]
  simp [clockSpecification]

theorem pipeline_startup {α : Type} (n : Nat) (input : Nat → α)
    (initial : α) (t : Nat) (h : t < n) : pipeline n input initial t = initial := by
  rw [pipeline_contract]
  simp [clockSpecification, Nat.not_le.mpr h]

theorem pipeline_map {α β : Type} (n : Nat) (input : Nat → α)
    (initial : α) (f : α → β) (t : Nat) :
    pipeline n (fun k => f (input k)) (f initial) t = f (pipeline n input initial t) := by
  simp only [pipeline_contract, clockSpecification]
  split <;> rfl

theorem pipeline_compose {α : Type} (n m : Nat) (input : Nat → α)
    (initial : α) (t : Nat) :
    pipeline n (pipeline m input initial) initial t = pipeline (n + m) input initial t := by
  simp only [pipeline_contract, clockSpecification]
  by_cases hn : n ≤ t
  · by_cases hm : m ≤ t - n
    · have hnm : n + m ≤ t := by omega
      have he : t - n - m = t - (n + m) := by omega
      simp [hn, hm, hnm, he]
    · have hnm : ¬n + m ≤ t := by omega
      simp [hn, hm, hnm]
  · have hnm : ¬n + m ≤ t := by omega
    simp [hn, hnm]

structure Event (α : Type) where
  origin : Nat
  value : α
  deriving DecidableEq, Repr

def tag {α : Type} (input : Nat → α) (t : Nat) : Option (Event α) :=
  some ⟨t, input t⟩

theorem event_delivery {α : Type} (n : Nat) (input : Nat → α) (k : Nat) :
    pipeline n (tag input) none (k + n) = some ⟨k, input k⟩ := by
  simpa [tag] using pipeline_delivery n (tag input) none k

theorem event_no_duplication (latency k j : Nat)
    (h : k + latency = j + latency) : k = j := by omega

theorem event_order (latency k j : Nat) :
    k + latency < j + latency ↔ k < j := by omega

def finiteRun {α : Type} (output : Nat → α) (length : Nat) : List α :=
  (List.range length).map output

theorem finiteRun_length {α : Type} (output : Nat → α) (length : Nat) :
    (finiteRun output length).length = length := by simp [finiteRun]

theorem finiteRun_successor {α : Type} (output : Nat → α) (length : Nat) :
    finiteRun output (length + 1) = finiteRun output length ++ [output length] := by
  simp [finiteRun, List.range_succ, List.map_append]

end Casper.ButterflyDirectFamily
