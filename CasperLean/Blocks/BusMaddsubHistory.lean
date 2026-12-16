import CasperLean.Blocks.BusMultFamilySemantics

/-! Clocked and enabled-event register semantics. Execution updates each stage
from the previous clock's stage. The independent specification selects an
input-clock identity from the complete enabling history, not from payloads. -/
namespace Casper.BusMaddsub

abbrev Stream (α : Type) := Nat → Option α

def recentEnables (enable : Nat → Bool) : Nat → List Nat
  | 0 => []
  | t + 1 => if enable t then t :: recentEnables enable t else recentEnables enable t

/-- Clock t observes state before processing enable t. A zero-stage bank is
combinational and has no stored state. -/
def sourceTime (enable : Nat → Bool) (depth t : Nat) : Option Nat :=
  if depth = 0 then some t else (recentEnables enable t)[depth - 1]?

def enabledRegisters (enable : Nat → Bool) (input : Stream α) : Nat → Nat → Option α
  | 0, 0 => input 0
  | 0, _ + 1 => none
  | t + 1, 0 => input (t + 1)
  | t + 1, d + 1 =>
      if enable t then enabledRegisters enable input t d
      else enabledRegisters enable input t (d + 1)

@[simp] theorem enabledRegisters_zero (enable : Nat → Bool) (input : Stream α) (t : Nat) :
    enabledRegisters enable input t 0 = input t := by cases t <;> rfl

theorem sourceTime_zero (enable : Nat → Bool) (t : Nat) :
    sourceTime enable 0 t = some t := by simp [sourceTime]

theorem sourceTime_step (enable : Nat → Bool) (d t : Nat) :
    sourceTime enable (d + 1) (t + 1) =
      if enable t then sourceTime enable d t else sourceTime enable (d + 1) t := by
  cases h : enable t <;> cases d <;> simp [sourceTime, recentEnables, h]

theorem enabled_register_contract (enable : Nat → Bool) (input : Stream α)
    (t depth : Nat) :
    enabledRegisters enable input t depth = (sourceTime enable depth t).bind input := by
  induction t generalizing depth with
  | zero => cases depth <;> simp [enabledRegisters, sourceTime, recentEnables]
  | succ t ih =>
      cases depth with
      | zero => simp [enabledRegisters, sourceTime]
      | succ d =>
          rw [sourceTime_step]
          cases h : enable t <;> simp [enabledRegisters, h, ih]

def bankState (enable : Nat → Bool) (input : Stream α) (depth t : Nat) :
    List (Option α) :=
  (List.range depth).map fun stage => enabledRegisters enable input t (stage + 1)

theorem bank_initial (enable : Nat → Bool) (input : Stream α) (depth : Nat) :
    bankState enable input depth 0 = List.replicate depth none := by
  have constant (xs : List Nat) : xs.map (fun _ => (none : Option α)) =
      List.replicate xs.length none := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [List.replicate_succ, ih]
  simpa [bankState, enabledRegisters] using constant (List.range depth)

theorem bank_state_shape (enable : Nat → Bool) (input : Stream α) (depth t : Nat) :
    (bankState enable input depth t).length = depth := by simp [bankState]

theorem bank_stage_transition (enable : Nat → Bool) (input : Stream α) (d t : Nat) :
    enabledRegisters enable input (t + 1) (d + 1) =
      if enable t then enabledRegisters enable input t d
      else enabledRegisters enable input t (d + 1) := rfl

theorem stall_holds_all_stages (enable : Nat → Bool) (input : Stream α)
    (depth t : Nat) (stall : enable t = false) :
    bankState enable input depth (t + 1) = bankState enable input depth t := by
  simp [bankState, enabledRegisters, stall]

theorem enabled_map (enable : Nat → Bool) (input : Stream α) (f : α → β)
    (t d : Nat) :
    enabledRegisters enable (fun k => (input k).map f) t d =
      (enabledRegisters enable input t d).map f := by
  rw [enabled_register_contract, enabled_register_contract]
  cases sourceTime enable d t <;> rfl

theorem sourceTime_all_true (d t : Nat) :
    sourceTime (fun _ => true) d t = if d ≤ t then some (t - d) else none := by
  induction t generalizing d with
  | zero => cases d <;> simp [sourceTime, recentEnables]
  | succ t ih =>
      cases d with
      | zero => simp [sourceTime]
      | succ d =>
          rw [sourceTime_step]
          simp [ih, Nat.succ_le_succ_iff]

theorem always_enabled_is_clocked (input : Stream α) (d t : Nat) :
    enabledRegisters (fun _ => true) input t d =
      Casper.BusMultFamily.registers input d t := by
  rw [enabled_register_contract, sourceTime_all_true, Casper.BusMultFamily.registers_clock]
  split <;> rfl

/-- Input-side service count: enabling edges strictly after a selected edge k
and strictly before the observed clock t. No output values enter this count. -/
def serviceCount (enable : Nat → Bool) (k : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => serviceCount enable k t + if k < t ∧ enable t = true then 1 else 0

theorem serviceCount_before (enable : Nat → Bool) (k t : Nat) (h : t ≤ k + 1) :
    serviceCount enable k t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have ht : t ≤ k + 1 := by omega
      have hn : ¬ k < t := by omega
      simp [serviceCount, hn, ih ht]

/-- A sample accepted at edge k advances once for every later enabled edge.
This is a useful delivery theorem for arbitrary stalls and arbitrary payloads,
including identical payloads at different input clocks. -/
theorem delivery_by_service (enable : Nat → Bool) (input : Stream α)
    (k t : Nat) (past : k < t) (accepted : enable k = true) :
    enabledRegisters enable input t (serviceCount enable k t + 1) = input k := by
  induction t with
  | zero => omega
  | succ t ih =>
      by_cases same : k = t
      · subst t
        rw [serviceCount_before enable k (k + 1) (by omega)]
        simp [enabledRegisters, accepted]
      · have earlier : k < t := by omega
        have step := ih earlier
        cases he : enable t with
        | false => simpa [serviceCount, he, enabledRegisters] using step
        | true =>
            simpa [serviceCount, earlier, he, enabledRegisters, Nat.add_assoc] using step

theorem depth_delivery (enable : Nat → Bool) (input : Stream α)
    (k t depth : Nat) (past : k < t) (accepted : enable k = true)
    (service : serviceCount enable k t + 1 = depth) :
    enabledRegisters enable input t depth = input k := by
  rw [← service]
  exact delivery_by_service enable input k t past accepted

theorem selected_identity_by_service (enable : Nat → Bool) (k t depth : Nat)
    (past : k < t) (accepted : enable k = true)
    (service : serviceCount enable k t + 1 = depth) :
    sourceTime enable depth t = some k := by
  have h := depth_delivery enable (fun n => some n) k t depth past accepted service
  simpa [enabled_register_contract] using h

theorem consecutive_service (enable : Nat → Bool) (k t : Nat) (past : k < t)
    (active : ∀ j, k < j → j < t → enable j = true) :
    serviceCount enable k t + 1 = t - k := by
  induction t with
  | zero => omega
  | succ t ih =>
      by_cases same : k = t
      · subst t
        rw [serviceCount_before enable k (k + 1) (by omega)]
        omega
      · have earlier : k < t := by omega
        have previous := ih earlier (fun j hkj hjt => active j hkj (by omega))
        have now := active t earlier (by omega)
        simp only [serviceCount, earlier, now, and_self, ite_true]
        omega

theorem recentEnables_bounded (enable : Nat → Bool) (t k : Nat)
    (member : k ∈ recentEnables enable t) : k < t ∧ enable k = true := by
  induction t with
  | zero => simp [recentEnables] at member
  | succ t ih =>
      cases he : enable t with
      | false =>
          simp [recentEnables, he] at member
          have h := ih member
          exact ⟨by omega, h.2⟩
      | true =>
          simp [recentEnables, he] at member
          rcases member with eq | mem
          · subst k; exact ⟨by omega, he⟩
          · have h := ih mem; exact ⟨by omega, h.2⟩

theorem selected_input_only (enable : Nat → Bool) (depth t k : Nat)
    (positive : 0 < depth) (selected : sourceTime enable depth t = some k) :
    k < t ∧ enable k = true := by
  have hn : depth ≠ 0 := by omega
  simp only [sourceTime, hn, ite_false] at selected
  exact recentEnables_bounded enable t k (List.mem_of_getElem? selected)

/-- Every stage carries its input's clock identity even when payloads coincide. -/
theorem tagged_identity (enable : Nat → Bool) (input : Stream α) (depth t : Nat)
    (k : Nat) (value : α)
    (h : enabledRegisters enable (fun n => (input n).map (fun a => (n, a))) t depth =
      some (k, value)) : sourceTime enable depth t = some k ∧ input k = some value := by
  rw [enabled_register_contract] at h
  cases hs : sourceTime enable depth t with
  | none => simp [hs] at h
  | some n =>
      cases hi : input n with
      | none => simp [hs, hi] at h
      | some a =>
          simp [hs, hi] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨rfl, hi⟩

theorem earlier_history_index (enable : Nat → Bool) (t i j a : Nat)
    (ordered : i ≤ j) (atJ : (recentEnables enable t)[j]? = some a) :
    ∃ b, (recentEnables enable t)[i]? = some b ∧ a ≤ b := by
  induction t generalizing i j a with
  | zero => simp [recentEnables] at atJ
  | succ t ih =>
      cases he : enable t with
      | false =>
          simp only [recentEnables, he, Bool.false_eq_true, ite_false] at atJ ⊢
          exact ih i j a ordered atJ
      | true =>
          simp only [recentEnables, he, ite_true] at atJ ⊢
          cases i with
          | zero =>
              refine ⟨t, rfl, ?_⟩
              cases j with
              | zero => simp at atJ; omega
              | succ j =>
                  have member : a ∈ recentEnables enable t :=
                    List.mem_of_getElem? atJ
                  have bounded := recentEnables_bounded enable t a member
                  omega
          | succ i =>
              cases j with
              | zero => omega
              | succ j => exact ih i j a (by omega) atJ

theorem selection_advances (enable : Nat → Bool) (depth t a : Nat)
    (selected : sourceTime enable depth t = some a) :
    ∃ b, sourceTime enable depth (t + 1) = some b ∧ a ≤ b := by
  cases depth with
  | zero =>
      simp only [sourceTime_zero, Option.some.injEq] at selected
      exact ⟨t + 1, sourceTime_zero enable (t + 1), by omega⟩
  | succ d =>
      rw [sourceTime_step]
      cases he : enable t with
      | false => exact ⟨a, by simpa [he] using selected, by omega⟩
      | true =>
          simp only [he, ite_true]
          cases d with
          | zero =>
              have h := selected_input_only enable 1 t a (by omega) selected
              exact ⟨t, sourceTime_zero enable t, by omega⟩
          | succ d =>
              simp only [sourceTime, Nat.add_eq_zero_iff, Nat.succ_ne_zero,
                and_false, ite_false, Nat.add_sub_cancel] at selected ⊢
              exact earlier_history_index enable t d (d + 1) a (by omega) selected

theorem selection_monotone (enable : Nat → Bool) (depth t u a : Nat)
    (ordered : t ≤ u) (selected : sourceTime enable depth t = some a) :
    ∃ b, sourceTime enable depth u = some b ∧ a ≤ b := by
  induction u with
  | zero =>
      have ht : t = 0 := by omega
      subst t
      exact ⟨a, selected, by omega⟩
  | succ u ih =>
      by_cases eq : t = u + 1
      · subst t; exact ⟨a, selected, by omega⟩
      · rcases ih (by omega) with ⟨b, hb, hab⟩
        rcases selection_advances enable depth u b hb with ⟨c, hc, hbc⟩
        exact ⟨c, hc, by omega⟩

/-- The operand mux selects the current input on an admitted clock and the
one-stage enabled register on a bubble. This is the `hold_input` helper's
zero-latency mux and feedback-free enabled register, including its uninitialized
state before any admission. -/
def holdInput (enable : Nat → Bool) (input : Stream α) (t : Nat) : Option α :=
  if enable t then input t else enabledRegisters enable input t 1

/-- The source clock selected by `hold_input`, including a possible admission
on the current clock. It depends only on the external admission history. -/
def heldTime (enable : Nat → Bool) (t : Nat) : Option Nat :=
  if enable t then some t else sourceTime enable 1 t

theorem hold_input_contract (enable : Nat → Bool) (input : Stream α) (t : Nat) :
    holdInput enable input t = (heldTime enable t).bind input := by
  cases h : enable t <;> simp [holdInput, heldTime, h, enabled_register_contract]

theorem held_time_current (enable : Nat → Bool) (t : Nat) (accepted : enable t = true) :
    heldTime enable t = some t := by simp [heldTime, accepted]

theorem hold_input_current (enable : Nat → Bool) (input : Stream α) (t : Nat)
    (accepted : enable t = true) : holdInput enable input t = input t := by
  simp [holdInput, accepted]

theorem held_time_next_state (enable : Nat → Bool) (t : Nat) :
    heldTime enable t = sourceTime enable 1 (t + 1) := by
  rw [sourceTime_step enable 0 t, sourceTime_zero]
  rfl

theorem held_time_step (enable : Nat → Bool) (t : Nat) :
    heldTime enable (t + 1) =
      if enable (t + 1) then some (t + 1) else heldTime enable t := by
  simp only [heldTime, sourceTime_step, sourceTime_zero]

theorem held_time_selected (enable : Nat → Bool) (t k : Nat)
    (selected : heldTime enable t = some k) : k ≤ t ∧ enable k = true := by
  rw [held_time_next_state] at selected
  have h := selected_input_only enable 1 (t + 1) k (by omega) selected
  exact ⟨by omega, h.2⟩

theorem held_time_monotone (enable : Nat → Bool) (t u k : Nat)
    (ordered : t ≤ u) (selected : heldTime enable t = some k) :
    ∃ j, heldTime enable u = some j ∧ k ≤ j := by
  rw [held_time_next_state] at selected
  simpa only [held_time_next_state] using
    selection_monotone enable 1 (t + 1) (u + 1) k (by omega) selected

/-- Bubbles hold the admitted operand at the mux; they do not stall any of
the downstream multiplier or adder registers. -/
theorem hold_input_bubble (enable : Nat → Bool) (input : Stream α) (t : Nat)
    (bubble : enable (t + 1) = false) :
    holdInput enable input (t + 1) = holdInput enable input t := by
  simp only [hold_input_contract, held_time_step, bubble, Bool.false_eq_true, ite_false]

theorem hold_input_map (enable : Nat → Bool) (input : Stream α) (f : α → β) (t : Nat) :
    holdInput enable (fun k => (input k).map f) t =
      (holdInput enable input t).map f := by
  simp only [hold_input_contract]
  cases heldTime enable t <;> rfl

/-- Shifting an admission history shifts every held source identity by the
same delay. Before the delay has elapsed there is no admitted operand. -/
theorem held_time_delay (enable : Nat → Bool) (delay t : Nat) :
    heldTime (fun s => if delay ≤ s then enable (s - delay) else false) t =
      if delay ≤ t then (heldTime enable (t - delay)).map (fun k => k + delay)
      else none := by
  induction t with
  | zero =>
      by_cases zero : delay = 0
      · subst delay
        simp [heldTime, sourceTime, recentEnables]
      · have positive : ¬ delay ≤ 0 := by omega
        simp [heldTime, sourceTime, recentEnables, positive]
  | succ t ih =>
      rw [held_time_step, ih]
      by_cases ready : delay ≤ t
      · have ready' : delay ≤ t + 1 := by omega
        have sub : t + 1 - delay = (t - delay) + 1 := by omega
        have add : (t - delay) + 1 + delay = t + 1 := by omega
        cases enabled : enable ((t - delay) + 1) <;>
          simp [ready, ready', ih, sub, held_time_step, enabled, add]
      · by_cases first : delay = t + 1
        · subst delay
          simp [ih, ready, heldTime, sourceTime, recentEnables]
        · have early : ¬ delay ≤ t + 1 := by omega
          simp [early, ready, ih]

end Casper.BusMaddsub
