import CasperLean.Blocks.CosinFamilyModel

/-!
Unbounded clock-history and register-state lemmas for the family-local
interpreter. All results quantify arbitrary input functions, including histories
with absent samples. A register shifts on every clock; `none` is a sample value,
not an enable or stall signal.
-/

namespace Casper.Blocks.CosinFamily

/-- The recursive transition interpreter equals independent random-access history. -/
theorem pipeline_eq_history (initial : β) (input : Nat → β) (depth time : Nat) :
    pipeline initial input depth time = history initial input depth time := by
  induction depth generalizing time with
  | zero => simp [pipeline, history]
  | succ depth ih =>
    cases time with
    | zero => simp [pipeline, history]
    | succ time => simpa [pipeline, history] using ih time

theorem pipeline_initial (initial : β) (input : Nat → β) (depth : Nat) :
    pipeline initial input (depth + 1) 0 = initial := rfl

theorem pipeline_transition (initial : β) (input : Nat → β) (depth time : Nat) :
    pipeline initial input (depth + 1) (time + 1) =
      pipeline initial input depth time := rfl

theorem pipeline_zero (initial : β) (input : Nat → β) (time : Nat) :
    pipeline initial input 0 time = input time := rfl

/-- Adjacent register banks with the same initialization compose by adding depths. -/
theorem pipeline_add (initial : β) (input : Nat → β) (first second time : Nat) :
    pipeline initial (pipeline initial input first) second time =
      pipeline initial input (first + second) time := by
  induction second generalizing time with
  | zero => simp [pipeline]
  | succ second ih =>
    cases time with
    | zero => simp [pipeline]
    | succ time => simpa [pipeline] using ih time

/-- Every input event is delivered after exactly the declared number of clocks. -/
theorem pipeline_at_add_delay (initial : β) (input : Nat → β) (depth time : Nat) :
    pipeline initial input depth (time + depth) = input time := by
  rw [pipeline_eq_history]
  have h : ¬ time + depth < depth := by omega
  simp [history, h]

theorem pipeline_before_delay (initial : β) (input : Nat → β) (depth time : Nat)
    (h : time < depth) : pipeline initial input depth time = initial := by
  rw [pipeline_eq_history]
  simp [history, h]

theorem pipeline_after_delay (initial : β) (input : Nat → β) (depth time : Nat)
    (h : depth ≤ time) : pipeline initial input depth time = input (time - depth) := by
  rw [pipeline_eq_history]
  simp [history, Nat.not_lt.mpr h]

/-- A finite input prefix determines every earlier observation for any bank depth. -/
theorem pipeline_prefix (initial : β) (input other : Nat → β)
    (depth time horizon : Nat) (ht : time ≤ horizon)
    (h : ∀ s, s ≤ horizon → input s = other s) :
    pipeline initial input depth time = pipeline initial other depth time := by
  rw [pipeline_eq_history, pipeline_eq_history]
  unfold history
  split
  · rfl
  · exact h (time - depth) (by omega)

/-- Functional equality of a producer propagates through every register bank. -/
theorem pipeline_congr (initial : β) (input other : Nat → β)
    (h : ∀ time, input time = other time) (depth time : Nat) :
    pipeline initial input depth time = pipeline initial other depth time := by
  exact pipeline_prefix initial input other depth time time (Nat.le_refl _) (fun s _ => h s)

/-- A combinational value map commutes with a bank when initialization is mapped too. -/
theorem pipeline_map (f : β → γ) (initial : β) (input : Nat → β)
    (depth time : Nat) :
    pipeline (f initial) (fun t => f (input t)) depth time =
      f (pipeline initial input depth time) := by
  induction depth generalizing time with
  | zero => rfl
  | succ depth ih =>
    cases time with
    | zero => rfl
    | succ time => exact ih time

/-- Clock advancement does not turn an absent event into a stall. -/
theorem pipeline_absence (initial : Option β) (input : Nat → Option β)
    (depth time : Nat) (h : input time = none) :
    pipeline initial input depth (time + depth) = none := by
  rw [pipeline_at_add_delay, h]

/-- Distinct input clocks have distinct delivery clocks, independently of payload equality. -/
theorem pipeline_delivery_clock_injective (depth first second : Nat) :
    first + depth = second + depth ↔ first = second := by omega

theorem pipeline_delivery_clock_order (depth first second : Nat) :
    first + depth < second + depth ↔ first < second := by omega

/-- Event identity is preserved even when another event has the same payload. -/
theorem pipeline_tagged_delivery (initial : Option (Tagged β))
    (input : Nat → Option (Tagged β)) (depth time : Nat) (value : β)
    (h : input time = some ⟨value, some time⟩) :
    pipeline initial input depth (time + depth) = some ⟨value, some time⟩ := by
  rw [pipeline_at_add_delay, h]

theorem registers_shape (initial : β) (input : Nat → β) (depth time : Nat) :
    (registers initial input depth time).length = depth := by
  simp [registers]

/-- Every register, including intermediate stages, has the declared initial value. -/
theorem registers_init (initial : β) (input : Nat → β) (depth : Nat) :
    registers initial input depth 0 = List.replicate depth initial := by
  have hmap : ∀ xs : List Nat,
      xs.map (fun k => pipeline initial input (k + 1) 0) =
        List.replicate xs.length initial := by
    intro xs
    induction xs with
    | nil => rfl
    | cons k xs ih =>
      change initial :: xs.map (fun k => pipeline initial input (k + 1) 0) =
        initial :: List.replicate xs.length initial
      exact congrArg (List.cons initial) ih
  unfold registers
  rw [hmap]
  simp

/-- Each stage takes the preceding stage's previous-clock value. Stage zero is input. -/
theorem registers_transition (initial : β) (input : Nat → β) (depth time : Nat) :
    registers initial input depth (time + 1) =
      (List.range depth).map (fun k => pipeline initial input k time) := by
  simp [registers, pipeline]

/-- Whole-bank shift equation, with the current input entering the first register. -/
theorem registers_shift (initial : β) (input : Nat → β) (depth time : Nat) :
    registers initial input (depth + 1) (time + 1) =
      input time :: registers initial input depth time := by
  rw [registers_transition]
  rw [List.range_succ_eq_map]
  simp [registers, List.map_map, pipeline, Function.comp_def]

theorem registers_prefix (initial : β) (input other : Nat → β)
    (depth time horizon : Nat) (ht : time ≤ horizon)
    (h : ∀ s, s ≤ horizon → input s = other s) :
    registers initial input depth time = registers initial other depth time := by
  unfold registers
  apply congrArg (fun f : Nat → β => (List.range depth).map f)
  funext k
  exact pipeline_prefix initial input other (k + 1) time horizon ht h

end Casper.Blocks.CosinFamily
