import CasperLean.Blocks.DblBufferModel

/-!
# Independent history contract for dbl_buffer

The specification scans a finite input prefix backwards for a matching write.
It does not call `commit`, `eventState`, `memoryAt`, `ramRead`, or `run`.
Read identities and last-writer identities remain visible even when payloads
are equal. The proofs connect the executable two-RAM state to this history.
-/

namespace Casper.DblBuffer

universe u

variable {α : Type u} {depth : Nat}

/-- An input event writes this bank and address. -/
abbrev Writes (input : Nat → Input depth α) (bank : Bool) (addr : Fin depth)
    (event : Nat) : Prop :=
  (input event).we = true ∧ (input event).rwMode = bank ∧ (input event).wrAddr = addr

/-- Independent reverse-prefix search; the event at `before` is excluded. -/
def lastWriter (input : Nat → Input depth α) (bank : Bool) (addr : Fin depth)
    (before : Nat) : Option Nat :=
  (List.range before).reverse.find? (fun event => decide (Writes input bank addr event))

def expectedCell (zero : α) (input : Nat → Input depth α) (bank : Bool)
    (addr : Fin depth) (before : Nat) : Cell α :=
  match lastWriter input bank addr before with
  | none => ⟨zero, none⟩
  | some writer => ⟨(input writer).din, some writer⟩

/-- A read always addresses the bank opposite the current writing bank. -/
def readSpec (zero : α) (input : Nat → Input depth α) (event : Nat) :
    Observation depth α :=
  ⟨event, !(input event).rwMode, (input event).rdAddr,
    expectedCell zero input (!(input event).rwMode) (input event).rdAddr event⟩

/-- Public temporal contract; startup absence is an instrumentation convention. -/
def contract (zero : α) (latency : Nat) (input : Nat → Input depth α)
    (clock : Nat) : Option (Observation depth α) :=
  if clock < latency + 2 then none
  else some (readSpec zero input (clock - (latency + 2)))

theorem lastWriter_zero (input : Nat → Input depth α) (bank : Bool)
    (addr : Fin depth) : lastWriter input bank addr 0 = none := rfl

theorem lastWriter_succ (input : Nat → Input depth α) (bank : Bool)
    (addr : Fin depth) (n : Nat) :
    lastWriter input bank addr (n + 1) =
      if Writes input bank addr n then some n else lastWriter input bank addr n := by
  by_cases h : Writes input bank addr n <;>
    simp [lastWriter, List.range_succ, List.reverse_append, h]

/-- Exact bounded maximality, including identity, not merely payload equality. -/
theorem lastWriter_some_iff (input : Nat → Input depth α) (bank : Bool)
    (addr : Fin depth) (n writer : Nat) :
    lastWriter input bank addr n = some writer ↔
      writer < n ∧ Writes input bank addr writer ∧
        ∀ event, writer < event → event < n → ¬ Writes input bank addr event := by
  induction n generalizing writer with
  | zero => simp [lastWriter_zero]
  | succ n ih =>
    rw [lastWriter_succ]
    by_cases h : Writes input bank addr n
    · rw [ite_eq_left h]
      constructor
      · intro heq
        have hw : n = writer := Option.some.inj heq
        subst writer
        exact ⟨by omega, h, by intro event hne hen; omega⟩
      · rintro ⟨hw, hm, hmax⟩
        have heq : writer = n := by
          by_contra hne
          exact hmax n (by omega) (by omega) h
        subst writer
        rfl
    · rw [ite_eq_right h, ih]
      constructor
      · rintro ⟨hw, hm, hmax⟩
        refine ⟨by omega, hm, ?_⟩
        intro event hwe hen he
        by_cases heq : event = n
        · subst event
          exact h he
        · exact hmax event hwe (by omega) he
      · rintro ⟨hw, hm, hmax⟩
        have hne : writer ≠ n := by
          intro heq
          subst writer
          exact h hm
        refine ⟨by omega, hm, ?_⟩
        intro event hwe hen
        exact hmax event hwe (by omega)

/-- An initialized cell is exactly a cell with no earlier matching write. -/
theorem lastWriter_none_iff (input : Nat → Input depth α) (bank : Bool)
    (addr : Fin depth) (n : Nat) :
    lastWriter input bank addr n = none ↔
      ∀ event, event < n → ¬ Writes input bank addr event := by
  induction n with
  | zero => simp [lastWriter_zero]
  | succ n ih =>
    rw [lastWriter_succ]
    by_cases h : Writes input bank addr n
    · rw [ite_eq_left h]
      constructor
      · intro heq
        cases heq
      · intro hall
        exact False.elim (hall n (by omega) h)
    · rw [ite_eq_right h, ih]
      constructor
      · intro hall event hen
        by_cases heq : event = n
        · subst event
          exact h
        · exact hall event (by omega)
      · intro hall event hen
        exact hall event (by omega)

theorem expectedCell_zero (zero : α) (input : Nat → Input depth α)
    (bank : Bool) (addr : Fin depth) :
    expectedCell zero input bank addr 0 = ⟨zero, none⟩ := rfl

theorem expectedCell_succ (zero : α) (input : Nat → Input depth α)
    (bank : Bool) (addr : Fin depth) (n : Nat) :
    expectedCell zero input bank addr (n + 1) =
      if Writes input bank addr n then ⟨(input n).din, some n⟩
      else expectedCell zero input bank addr n := by
  by_cases h : Writes input bank addr n
  · simp only [expectedCell, lastWriter_succ, ite_eq_left h]
  · simp only [expectedCell, lastWriter_succ, ite_eq_right h]

/-- All banks, all addresses, arbitrary input histories, and arbitrary clocks. -/
theorem eventState_eq_expectedCell (zero : α) (input : Nat → Input depth α)
    (n : Nat) (bank : Bool) (addr : Fin depth) :
    eventState zero input n bank addr = expectedCell zero input bank addr n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [eventState, commit_cell, expectedCell_succ, Writes, ih]

theorem memoryAt_eq_expectedCell (zero : α) (input : Nat → Input depth α)
    (n : Nat) (bank : Bool) (addr : Fin depth) :
    memoryAt zero input (n + 1) bank addr = expectedCell zero input bank addr n := by
  rw [memoryAt_succ, eventState_eq_expectedCell]

theorem expectedCell_writer (zero : α) (input : Nat → Input depth α)
    (bank : Bool) (addr : Fin depth) (n : Nat) :
    (expectedCell zero input bank addr n).writer = lastWriter input bank addr n := by
  unfold expectedCell
  cases lastWriter input bank addr n <;> rfl

theorem expectedCell_of_latest (zero : α) (input : Nat → Input depth α)
    (bank : Bool) (addr : Fin depth) (n writer : Nat)
    (h : lastWriter input bank addr n = some writer) :
    expectedCell zero input bank addr n = ⟨(input writer).din, some writer⟩ := by
  simp [expectedCell, h]

theorem expectedCell_of_no_write (zero : α) (input : Nat → Input depth α)
    (bank : Bool) (addr : Fin depth) (n : Nat)
    (h : ∀ event, event < n → ¬ Writes input bank addr event) :
    expectedCell zero input bank addr n = ⟨zero, none⟩ := by
  simp [expectedCell, (lastWriter_none_iff input bank addr n).mpr h]

/-- A useful input-side service condition: write, retain, then read that cell. -/
theorem expectedCell_of_service (zero : α) (input : Nat → Input depth α)
    (bank : Bool) (addr : Fin depth) (n writer : Nat)
    (hbefore : writer < n) (hwrite : Writes input bank addr writer)
    (hretain : ∀ event, writer < event → event < n → ¬ Writes input bank addr event) :
    expectedCell zero input bank addr n = ⟨(input writer).din, some writer⟩ := by
  apply expectedCell_of_latest
  exact (lastWriter_some_iff input bank addr n writer).mpr ⟨hbefore, hwrite, hretain⟩

theorem readSpec_of_service (zero : α) (input : Nat → Input depth α)
    (event writer : Nat) (hbefore : writer < event)
    (hwrite : Writes input (!(input event).rwMode) (input event).rdAddr writer)
    (hretain : ∀ k, writer < k → k < event →
      ¬ Writes input (!(input event).rwMode) (input event).rdAddr k) :
    (readSpec zero input event).cell = ⟨(input writer).din, some writer⟩ := by
  exact expectedCell_of_service zero input (!(input event).rwMode)
    (input event).rdAddr event writer hbefore hwrite hretain

/-- Writer identity exposes wrong-bank, stale-value, and future-write defects. -/
theorem readSpec_writer_iff (zero : α) (input : Nat → Input depth α)
    (event writer : Nat) :
    (readSpec zero input event).cell.writer = some writer ↔
      writer < event ∧
        Writes input (!(input event).rwMode) (input event).rdAddr writer ∧
        ∀ k, writer < k → k < event →
          ¬ Writes input (!(input event).rwMode) (input event).rdAddr k := by
  simp only [readSpec, expectedCell_writer, lastWriter_some_iff]

/-- The RAM state uses only the processed prefix; future continuation is arbitrary. -/
theorem eventState_prefix (zero : α) (input other : Nat → Input depth α) (n : Nat) :
    (∀ event, event < n → input event = other event) →
      eventState zero input n = eventState zero other n := by
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    have hp : ∀ event, event < n → input event = other event := by
      intro event he
      exact h event (by omega)
    rw [eventState, eventState, ih hp, h n (by omega)]

theorem expectedCell_prefix (zero : α) (input other : Nat → Input depth α)
    (bank : Bool) (addr : Fin depth) (n : Nat)
    (h : ∀ event, event < n → input event = other event) :
    expectedCell zero input bank addr n = expectedCell zero other bank addr n := by
  rw [← eventState_eq_expectedCell, ← eventState_eq_expectedCell]
  exact congrFun (congrFun (eventState_prefix zero input other n h) bank) addr

theorem readSpec_prefix (zero : α) (input other : Nat → Input depth α) (n : Nat)
    (h : ∀ event, event ≤ n → input event = other event) :
    readSpec zero input n = readSpec zero other n := by
  have hn : input n = other n := h n (Nat.le_refl n)
  have hp : ∀ event, event < n → input event = other event := by
    intro event he
    exact h event (by omega)
  simp only [readSpec, hn, expectedCell_prefix zero input other _ _ n hp]

end Casper.DblBuffer
