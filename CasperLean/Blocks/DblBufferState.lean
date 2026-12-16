import CasperLean.Blocks.DblBufferModel

/-! Operational register semantics for every finite delay in the source graph. -/

namespace Casper.DblBuffer

/-- A chain's register contents, nearest input first, after `clock` edges.
Any finite source pipeline is a finite prefix of this executable recurrence. -/
def registerState (input : Nat → Option α) : Nat → Nat → Option α
  | 0, _ => none
  | clock + 1, 0 => input clock
  | clock + 1, stage + 1 => registerState input clock stage

theorem delay_zero (input : Nat → Option α) (clock : Nat) :
    delay 0 input clock = input clock := by simp [delay]

theorem delay_initial (input : Nat → Option α) (stage : Nat) :
    delay (stage + 1) input 0 = none := by simp [delay]

theorem delay_register_step (input : Nat → Option α) (stage clock : Nat) :
    delay (stage + 1) input (clock + 1) = delay stage input clock := by
  simp [delay, Nat.add_lt_add_iff_right, Nat.add_sub_add_right]

/-- No abstract delay-correctness premise: the register recurrence is proved. -/
theorem registerState_eq_delay (input : Nat → Option α) (clock stage : Nat) :
    registerState input clock stage = delay (stage + 1) input clock := by
  induction clock generalizing stage with
  | zero => simp [registerState, delay]
  | succ clock ih =>
    cases stage with
    | zero => simp [registerState, delay]
    | succ stage =>
      rw [registerState, ih, delay_register_step]

def pipelineState (input : Nat → Option α) (stages clock : Nat) : List (Option α) :=
  (List.range stages).map (registerState input clock)

theorem pipelineState_shape (input : Nat → Option α) (stages clock : Nat) :
    (pipelineState input stages clock).length = stages := by simp [pipelineState]

theorem pipelineState_initial (input : Nat → Option α) (stages : Nat) :
    pipelineState input stages 0 = List.replicate stages none := by
  simp [pipelineState, registerState]

theorem pipelineState_history (input : Nat → Option α) (stages clock : Nat) :
    pipelineState input stages clock =
      (List.range stages).map (fun stage => delay (stage + 1) input clock) := by
  apply List.map_congr_left
  intro stage _
  exact registerState_eq_delay input clock stage

/-- Each RAM returns the old cell, even when that same bank is being written. -/
theorem ram_read_before_write (zero : α) (input : Nat → Input depth α)
    (bank : Bool) (event : Nat) :
    ramRead zero input bank (event + 1) =
      some ⟨event, bank, bankAddress bank (input event),
        eventState zero input event bank (bankAddress bank (input event))⟩ := by
  simp [ramRead, front_succ, memoryAt_succ]

/-- The public reading bank is protected from the simultaneous write. -/
theorem simultaneous_distinct_banks (s : State depth α) (event : Nat)
    (i : Input depth α) :
    commit s event i (!i.rwMode) i.rdAddr = s (!i.rwMode) i.rdAddr ∧
      bankAddress (!i.rwMode) i = i.rdAddr ∧ bankWriteEnable (!i.rwMode) i = false := by
  exact ⟨congrFun (reading_bank_unchanged s event i) i.rdAddr,
    bankAddress_read i, bankWriteEnable_read i⟩

end Casper.DblBuffer
