import CasperLean.Contracts.FrameLength4Netlist

namespace Casper.Contracts.FrameLength4

/-- Execution of the frozen three-register Boolean network. Clock t observes
its registers before transition t; its output has no added pipeline register. -/
def normalizedState (input : Nat → Input) : Nat → BitVec 3
  | 0 => 0
  | t+1 => (normalizedStep (normalizedState input t) (input t)).1

def normalizedOutput (input : Nat → Input) (t : Nat) : Bool :=
  (normalizedStep (normalizedState input t) (input t)).2

/-- Unbounded implementation/model state correspondence; no step-equivalence
premise is assumed. The finite local certificate discharges that obligation. -/
theorem normalized_state_refines (input : Nat → Input) (t : Nat) :
    normalizedState input t = state input t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [normalizedState, ih, normalized_step_refines, state]

theorem normalized_output_refines (input : Nat → Input) (t : Nat) :
    normalizedOutput input t = output input t := by
  simp [normalizedOutput, normalized_state_refines, normalized_step_refines, output]

/-- Complete normalized implementation contract for every control history:
state value modulo eight and exact current-clock public error, including stalls,
invalid markers, resets after terminals, and all overlength aliases. -/
theorem normalized_complete_contract (input : Nat → Input) (t : Nat) :
    (normalizedState input t).toNat = openWords input t % 8 ∧
    normalizedOutput input t =
      (terminal (input t) && decide (openWords input t % 8 ≠ 3)) := by
  rw [normalized_state_refines, normalized_output_refines]
  exact complete_contract input t

/-- The normalized circuit checks a productive four-word frame on its terminal
clock, with the same no-error/reset guarantee as the complete model contract. -/
theorem normalized_four_word_progress (input : Nat → Input) (start n : Nat)
    (fresh : openWords input start = 0)
    (quiet : ∀ j < n, terminal (input (start+j)) = false)
    (three : admitted input start n = 3)
    (last : terminal (input (start+n)) = true) :
    normalizedOutput input (start+n) = false ∧
    normalizedState input (start+n+1) = 0 ∧ openWords input (start+n+1) = 0 := by
  rw [normalized_output_refines, normalized_state_refines]
  exact four_word_progress input start n fresh quiet three last

/-- A post-edge rather than pre-edge observer produces the wrong flag on a
correct terminal. This fixes the sampling convention with a concrete witness. -/
theorem wrong_observation_clock_rejected :
    let i : Input := ⟨true,true,false⟩
    (normalizedStep 3 i).2 = false ∧ flag (normalizedStep 3 i).1 i = true := by
  decide +kernel

/-- Ungated EOF must not reset or raise error on an invalid clock. -/
theorem invalid_marker_control :
    let i : Input := ⟨false,true,true⟩
    normalizedStep 2 i = (2,false) := by
  decide +kernel

/-- The ideal exact-length oracle is deliberately rejected: twelve admitted
words alias four in this configured three-bit implementation. -/
theorem normalized_twelve_word_alias (input : Nat → Input) (t : Nat)
    (count : openWords input t = 11) (last : terminal (input t) = true) :
    normalizedOutput input t = false := by
  rw [normalized_output_refines]
  exact twelve_word_alias input t count last

end Casper.Contracts.FrameLength4
