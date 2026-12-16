/-
  Concrete boundaries between the recursive evaluator and the execution engine.

  These examples are outside the total-input assumptions used in the pipeline and
  complex-bus proofs. They show that a general `eval`/`out` correspondence needs
  hypotheses on the primitives and inputs; `out` obtains its result from `run`.
-/
import CasperLean.Core.Netlist

namespace Casper.HW.EvaluatorBoundary

/-- An acyclic inport -> one-cycle ROM -> outport drawing. -/
def romLoopAcyclic : Netlist ℕ where
  blocks := [(0, .inport 1), (1, .romLoop [5] { w := 3 } 1 []), (2, .outport 1)]
  wires := [⟨0, 1, 1, 1⟩, ⟨1, 1, 2, 1⟩]
  name := fun _ => ""

/-- No input value is available. -/
def missingInput : ℕ → ℕ → Option TV := fun _ _ => none

/-- A valid address at cycle zero, followed by missing inputs. -/
def disappearingInput (port t : ℕ) : Option TV :=
  if port = 1 ∧ t = 0 then some ⟨{ w := 2 }, 0⟩ else none

/-- `eval` supplies the ROM's typed power-up zero; `out` supplies no value. -/
theorem romLoop_startup_values :
    romLoopAcyclic.eval missingInput 3 0 2 1 = some ⟨{ w := 3 }, 0⟩ ∧
    romLoopAcyclic.out missingInput 3 1 0 = none := by
  constructor <;> decide +kernel

theorem romLoop_startup_eval_ne_out :
    romLoopAcyclic.eval missingInput 3 0 2 1 ≠ romLoopAcyclic.out missingInput 3 1 0 := by
  rcases romLoop_startup_values with ⟨heval, hout⟩
  rw [heval, hout]
  decide

/-- After latency, `eval` reads the past address, while `out` also needs the
current input to produce a ROM value. -/
theorem romLoop_after_latency_values :
    romLoopAcyclic.eval disappearingInput 3 1 2 1 = some ⟨{ w := 3 }, 5⟩ ∧
    romLoopAcyclic.out disappearingInput 3 1 1 = none := by
  constructor <;> decide +kernel

theorem romLoop_after_latency_eval_ne_out :
    romLoopAcyclic.eval disappearingInput 3 1 2 1 ≠
      romLoopAcyclic.out disappearingInput 3 1 1 := by
  rcases romLoop_after_latency_values with ⟨heval, hout⟩
  rw [heval, hout]
  decide

end Casper.HW.EvaluatorBoundary
