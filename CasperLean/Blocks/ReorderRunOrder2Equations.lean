/- Candidate equations for the exact optional order-two source graph. -/
import CasperLean.Blocks.ReorderRunOrder2Structure

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem reorderO2Table_size (map : List ℤ) (ml bl fl : ℕ) (bm : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (reorderO2Table map ml bl fl bm ins T).size = 28 := by rfl

/-- Every candidate stream is exactly the original primitive applied to the
original compiled predecessor streams; no ideal reorder engine is assumed. -/
theorem reorderO2_equations (map : List ℤ) (ml bl fl : ℕ) (bm : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    RunEquations (reorderSyncO2Raw map ml bl fl bm) ins T
      (reorderO2Table map ml bl fl bm ins T) := by
  intro i hi
  have h : i < 28 := by simpa [reorderO2Table_size] using hi
  interval_cases i <;>
    (simp only [runInputs, reorderSyncO2Raw_drivers];
     simp [reorderO2Table, reorderO2First, reorderO2Drivers, runPrim, reorderSyncO2Raw,
       Prim.arity, List.range_succ])

end Casper.Blocks
