import CasperLean.Blocks.ReorderRunOrder1Structure

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem reorderO1Table_size (map : List ℤ) (ml bl fl : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (reorderO1Table map ml bl fl ins T).size = 18 := by rfl

theorem reorderO1_equations (map : List ℤ) (ml bl fl : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    RunEquations (reorderSyncO1Raw map ml bl fl) ins T
      (reorderO1Table map ml bl fl ins T) := by
  intro i hi
  have h : i < 18 := by simpa [reorderO1Table_size] using hi
  interval_cases i <;>
    (simp only [runInputs, reorderSyncO1Raw_drivers];
     simp [reorderO1Table, reorderO1First, reorderO1Drivers, runPrim,
       reorderSyncO1Raw, Prim.arity, List.range_succ])

end Casper.Blocks
