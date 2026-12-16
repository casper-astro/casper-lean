/- Actual indexed driver table of the generated order-two drawing. -/
import CasperLean.Blocks.ReorderRunOrder2Streams

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem reorderSyncO2Raw_blocks_length (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool) :
    (reorderSyncO2Raw map ml bl fl bramMap).blocks.length = 28 := by
  rfl

/-- Exact compiled indexed dependencies in original source block order. -/
def reorderO2Drivers : Array (Array (Option (ℕ × ℕ))) :=
  #[#[], #[some (0,1)], #[some (0,1)], #[some (0,1)],
        #[some (2,1)], #[some (4,1)], #[some (3,1)], #[some (6,1)],
        #[], #[some (8,1)], #[some (9,1),some (1,1)],
        #[some (9,1),some (10,1)], #[some (11,1)], #[some (12,1)],
        #[], #[some (14,1)], #[some (23,1)], #[some (8,1),some (0,1)],
        #[some (17,1)], #[some (24,1)], #[some (18,1)], #[some (25,1)],
        #[some (21,1)], #[some (22,1),some (15,1),some (7,1)],
        #[some (17,1)], #[some (19,1),some (20,1),some (27,1)],
        #[some (18,1)], #[some (26,1)]]

/-- The exact zero-based source indexes used by `Netlist.run`. -/
theorem reorderSyncO2Raw_drivers (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool) :
    runDrivers (reorderSyncO2Raw map ml bl fl bramMap) = reorderO2Drivers := by
  simp [runDrivers, reorderSyncO2Raw, reorderO2Drivers, Netlist.driver,
    Prim.arity, List.findIdx?_cons, List.range_succ]

end Casper.Blocks
