import CasperLean.Blocks.ReorderRunOrder1Streams

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem reorderSyncO1Raw_blocks_length (map : List ℤ) (ml bl fl : ℕ) :
    (reorderSyncO1Raw map ml bl fl).blocks.length = 18 := by rfl

def reorderO1Drivers : Array (Array (Option (ℕ × ℕ))) :=
  #[#[], #[some (0,1)], #[some (0,1)], #[some (0,1)],
    #[some (2,1)], #[some (4,1)], #[some (3,1)], #[some (6,1)],
    #[], #[some (8,1)], #[some (9,1),some (1,1)],
    #[some (9,1),some (10,1)], #[some (11,1)], #[some (12,1)],
    #[], #[some (14,1)], #[some (17,1)], #[some (15,1),some (7,1)]]

theorem reorderSyncO1Raw_drivers (map : List ℤ) (ml bl fl : ℕ) :
    runDrivers (reorderSyncO1Raw map ml bl fl) = reorderO1Drivers := by
  simp [runDrivers, reorderSyncO1Raw, reorderO1Drivers, Netlist.driver,
    Prim.arity, List.findIdx?_cons, List.range_succ]

end Casper.Blocks
