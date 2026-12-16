/- Exact physical run and library semantics of the source order-two graph. -/
import CasperLean.Blocks.ReorderRunOrder2Core
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem reorderO2_collect (map : List ℤ) (ml bl fl : ℕ) (bm : Bool) (T : ℕ) (st : RunState) :
    runCollect (reorderSyncO2Raw map ml bl fl bm) T st =
      #[(st[13]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
        (st[5]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
        (st[16]!.bind (·[0]?)).getD (Array.replicate (T+1) none)] := by
  simp [runCollect, reorderSyncO2Raw, List.findIdx?_cons,
    Array.range_succ, show Array.range 0 = (#[] : Array ℕ) from rfl, List.foldl_cons, Function.comp_def]
theorem reorderO2_run (map : List ℤ) (ml bl fl : ℕ) (bm : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (reorderSyncO2Raw map ml bl fl bm).run ins T =
      reorderO2Outputs map ml bl fl bm ins T := by
  rw [run_eq_schedule, reorderO2_schedule, reorderO2_collect]
  simp [reorderO2Outputs, reorderO2First, reorderO2Table]

/-- The original successful initializer executes this exact optional stream trace. -/
theorem reorderSyncO2_sem (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (hN : 2 ≤ map.length)
    (hpow : 2 ^ (Nat.log2 (map.length - 1) + 1) = map.length)
    (horder : computeOrder (map.map Int.toNat) = some 2)
    (fuel : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.sem fuel (reorder (reorderSyncParams map ml bl fl bramMap)) ins T =
      reorderO2Outputs map ml bl fl bramMap ins T := by
  rw [reorderSyncO2_generate map ml bl fl bramMap hN hpow horder]
  exact reorderO2_run map ml bl fl bramMap ins T

end Casper.Blocks
