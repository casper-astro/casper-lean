/- Exact physical run and library semantics of the source order-one graph. -/
import CasperLean.Blocks.ReorderRunOrder1Core
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem reorderO1_collect (map : List ℤ) (ml bl fl : ℕ)  (T : ℕ) (st : RunState) :
    runCollect (reorderSyncO1Raw map ml bl fl) T st =
      #[(st[13]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
        (st[5]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
        (st[16]!.bind (·[0]?)).getD (Array.replicate (T+1) none)] := by
  simp [runCollect, reorderSyncO1Raw, List.findIdx?_cons,
    Array.range_succ, show Array.range 0 = (#[] : Array ℕ) from rfl, List.foldl_cons, Function.comp_def]
theorem reorderO1_run (map : List ℤ) (ml bl fl : ℕ) 
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (reorderSyncO1Raw map ml bl fl).run ins T =
      reorderO1Outputs map ml bl fl ins T := by
  rw [run_eq_schedule, reorderO1_schedule, reorderO1_collect]
  simp [reorderO1Outputs, reorderO1First, reorderO1Table]

/-- The original successful initializer executes this exact optional stream trace. -/
theorem reorderSyncO1_sem (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (hN : 2 ≤ map.length)
    (hpow : 2 ^ (Nat.log2 (map.length - 1) + 1) = map.length)
    (horder : computeOrder (map.map Int.toNat) = some 1)
    (fuel : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.sem fuel (reorder (reorderSyncParams map ml bl fl bramMap)) ins T =
      reorderO1Outputs map ml bl fl ins T := by
  rw [reorderSyncO1_generate map ml bl fl bramMap hN hpow horder]
  exact reorderO1_run map ml bl fl ins T

end Casper.Blocks
