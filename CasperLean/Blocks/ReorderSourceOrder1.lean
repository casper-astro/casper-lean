/- Exact single-lane synchronous order-one source branch of `reorder_init.m`. -/
import CasperLean.Blocks.ReorderSourceOrder2

namespace Casper.Blocks
open Casper.HW

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- The source order-one delay graph before `clean_blocks`. -/
def reorderSyncO1Raw (map : List ℤ) (ml bl fl : ℕ) : Netlist ReorderV := Id.run do
  let N := map.length
  let P := ml + 2
  let Q := bl + fl
  let rep : Prim := .lib "casper_library_bus/bus_replicate"
    [("replication", "1"), ("csp_latency", "0"), ("misc", "off")] 1 1
    (Netlist.sem 64 (busReplicate ⟨1, 0, false, false⟩))
  let expandWe : Prim := .lib "casper_library_flow_control/bus_expand"
    [("mode", "divisions of equal size"), ("outputNum", "1"), ("outputWidth", "1"),
     ("outputBinaryPt", "0"), ("outputArithmeticType", "2")] 1 1
    (Netlist.sem 64 (busExpand ⟨true, 1, [1], [0], [2]⟩))
  let blocks : List (ReorderV × Prim) :=
    [(.en,.inport 2),(.delayWe0,.delay P true),(.delayWe1,.delay P true),
     (.delayWe2,.delay P true),(.delayValid,.delay Q true),(.valid,.outport 2),
     (.weReplicate,rep),(.weExpand,expandWe),(.sync,.inport 1),
     (.preSyncDelay,.delay P true),(.orB,.logical .or 2 0),
     (.syncDelayEn,.lib "casper_library_delays/sync_delay_en" [("DelayLen",toString N)]
       2 1 (Netlist.sem 64 (syncDelay "sync_delay_en" N))),
     (.postSyncDelay,.delay Q true),(.syncOut,.outport 1),
     (.din 0,.inport 3),(.delayDin 0,.delay P true),(.dout 0,.outport 3),
     (.delayDinBram 0,.lib "casper_library_delays/delay_bram_en_plus"
       [("DelayLen","length(map)"),("bram_latency",toString Q)] 2 1
       (delayBramEnPlusSem N Q))]
  let wires : List (Wire ReorderV) :=
    [⟨.en,1,.delayWe0,1⟩,⟨.en,1,.delayWe1,1⟩,⟨.en,1,.delayWe2,1⟩,
     ⟨.delayWe1,1,.delayValid,1⟩,⟨.delayValid,1,.valid,1⟩,
     ⟨.delayWe2,1,.weReplicate,1⟩,⟨.weReplicate,1,.weExpand,1⟩,
     ⟨.sync,1,.preSyncDelay,1⟩,⟨.delayWe0,1,.orB,2⟩,
     ⟨.preSyncDelay,1,.orB,1⟩,⟨.orB,1,.syncDelayEn,2⟩,
     ⟨.preSyncDelay,1,.syncDelayEn,1⟩,⟨.syncDelayEn,1,.postSyncDelay,1⟩,
     ⟨.postSyncDelay,1,.syncOut,1⟩,
     ⟨.din 0,1,.delayDin 0,1⟩,
     ⟨.delayDin 0,1,.delayDinBram 0,1⟩,
     ⟨.delayDinBram 0,1,.dout 0,1⟩,
     ⟨.weExpand,1,.delayDinBram 0,2⟩]
  return ⟨blocks,wires,reorderSyncName⟩

theorem reorderSyncO1_generate_clean (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (hN : 2 ≤ map.length)
    (hpow : 2 ^ (Nat.log2 (map.length - 1) + 1) = map.length)
    (horder : computeOrder (map.map Int.toNat) = some 1) :
    reorder (reorderSyncParams map ml bl fl bramMap) =
      .ok (reorderSyncO1Raw map ml bl fl).clean := by
  have hne : map ≠ [] := by intro h; simp [h] at hN
  have h1 : map.length ≠ 1 := by omega
  have hpre : 2+ml=ml+2 := Nat.add_comm _ _
  simp [reorder,reorderSyncParams,hne,h1,horder,hpow,
    reorderSyncO1Raw,List.range_one,hpre]
  rfl
/-- The order-one graph survives the original cleanup pass. -/
theorem reorderSyncO1Raw_clean (map : List ℤ) (ml bl fl : ℕ) :
    (reorderSyncO1Raw map ml bl fl).clean = reorderSyncO1Raw map ml bl fl := by
  apply Netlist.clean_eq_self
  · intro b p hp j hj
    simp [reorderSyncO1Raw] at hp
    rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rcases h with ⟨rfl,rfl⟩
    all_goals simp [Prim.arity] at hj
    all_goals have hj2 : j < 2 := by omega
    all_goals interval_cases j <;> simp [reorderSyncO1Raw, Netlist.driver] at *
  · intro b p hp
    simp [reorderSyncO1Raw] at hp ⊢
    rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rcases h with ⟨rfl,rfl⟩ <;> aesop

/-- Generator success and source graph equality for the order-one branch. -/
theorem reorderSyncO1_generate (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (hN : 2 ≤ map.length)
    (hpow : 2 ^ (Nat.log2 (map.length - 1) + 1) = map.length)
    (horder : computeOrder (map.map Int.toNat) = some 1) :
    reorder (reorderSyncParams map ml bl fl bramMap) =
      .ok (reorderSyncO1Raw map ml bl fl) := by
  rw [reorderSyncO1_generate_clean map ml bl fl bramMap hN hpow horder,
    reorderSyncO1Raw_clean]

end Casper.Blocks
