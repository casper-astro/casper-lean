/- Exact source single-lane in-place order-greater-than-two reorder graph. -/
import CasperLean.Blocks.ReorderSourceOrder2

namespace Casper.Blocks
open Casper.HW

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def reorderSyncInPlaceRaw (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool) : Netlist ReorderV := Id.run do
  let N := map.length
  let w := Nat.log2 (N - 1) + 1
  let mN := map.map Int.toNat
  let ty : Ty := { w }
  let rep : Prim := .lib "casper_library_bus/bus_replicate"
    [("replication", "1"), ("csp_latency", "0"), ("misc", "off")] 1 1
    (Netlist.sem 64 (busReplicate ⟨1, 0, false, false⟩))
  let expandWe : Prim := .lib "casper_library_flow_control/bus_expand"
    [("mode", "divisions of equal size"), ("outputNum", "1"), ("outputWidth", "1"),
     ("outputBinaryPt", "0"), ("outputArithmeticType", "2")] 1 1
    (Netlist.sem 64 (busExpand ⟨true, 1, [1], [0], [2]⟩))
  let expandAddr : Prim := .lib "casper_library_flow_control/bus_expand"
    [("mode", "divisions of equal size"), ("outputNum", "1"), ("outputWidth", toString w),
     ("outputBinaryPt", "0"), ("outputArithmeticType", "0")] 1 1
    (Netlist.sem 64 (busExpand ⟨true, 1, [w], [0], [0]⟩))
  let rom : Prim := .romLoop mN ty ml
    [("depth", toString N), ("initVector", mat2str map), ("latency", toString ml),
     ("arith_type", "Unsigned"), ("n_bits", toString w), ("bin_pt", "0"),
     ("distributed_mem", if bramMap then "Block RAM" else "Distributed memory")]
  let buf : Prim := .lib "xbsIndex_r4/Single Port RAM"
    [("depth", toString (2 ^ w)), ("optimize", "Speed"),
     ("write_mode", "Read Before Write"), ("latency", toString (bl + fl))] 3 1
    (spramInitSem (2 ^ w) (bl + fl) (spramDefaultInit (2 ^ w)))
  let blocks : List (ReorderV × Prim) :=
    [(.en,.inport 2),(.delayWe0,.delay (2+ml) true),(.delayWe1,.delay (2+ml) true),
     (.delayWe2,.delay (2+ml) true),(.delayValid,.delay (bl+fl) true),(.valid,.outport 2),
     (.weReplicate,rep),(.weExpand,expandWe),(.sync,.inport 1),
     (.preSyncDelay,.delay (2+ml) true),(.orB,.logical .or 2 0),
     (.syncDelayEn,.lib "casper_library_delays/sync_delay_en" [("DelayLen",toString N)]
       2 1 (Netlist.sem 64 (syncDelay "sync_delay_en" N))),
     (.postSyncDelay,.delay (bl+fl) true),(.syncOut,.outport 1),
     (.din 0,.inport 3),(.delayDin 0,.delay (2+ml) true),(.dout 0,.outport 3),
     (.addrReplicate,rep),(.addrExpand,expandAddr),(.buf 0,buf)]
  let middle : List (ReorderV × Prim) := [(.counter, .counter { w := w, rst := true, en := true }),
        (.dsync, .delay 1 true), (.msb, .sliceU 1 0 true),
        (.edgeDetect, .lib "casper_library_misc/edge_detect"
          [("edge", "Falling"), ("polarity", "Active High")] 1 1
          (Netlist.sem 64 (edgeDetect "Falling" "Active High"))),
        (.mapSrc, .regRE true true 0), (.dmapSrc, .delay ml true), (.mapMux, .mux 2 1),
        (.daddr0, .delay 1 true),
        (.currentMap, .lib "casper_library_bus/bus_dual_port_ram"
          [("n_bits", toString w), ("bin_pts", "0"),
           ("init_vector", s!"[0:{2 ^ w - 1}]'"), ("max_fanout", "1"),
           ("mem_type", (if bramMap then "Block RAM" else "Distributed memory")), ("bram_optimization", "Speed"), ("async_a", "off"),
           ("async_b", "off"), ("misc", "off"), ("bram_latency", toString ml),
           ("fan_latency", toString (1 + ml + 1)), ("addra_register", "on"),
           ("dina_register", "off"), ("dina_implementation", "behavioral"),
           ("wea_register", "on"), ("wea_implementation", "core"), ("addrb_register", "off"),
           ("addra_implementation", "behavioral"), ("dinb_register", "off"),
           ("dinb_implementation", "behavioral"), ("web_register", "off"),
           ("web_implementation", "behavioral")] (if bramMap then 6 else 4) 2
          (busDpramSem (reorderCm0 (2 ^ w)) ty ml (1 + ml + 1))),
        (.term, .lib "Terminator" [] 1 0 fun _ _ => #[])]
  let wires : List (Wire ReorderV) :=
    [⟨.en,1,.delayWe0,1⟩,⟨.en,1,.delayWe1,1⟩,⟨.en,1,.delayWe2,1⟩,
     ⟨.delayWe1,1,.delayValid,1⟩,⟨.delayValid,1,.valid,1⟩,
     ⟨.delayWe2,1,.weReplicate,1⟩,⟨.weReplicate,1,.weExpand,1⟩,
     ⟨.sync,1,.preSyncDelay,1⟩,⟨.delayWe0,1,.orB,2⟩,
     ⟨.preSyncDelay,1,.orB,1⟩,⟨.orB,1,.syncDelayEn,2⟩,
     ⟨.preSyncDelay,1,.syncDelayEn,1⟩,⟨.syncDelayEn,1,.postSyncDelay,1⟩,
     ⟨.postSyncDelay,1,.syncOut,1⟩,
     ⟨.din 0,1,.delayDin 0,1⟩,
    ⟨.addrReplicate,1,.addrExpand,1⟩,
    ⟨.weExpand,1,.buf 0,3⟩,⟨.addrExpand,1,.buf 0,1⟩,
    ⟨.delayDin 0,1,.buf 0,2⟩,⟨.buf 0,1,.dout 0,1⟩]
  let middleWires : List (Wire ReorderV) := [⟨.sync, 1, .counter, 1⟩, ⟨.en, 1, .counter, 2⟩, ⟨.sync, 1, .dsync, 1⟩,
        ⟨.counter, 1, .msb, 1⟩, ⟨.msb, 1, .edgeDetect, 1⟩, ⟨.edgeDetect, 1, .mapSrc, 1⟩,
        ⟨.dsync, 1, .mapSrc, 2⟩, ⟨.edgeDetect, 1, .mapSrc, 3⟩, ⟨.mapSrc, 1, .dmapSrc, 1⟩,
        ⟨.dmapSrc, 1, .mapMux, 1⟩, ⟨.mapMux, 1, .addrReplicate, 1⟩, ⟨.counter, 1, .daddr0, 1⟩,
        ⟨.daddr0, 1, .currentMap, 4⟩, ⟨.currentMap, 2, .mapMux, 3⟩, ⟨.currentMap, 1, .term, 1⟩]
  let extra : List (ReorderV × Prim) := if bramMap then
    [(.blank,.constant ty 0 "0"),(.never,.constant {w:=1,bool:=true} 0 "0")] else []
  let extraWires : List (Wire ReorderV) := if bramMap then
    [⟨.blank,1,.currentMap,5⟩,⟨.never,1,.currentMap,6⟩] else []
  let final : List (ReorderV × Prim) :=
    [(.den,.delay (1+ml) true),(.daddr1,.delay ml true),(.mapMod,rom),(.dnewMap,.delay 1 true)]
  let finalWires : List (Wire ReorderV) :=
    [⟨.en,1,.den,1⟩,⟨.den,1,.currentMap,3⟩,⟨.daddr0,1,.daddr1,1⟩,
     ⟨.daddr1,1,.mapMux,2⟩,⟨.daddr1,1,.currentMap,1⟩,⟨.mapMux,1,.mapMod,1⟩,
     ⟨.mapMod,1,.dnewMap,1⟩,⟨.dnewMap,1,.currentMap,2⟩]
  return ⟨blocks ++ middle ++ extra ++ final,
    wires ++ middleWires ++ extraWires ++ finalWires,reorderSyncName⟩

/-- The original initializer selects this graph for a successful order greater than two.
The numeric child semantics and initialization are exactly those in `reorder`. -/
theorem reorderSyncInPlace_generate_clean (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (order : ℕ) (hN : 2 ≤ map.length)
    (hpow : 2 ^ (Nat.log2 (map.length - 1) + 1) = map.length)
    (horder : computeOrder (map.map Int.toNat) = some order) (ho : 2 < order) :
    reorder (reorderSyncParams map ml bl fl bramMap) =
      .ok (reorderSyncInPlaceRaw map ml bl fl bramMap).clean := by
  have hne : map ≠ [] := by intro h; simp [h] at hN
  have h1 : map.length ≠ 1 := by omega
  have ho1 : order ≠ 1 := by omega
  have ho2 : order ≠ 2 := by omega
  cases bramMap <;>
    simp [reorder,reorderSyncParams,hne,h1,horder,hpow,ho1,ho2,
      reorderSyncInPlaceRaw,List.range_one] <;> rfl


/-- Every original node is connected and each primitive input has an actual driver. -/
theorem reorderSyncInPlaceRaw_clean (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool) :
    (reorderSyncInPlaceRaw map ml bl fl bramMap).clean =
      reorderSyncInPlaceRaw map ml bl fl bramMap := by
  cases bramMap
  · apply Netlist.clean_eq_self
    · intro b p hp j hj
      simp [reorderSyncInPlaceRaw] at hp
      rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rcases h with ⟨rfl,rfl⟩
      all_goals simp [Prim.arity] at hj
      all_goals have hj6 : j < 6 := by omega
      all_goals interval_cases j <;> simp [reorderSyncInPlaceRaw,Netlist.driver] at *
    · intro b p hp
      simp [reorderSyncInPlaceRaw] at hp ⊢
      rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rcases h with ⟨rfl,rfl⟩ <;> aesop
  · apply Netlist.clean_eq_self
    · intro b p hp j hj
      simp [reorderSyncInPlaceRaw] at hp
      rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rcases h with ⟨rfl,rfl⟩
      all_goals simp [Prim.arity] at hj
      all_goals have hj6 : j < 6 := by omega
      all_goals interval_cases j <;> simp [reorderSyncInPlaceRaw,Netlist.driver] at *
    · intro b p hp
      simp [reorderSyncInPlaceRaw] at hp ⊢
      rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rcases h with ⟨rfl,rfl⟩ <;> aesop

/-- The actual successful source graph is already a cleanup fixed point. -/
theorem reorderSyncInPlace_generate (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (order : ℕ) (hN : 2 ≤ map.length)
    (hpow : 2 ^ (Nat.log2 (map.length - 1) + 1) = map.length)
    (horder : computeOrder (map.map Int.toNat) = some order) (ho : 2 < order) :
    reorder (reorderSyncParams map ml bl fl bramMap) =
      .ok (reorderSyncInPlaceRaw map ml bl fl bramMap) := by
  rw [reorderSyncInPlace_generate_clean map ml bl fl bramMap order hN hpow horder ho,
    reorderSyncInPlaceRaw_clean]

end Casper.Blocks
