/- Compiled source indexes and ports for the higher-order in-place reorder. -/
import CasperLean.Blocks.ReorderSourceInPlace
import CasperLean.Core.AcyclicRunLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- Number of source nodes present only for the block-RAM map layout. -/
def reorderInPlaceExtra (bramMap : Bool) : ℕ := if bramMap then 2 else 0

/-- Original ordered vertex names; no topological reordering is performed. -/
def reorderInPlaceIds (bramMap : Bool) : List ReorderV :=
  [.en,.delayWe0,.delayWe1,.delayWe2,.delayValid,.valid,.weReplicate,.weExpand,
   .sync,.preSyncDelay,.orB,.syncDelayEn,.postSyncDelay,.syncOut,
   .din 0,.delayDin 0,.dout 0,.addrReplicate,.addrExpand,.buf 0,
   .counter,.dsync,.msb,.edgeDetect,.mapSrc,.dmapSrc,.mapMux,.daddr0,.currentMap,.term] ++
  (if bramMap then [.blank,.never] else []) ++ [.den,.daddr1,.mapMod,.dnewMap]

/-- Actual primitive array, retaining the original RAM/edge-detect child calls. -/
def reorderInPlacePrims (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool) : Array Prim := Id.run do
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
  return #[.inport 2,.delay (2+ml) true,.delay (2+ml) true,.delay (2+ml) true,
    .delay (bl+fl) true,.outport 2,rep,expandWe,.inport 1,.delay (2+ml) true,
    .logical .or 2 0,
    .lib "casper_library_delays/sync_delay_en" [("DelayLen",toString N)] 2 1
      (Netlist.sem 64 (syncDelay "sync_delay_en" N)),
    .delay (bl+fl) true,.outport 1,.inport 3,.delay (2+ml) true,.outport 3,
    rep,expandAddr,buf,.counter {w:=w,rst:=true,en:=true},.delay 1 true,.sliceU 1 0 true,
    .lib "casper_library_misc/edge_detect" [("edge","Falling"),("polarity","Active High")] 1 1
      (Netlist.sem 64 (edgeDetect "Falling" "Active High")),
    .regRE true true 0,.delay ml true,.mux 2 1,.delay 1 true,
    .lib "casper_library_bus/bus_dual_port_ram"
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
          (busDpramSem (reorderCm0 (2 ^ w)) ty ml (1 + ml + 1)), .lib "Terminator" [] 1 0 (fun _ _ => #[])] ++
    (if bramMap then #[.constant ty 0 "0",.constant {w:=1,bool:=true} 0 "0"] else #[]) ++
    #[.delay (1+ml) true,.delay ml true,rom,.delay 1 true]

/-- Exact compiled dependencies, including the real current-map feedback cycle. -/
def reorderInPlaceDrivers (bramMap : Bool) : Array (Array (Option (ℕ × ℕ))) :=
  let e := reorderInPlaceExtra bramMap
  #[#[],#[some (0,1)],#[some (0,1)],#[some (0,1)],#[some (2,1)],#[some (4,1)],
    #[some (3,1)],#[some (6,1)],#[],#[some (8,1)],#[some (9,1),some (1,1)],
    #[some (9,1),some (10,1)],#[some (11,1)],#[some (12,1)],#[],#[some (14,1)],
    #[some (19,1)],#[some (26,1)],#[some (17,1)],#[some (18,1),some (15,1),some (7,1)],
    #[some (8,1),some (0,1)],#[some (8,1)],#[some (20,1)],#[some (22,1)],
    #[some (23,1),some (21,1),some (23,1)],#[some (24,1)],
    #[some (25,1),some (31+e,1),some (28,2)],#[some (20,1)],
    (#[some (31+e,1),some (33+e,1),some (30+e,1),some (27,1)] ++
      if bramMap then #[some (30,1),some (31,1)] else #[]),#[some (28,1)]] ++
    (if bramMap then #[#[],#[]] else #[]) ++
    #[#[some (0,1)],#[some (27,1)],#[some (26,1)],#[some (32+e,1)]]

theorem reorderSyncInPlaceRaw_ids (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool) :
    (reorderSyncInPlaceRaw map ml bl fl bramMap).blocks.map Prod.fst =
      reorderInPlaceIds bramMap := by
  cases bramMap <;> rfl

theorem reorderSyncInPlaceRaw_ids_nodup (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool) :
    ((reorderSyncInPlaceRaw map ml bl fl bramMap).blocks.map Prod.fst).Nodup := by
  rw [reorderSyncInPlaceRaw_ids]
  cases bramMap <;> decide

theorem reorderSyncInPlaceRaw_length (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool) :
    (reorderSyncInPlaceRaw map ml bl fl bramMap).blocks.length = 34+reorderInPlaceExtra bramMap := by
  cases bramMap <;> rfl

theorem reorderSyncInPlaceRaw_prim (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool) (i : ℕ) :
    runPrim (reorderSyncInPlaceRaw map ml bl fl bramMap) i =
      (reorderInPlacePrims map ml bl fl bramMap)[i]?.getD (.inport 0) := by
  cases bramMap <;> simp [runPrim,reorderSyncInPlaceRaw,reorderInPlacePrims]

theorem reorderSyncInPlaceRaw_drivers (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool) :
    runDrivers (reorderSyncInPlaceRaw map ml bl fl bramMap) =
      reorderInPlaceDrivers bramMap := by
  cases bramMap <;>
    simp [runDrivers,reorderSyncInPlaceRaw,reorderInPlaceDrivers,reorderInPlaceExtra,
      Netlist.driver,Prim.arity,List.findIdx?_cons,List.range_succ]

/-- Three physical inputs: sync, enable and data. -/
theorem reorderSyncInPlaceRaw_input_max (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool) :
    ((reorderSyncInPlaceRaw map ml bl fl bramMap).blocks.filterMap
      (fun x => match x.2 with | .inport m => some m | _ => none)).foldl max 0 = 3 := by
  cases bramMap <;> simp [reorderSyncInPlaceRaw]

/-- Physical output order is sync, valid, data, despite their source node order. -/
theorem reorderInPlace_collect (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (T : ℕ) (st : RunState) :
    runCollect (reorderSyncInPlaceRaw map ml bl fl bramMap) T st =
      #[(st[13]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
        (st[5]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
        (st[16]!.bind (·[0]?)).getD (Array.replicate (T+1) none)] := by
  cases bramMap <;> simp [runCollect,reorderSyncInPlaceRaw,List.findIdx?_cons,
    Array.range_succ,show Array.range 0 = (#[] : Array ℕ) from rfl,List.foldl_cons,Function.comp_def]

end Casper.Blocks
