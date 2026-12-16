/- Exact single-lane synchronous order-two source branch of `reorder_init.m`. -/
import CasperLean.Blocks.Reorder
import CasperLean.Core.StructureLemmas

namespace Casper.Blocks
open Casper.HW

/-- The source configuration used by both reorder children of the synchronous
complex unscrambler. The map is kept as the actual mask vector. -/
def reorderSyncParams (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool) : ReorderP :=
  { map, mapLatency := ml, bramLatency := bl, fanoutLatency := fl, bramMap }

def reorderSyncName : ReorderV → String
  | .sync => "sync" | .en => "en" | .din k => s!"din{k}" | .syncOut => "sync_out"
  | .valid => "valid" | .dout k => s!"dout{k}"
  | .delayWe0 => "delay_we0" | .delayWe1 => "delay_we1" | .delayWe2 => "delay_we2"
  | .delayValid => "delay_valid" | .weReplicate => "we_replicate" | .weExpand => "we_expand"
  | .preSyncDelay => "pre_sync_delay" | .orB => "or" | .syncDelayEn => "sync_delay_en"
  | .postSyncDelay => "post_sync_delay"
  | .delayDin k => s!"delay_din{k}" | .delayDinBram k => s!"delay_din_bram{k}"
  | .counter => "Counter" | .slice1 => "Slice1" | .slice2 => "Slice2" | .delaySel => "delay_sel"
  | .delayD0 => "delay_d0" | .addrReplicate => "addr_replicate" | .addrExpand => "addr_expand"
  | .buf k => s!"buf{k}" | .mux => "Mux" | .map1 => "map1" | .delayMap1 => "delay_map1"
  | .dsync => "dsync" | .msb => "msb" | .edgeDetect => "edge_detect" | .mapSrc => "map_src"
  | .dmapSrc => "dmap_src" | .mapMux => "map_mux" | .daddr0 => "daddr0"
  | .currentMap => "current_map" | .term => "term" | .blank => "blank" | .never => "never"
  | .den => "den" | .daddr1 => "daddr1" | .mapMod => "map_mod" | .dnewMap => "dnew_map"
  | .dblBuffer k => s!"dbl_buffer{k}" | .zero => "zero" | .swBramSlice => "sw_bram_slice"

/-- The generated graph before `clean_blocks` when the source map has order two. -/
def reorderSyncO2Raw (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool) : Netlist ReorderV := Id.run do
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
    [(.en,.inport 2),(.delayWe0,.delay (ml+1) true),(.delayWe1,.delay (ml+1) true),
     (.delayWe2,.delay (ml+1) true),(.delayValid,.delay (bl+fl) true),(.valid,.outport 2),
     (.weReplicate,rep),(.weExpand,expandWe),(.sync,.inport 1),
     (.preSyncDelay,.delay (ml+1) true),(.orB,.logical .or 2 0),
     (.syncDelayEn,.lib "casper_library_delays/sync_delay_en" [("DelayLen",toString N)]
       2 1 (Netlist.sem 64 (syncDelay "sync_delay_en" N))),
     (.postSyncDelay,.delay (bl+fl) true),(.syncOut,.outport 1),
     (.din 0,.inport 3),(.delayDin 0,.delay (ml+1) true),(.dout 0,.outport 3),
     (.counter,.counter {w:=w+1,rst:=true,en:=true}),(.slice2,.sliceL w 0 false),
     (.delaySel,.delay ml true),(.delayD0,.delay ml true),
     (.addrReplicate,rep),(.addrExpand,expandAddr),(.buf 0,buf),
     (.slice1,.sliceU 1 0 false),(.mux,.mux 2 1),(.map1,rom),
     (.delayMap1,.delay 0 true)]
  let wires : List (Wire ReorderV) :=
    [⟨.en,1,.delayWe0,1⟩,⟨.en,1,.delayWe1,1⟩,⟨.en,1,.delayWe2,1⟩,
     ⟨.delayWe1,1,.delayValid,1⟩,⟨.delayValid,1,.valid,1⟩,
     ⟨.delayWe2,1,.weReplicate,1⟩,⟨.weReplicate,1,.weExpand,1⟩,
     ⟨.sync,1,.preSyncDelay,1⟩,⟨.delayWe0,1,.orB,2⟩,
     ⟨.preSyncDelay,1,.orB,1⟩,⟨.orB,1,.syncDelayEn,2⟩,
     ⟨.preSyncDelay,1,.syncDelayEn,1⟩,⟨.syncDelayEn,1,.postSyncDelay,1⟩,
     ⟨.postSyncDelay,1,.syncOut,1⟩,
     ⟨.din 0,1,.delayDin 0,1⟩,
     ⟨.sync,1,.counter,1⟩,⟨.en,1,.counter,2⟩,
     ⟨.counter,1,.slice2,1⟩,⟨.slice2,1,.delayD0,1⟩,
     ⟨.addrReplicate,1,.addrExpand,1⟩,
     ⟨.weExpand,1,.buf 0,3⟩,⟨.addrExpand,1,.buf 0,1⟩,
     ⟨.delayDin 0,1,.buf 0,2⟩,⟨.buf 0,1,.dout 0,1⟩,
     ⟨.counter,1,.slice1,1⟩,⟨.slice1,1,.delaySel,1⟩,
     ⟨.delaySel,1,.mux,1⟩,⟨.delayD0,1,.mux,2⟩,
     ⟨.mux,1,.addrReplicate,1⟩,
     ⟨.slice2,1,.map1,1⟩,⟨.map1,1,.delayMap1,1⟩,
     ⟨.delayMap1,1,.mux,3⟩]
  return ⟨blocks,wires,reorderSyncName⟩

/-- The original initializer chooses this exact order-two graph, before cleanup. -/
theorem reorderSyncO2_generate_clean (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (hN : 2 ≤ map.length)
    (hpow : 2 ^ (Nat.log2 (map.length - 1) + 1) = map.length)
    (horder : computeOrder (map.map Int.toNat) = some 2) :
    reorder (reorderSyncParams map ml bl fl bramMap) =
      .ok (reorderSyncO2Raw map ml bl fl bramMap).clean := by
  have hne : map ≠ [] := by intro h; simp [h] at hN
  have h1 : map.length ≠ 1 := by omega
  simp [reorder, reorderSyncParams, hne, h1, horder, hpow,
    reorderSyncO2Raw, List.range_one]
  rfl

/-- All source order-two blocks survive the actual cleanup pass. -/
theorem reorderSyncO2Raw_clean (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool) :
    (reorderSyncO2Raw map ml bl fl bramMap).clean =
      reorderSyncO2Raw map ml bl fl bramMap := by
  apply Netlist.clean_eq_self
  · intro b p hp j hj
    simp [reorderSyncO2Raw] at hp
    rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rcases h with ⟨rfl,rfl⟩
    all_goals simp [Prim.arity] at hj
    all_goals have hj3 : j < 3 := by omega
    all_goals interval_cases j <;> simp [reorderSyncO2Raw, Netlist.driver] at *
  · intro b p hp
    simp [reorderSyncO2Raw] at hp ⊢
    rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rcases h with ⟨rfl,rfl⟩ <;> aesop

/-- Source generation and cleanup are both discharged for the order-two branch. -/
theorem reorderSyncO2_generate (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (hN : 2 ≤ map.length)
    (hpow : 2 ^ (Nat.log2 (map.length - 1) + 1) = map.length)
    (horder : computeOrder (map.map Int.toNat) = some 2) :
    reorder (reorderSyncParams map ml bl fl bramMap) =
      .ok (reorderSyncO2Raw map ml bl fl bramMap) := by
  rw [reorderSyncO2_generate_clean map ml bl fl bramMap hN hpow horder,
    reorderSyncO2Raw_clean]


end Casper.Blocks
