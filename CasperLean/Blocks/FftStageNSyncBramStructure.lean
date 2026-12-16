/- Exact synchronous BRAM-delay stage graph and physical dependency table. -/
import CasperLean.Blocks.FftStageNSourceLemmas
import CasperLean.Core.StructureLemmas
import CasperLean.Core.AcyclicRunLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

structure FftStageNSyncBramContext where
  p : FftStageNP
  ram : FftStageSem
  sync : FftStageSem
  butterfly : FftStageSem

def fsbNodes : List FSN := [.in1,.in2,.ofIn,.sync,.shift,.din0,.dsync0,.counter,.slice1,
  .mux1,.mux0,.dmux0,.dsync1,.dsync2,.din1,.addr0,.delay0,.we0,.addr1,.delay1,.we1,
  .syncDelay,.slice0,.butterfly,.logical1,.out1,.out2,.ofOut,.syncOut]

def fsbPrim (c : FftStageNSyncBramContext) : FSN → Prim
  | .in1 => .inport 1 | .in2 => .inport 2 | .ofIn => .inport 3 | .sync => .inport 4 | .shift => .inport 5
  | .din0 | .dsync0 => .delay (fftStageNFanLatency c.p) true
  | .dmux0 => .delay (fftStageNFanLatency c.p+c.p.bramLatency) true
  | .dsync2 | .din1 => .delay c.p.bramLatency true
  | .counter => .counter {w:=fftStageNDistance c.p+1,rst:=true,en:=false}
  | .addr0 | .addr1 => .counter {w:=fftStageNDistance c.p,en:=false}
  | .we0 | .we1 => .constant {w:=1,bool:=true} 1 "1"
  | .slice1 => .sliceU 1 0 false
  | .mux1 | .mux0 => .mux 2 (fftStageNMuxLatency c.p)
  | .dsync1 => .delay (fftStageNMuxLatency c.p+fftStageNFanLatency c.p+c.p.bramLatency) true
  | .delay0 | .delay1 => .lib "casper_library_bus/bus_single_port_ram" (fftStageNBramMask c.p) 3 1 c.ram
  | .syncDelay => .lib "casper_library_delays/sync_delay" [("DelayLen","2^(FFTSize - FFTStage)")] 1 1 c.sync
  | .slice0 => .sliceL 1 (c.p.FFTStage-1) true
  | .butterfly => .lib "casper_library_ffts/butterfly_direct" (fftStageNButterflyMask c.p) 4 4 c.butterfly
  | .logical1 => .logical .or 2 1
  | .out1 => .outport 1 | .out2 => .outport 2 | .ofOut => .outport 3 | .syncOut => .outport 4
  | _ => .inport 0

def fsbWires : List (Wire FSN) :=
  [⟨.in1,1,.din0,1⟩,⟨.sync,1,.dsync0,1⟩,
   ⟨.counter,1,.slice1,1⟩,⟨.slice1,1,.mux1,1⟩,⟨.slice1,1,.mux0,1⟩,⟨.mux0,1,.dmux0,1⟩,
   ⟨.dsync0,1,.dsync2,1⟩,⟨.dsync2,1,.dsync1,1⟩,⟨.dsync2,1,.counter,1⟩,
   ⟨.din0,1,.din1,1⟩,⟨.din1,1,.mux1,2⟩,⟨.din1,1,.mux0,3⟩,
   ⟨.addr0,1,.delay0,1⟩,⟨.we0,1,.delay0,3⟩,⟨.addr1,1,.delay1,1⟩,⟨.we1,1,.delay1,3⟩,
   ⟨.in2,1,.delay0,2⟩,⟨.mux1,1,.delay1,2⟩,
   ⟨.delay0,1,.mux1,3⟩,⟨.delay0,1,.mux0,2⟩,⟨.dsync1,1,.syncDelay,1⟩,
   ⟨.shift,1,.slice0,1⟩,⟨.dmux0,1,.butterfly,2⟩,⟨.slice0,1,.butterfly,4⟩,⟨.delay1,1,.butterfly,1⟩,
   ⟨.syncDelay,1,.butterfly,3⟩,⟨.ofIn,1,.logical1,2⟩,⟨.butterfly,3,.logical1,1⟩,
   ⟨.butterfly,1,.out1,1⟩,⟨.butterfly,2,.out2,1⟩,⟨.logical1,1,.ofOut,1⟩,⟨.butterfly,4,.syncOut,1⟩]

def fsbRaw (c : FftStageNSyncBramContext) : Netlist FSN :=
  ⟨fsbNodes.map (fun key => (key,fsbPrim c key)),fsbWires,fftStageNName⟩

def fsbIndex : FSN → ℕ
  | .in1 => 0 | .in2 => 1 | .ofIn => 2 | .sync => 3 | .shift => 4 | .din0 => 5
  | .dsync0 => 6 | .counter => 7 | .slice1 => 8 | .mux1 => 9 | .mux0 => 10 | .dmux0 => 11
  | .dsync1 => 12 | .dsync2 => 13 | .din1 => 14 | .addr0 => 15 | .delay0 => 16 | .we0 => 17
  | .addr1 => 18 | .delay1 => 19 | .we1 => 20 | .syncDelay => 21 | .slice0 => 22
  | .butterfly => 23 | .logical1 => 24 | .out1 => 25 | .out2 => 26 | .ofOut => 27 | .syncOut => 28 | _ => 0

def fsbDeps : FSN → List (FSN × ℕ)
  | .din0 => [(.in1,1)] | .dsync0 => [(.sync,1)] | .counter | .dsync1 => [(.dsync2,1)]
  | .slice1 => [(.counter,1)] | .mux1 => [(.slice1,1),(.din1,1),(.delay0,1)]
  | .mux0 => [(.slice1,1),(.delay0,1),(.din1,1)] | .dmux0 => [(.mux0,1)]
  | .dsync2 => [(.dsync0,1)] | .din1 => [(.din0,1)]
  | .delay0 => [(.addr0,1),(.in2,1),(.we0,1)] | .delay1 => [(.addr1,1),(.mux1,1),(.we1,1)]
  | .syncDelay => [(.dsync1,1)] | .slice0 => [(.shift,1)]
  | .butterfly => [(.delay1,1),(.dmux0,1),(.syncDelay,1),(.slice0,1)]
  | .logical1 => [(.butterfly,3),(.ofIn,1)] | .out1 => [(.butterfly,1)] | .out2 => [(.butterfly,2)]
  | .ofOut => [(.logical1,1)] | .syncOut => [(.butterfly,4)] | _ => []

@[simp] theorem fsbNodes_length : fsbNodes.length=29 := rfl
theorem fsbIndex_get : fsbNodes.map fsbIndex = List.range 29 := by decide

theorem fsbIndex_node (key : FSN) (hk : key∈fsbNodes) : fsbNodes[fsbIndex key]?=some key := by
  cases key <;> simp [fsbNodes,fsbIndex] at *

theorem fsbDeps_length (c : FftStageNSyncBramContext) (key : FSN) (hk : key∈fsbNodes) :
    (fsbDeps key).length=(fsbPrim c key).arity := by
  cases key <;> simp [fsbNodes,fsbDeps,fsbPrim,Prim.arity] at *

theorem fsbDeps_mem (key : FSN) (hk : key∈fsbNodes) (v : FSN × ℕ) (hv : v∈fsbDeps key) :
    v.1∈fsbNodes := by
  cases key <;> simp [fsbNodes,fsbDeps] at hk hv
  all_goals rcases hv with rfl | rfl | rfl | rfl <;> simp [fsbNodes]

theorem fsbRaw_driver (c : FftStageNSyncBramContext) (key : FSN) (hk : key∈fsbNodes)
    (j : ℕ) (hj : j<(fsbDeps key).length) :
    (fsbRaw c).driver key (j+1) = (fsbDeps key)[j]? := by
  cases key <;> simp [fsbNodes,fsbDeps] at hk hj
  all_goals have hj4 : j<4 := by omega
  all_goals interval_cases j
  all_goals simp_all [Netlist.driver,fsbRaw,fsbWires,fsbDeps]

theorem fsbRaw_get (c : FftStageNSyncBramContext) (key : FSN) (hk : key∈fsbNodes) :
    (fsbRaw c).blocks[fsbIndex key]?=some (key,fsbPrim c key) := by
  simp [fsbRaw,fsbIndex_node key hk]

theorem fsbRaw_find (c : FftStageNSyncBramContext) (key : FSN) (hk : key∈fsbNodes) :
    (fsbRaw c).blocks.toArray.findIdx? (·.1=key)=some (fsbIndex key) := by
  cases key <;> simp [fsbNodes] at hk
  all_goals simp [fsbRaw,fsbNodes,fsbIndex,List.findIdx?_cons]

theorem fsbRaw_runPrim (c : FftStageNSyncBramContext) (key : FSN) (hk : key∈fsbNodes) :
    runPrim (fsbRaw c) (fsbIndex key)=fsbPrim c key := by
  simp [runPrim,fsbRaw_get c key hk]

theorem fsbRaw_runDrivers (c : FftStageNSyncBramContext) (key : FSN) (hk : key∈fsbNodes) :
    (runDrivers (fsbRaw c))[fsbIndex key]? =
      some ((fsbDeps key).toArray.map fun v => some (fsbIndex v.1,v.2)) := by
  simp only [runDrivers,Array.getElem?_map,List.getElem?_toArray,fsbRaw_get c key hk,Option.map_some]
  congr 1
  apply Array.ext
  · simp [fsbDeps_length c key hk]
  · intro j hj hj'
    have hjd : j<(fsbDeps key).length := by simpa using hj'
    have hmem := fsbDeps_mem key hk (fsbDeps key)[j] (List.getElem_mem hjd)
    have hf : (fsbRaw c).blocks.findIdx? (·.1=(fsbDeps key)[j].1) = some (fsbIndex (fsbDeps key)[j].1) := by
      simpa using fsbRaw_find c _ hmem
    simp [fsbRaw_driver c key hk j hjd,List.getElem?_eq_getElem hjd,hf]

/-- Cleanup preserves all 29 source blocks and every physical driver. -/
theorem fsbRaw_clean (c : FftStageNSyncBramContext) : (fsbRaw c).clean=fsbRaw c := by
  apply Netlist.clean_eq_self
  · intro key prim hp j hj
    obtain ⟨key',hk,he⟩ := List.mem_map.mp hp
    cases he
    rw [← fsbDeps_length c key hk] at hj
    rw [fsbRaw_driver c key hk j hj]
    simp [hj]
  · intro key prim hp
    obtain ⟨key',hk,he⟩ := List.mem_map.mp hp
    cases he
    change ∃ w∈fsbWires, w.src=key ∨ w.dst=key
    cases key <;> simp [fsbNodes] at hk
    all_goals simp [fsbWires]

/-- The actual cleaned stage for sync/BRAM parameters is this original graph. -/
theorem fftStageNRaw_sync_bram (c : FftStageNSyncBramContext)
    (ha : c.p.async=false) (hb : fftStageNUsesBram c.p=true) (delay : FftStageSem) :
    fftStageNRaw c.p delay c.ram c.sync c.butterfly = fsbRaw c := by
  rw [fftStageNRaw]
  have h : Netlist.mk (fftStageNNodes c.p delay c.ram c.sync c.butterfly)
      (fftStageNWires c.p) fftStageNName = fsbRaw c := by
    simp [fftStageNNodes,fftStageNWires,ha,hb,fsbRaw,fsbNodes,fsbPrim,fsbWires]
  rw [h,fsbRaw_clean]

end Casper.Blocks
