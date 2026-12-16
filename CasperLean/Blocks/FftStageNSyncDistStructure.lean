/- Exact synchronous distributed-delay stage graph and physical dependency table. -/
import CasperLean.Blocks.FftStageNSourceLemmas
import CasperLean.Core.StructureLemmas
import CasperLean.Core.AcyclicRunLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

structure FftStageNSyncDistContext where
  p : FftStageNP
  delay : FftStageSem
  sync : FftStageSem
  butterfly : FftStageSem

def fsdNodes : List FSN := [.in1,.in2,.ofIn,.sync,.shift,.din0,.dsync0,.counter,.slice1,
  .mux1,.mux0,.dmux0,.dsync1,.delay0,.din2,.delay1,.dmux1,.syncDelay,.slice0,.butterfly,
  .logical1,.out1,.out2,.ofOut,.syncOut]

def fsdPrim (c : FftStageNSyncDistContext) : FSN → Prim
  | .in1 => .inport 1 | .in2 => .inport 2 | .ofIn => .inport 3 | .sync => .inport 4 | .shift => .inport 5
  | .din0 | .dsync0 | .dmux0 | .din2 | .dmux1 => .delay (fftStageNFanLatency c.p) true
  | .counter => .counter {w:=fftStageNDistance c.p+1,rst:=true,en:=false}
  | .slice1 => .sliceU 1 0 false
  | .mux1 | .mux0 => .mux 2 (fftStageNMuxLatency c.p)
  | .dsync1 => .delay (fftStageNMuxLatency c.p+fftStageNFanLatency c.p) true
  | .delay0 | .delay1 => .lib "casper_library_bus/bus_delay" (fftStageNDelayMask c.p) 1 1 c.delay
  | .syncDelay => .lib "casper_library_delays/sync_delay" [("DelayLen","2^(FFTSize - FFTStage)")] 1 1 c.sync
  | .slice0 => .sliceL 1 (c.p.FFTStage-1) true
  | .butterfly => .lib "casper_library_ffts/butterfly_direct" (fftStageNButterflyMask c.p) 4 4 c.butterfly
  | .logical1 => .logical .or 2 1
  | .out1 => .outport 1 | .out2 => .outport 2 | .ofOut => .outport 3 | .syncOut => .outport 4
  | _ => .inport 0

def fsdWires : List (Wire FSN) :=
  [⟨.in1,1,.din0,1⟩,⟨.sync,1,.dsync0,1⟩,
   ⟨.counter,1,.slice1,1⟩,⟨.slice1,1,.mux1,1⟩,⟨.slice1,1,.mux0,1⟩,⟨.mux0,1,.dmux0,1⟩,
   ⟨.din0,1,.mux1,2⟩,⟨.din0,1,.mux0,3⟩,⟨.dsync0,1,.dsync1,1⟩,⟨.dsync0,1,.counter,1⟩,
   ⟨.in2,1,.din2,1⟩,⟨.din2,1,.delay0,1⟩,⟨.mux1,1,.dmux1,1⟩,⟨.dmux1,1,.delay1,1⟩,
   ⟨.delay0,1,.mux1,3⟩,⟨.delay0,1,.mux0,2⟩,⟨.dsync1,1,.syncDelay,1⟩,
   ⟨.shift,1,.slice0,1⟩,⟨.dmux0,1,.butterfly,2⟩,⟨.slice0,1,.butterfly,4⟩,⟨.delay1,1,.butterfly,1⟩,
   ⟨.syncDelay,1,.butterfly,3⟩,⟨.ofIn,1,.logical1,2⟩,⟨.butterfly,3,.logical1,1⟩,
   ⟨.butterfly,1,.out1,1⟩,⟨.butterfly,2,.out2,1⟩,⟨.logical1,1,.ofOut,1⟩,⟨.butterfly,4,.syncOut,1⟩]

def fsdRaw (c : FftStageNSyncDistContext) : Netlist FSN :=
  ⟨fsdNodes.map (fun key => (key,fsdPrim c key)),fsdWires,fftStageNName⟩

def fsdIndex : FSN → ℕ
  | .in1 => 0 | .in2 => 1 | .ofIn => 2 | .sync => 3 | .shift => 4 | .din0 => 5
  | .dsync0 => 6 | .counter => 7 | .slice1 => 8 | .mux1 => 9 | .mux0 => 10 | .dmux0 => 11
  | .dsync1 => 12 | .delay0 => 13 | .din2 => 14 | .delay1 => 15 | .dmux1 => 16
  | .syncDelay => 17 | .slice0 => 18 | .butterfly => 19 | .logical1 => 20
  | .out1 => 21 | .out2 => 22 | .ofOut => 23 | .syncOut => 24 | _ => 0

def fsdDeps : FSN → List (FSN × ℕ)
  | .din0 => [(.in1,1)] | .dsync0 => [(.sync,1)] | .counter | .dsync1 => [(.dsync0,1)]
  | .slice1 => [(.counter,1)] | .mux1 => [(.slice1,1),(.din0,1),(.delay0,1)]
  | .mux0 => [(.slice1,1),(.delay0,1),(.din0,1)] | .dmux0 => [(.mux0,1)]
  | .delay0 => [(.din2,1)] | .din2 => [(.in2,1)] | .delay1 => [(.dmux1,1)] | .dmux1 => [(.mux1,1)]
  | .syncDelay => [(.dsync1,1)] | .slice0 => [(.shift,1)]
  | .butterfly => [(.delay1,1),(.dmux0,1),(.syncDelay,1),(.slice0,1)]
  | .logical1 => [(.butterfly,3),(.ofIn,1)] | .out1 => [(.butterfly,1)] | .out2 => [(.butterfly,2)]
  | .ofOut => [(.logical1,1)] | .syncOut => [(.butterfly,4)] | _ => []

@[simp] theorem fsdNodes_length : fsdNodes.length=25 := rfl
theorem fsdIndex_get : fsdNodes.map fsdIndex = List.range 25 := by decide

theorem fsdIndex_node (key : FSN) (hk : key∈fsdNodes) : fsdNodes[fsdIndex key]?=some key := by
  cases key <;> simp [fsdNodes,fsdIndex] at *

theorem fsdDeps_length (c : FftStageNSyncDistContext) (key : FSN) (hk : key∈fsdNodes) :
    (fsdDeps key).length=(fsdPrim c key).arity := by
  cases key <;> simp [fsdNodes,fsdDeps,fsdPrim,Prim.arity] at *

theorem fsdDeps_mem (key : FSN) (hk : key∈fsdNodes) (v : FSN × ℕ) (hv : v∈fsdDeps key) :
    v.1∈fsdNodes := by
  cases key <;> simp [fsdNodes,fsdDeps] at hk hv
  all_goals rcases hv with rfl | rfl | rfl | rfl <;> simp [fsdNodes]

theorem fsdRaw_driver (c : FftStageNSyncDistContext) (key : FSN) (hk : key∈fsdNodes)
    (j : ℕ) (hj : j<(fsdDeps key).length) :
    (fsdRaw c).driver key (j+1) = (fsdDeps key)[j]? := by
  cases key <;> simp [fsdNodes,fsdDeps] at hk hj
  all_goals have hj4 : j<4 := by omega
  all_goals interval_cases j
  all_goals simp_all [Netlist.driver,fsdRaw,fsdWires,fsdDeps]

theorem fsdRaw_get (c : FftStageNSyncDistContext) (key : FSN) (hk : key∈fsdNodes) :
    (fsdRaw c).blocks[fsdIndex key]?=some (key,fsdPrim c key) := by
  simp [fsdRaw,fsdIndex_node key hk]

theorem fsdRaw_find (c : FftStageNSyncDistContext) (key : FSN) (hk : key∈fsdNodes) :
    (fsdRaw c).blocks.toArray.findIdx? (·.1=key)=some (fsdIndex key) := by
  cases key <;> simp [fsdNodes] at hk
  all_goals simp [fsdRaw,fsdNodes,fsdIndex,List.findIdx?_cons]

theorem fsdRaw_runPrim (c : FftStageNSyncDistContext) (key : FSN) (hk : key∈fsdNodes) :
    runPrim (fsdRaw c) (fsdIndex key)=fsdPrim c key := by
  simp [runPrim,fsdRaw_get c key hk]

theorem fsdRaw_runDrivers (c : FftStageNSyncDistContext) (key : FSN) (hk : key∈fsdNodes) :
    (runDrivers (fsdRaw c))[fsdIndex key]? =
      some ((fsdDeps key).toArray.map fun v => some (fsdIndex v.1,v.2)) := by
  simp only [runDrivers,Array.getElem?_map,List.getElem?_toArray,fsdRaw_get c key hk,Option.map_some]
  congr 1
  apply Array.ext
  · simp [fsdDeps_length c key hk]
  · intro j hj hj'
    have hjd : j<(fsdDeps key).length := by simpa using hj'
    have hmem := fsdDeps_mem key hk (fsdDeps key)[j] (List.getElem_mem hjd)
    have hf : (fsdRaw c).blocks.findIdx? (·.1=(fsdDeps key)[j].1) = some (fsdIndex (fsdDeps key)[j].1) := by
      simpa using fsdRaw_find c _ hmem
    simp [fsdRaw_driver c key hk j hjd,List.getElem?_eq_getElem hjd,hf]

/-- Cleanup preserves all 25 source blocks and every physical driver. -/
theorem fsdRaw_clean (c : FftStageNSyncDistContext) : (fsdRaw c).clean=fsdRaw c := by
  apply Netlist.clean_eq_self
  · intro key prim hp j hj
    obtain ⟨key',hk,he⟩ := List.mem_map.mp hp
    cases he
    rw [← fsdDeps_length c key hk] at hj
    rw [fsdRaw_driver c key hk j hj]
    simp [hj]
  · intro key prim hp
    obtain ⟨key',hk,he⟩ := List.mem_map.mp hp
    cases he
    change ∃ w∈fsdWires, w.src=key ∨ w.dst=key
    cases key <;> simp [fsdNodes] at hk
    all_goals simp [fsdWires]

/-- The actual cleaned stage for sync/distributed parameters is this original graph. -/
theorem fftStageNRaw_sync_dist (c : FftStageNSyncDistContext)
    (ha : c.p.async=false) (hb : fftStageNUsesBram c.p=false) (ram : FftStageSem) :
    fftStageNRaw c.p c.delay ram c.sync c.butterfly = fsdRaw c := by
  rw [fftStageNRaw]
  have h : Netlist.mk (fftStageNNodes c.p c.delay ram c.sync c.butterfly)
      (fftStageNWires c.p) fftStageNName = fsdRaw c := by
    simp [fftStageNNodes,fftStageNWires,ha,hb,fsdRaw,fsdNodes,fsdPrim,fsdWires]
  rw [h,fsdRaw_clean]

end Casper.Blocks
