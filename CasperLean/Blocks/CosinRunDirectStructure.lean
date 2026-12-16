/- Source direct-address add_convert branch of the packed full-cycle cosin. -/
import CasperLean.Blocks.Cosin
import CasperLean.Core.AcyclicRunLemmas
import CasperLean.Core.StructureLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def cosinRunAddressLatency (p : CosinP) : ℕ := p.addLatency+p.muxLatency+p.convLatency

def cosinRunDirectNodes : List AC :=
  [.theta,.add,.newAdd,.delay14,.convert2,.delay13,.negate,.invert,.misci,.delay1,.misco]

def cosinRunDirectPrims (p : CosinP) : AC → Prim
  | .theta => .inport 1 | .misci => .inport 2
  | .add => .outport 2 | .negate => .outport 1 | .misco => .outport 3
  | .newAdd => .sliceL p.tableBits 0 false
  | .delay14 => .delay p.addLatency false
  | .convert2 => .xconvert .unsigned p.tableBits 0 .truncate .saturate p.convLatency
  | .delay13 => .delay p.muxLatency true
  | .invert => .constant {w:=1,bool:=true} 0 "0"
  | .delay1 => .delay (p.muxLatency+p.addLatency+p.convLatency) true
  | _ => .inport 0

def cosinRunDirectWires : List (Wire AC) :=
  [⟨.theta,1,.newAdd,1⟩,⟨.newAdd,1,.delay14,1⟩,⟨.convert2,1,.add,1⟩,
   ⟨.delay14,1,.delay13,1⟩,⟨.delay13,1,.convert2,1⟩,⟨.invert,1,.negate,1⟩,
   ⟨.misci,1,.delay1,1⟩,⟨.delay1,1,.misco,1⟩]

def cosinRunDirectRaw (p : CosinP) : Netlist AC :=
  ⟨cosinRunDirectNodes.map (fun key => (key,cosinRunDirectPrims p key)),cosinRunDirectWires,acName⟩

/-- The actual source chooses its direct path for either packed full-cycle function. -/
theorem cosinRunDirect_generate (p : CosinP) (f : String) (hf : f="cos" ∨ f="-sin") :
    addConvert p p.tableBits p.tableBits p.tableBits f f = .ok (cosinRunDirectRaw p) := by
  rcases hf with rfl | rfl <;>
    simp [addConvert,quadIdx,cosinRunDirectRaw,cosinRunDirectNodes,cosinRunDirectPrims,
      cosinRunDirectWires,pure,Except.pure]

def cosinRunDirectIndex : AC → ℕ
  | .theta => 0 | .add => 1 | .newAdd => 2 | .delay14 => 3 | .convert2 => 4
  | .delay13 => 5 | .negate => 6 | .invert => 7 | .misci => 8 | .delay1 => 9 | .misco => 10
  | _ => 0

def cosinRunDirectDeps : AC → List (AC × ℕ)
  | .add => [(.convert2,1)] | .newAdd => [(.theta,1)] | .delay14 => [(.newAdd,1)]
  | .convert2 => [(.delay13,1)] | .delay13 => [(.delay14,1)] | .negate => [(.invert,1)]
  | .delay1 => [(.misci,1)] | .misco => [(.delay1,1)] | _ => []

@[simp] theorem cosinRunDirectNodes_length : cosinRunDirectNodes.length=11 := rfl

theorem cosinRunDirectIndex_get : cosinRunDirectNodes.map cosinRunDirectIndex = List.range 11 := by decide

theorem cosinRunDirectIndex_node (key : AC) (hk : key ∈ cosinRunDirectNodes) :
    cosinRunDirectNodes[cosinRunDirectIndex key]?=some key := by
  cases key <;> simp [cosinRunDirectNodes,cosinRunDirectIndex] at *

theorem cosinRunDirectDeps_length (p : CosinP) (key : AC) (hk : key ∈ cosinRunDirectNodes) :
    (cosinRunDirectDeps key).length=(cosinRunDirectPrims p key).arity := by
  cases key <;> simp [cosinRunDirectNodes,cosinRunDirectDeps,cosinRunDirectPrims,Prim.arity] at *

theorem cosinRunDirectDeps_mem (key : AC) (hk : key ∈ cosinRunDirectNodes)
    (v : AC × ℕ) (hv : v ∈ cosinRunDirectDeps key) : v.1 ∈ cosinRunDirectNodes := by
  cases key <;> simp [cosinRunDirectNodes,cosinRunDirectDeps] at hk hv
  all_goals subst v; simp [cosinRunDirectNodes]

theorem cosinRunDirectRaw_driver (p : CosinP) (key : AC) (hk : key ∈ cosinRunDirectNodes)
    (j : ℕ) (hj : j<(cosinRunDirectDeps key).length) :
    (cosinRunDirectRaw p).driver key (j+1) = (cosinRunDirectDeps key)[j]? := by
  cases key <;> simp [cosinRunDirectNodes,cosinRunDirectDeps] at hk hj
  all_goals have hj0 : j=0 := by omega
  all_goals subst j
  all_goals simp [Netlist.driver,cosinRunDirectRaw,cosinRunDirectWires,cosinRunDirectDeps]

theorem cosinRunDirectRaw_get (p : CosinP) (key : AC) (hk : key ∈ cosinRunDirectNodes) :
    (cosinRunDirectRaw p).blocks[cosinRunDirectIndex key]?=some (key,cosinRunDirectPrims p key) := by
  simp [cosinRunDirectRaw,cosinRunDirectIndex_node key hk]

theorem cosinRunDirectRaw_find (p : CosinP) (key : AC) (hk : key ∈ cosinRunDirectNodes) :
    (cosinRunDirectRaw p).blocks.toArray.findIdx? (·.1=key)=some (cosinRunDirectIndex key) := by
  cases key <;> simp [cosinRunDirectNodes] at hk
  all_goals simp [cosinRunDirectRaw,cosinRunDirectNodes,cosinRunDirectIndex,List.findIdx?_cons]

theorem cosinRunDirectRaw_runPrim (p : CosinP) (key : AC) (hk : key ∈ cosinRunDirectNodes) :
    runPrim (cosinRunDirectRaw p) (cosinRunDirectIndex key)=cosinRunDirectPrims p key := by
  simp [runPrim,cosinRunDirectRaw_get p key hk]

theorem cosinRunDirectRaw_runDrivers (p : CosinP) (key : AC) (hk : key ∈ cosinRunDirectNodes) :
    (runDrivers (cosinRunDirectRaw p))[cosinRunDirectIndex key]? =
      some ((cosinRunDirectDeps key).toArray.map fun v => some (cosinRunDirectIndex v.1,v.2)) := by
  simp only [runDrivers,Array.getElem?_map,List.getElem?_toArray,cosinRunDirectRaw_get p key hk,Option.map_some]
  congr 1
  apply Array.ext
  · simp [cosinRunDirectDeps_length p key hk]
  · intro j hj hj'
    have hjd : j<(cosinRunDirectDeps key).length := by simpa using hj'
    have hmem := cosinRunDirectDeps_mem key hk (cosinRunDirectDeps key)[j] (List.getElem_mem hjd)
    have hf : (cosinRunDirectRaw p).blocks.findIdx? (·.1=(cosinRunDirectDeps key)[j].1) =
        some (cosinRunDirectIndex (cosinRunDirectDeps key)[j].1) := by
      simpa using cosinRunDirectRaw_find p _ hmem
    simp [cosinRunDirectRaw_driver p key hk j hjd,List.getElem?_eq_getElem hjd,hf]

end Casper.Blocks
