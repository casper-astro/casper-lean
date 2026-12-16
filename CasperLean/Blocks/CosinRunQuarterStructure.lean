/- Source quarter-cycle address translator, retaining the original twenty-three-node order. -/
import CasperLean.Blocks.CosinRunDirectStreams
import CasperLean.Core.StructureLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def cosinRunQuarterNodes : List AC :=
  [.theta,.pad,.fluff,.add,.newAdd,.quadrant,.dirOff,.addSub5,.lookup,.concat,
   .delay14,.convert2,.backwards,.const4,.addSub,.mux,.delay13,.negate,.invert,.delay2,.misci,.delay1,.misco]

def cosinRunQuarterPrims (p : CosinP) (q : Bool) : AC → Prim
  | .theta => .inport 1 | .misci => .inport 2
  | .add => .outport 2 | .negate => .outport 1 | .misco => .outport 3
  | .pad => .constant {w:=1} 0 "0" | .fluff | .concat => .concat 2
  | .newAdd => .sliceL (p.tableBits-1) 0 false | .quadrant => .sliceU 2 0 false
  | .dirOff => .constant {w:=2} (if q then 2 else 1) (if q then "2" else "1")
  | .addSub5 => acAddSub false 2 0 | .lookup => .sliceL (p.tableBits-1) 0 false
  | .delay14 => .delay p.addLatency false
  | .convert2 => .xconvert .unsigned (p.tableBits-1) 0 .truncate .saturate p.convLatency
  | .backwards => .sliceL 1 0 true
  | .const4 => .constant {w:=p.tableBits} (2^(p.tableBits-1)) (toString (2^(p.tableBits-1)))
  | .addSub => acAddSub true p.tableBits p.addLatency
  | .mux => .mux 2 p.muxLatency
  | .delay13 => .delay p.addLatency false | .invert => .sliceU 1 0 true
  | .delay2 => .delay (cosinRunAddressLatency p) true
  | .delay1 => .delay (p.muxLatency+p.addLatency+p.convLatency) true
  | _ => .inport 0

def cosinRunQuarterWires : List (Wire AC) :=
  [⟨.theta,1,.fluff,2⟩,⟨.pad,1,.fluff,1⟩,
   ⟨.fluff,1,.quadrant,1⟩,⟨.dirOff,1,.addSub5,1⟩,⟨.quadrant,1,.addSub5,2⟩,
   ⟨.fluff,1,.lookup,1⟩,⟨.lookup,1,.concat,2⟩,⟨.addSub5,1,.concat,1⟩,
   ⟨.concat,1,.newAdd,1⟩,⟨.newAdd,1,.delay14,1⟩,⟨.convert2,1,.add,1⟩,
   ⟨.addSub5,1,.backwards,1⟩,⟨.backwards,1,.delay13,1⟩,
   ⟨.newAdd,1,.addSub,2⟩,⟨.const4,1,.addSub,1⟩,⟨.delay13,1,.mux,1⟩,
   ⟨.delay14,1,.mux,2⟩,⟨.addSub,1,.mux,3⟩,⟨.mux,1,.convert2,1⟩,
   ⟨.addSub5,1,.invert,1⟩,⟨.invert,1,.delay2,1⟩,⟨.delay2,1,.negate,1⟩,
   ⟨.misci,1,.delay1,1⟩,⟨.delay1,1,.misco,1⟩]

def cosinRunQuarterRaw (p : CosinP) (q : Bool) : Netlist AC :=
  ⟨cosinRunQuarterNodes.map (fun key => (key,cosinRunQuarterPrims p q key)),cosinRunQuarterWires,acName⟩

/-- The actual quarter-cycle source includes reflected addressing and its saturating converter. -/
theorem cosinRunQuarter_generate (p : CosinP) (q : Bool) (hb : 2≤p.tableBits) :
    addConvert p (p.tableBits+1) p.tableBits (p.tableBits-1) "sin" (if q then "-sin" else "cos") =
      .ok (cosinRunQuarterRaw p q) := by
  have h1 : p.tableBits+1-p.tableBits=1 := by omega
  have hd : p.tableBits+1-(p.tableBits-1)=2 := by omega
  have hw : p.tableBits-1+1=p.tableBits := by omega
  have h2 : p.tableBits+1-2=p.tableBits-1 := by omega
  cases q <;> simp [addConvert,quadIdx,h1,h2,hd,hw,cosinRunQuarterRaw,cosinRunQuarterNodes,
    cosinRunQuarterPrims,cosinRunQuarterWires,cosinRunAddressLatency,pure,Except.pure] <;> decide

def cosinRunQuarterIndex : AC → ℕ
  | .theta => 0 | .pad => 1 | .fluff => 2 | .add => 3 | .newAdd => 4
  | .quadrant => 5 | .dirOff => 6 | .addSub5 => 7 | .lookup => 8 | .concat => 9
  | .delay14 => 10 | .convert2 => 11 | .backwards => 12 | .const4 => 13 | .addSub => 14
  | .mux => 15 | .delay13 => 16 | .negate => 17 | .invert => 18 | .delay2 => 19
  | .misci => 20 | .delay1 => 21 | .misco => 22
  | _ => 0

def cosinRunQuarterDeps : AC → List (AC × ℕ)
  | .fluff => [(.pad,1),(.theta,1)] | .quadrant | .lookup => [(.fluff,1)]
  | .addSub5 => [(.dirOff,1),(.quadrant,1)] | .concat => [(.addSub5,1),(.lookup,1)]
  | .add => [(.convert2,1)] | .newAdd => [(.concat,1)] | .delay14 => [(.newAdd,1)]
  | .convert2 => [(.mux,1)] | .delay13 => [(.backwards,1)]
  | .backwards => [(.addSub5,1)] | .addSub => [(.const4,1),(.newAdd,1)]
  | .mux => [(.delay13,1),(.delay14,1),(.addSub,1)] | .negate => [(.delay2,1)]
  | .invert => [(.addSub5,1)] | .delay2 => [(.invert,1)]
  | .delay1 => [(.misci,1)] | .misco => [(.delay1,1)] | _ => []

@[simp] theorem cosinRunQuarterNodes_length : cosinRunQuarterNodes.length=23 := rfl
theorem cosinRunQuarterIndex_get : cosinRunQuarterNodes.map cosinRunQuarterIndex = List.range 23 := by decide

theorem cosinRunQuarterIndex_node (key : AC) (hk : key ∈ cosinRunQuarterNodes) :
    cosinRunQuarterNodes[cosinRunQuarterIndex key]?=some key := by
  cases key <;> simp [cosinRunQuarterNodes,cosinRunQuarterIndex] at *

theorem cosinRunQuarterDeps_length (p : CosinP) (q : Bool) (key : AC) (hk : key ∈ cosinRunQuarterNodes) :
    (cosinRunQuarterDeps key).length=(cosinRunQuarterPrims p q key).arity := by
  cases key <;> simp [cosinRunQuarterNodes,cosinRunQuarterDeps,cosinRunQuarterPrims,acAddSub,Prim.arity] at *

theorem cosinRunQuarterDeps_mem (key : AC) (hk : key ∈ cosinRunQuarterNodes)
    (v : AC × ℕ) (hv : v ∈ cosinRunQuarterDeps key) : v.1 ∈ cosinRunQuarterNodes := by
  cases key <;> simp [cosinRunQuarterNodes,cosinRunQuarterDeps] at hk hv
  all_goals rcases hv with rfl | rfl | rfl <;> simp [cosinRunQuarterNodes]

theorem cosinRunQuarterRaw_driver (p : CosinP) (q : Bool) (key : AC) (hk : key ∈ cosinRunQuarterNodes)
    (j : ℕ) (hj : j<(cosinRunQuarterDeps key).length) :
    (cosinRunQuarterRaw p q).driver key (j+1) = (cosinRunQuarterDeps key)[j]? := by
  cases key <;> simp [cosinRunQuarterNodes,cosinRunQuarterDeps] at hk hj
  all_goals have hj2 : j<3 := by omega
  all_goals interval_cases j
  all_goals simp_all [Netlist.driver,cosinRunQuarterRaw,cosinRunQuarterWires,cosinRunQuarterDeps]

theorem cosinRunQuarterRaw_get (p : CosinP) (q : Bool) (key : AC) (hk : key ∈ cosinRunQuarterNodes) :
    (cosinRunQuarterRaw p q).blocks[cosinRunQuarterIndex key]?=some (key,cosinRunQuarterPrims p q key) := by
  simp [cosinRunQuarterRaw,cosinRunQuarterIndex_node key hk]

theorem cosinRunQuarterRaw_find (p : CosinP) (q : Bool) (key : AC) (hk : key ∈ cosinRunQuarterNodes) :
    (cosinRunQuarterRaw p q).blocks.toArray.findIdx? (·.1=key)=some (cosinRunQuarterIndex key) := by
  cases key <;> simp [cosinRunQuarterNodes] at hk
  all_goals simp [cosinRunQuarterRaw,cosinRunQuarterNodes,cosinRunQuarterIndex,List.findIdx?_cons]

theorem cosinRunQuarterRaw_runPrim (p : CosinP) (q : Bool) (key : AC) (hk : key ∈ cosinRunQuarterNodes) :
    runPrim (cosinRunQuarterRaw p q) (cosinRunQuarterIndex key)=cosinRunQuarterPrims p q key := by
  simp [runPrim,cosinRunQuarterRaw_get p q key hk]

theorem cosinRunQuarterRaw_runDrivers (p : CosinP) (q : Bool) (key : AC) (hk : key ∈ cosinRunQuarterNodes) :
    (runDrivers (cosinRunQuarterRaw p q))[cosinRunQuarterIndex key]? =
      some ((cosinRunQuarterDeps key).toArray.map fun v => some (cosinRunQuarterIndex v.1,v.2)) := by
  simp only [runDrivers,Array.getElem?_map,List.getElem?_toArray,cosinRunQuarterRaw_get p q key hk,Option.map_some]
  congr 1
  apply Array.ext
  · simp [cosinRunQuarterDeps_length p q key hk]
  · intro j hj hj'
    have hjd : j<(cosinRunQuarterDeps key).length := by simpa using hj'
    have hmem := cosinRunQuarterDeps_mem key hk (cosinRunQuarterDeps key)[j] (List.getElem_mem hjd)
    have hf : (cosinRunQuarterRaw p q).blocks.findIdx? (·.1=(cosinRunQuarterDeps key)[j].1) =
        some (cosinRunQuarterIndex (cosinRunQuarterDeps key)[j].1) := by
      simpa using cosinRunQuarterRaw_find p q _ hmem
    simp [cosinRunQuarterRaw_driver p q key hk j hjd,List.getElem?_eq_getElem hjd,hf]

end Casper.Blocks
