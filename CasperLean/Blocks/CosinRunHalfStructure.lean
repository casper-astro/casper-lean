/- Source half-cycle address translator, retaining the original nineteen-node order. -/
import CasperLean.Blocks.CosinRunDirectStreams
import CasperLean.Core.StructureLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def cosinRunHalfNodes : List AC :=
  [.theta,.pad,.fluff,.add,.newAdd,.quadrant,.dirOff,.addSub5,.lookup,.concat,
   .delay14,.convert2,.delay13,.negate,.invert,.delay2,.misci,.delay1,.misco]

def cosinRunHalfPrims (p : CosinP) (q : Bool) : AC → Prim
  | .theta => .inport 1 | .misci => .inport 2
  | .add => .outport 2 | .negate => .outport 1 | .misco => .outport 3
  | .pad => .constant {w:=1} 0 "0" | .fluff | .concat => .concat 2
  | .newAdd => .sliceL p.tableBits 0 false | .quadrant => .sliceU 2 0 false
  | .dirOff => .constant {w:=2} (if q then 1 else 0) (if q then "1" else "0")
  | .addSub5 => acAddSub false 2 0 | .lookup => .sliceL (p.tableBits-1) 0 false
  | .delay14 => .delay p.addLatency false
  | .convert2 => .xconvert .unsigned p.tableBits 0 .truncate .saturate p.convLatency
  | .delay13 => .delay p.muxLatency true | .invert => .sliceU 1 0 true
  | .delay2 => .delay (cosinRunAddressLatency p) true
  | .delay1 => .delay (p.muxLatency+p.addLatency+p.convLatency) true
  | _ => .inport 0

def cosinRunHalfWires : List (Wire AC) :=
  [⟨.theta,1,.fluff,2⟩,⟨.pad,1,.fluff,1⟩,
   ⟨.fluff,1,.quadrant,1⟩,⟨.dirOff,1,.addSub5,1⟩,⟨.quadrant,1,.addSub5,2⟩,
   ⟨.fluff,1,.lookup,1⟩,⟨.lookup,1,.concat,2⟩,⟨.addSub5,1,.concat,1⟩,
   ⟨.concat,1,.newAdd,1⟩,⟨.newAdd,1,.delay14,1⟩,⟨.convert2,1,.add,1⟩,
   ⟨.delay14,1,.delay13,1⟩,⟨.delay13,1,.convert2,1⟩,
   ⟨.addSub5,1,.invert,1⟩,⟨.invert,1,.delay2,1⟩,⟨.delay2,1,.negate,1⟩,
   ⟨.misci,1,.delay1,1⟩,⟨.delay1,1,.misco,1⟩]

def cosinRunHalfRaw (p : CosinP) (q : Bool) : Netlist AC :=
  ⟨cosinRunHalfNodes.map (fun key => (key,cosinRunHalfPrims p q key)),cosinRunHalfWires,acName⟩

/-- The actual half-cycle source uses quadrant translation even for the cosine output. -/
theorem cosinRunHalf_generate (p : CosinP) (q : Bool) (hb : 2≤p.tableBits) :
    addConvert p (p.tableBits+1) p.tableBits p.tableBits "cos" (if q then "-sin" else "cos") =
      .ok (cosinRunHalfRaw p q) := by
  have h1 : p.tableBits+1-p.tableBits=1 := by omega
  have h2 : p.tableBits+1-2=p.tableBits-1 := by omega
  cases q <;> simp [addConvert,quadIdx,h1,h2,cosinRunHalfRaw,cosinRunHalfNodes,
    cosinRunHalfPrims,cosinRunHalfWires,cosinRunAddressLatency,pure,Except.pure] <;> decide

def cosinRunHalfIndex : AC → ℕ
  | .theta => 0 | .pad => 1 | .fluff => 2 | .add => 3 | .newAdd => 4
  | .quadrant => 5 | .dirOff => 6 | .addSub5 => 7 | .lookup => 8 | .concat => 9
  | .delay14 => 10 | .convert2 => 11 | .delay13 => 12 | .negate => 13
  | .invert => 14 | .delay2 => 15 | .misci => 16 | .delay1 => 17 | .misco => 18
  | _ => 0

def cosinRunHalfDeps : AC → List (AC × ℕ)
  | .fluff => [(.pad,1),(.theta,1)] | .quadrant | .lookup => [(.fluff,1)]
  | .addSub5 => [(.dirOff,1),(.quadrant,1)] | .concat => [(.addSub5,1),(.lookup,1)]
  | .add => [(.convert2,1)] | .newAdd => [(.concat,1)] | .delay14 => [(.newAdd,1)]
  | .convert2 => [(.delay13,1)] | .delay13 => [(.delay14,1)] | .negate => [(.delay2,1)]
  | .invert => [(.addSub5,1)] | .delay2 => [(.invert,1)]
  | .delay1 => [(.misci,1)] | .misco => [(.delay1,1)] | _ => []

@[simp] theorem cosinRunHalfNodes_length : cosinRunHalfNodes.length=19 := rfl
theorem cosinRunHalfIndex_get : cosinRunHalfNodes.map cosinRunHalfIndex = List.range 19 := by decide

theorem cosinRunHalfIndex_node (key : AC) (hk : key ∈ cosinRunHalfNodes) :
    cosinRunHalfNodes[cosinRunHalfIndex key]?=some key := by
  cases key <;> simp [cosinRunHalfNodes,cosinRunHalfIndex] at *

theorem cosinRunHalfDeps_length (p : CosinP) (q : Bool) (key : AC) (hk : key ∈ cosinRunHalfNodes) :
    (cosinRunHalfDeps key).length=(cosinRunHalfPrims p q key).arity := by
  cases key <;> simp [cosinRunHalfNodes,cosinRunHalfDeps,cosinRunHalfPrims,acAddSub,Prim.arity] at *

theorem cosinRunHalfDeps_mem (key : AC) (hk : key ∈ cosinRunHalfNodes)
    (v : AC × ℕ) (hv : v ∈ cosinRunHalfDeps key) : v.1 ∈ cosinRunHalfNodes := by
  cases key <;> simp [cosinRunHalfNodes,cosinRunHalfDeps] at hk hv
  all_goals rcases hv with rfl | rfl <;> simp [cosinRunHalfNodes]

theorem cosinRunHalfRaw_driver (p : CosinP) (q : Bool) (key : AC) (hk : key ∈ cosinRunHalfNodes)
    (j : ℕ) (hj : j<(cosinRunHalfDeps key).length) :
    (cosinRunHalfRaw p q).driver key (j+1) = (cosinRunHalfDeps key)[j]? := by
  cases key <;> simp [cosinRunHalfNodes,cosinRunHalfDeps] at hk hj
  all_goals have hj2 : j<2 := by omega
  all_goals interval_cases j
  all_goals simp_all [Netlist.driver,cosinRunHalfRaw,cosinRunHalfWires,cosinRunHalfDeps]

theorem cosinRunHalfRaw_get (p : CosinP) (q : Bool) (key : AC) (hk : key ∈ cosinRunHalfNodes) :
    (cosinRunHalfRaw p q).blocks[cosinRunHalfIndex key]?=some (key,cosinRunHalfPrims p q key) := by
  simp [cosinRunHalfRaw,cosinRunHalfIndex_node key hk]

theorem cosinRunHalfRaw_find (p : CosinP) (q : Bool) (key : AC) (hk : key ∈ cosinRunHalfNodes) :
    (cosinRunHalfRaw p q).blocks.toArray.findIdx? (·.1=key)=some (cosinRunHalfIndex key) := by
  cases key <;> simp [cosinRunHalfNodes] at hk
  all_goals simp [cosinRunHalfRaw,cosinRunHalfNodes,cosinRunHalfIndex,List.findIdx?_cons]

theorem cosinRunHalfRaw_runPrim (p : CosinP) (q : Bool) (key : AC) (hk : key ∈ cosinRunHalfNodes) :
    runPrim (cosinRunHalfRaw p q) (cosinRunHalfIndex key)=cosinRunHalfPrims p q key := by
  simp [runPrim,cosinRunHalfRaw_get p q key hk]

theorem cosinRunHalfRaw_runDrivers (p : CosinP) (q : Bool) (key : AC) (hk : key ∈ cosinRunHalfNodes) :
    (runDrivers (cosinRunHalfRaw p q))[cosinRunHalfIndex key]? =
      some ((cosinRunHalfDeps key).toArray.map fun v => some (cosinRunHalfIndex v.1,v.2)) := by
  simp only [runDrivers,Array.getElem?_map,List.getElem?_toArray,cosinRunHalfRaw_get p q key hk,Option.map_some]
  congr 1
  apply Array.ext
  · simp [cosinRunHalfDeps_length p q key hk]
  · intro j hj hj'
    have hjd : j<(cosinRunHalfDeps key).length := by simpa using hj'
    have hmem := cosinRunHalfDeps_mem key hk (cosinRunHalfDeps key)[j] (List.getElem_mem hjd)
    have hf : (cosinRunHalfRaw p q).blocks.findIdx? (·.1=(cosinRunHalfDeps key)[j].1) =
        some (cosinRunHalfIndex (cosinRunHalfDeps key)[j].1) := by
      simpa using cosinRunHalfRaw_find p q _ hmem
    simp [cosinRunHalfRaw_driver p q key hk j hjd,List.getElem?_eq_getElem hjd,hf]

end Casper.Blocks
