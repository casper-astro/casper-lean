/- Actual unpacked half-cycle cosin, with the source dual-port RAM and source ordering. -/
import CasperLean.Blocks.CosinRunHalfStructure
import CasperLean.Blocks.CosinRunPackedStructure

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

structure CosinRunHalfShared (p : CosinP) : Prop where
  shared : p.indepTheta=false
  fraction : p.fraction=1
  store : p.store=1
  pack : p.pack=false
  phase : p.phase=0

theorem cosinRunShared_derived (p : CosinP) (h : CosinRunHalfShared p) (ht : 2≤p.tableBits) :
    cosinDerived p=(1,false,"cos","cos",p.tableBits+1,p.tableBits) := by
  have hb : ¬p.tableBits+1<3 := by omega
  have hz : ((0:Float)!=0)=false := by decide
  unfold cosinDerived
  rw [h.fraction,h.store,h.pack,h.phase,hz]
  simp [hb]

/-- Exact System Generator quantization and expression operation order from the source RAM. -/
def cosinRunSharedWords (p : CosinP) : List ℕ :=
  (List.range (2^p.tableBits)).map fun k => sgQuant p.nBits p.binPt (genValExpr "cos" p.phase (p.tableBits+1) k)

def cosinRunSharedInitStr (p : CosinP) : String :=
  let phaseStr := if p.phase == 0 then "0" else toString p.phase
  s!"cos(({phaseStr}*(2*pi))+(2*pi)/(2^{p.tableBits+1})*(0:(2^{p.tableBits})-1))"

def cosinRunSharedPrims (p : CosinP) (dist : Bool) : CS → Prim
  | .theta => .inport 1 | .assert => .assertTy {w:=p.tableBits}
  | .misci => if p.misc then .inport 2 else .constant {w:=1} 0 "0"
  | .const4 | .const5 => .constant {w:=1} 0 "0"
  | .addConvert0 => .lib "SubSystem" [] 2 3
      (Netlist.sem 64 (addConvert p (p.tableBits+1) p.tableBits p.tableBits "cos" p.output0))
  | .addConvert1 => .lib "SubSystem" [] 2 3
      (Netlist.sem 64 (addConvert p (p.tableBits+1) p.tableBits p.tableBits "cos" p.output1))
  | .delay | .delay8 | .delay10 => .delay p.bramLatency true
  | .lookup => .dualPortRam (2^p.tableBits) p.bramLatency {w:=p.nBits,arith:=.signed,bp:=p.binPt}
      (cosinRunSharedWords p).toArray s!"2^({p.tableBits})" (cosinRunSharedInitStr p) dist
  | .const | .const1 => .constant {w:=p.nBits,arith:=.signed,bp:=p.binPt} 0 "0" (some "Signed (2's comp)")
  | .const2 | .const3 => .constant {w:=1,bool:=true} 0 "0"
  | .invert0 | .invert1 => cosinRunPackedInvert p
  | .out0 => .outport 1 | .out1 => .outport 2
  | .misco => if p.misc then .outport 3 else .sink "Terminator" []
  | _ => .sink "Terminator" []

def cosinRunSharedNodes (dist : Bool) : List CS :=
  [.theta,.assert,.misci,.const4,.addConvert0,.terminator,.addConvert1,.delay,.lookup,.const,.const2] ++
  (if dist then [] else [.const1,.const3]) ++
  [.delay8,.delay10,.const5,.invert0,.invert1,.terminator1,.out0,.out1,.misco]

def cosinRunSharedWires (dist : Bool) : List (Wire CS) :=
  [⟨.theta,1,.assert,1⟩,⟨.assert,1,.addConvert0,1⟩,⟨.const4,1,.addConvert0,2⟩,
   ⟨.addConvert0,3,.terminator,1⟩,⟨.misci,1,.addConvert1,2⟩,⟨.assert,1,.addConvert1,1⟩,
   ⟨.addConvert1,3,.delay,1⟩,⟨.addConvert0,2,.lookup,1⟩,⟨.addConvert1,2,.lookup,4⟩,
   ⟨.const,1,.lookup,2⟩,⟨.const2,1,.lookup,3⟩] ++
  (if dist then [] else [⟨.const1,1,.lookup,5⟩,⟨.const3,1,.lookup,6⟩]) ++
  [⟨.addConvert1,1,.delay8,1⟩,⟨.addConvert0,1,.delay10,1⟩,⟨.delay10,1,.invert0,1⟩,
   ⟨.const5,1,.invert0,3⟩,⟨.lookup,1,.invert0,2⟩,⟨.delay8,1,.invert1,1⟩,
   ⟨.lookup,2,.invert1,2⟩,⟨.invert0,2,.terminator1,1⟩,⟨.delay,1,.invert1,3⟩,
   ⟨.invert0,1,.out0,1⟩,⟨.invert1,1,.out1,1⟩,⟨.invert1,2,.misco,1⟩]

def cosinRunSharedRaw (p : CosinP) (dist : Bool) : Netlist CS :=
  ⟨(cosinRunSharedNodes dist).map (fun key => (key,cosinRunSharedPrims p dist key)),
    cosinRunSharedWires dist,cosinRunPackedName p⟩

set_option maxHeartbeats 1000000 in
theorem cosinRunShared_generate (p : CosinP) (dist : Bool) (h : CosinRunHalfShared p)
    (ht : 2≤p.tableBits) (hb : p.bram=if dist then "distributed RAM" else "BRAM") :
    cosin p=.ok (cosinRunSharedRaw p dist).clean := by
  have hn : p.tableBits≠0 := by omega
  have hf : ¬p.tableBits+1<3 := by omega
  cases dist <;> cases hm : p.misc <;>
    simp [cosin,hn,cosinRunShared_derived p h ht,h.shared,hf,hb,hm,
      cosinRunSharedRaw,cosinRunSharedNodes,cosinRunSharedPrims,cosinRunPackedInvert,
      cosinRunSharedWords,cosinRunSharedInitStr,cosinRunSharedWires,pure,Except.pure]
  all_goals rfl

def cosinRunSharedIndex (dist : Bool) : CS → ℕ
  | .theta => 0 | .assert => 1 | .misci => 2 | .const4 => 3 | .addConvert0 => 4
  | .terminator => 5 | .addConvert1 => 6 | .delay => 7 | .lookup => 8 | .const => 9 | .const2 => 10
  | .const1 => 11 | .const3 => 12
  | .delay8 => 11+(if dist then 0 else 2) | .delay10 => 12+(if dist then 0 else 2)
  | .const5 => 13+(if dist then 0 else 2) | .invert0 => 14+(if dist then 0 else 2)
  | .invert1 => 15+(if dist then 0 else 2) | .terminator1 => 16+(if dist then 0 else 2)
  | .out0 => 17+(if dist then 0 else 2) | .out1 => 18+(if dist then 0 else 2)
  | .misco => 19+(if dist then 0 else 2) | _ => 0

def cosinRunSharedDeps (dist : Bool) : CS → List (CS × ℕ)
  | .assert => [(.theta,1)]
  | .addConvert0 => [(.assert,1),(.const4,1)] | .terminator => [(.addConvert0,3)]
  | .addConvert1 => [(.assert,1),(.misci,1)] | .delay => [(.addConvert1,3)]
  | .lookup => [(.addConvert0,2),(.const,1),(.const2,1),(.addConvert1,2)] ++
      (if dist then [] else [(.const1,1),(.const3,1)])
  | .delay8 => [(.addConvert1,1)] | .delay10 => [(.addConvert0,1)]
  | .invert0 => [(.delay10,1),(.lookup,1),(.const5,1)]
  | .invert1 => [(.delay8,1),(.lookup,2),(.delay,1)]
  | .terminator1 => [(.invert0,2)] | .out0 => [(.invert0,1)] | .out1 => [(.invert1,1)]
  | .misco => [(.invert1,2)] | _ => []

@[simp] theorem cosinRunSharedNodes_length (dist : Bool) :
    (cosinRunSharedNodes dist).length=20+(if dist then 0 else 2) := by cases dist <;> rfl

theorem cosinRunSharedIndex_get (dist : Bool) :
    (cosinRunSharedNodes dist).map (cosinRunSharedIndex dist) = List.range (20+(if dist then 0 else 2)) := by
  cases dist <;> decide
theorem cosinRunSharedIndex_node (dist : Bool) (key : CS) (hk : key ∈ cosinRunSharedNodes dist) :
    (cosinRunSharedNodes dist)[cosinRunSharedIndex dist key]?=some key := by
  cases dist <;> cases key <;> simp [cosinRunSharedNodes,cosinRunSharedIndex] at *

theorem cosinRunSharedDeps_length (p : CosinP) (dist : Bool) (key : CS) (hk : key ∈ cosinRunSharedNodes dist) :
    (cosinRunSharedDeps dist key).length=(cosinRunSharedPrims p dist key).arity := by
  cases dist <;> cases key <;> cases hm : p.misc <;> simp [cosinRunSharedNodes,cosinRunSharedDeps,cosinRunSharedPrims,cosinRunPackedInvert,Prim.dualPortRam,Prim.arity,hm] at *

theorem cosinRunSharedDeps_mem (dist : Bool) (key : CS) (hk : key ∈ cosinRunSharedNodes dist)
    (v : CS × ℕ) (hv : v ∈ cosinRunSharedDeps dist key) : v.1 ∈ cosinRunSharedNodes dist := by
  cases dist <;> cases key <;> simp [cosinRunSharedNodes,cosinRunSharedDeps] at hk hv
  all_goals rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [cosinRunSharedNodes]

theorem cosinRunSharedRaw_driver (p : CosinP) (dist : Bool) (key : CS) (hk : key ∈ cosinRunSharedNodes dist)
    (j : ℕ) (hj : j<(cosinRunSharedDeps dist key).length) :
    (cosinRunSharedRaw p dist).driver key (j+1) = (cosinRunSharedDeps dist key)[j]? := by
  cases dist <;> cases key <;> simp [cosinRunSharedNodes,cosinRunSharedDeps] at hk hj
  all_goals have hj3 : j<6 := by omega
  all_goals interval_cases j <;> simp_all
  all_goals simp [Netlist.driver,cosinRunSharedRaw,cosinRunSharedWires,cosinRunSharedDeps]

theorem cosinRunSharedRaw_get (p : CosinP) (dist : Bool) (key : CS) (hk : key ∈ cosinRunSharedNodes dist) :
    (cosinRunSharedRaw p dist).blocks[cosinRunSharedIndex dist key]?=some (key,cosinRunSharedPrims p dist key) := by
  simp [cosinRunSharedRaw,cosinRunSharedIndex_node dist key hk]

theorem cosinRunSharedRaw_find (p : CosinP) (dist : Bool) (key : CS) (hk : key ∈ cosinRunSharedNodes dist) :
    (cosinRunSharedRaw p dist).blocks.toArray.findIdx? (·.1=key)=some (cosinRunSharedIndex dist key) := by
  cases dist <;> cases key <;> simp [cosinRunSharedNodes] at hk
  all_goals simp [cosinRunSharedRaw,cosinRunSharedNodes,cosinRunSharedIndex,List.findIdx?_cons]

theorem cosinRunSharedRaw_runPrim (p : CosinP) (dist : Bool) (key : CS) (hk : key ∈ cosinRunSharedNodes dist) :
    runPrim (cosinRunSharedRaw p dist) (cosinRunSharedIndex dist key)=cosinRunSharedPrims p dist key := by
  simp [runPrim,cosinRunSharedRaw_get p dist key hk]

theorem cosinRunSharedRaw_runDrivers (p : CosinP) (dist : Bool) (key : CS) (hk : key ∈ cosinRunSharedNodes dist) :
    (runDrivers (cosinRunSharedRaw p dist))[cosinRunSharedIndex dist key]? =
      some ((cosinRunSharedDeps dist key).toArray.map fun v => some (cosinRunSharedIndex dist v.1,v.2)) := by
  simp only [runDrivers,Array.getElem?_map,List.getElem?_toArray,cosinRunSharedRaw_get p dist key hk,Option.map_some]
  congr 1
  apply Array.ext
  · simp [cosinRunSharedDeps_length p dist key hk]
  · intro j hj hj'
    have hjd : j<(cosinRunSharedDeps dist key).length := by simpa using hj'
    have hmem := cosinRunSharedDeps_mem dist key hk (cosinRunSharedDeps dist key)[j] (List.getElem_mem hjd)
    have hf : (cosinRunSharedRaw p dist).blocks.findIdx? (·.1=(cosinRunSharedDeps dist key)[j].1) =
        some (cosinRunSharedIndex dist (cosinRunSharedDeps dist key)[j].1) := by
      simpa using cosinRunSharedRaw_find p dist _ hmem
    simp [cosinRunSharedRaw_driver p dist key hk j hjd,List.getElem?_eq_getElem hjd,hf]

/-- Every emitted block is connected and every required port has its original driver. -/
theorem cosinRunSharedRaw_clean (p : CosinP) (dist : Bool) : (cosinRunSharedRaw p dist).clean=cosinRunSharedRaw p dist := by
  apply Netlist.clean_eq_self
  · intro key prim hp j hj
    obtain ⟨key',hk,he⟩ := List.mem_map.mp hp
    cases he
    rw [← cosinRunSharedDeps_length p dist key hk] at hj
    rw [cosinRunSharedRaw_driver p dist key hk j hj]
    simp [hj]
  · intro key prim hp
    obtain ⟨key',hk,he⟩ := List.mem_map.mp hp
    cases he
    change ∃ w ∈ cosinRunSharedWires dist, w.src=key ∨ w.dst=key
    cases dist <;> cases key <;> simp [cosinRunSharedNodes] at hk
    all_goals simp [cosinRunSharedWires]

theorem cosinRunShared_eq (p : CosinP) (dist : Bool) (h : CosinRunHalfShared p)
    (ht : 2≤p.tableBits) (hb : p.bram=if dist then "distributed RAM" else "BRAM") :
    cosin p=.ok (cosinRunSharedRaw p dist) := by
  rw [cosinRunShared_generate p dist h ht hb,cosinRunSharedRaw_clean]

end Casper.Blocks
