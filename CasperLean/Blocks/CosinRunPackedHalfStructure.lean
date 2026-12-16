/- Actual packed half-cycle cosin graph, retaining source ROM words and nested children. -/
import CasperLean.Blocks.CosinRunHalfProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Packed half-cycle storage with one shared theta input. Phase remains the source Float. -/
structure CosinRunPackedHalf (p : CosinP) : Prop where
  shared : p.indepTheta=false
  fraction : p.fraction=1
  store : p.store=1
  pack : p.pack=true

theorem cosinRunPackedHalf_derived (p : CosinP) (h : CosinRunPackedHalf p) :
    cosinDerived p=(1,true,p.output0,p.output1,p.tableBits+1,p.tableBits) := by
  simp [cosinDerived,h.fraction,h.store,h.pack]

def cosinRunPackedHalfName (p : CosinP) : CS → String
  | .theta => "theta" | .assert => "assert" | .theta2 => "theta2" | .assert2 => "assert2"
  | .misci => "misci" | .const4 => "Constant4" | .addConvert0 => "add_convert0"
  | .terminator => "Terminator" | .addConvert1 => "add_convert1" | .delay => "Delay"
  | .rom => "ROM" | .terminator4 => "Terminator4" | .cToRi => "c_to_ri" | .lookup => "lookup"
  | .const => "Constant" | .const2 => "Constant2" | .const1 => "Constant1" | .const3 => "Constant3"
  | .delay8 => "Delay8" | .delay10 => "Delay10" | .const5 => "Constant5" | .invert0 => "invert0"
  | .invert1 => "invert1" | .terminator1 => "Terminator1"
  | .out0 => if p.output0 = p.output1 then p.output0 ++ "0" else p.output0
  | .out1 => if p.output0 = p.output1 then p.output1 ++ "1" else p.output1
  | .misco => "misco"

def cosinRunPackedHalfInvert (p : CosinP) : Prim :=
  .lib "SubSystem" [("n_bits",toString p.nBits),("bin_pt",toString p.binPt),
    ("neg_latency",toString p.negLatency),("mux_latency",toString p.muxLatency)] 3 2
    (Netlist.sem 64 (pure (invertNl p) : Except String _))

def cosinRunPackedHalfWords (p : CosinP) : List ℕ :=
  (List.range (2^p.tableBits)).map (cosinRomWord p (p.tableBits+1))

def cosinRunPackedHalfPrims (p : CosinP) : CS → Prim
  | .theta => .inport 1 | .assert => .assertTy {w:=p.tableBits}
  | .misci => if p.misc then .inport 2 else .constant {w:=1} 0 "0"
  | .const4 | .const5 => .constant {w:=1} 0 "0"
  | .addConvert0 => .lib "SubSystem" [] 2 3
      (Netlist.sem 64 (addConvert p (p.tableBits+1) p.tableBits p.tableBits p.output0 p.output0))
  | .addConvert1 => .lib "SubSystem" [] 2 3
      (Netlist.sem 64 (addConvert p (p.tableBits+1) p.tableBits p.tableBits p.output1 p.output1))
  | .delay | .delay8 | .delay10 => .delay p.bramLatency true
  | .rom => .rom (2^p.tableBits) p.bramLatency {w:=2*p.nBits} (cosinRunPackedHalfWords p).toArray
      s!"2^({p.tableBits})" (mat2strRow (cosinRunPackedHalfWords p)) (p.bram="distributed RAM")
  | .cToRi => .lib "casper_library_misc/c_to_ri" [("n_bits",toString p.nBits),("bin_pt",toString p.binPt)]
      1 2 (Netlist.sem 64 (pure (cToRi p.nBits p.binPt) : Except String _))
  | .invert0 | .invert1 => cosinRunPackedHalfInvert p
  | .out0 => .outport 1 | .out1 => .outport 2
  | .misco => if p.misc then .outport 3 else .sink "Terminator" []
  | _ => .sink "Terminator" []

def cosinRunPackedHalfNodes : List CS :=
  [.theta,.assert,.misci,.const4,.addConvert0,.terminator,.addConvert1,.delay,.rom,.terminator4,.cToRi,.delay8,.delay10,.const5,.invert0,.invert1,.terminator1,.out0,.out1,.misco]

def cosinRunPackedHalfWires : List (Wire CS) :=
  [⟨.theta,1,.assert,1⟩,
   ⟨.assert,1,.addConvert0,1⟩,
   ⟨.const4,1,.addConvert0,2⟩,
   ⟨.addConvert0,3,.terminator,1⟩,
   ⟨.misci,1,.addConvert1,2⟩,
   ⟨.assert,1,.addConvert1,1⟩,
   ⟨.addConvert1,3,.delay,1⟩,
   ⟨.addConvert0,2,.rom,1⟩,
   ⟨.addConvert1,2,.terminator4,1⟩,
   ⟨.rom,1,.cToRi,1⟩,
   ⟨.addConvert1,1,.delay8,1⟩,
   ⟨.addConvert0,1,.delay10,1⟩,
   ⟨.delay10,1,.invert0,1⟩,
   ⟨.const5,1,.invert0,3⟩,
   ⟨.cToRi,1,.invert0,2⟩,
   ⟨.delay8,1,.invert1,1⟩,
   ⟨.cToRi,2,.invert1,2⟩,
   ⟨.invert0,2,.terminator1,1⟩,
   ⟨.delay,1,.invert1,3⟩,
   ⟨.invert0,1,.out0,1⟩,
   ⟨.invert1,1,.out1,1⟩,
   ⟨.invert1,2,.misco,1⟩]

def cosinRunPackedHalfRaw (p : CosinP) : Netlist CS :=
  ⟨cosinRunPackedHalfNodes.map (fun key => (key,cosinRunPackedHalfPrims p key)),cosinRunPackedHalfWires,cosinRunPackedHalfName p⟩

set_option maxHeartbeats 1000000 in
/-- Actual initializer factoring; the source Float-generated ROM entries are unchanged. -/
theorem cosinRunPackedHalf_generate (p : CosinP) (h : CosinRunPackedHalf p) (ht : 2≤p.tableBits)
    (hb : p.bram="BRAM" ∨ p.bram="distributed RAM") :
    cosin p=.ok (cosinRunPackedHalfRaw p).clean := by
  have hn : p.tableBits≠0 := by omega
  have hf : ¬p.tableBits+1<3 := by omega
  rcases hb with hb | hb <;> cases hm : p.misc <;>
    simp [cosin,hn,cosinRunPackedHalf_derived p h,h.shared,hf,hb,hm,
      cosinRunPackedHalfRaw,cosinRunPackedHalfNodes,cosinRunPackedHalfPrims,cosinRunPackedHalfInvert,
      cosinRunPackedHalfWords,cosinRunPackedHalfWires,pure,Except.pure]
  all_goals rfl

def cosinRunPackedHalfIndex : CS → ℕ
  | .theta => 0
  | .assert => 1
  | .misci => 2
  | .const4 => 3
  | .addConvert0 => 4
  | .terminator => 5
  | .addConvert1 => 6
  | .delay => 7
  | .rom => 8
  | .terminator4 => 9
  | .cToRi => 10
  | .delay8 => 11
  | .delay10 => 12
  | .const5 => 13
  | .invert0 => 14
  | .invert1 => 15
  | .terminator1 => 16
  | .out0 => 17
  | .out1 => 18
  | .misco => 19
  | _ => 0

def cosinRunPackedHalfDeps : CS → List (CS × ℕ)
  | .assert => [(.theta,1)]
  | .addConvert0 => [(.assert,1),(.const4,1)]
  | .terminator => [(.addConvert0,3)]
  | .addConvert1 => [(.assert,1),(.misci,1)]
  | .delay => [(.addConvert1,3)]
  | .rom => [(.addConvert0,2)]
  | .terminator4 => [(.addConvert1,2)]
  | .cToRi => [(.rom,1)]
  | .delay8 => [(.addConvert1,1)]
  | .delay10 => [(.addConvert0,1)]
  | .invert0 => [(.delay10,1),(.cToRi,1),(.const5,1)]
  | .invert1 => [(.delay8,1),(.cToRi,2),(.delay,1)]
  | .terminator1 => [(.invert0,2)]
  | .out0 => [(.invert0,1)]
  | .out1 => [(.invert1,1)]
  | .misco => [(.invert1,2)]
  | _ => []
@[simp] theorem cosinRunPackedHalfNodes_length : cosinRunPackedHalfNodes.length=20 := rfl

theorem cosinRunPackedHalfIndex_get : cosinRunPackedHalfNodes.map cosinRunPackedHalfIndex = List.range 20 := by decide

theorem cosinRunPackedHalfIndex_node (key : CS) (hk : key ∈ cosinRunPackedHalfNodes) :
    cosinRunPackedHalfNodes[cosinRunPackedHalfIndex key]?=some key := by
  cases key <;> simp [cosinRunPackedHalfNodes,cosinRunPackedHalfIndex] at *

theorem cosinRunPackedHalfDeps_length (p : CosinP) (key : CS) (hk : key ∈ cosinRunPackedHalfNodes) :
    (cosinRunPackedHalfDeps key).length=(cosinRunPackedHalfPrims p key).arity := by
  cases key <;> cases hm : p.misc <;> simp [cosinRunPackedHalfNodes,cosinRunPackedHalfDeps,cosinRunPackedHalfPrims,cosinRunPackedHalfInvert,Prim.arity,hm] at *

theorem cosinRunPackedHalfDeps_mem (key : CS) (hk : key ∈ cosinRunPackedHalfNodes)
    (v : CS × ℕ) (hv : v ∈ cosinRunPackedHalfDeps key) : v.1 ∈ cosinRunPackedHalfNodes := by
  cases key <;> simp [cosinRunPackedHalfNodes,cosinRunPackedHalfDeps] at hk hv
  all_goals rcases hv with rfl | rfl | rfl
  all_goals simp [cosinRunPackedHalfNodes]

theorem cosinRunPackedHalfRaw_driver (p : CosinP) (key : CS) (hk : key ∈ cosinRunPackedHalfNodes)
    (j : ℕ) (hj : j<(cosinRunPackedHalfDeps key).length) :
    (cosinRunPackedHalfRaw p).driver key (j+1) = (cosinRunPackedHalfDeps key)[j]? := by
  cases key <;> simp [cosinRunPackedHalfNodes,cosinRunPackedHalfDeps] at hk hj
  all_goals have hj3 : j<3 := by omega
  all_goals interval_cases j <;> simp_all
  all_goals simp [Netlist.driver,cosinRunPackedHalfRaw,cosinRunPackedHalfWires,cosinRunPackedHalfDeps]

theorem cosinRunPackedHalfRaw_get (p : CosinP) (key : CS) (hk : key ∈ cosinRunPackedHalfNodes) :
    (cosinRunPackedHalfRaw p).blocks[cosinRunPackedHalfIndex key]?=some (key,cosinRunPackedHalfPrims p key) := by
  simp [cosinRunPackedHalfRaw,cosinRunPackedHalfIndex_node key hk]

theorem cosinRunPackedHalfRaw_find (p : CosinP) (key : CS) (hk : key ∈ cosinRunPackedHalfNodes) :
    (cosinRunPackedHalfRaw p).blocks.toArray.findIdx? (·.1=key)=some (cosinRunPackedHalfIndex key) := by
  cases key <;> simp [cosinRunPackedHalfNodes] at hk
  all_goals simp [cosinRunPackedHalfRaw,cosinRunPackedHalfNodes,cosinRunPackedHalfIndex,List.findIdx?_cons]

theorem cosinRunPackedHalfRaw_runPrim (p : CosinP) (key : CS) (hk : key ∈ cosinRunPackedHalfNodes) :
    runPrim (cosinRunPackedHalfRaw p) (cosinRunPackedHalfIndex key)=cosinRunPackedHalfPrims p key := by
  simp [runPrim,cosinRunPackedHalfRaw_get p key hk]

theorem cosinRunPackedHalfRaw_runDrivers (p : CosinP) (key : CS) (hk : key ∈ cosinRunPackedHalfNodes) :
    (runDrivers (cosinRunPackedHalfRaw p))[cosinRunPackedHalfIndex key]? =
      some ((cosinRunPackedHalfDeps key).toArray.map fun v => some (cosinRunPackedHalfIndex v.1,v.2)) := by
  simp only [runDrivers,Array.getElem?_map,List.getElem?_toArray,cosinRunPackedHalfRaw_get p key hk,Option.map_some]
  congr 1
  apply Array.ext
  · simp [cosinRunPackedHalfDeps_length p key hk]
  · intro j hj hj'
    have hjd : j<(cosinRunPackedHalfDeps key).length := by simpa using hj'
    have hmem := cosinRunPackedHalfDeps_mem key hk (cosinRunPackedHalfDeps key)[j] (List.getElem_mem hjd)
    have hf : (cosinRunPackedHalfRaw p).blocks.findIdx? (·.1=(cosinRunPackedHalfDeps key)[j].1) =
        some (cosinRunPackedHalfIndex (cosinRunPackedHalfDeps key)[j].1) := by
      simpa using cosinRunPackedHalfRaw_find p _ hmem
    simp [cosinRunPackedHalfRaw_driver p key hk j hjd,List.getElem?_eq_getElem hjd,hf]

/-- Every emitted block is connected and every required port has its original driver. -/
theorem cosinRunPackedHalfRaw_clean (p : CosinP) : (cosinRunPackedHalfRaw p).clean=cosinRunPackedHalfRaw p := by
  apply Netlist.clean_eq_self
  · intro key prim hp j hj
    obtain ⟨key',hk,he⟩ := List.mem_map.mp hp
    cases he
    rw [← cosinRunPackedHalfDeps_length p key hk] at hj
    rw [cosinRunPackedHalfRaw_driver p key hk j hj]
    simp [hj]
  · intro key prim hp
    obtain ⟨key',hk,he⟩ := List.mem_map.mp hp
    cases he
    change ∃ w ∈ cosinRunPackedHalfWires, w.src=key ∨ w.dst=key
    cases key <;> simp [cosinRunPackedHalfNodes] at hk
    all_goals simp [cosinRunPackedHalfWires]

theorem cosinRunPackedHalf_eq (p : CosinP) (h : CosinRunPackedHalf p) (ht : 2≤p.tableBits)
    (hb : p.bram="BRAM" ∨ p.bram="distributed RAM") : cosin p=.ok (cosinRunPackedHalfRaw p) := by
  rw [cosinRunPackedHalf_generate p h ht hb,cosinRunPackedHalfRaw_clean]

end Casper.Blocks
