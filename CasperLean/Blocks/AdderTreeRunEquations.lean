/- Vertex equations for the actual source adder-tree stream table. -/
import CasperLean.Blocks.AdderTreeRunStreams

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist
local instance : Inhabited Prim := ⟨.inport 0⟩

/-- A successful primitive lookup identifies the same physical row used by
compilation; this does not assume a replacement primitive table. -/
theorem atr_prim_index {ι : Type} [DecidableEq ι] [Inhabited ι] (nl : Netlist ι)
    (b : ι) (p : Prim) (hp : nl.prim b=some p) :
    ∃ i, nl.blocks.toArray.findIdx? (·.1=b)=some i ∧ i<nl.blocks.length ∧
      nl.blocks.toArray[i]! = (b,p) ∧ runPrim nl i=p := by
  have hpa : (nl.blocks.toArray.find? (·.1=b)).map (·.2)=some p := by
    simpa [Netlist.prim] using hp
  rw [Array.find?_eq_bind_findIdx?_getElem?] at hpa
  cases hf : nl.blocks.toArray.findIdx? (·.1=b) with
  | none => simp [hf] at hpa
  | some i =>
    obtain ⟨hi,hbi,_⟩ := Array.findIdx?_eq_some_iff_getElem.mp hf
    have hi' : i<nl.blocks.length := by simpa using hi
    have hbi' : (nl.blocks.toArray[i]!).1=b := by simpa [getElem!_pos (nl.blocks.toArray) i hi] using hbi
    have hpi : (nl.blocks.toArray[i]!).2=p := by simpa [hf,hi,hi'] using hpa
    have he : nl.blocks.toArray[i]! = (b,p) := Prod.ext hbi' hpi
    refine ⟨i,rfl,hi',he,?_⟩
    simpa [runPrim,hi,hi',getElem!_pos (nl.blocks.toArray) i hi] using hpi

/-- Exact row of the compiled driver array at a known physical block. -/
theorem atr_driver_row {ι : Type} [DecidableEq ι] [Inhabited ι] (nl : Netlist ι)
    (b : ι) (p : Prim) (i : ℕ) (hi : i<nl.blocks.length)
    (he : nl.blocks.toArray[i]! = (b,p)) :
    (runDrivers nl)[i]! = ((List.range p.arity).map fun j => do
      let (s,q) ← nl.driver b (j+1)
      let k ← nl.blocks.toArray.findIdx? (·.1=s)
      pure (k,q)).toArray := by
  have hi' : i<nl.blocks.toArray.size := by simpa using hi
  simp only [getElem!_pos (nl.blocks.toArray) i hi'] at he
  have he' : nl.blocks[i] = (b,p) := he
  simp [runDrivers,hi,he']

/-- Name-indexed access to the recursively evaluated actual physical table. -/
def atrVertexStreams {ι : Type} [DecidableEq ι] (nl : Netlist ι)
    (ins : Array ATRStream) (T : ℕ) (rank : ℕ → ℕ) (b : ι) : ATROutputs :=
  atrNodeIndex nl ins T rank ((nl.blocks.toArray.findIdx? (·.1=b)).getD 0)

/-- Local source-name equation, with all inputs on their actual first output.
It applies directly to addTree, delay, inport and outport nodes. -/
theorem atrVertexStreams_equation {ι : Type} [DecidableEq ι] [Inhabited ι]
    (nl : Netlist ι) (ins : Array ATRStream) (T : ℕ) (rank : ℕ → ℕ)
    (horder : ∀ i < nl.blocks.length, ∀ j < (runPrim nl i).arity, ∀ s q,
      ((runDrivers nl)[i]!)[j]?.getD none = some (s,q) → rank s < rank i)
    (b : ι) (p : Prim) (hp : nl.prim b=some p)
    (src : List ι) (hlen : src.length=p.arity)
    (hd : ∀ j < src.length, nl.driver b (j+1)=some (src[j]!,1))
    (hm : ∀ a ∈ src, ∃ pa, nl.prim a=some pa) :
    atrVertexStreams nl ins T rank b =
      runBlockStreams ins T p (src.map fun a =>
        (atrVertexStreams nl ins T rank a)[0]?.getD (Array.replicate (T+1) none)) := by
  obtain ⟨i,hfi,hi,hei,hpi⟩ := atr_prim_index nl b p hp
  unfold atrVertexStreams
  simp only [hfi,Option.getD_some]
  rw [atrNodeIndex_equation nl ins T rank i (horder i hi)]
  rw [hpi]
  congr 1
  unfold atrSources
  rw [hpi]
  apply List.ext_getElem
  · simp [hlen]
  · intro j hj hj'
    have hjp : j<p.arity := by simpa using hj
    have hjl : j<src.length := by omega
    obtain ⟨pa,hpa⟩ := hm src[j]! (by simp [getElem!_pos src j hjl])
    obtain ⟨s,hfs,hs,hes,hps⟩ := atr_prim_index nl src[j]! pa hpa
    have row := atr_driver_row nl b p i hi hei
    simp only [List.getElem_map,List.getElem_range]
    rw [row]
    simp only [getElem!_pos src j hjl] at hfs
    simp only [List.findIdx?_toArray] at hfs
    simp [hjp,hd j hjl,getElem!_pos src j hjl,hfs]

end Casper.Blocks
