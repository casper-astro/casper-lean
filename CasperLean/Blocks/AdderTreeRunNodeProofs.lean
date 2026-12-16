/- Source and primitive laws for the actual generated adder-tree nodes. -/
import CasperLean.Blocks.AdderTreeRunNodeLaws
import CasperLean.Blocks.AdderTreeRunStructure
import CasperLean.Blocks.AdderTreeRunOrder

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- A source named by an actual compiled graph driver is an actual drawn
primitive; this includes the odd-tail register and the final early outport. -/
theorem adderTreeRun_driver_source_prim (N L : ℕ) (first : Bool) (impl : String)
    (hN : 0 < N) (b a : AddV) (dp q : ℕ)
    (hd : (adderTreeDrawing N L first impl).driver b dp = some (a,q)) :
    ∃ p, (adderTreeDrawing N L first impl).prim a = some p := by
  unfold Netlist.driver at hd
  obtain ⟨w,hwf,hpair⟩ := Option.map_eq_some_iff.mp hd
  obtain ⟨_,i,hi,he,_⟩ := List.find?_eq_some_iff_getElem.mp hwf
  have hwm : w ∈ (adderTreeDrawing N L first impl).wires := by
    rw [← he]
    exact List.getElem_mem hi
  have hsrc : w.src = a := congrArg Prod.fst hpair
  have hm := adderTreeDrawing_wire_source_mem N L first impl hN w hwm
  rw [hsrc] at hm
  obtain ⟨⟨k,p⟩,hkp,hka⟩ := List.mem_map.mp hm
  simp only at hka
  subst k
  exact ⟨p,adderTreeDrawing_prim N L first impl a p hkp⟩

/-- The actual generated tree supplies the primitive equations required by
the finite-prefix arithmetic induction, with no assumed library semantics. -/
theorem adderTreeRunNode_laws (N L : ℕ) (first : Bool) (impl : String) (hN : 0 < N)
    (ins : Array ATRStream) (T : ℕ) :
    AdderTreeNodeRunLaws (adderTreeDrawing N L first impl) ins T
      (adderTreeRunNodeStream N L first impl ins T) := by
  apply adderTreeRunNode_laws_of_order N L first impl ins T
  · exact adderTreeRun_order N L first impl hN
  · exact adderTreeRun_driver_source_prim N L first impl hN

/-- Each named actual node is the primitive runner applied to its original
named, physically connected sources. -/
theorem adderTreeRunNode_equation (N L : ℕ) (first : Bool) (impl : String) (hN : 0 < N)
    (ins : Array ATRStream) (T : ℕ) (b : AddV) (p : Prim)
    (hp : (adderTreeDrawing N L first impl).prim b = some p)
    (src : List AddV) (hlen : src.length = p.arity)
    (hd : ∀ j < src.length, (adderTreeDrawing N L first impl).driver b (j+1) = some (src[j]!,1)) :
    adderTreeRunNode N L first impl ins T b =
      runBlockStreams ins T p (src.map (adderTreeRunNodeStream N L first impl ins T)) := by
  have hm : ∀ a ∈ src, ∃ pa, (adderTreeDrawing N L first impl).prim a = some pa := by
    intro a ha
    obtain ⟨j,hj,he⟩ := List.getElem_of_mem ha
    have hda := hd j hj
    rw [getElem!_pos src j hj,he] at hda
    exact adderTreeRun_driver_source_prim N L first impl hN b a (j+1) 1 hda
  have he := atrVertexStreams_equation (adderTreeDrawing N L first impl) ins T
    (adderTreeRunOrder N L first impl) (adderTreeRun_order N L first impl hN) b p hp src hlen hd hm
  change atrVertexStreams (adderTreeDrawing N L first impl) ins T
    (adderTreeRunOrder N L first impl) b =
    runBlockStreams ins T p (src.map fun a =>
      (atrVertexStreams (adderTreeDrawing N L first impl) ins T
        (adderTreeRunOrder N L first impl) a)[0]?.getD (Array.replicate (T+1) none))
  exact he

end Casper.Blocks
