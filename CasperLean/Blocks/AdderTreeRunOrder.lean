/- Compiled dependency order for the original adder-tree graph. -/
import CasperLean.Blocks.AdderTreeRunStructure
import CasperLean.Blocks.AdderTreeRunDrivers

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist
local instance : Inhabited Prim := ⟨.inport 0⟩

/-- All actual compiled dependencies are present, never read dout, and point
backward except at the source's deliberately early data output. -/
theorem adderTreeRun_dependencies (N L : ℕ) (first : Bool) (impl : String) (hN : 0<N)
    (i : ℕ) (hi : i<(adderTreeDrawing N L first impl).blocks.length)
    (j : ℕ) (hj : j<(runPrim (adderTreeDrawing N L first impl) i).arity)
    (s q : ℕ)
    (hd : ((runDrivers (adderTreeDrawing N L first impl))[i]!)[j]?.getD none=some (s,q)) :
    s<(adderTreeDrawing N L first impl).blocks.length ∧ s≠N+3 ∧
      (i≠N+3 → s < i) := by
  let nl := adderTreeDrawing N L first impl
  let b := (nl.blocks.toArray[i]!).1
  have hn := adderTreeDrawing_ids_nodup N L first impl
  obtain ⟨a,hda,hfa⟩ := atr_driver_spec nl i j s q hi hj hd
  obtain ⟨w,hw,hdst,hport,hsrc,hsp⟩ := atr_driver_wire nl b a (j+1) q hda
  obtain ⟨hs,hsa⟩ := atr_find_index nl hn a s hfa
  have hib : (nl.blocks.map Prod.fst).idxOf b=i := atr_index_id nl hn i hi
  have hmem : a ∈ nl.blocks.map Prod.fst := by
    rw [←hsrc]
    exact adderTreeDrawing_wire_source_mem N L first impl hN w hw
  have hne : a≠.dout := by
    rw [←hsrc]
    exact adderTreeDrawing_wire_source_ne_dout N L first impl hN w hw
  have hsource : s≠N+3 := by
    intro he
    apply hne
    apply (List.idxOf_inj hmem).1
    rw [hsa,adderTreeDrawing_dout_index]
    exact he
  refine ⟨hs,hsource,?_⟩
  intro hie
  have hbne : b≠.dout := by
    intro hbe
    have hid : i=N+3 := by
      rw [hbe,adderTreeDrawing_dout_index] at hib
      exact hib.symm
    exact hie hid
  have hwne : w.dst≠.dout := by simpa [hdst] using hbne
  have ho := adderTreeDrawing_wire_order N L first impl w hw hwne
  rw [hsrc,hdst,hsa,hib] at ho
  exact ho

/-- The well-founded node streams use the original compiled dependencies;
only the early output row receives a larger dependency rank. -/
theorem adderTreeRun_order (N L : ℕ) (first : Bool) (impl : String) (hN : 0<N)
    (i : ℕ) (hi : i<(adderTreeDrawing N L first impl).blocks.length)
    (j : ℕ) (hj : j<(runPrim (adderTreeDrawing N L first impl) i).arity)
    (s q : ℕ)
    (hd : ((runDrivers (adderTreeDrawing N L first impl))[i]!)[j]?.getD none=some (s,q)) :
    adderTreeRunOrder N L first impl s < adderTreeRunOrder N L first impl i := by
  obtain ⟨hs,hne,ho⟩ := adderTreeRun_dependencies N L first impl hN i hi j hj s q hd
  by_cases hie : i=N+3
  · simp [adderTreeRunOrder,hne,hie,hs]
  · simpa [adderTreeRunOrder,hne,hie] using ho hie

/-- Complete candidate node table satisfies the actual runner equations. -/
theorem adderTreeRun_equations (N L : ℕ) (first : Bool) (impl : String) (hN : 0<N)
    (ins : Array ATRStream) (T : ℕ) :
    RunEquations (adderTreeDrawing N L first impl) ins T
      (atrTable (adderTreeDrawing N L first impl) ins T (adderTreeRunOrder N L first impl)) := by
  apply atrTable_equations
  intro i hi j hj s q hd
  exact ⟨(adderTreeRun_dependencies N L first impl hN i hi j hj s q hd).1,
    adderTreeRun_order N L first impl hN i hi j hj s q hd⟩

end Casper.Blocks
