/- Actual optimized scheduler for every positive-size source adder tree. -/
import CasperLean.Blocks.AdderTreeRunOrder
import CasperLean.Blocks.AdderTreeRunSchedule

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Convert
local instance : Inhabited Prim := ⟨.inport 0⟩

/-- The single-input source bypass is already in topological order. -/
theorem adderTreeRun_one_topological (L : ℕ) (first : Bool) (impl : String) :
    RunTopological (adderTreeDrawing 1 L first impl) := by
  intro i hi j hj s q hd
  by_cases hie : i=4
  · subst i
    have hj0 : j=0 := by
      simpa [runPrim,adderTreeDrawing,adderTreeLoop,adderTreeInitial,Prim.arity] using hj
    subst j
    simp [runDrivers,adderTreeDrawing,adderTreeLoop,adderTreeInitial,Netlist.driver,Prim.arity] at hd
    rcases hd with ⟨rfl,rfl⟩
    omega
  · exact (adderTreeRun_dependencies 1 L first impl (by omega) i hi j hj s q hd).2.2 hie

private theorem atr_dout_info (N L : ℕ) (first : Bool) (impl : String) :
    N+3 < (adderTreeDrawing N L first impl).blocks.length ∧
      runPrim (adderTreeDrawing N L first impl) (N+3)=.outport 2 := by
  let nl := adderTreeDrawing N L first impl
  have hp : nl.prim .dout=some (.outport 2) := by
    apply adderTreeDrawing_prim
    apply adderTreeDrawing_initial_block
    simp [adderTreeInitial]
  obtain ⟨i,hf,hi,hei,hpi⟩ := atr_prim_index nl .dout (.outport 2) hp
  have hin := (atr_find_index nl (adderTreeDrawing_ids_nodup N L first impl) .dout i hf).2
  rw [adderTreeDrawing_dout_index] at hin
  subst i
  exact ⟨hi,hpi⟩

private theorem atr_dout_late (N L : ℕ) (first : Bool) (impl : String) (hN : 1<N) :
    ∃ s, N+3 ≤ s ∧
      ((runDrivers (adderTreeDrawing N L first impl))[N+3]!)[0]?.getD none=some (s,1) := by
  let nl := adderTreeDrawing N L first impl
  let st := adderTreeLoop L (if impl="on" then true else first) (impl="Behavioral")
    (if impl="Behavioral" then "Fabric" else impl) (adderTreeInitial N L)
  let w : Wire AddV := ⟨st.2.2.1[0]!,1,.dout,1⟩
  have hw : w ∈ nl.wires := by simp [nl,adderTreeDrawing,w,st]
  have hmem := adderTreeDrawing_wire_source_mem N L first impl (by omega) w hw
  obtain ⟨v,hv,he⟩ := List.mem_map.mp hmem
  have hpv : nl.prim w.src=some v.2 := by
    rw [←he]
    exact adderTreeDrawing_prim N L first impl v.1 v.2 hv
  obtain ⟨s,hfs,hs,hes,hps⟩ := atr_prim_index nl w.src v.2 hpv
  have hsi := (atr_find_index nl (adderTreeDrawing_ids_nodup N L first impl) w.src s hfs).2
  have hafter := adderTreeDrawing_dout_source_after N L first impl hN w hw rfl
  rw [hsi] at hafter
  have hp : nl.prim .dout=some (.outport 2) := by
    apply adderTreeDrawing_prim
    apply adderTreeDrawing_initial_block
    simp [adderTreeInitial]
  obtain ⟨i,hfi,hi,hei,hpi⟩ := atr_prim_index nl .dout (.outport 2) hp
  have hin := (atr_find_index nl (adderTreeDrawing_ids_nodup N L first impl) .dout i hfi).2
  rw [adderTreeDrawing_dout_index] at hin
  subst i
  have row := atr_driver_row nl .dout (.outport 2) (N+3) hi hei
  have hd : nl.driver .dout 1=some (w.src,1) := adderTreeDrawing_driver N L first impl w hw
  have hfs' : nl.blocks.findIdx? (·.1=w.src)=some s := by simpa using hfs
  refine ⟨s,by omega,?_⟩
  change ((runDrivers nl)[N+3]!)[0]?.getD none=some (s,1)
  rw [row]
  simp [Prim.arity,hd,hfs']

/-- The original optimized scheduler fills precisely the recursively derived
actual primitive table: one scan for N=1, two scans for N>1. -/
theorem adderTreeRun_schedule (N L : ℕ) (first : Bool) (impl : String) (hN : 0<N)
    (ins : Array ATRStream) (T : ℕ) :
    runSchedule (adderTreeDrawing N L first impl) ins T=
      (atrTable (adderTreeDrawing N L first impl) ins T (adderTreeRunOrder N L first impl)).map some := by
  have heq := adderTreeRun_equations N L first impl hN ins T
  have ⟨he,hp⟩ := atr_dout_info N L first impl
  by_cases hone : N=1
  · subst N
    exact atrSchedule_one _ ins T _ (atrTable_size ..) heq
      (adderTreeRun_one_topological L first impl) (by omega)
  · exact atrSchedule_two _ ins T _ (N+3) (atrTable_size ..) heq he (by omega)
      (adderTreeRun_dependencies N L first impl hN) hp (atr_dout_late N L first impl (by omega))

end Casper.Blocks
