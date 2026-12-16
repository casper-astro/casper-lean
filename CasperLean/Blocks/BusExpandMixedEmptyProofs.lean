/- All-ignored mixed bus_expand cleanup and empty runner result. -/
import CasperLean.Blocks.BusExpandMixedRunProofs

namespace Casper.Blocks
open Casper.HW

private theorem bmx_all_ignored_blocks (lanes : List BusExpandMixedLane)
    (h : ∀ q < lanes.length, (busExpandMixedLane lanes q).kind.kept = false) :
    (List.range lanes.length).flatMap (busExpandMixedBlocks lanes) = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro q hq
  simp [busExpandMixedBlocks,h q (List.mem_range.mp hq)]
private theorem bmx_all_ignored_wires (lanes : List BusExpandMixedLane)
    (h : ∀ q < lanes.length, (busExpandMixedLane lanes q).kind.kept = false) :
    (List.range lanes.length).flatMap (busExpandMixedWires lanes) = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro q hq
  simp [busExpandMixedWires,h q (List.mem_range.mp hq)]

/-- Cleanup removes the disconnected input if every division is ignored. -/
theorem busExpandMixed_all_ignored_clean (lanes : List BusExpandMixedLane)
    (h : ∀ q < lanes.length, (busExpandMixedLane lanes q).kind.kept = false) :
    (busExpandMixedDrawing lanes).clean = Netlist.mk [] [] (busExpandMixedName lanes.length) := by
  simp [busExpandMixedDrawing,bmx_all_ignored_blocks lanes h,bmx_all_ignored_wires lanes h,
    Netlist.clean,Netlist.remove,Netlist.driver,Prim.arity,Prim.outPorts]

/-- When every division is ignored the actual generated library has no outputs. -/
theorem busExpandMixed_sem_all_ignored (lanes : List BusExpandMixedLane)
    (hv : ∀ l ∈ lanes, l.Valid)
    (h : ∀ q < lanes.length, (busExpandMixedLane lanes q).kind.kept = false)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (busExpand (busExpandMixedParams lanes)) ins T = #[] := by
  rw [busExpandMixed_generate_clean lanes hv,busExpandMixed_all_ignored_clean lanes h]
  simp [Netlist.sem,Netlist.run]

/-- Full optional-stream contract for every legal vector, including all ignored. -/
theorem busExpandMixed_sem_all (lanes : List BusExpandMixedLane)
    (hv : ∀ l ∈ lanes, l.Valid) (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (busExpand (busExpandMixedParams lanes)) ins T = busExpandMixedStreams lanes ins T := by
  by_cases hn : ∃ q < lanes.length, (busExpandMixedLane lanes q).kind.kept = true
  · exact busExpandMixed_sem lanes hv hn fuel T ins
  · have h : ∀ q < lanes.length, (busExpandMixedLane lanes q).kind.kept = false := by
      intro q hq
      cases hk : (busExpandMixedLane lanes q).kind.kept with
      | false => rfl
      | true => exact False.elim (hn ⟨q,hq,hk⟩)
    rw [busExpandMixed_sem_all_ignored lanes hv h]
    have hfilter : (List.range lanes.length).filter (fun q => (busExpandMixedLane lanes q).kind.kept) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro q hq
      simp [h q (List.mem_range.mp hq)]
    simp [busExpandMixedStreams,hfilter]

end Casper.Blocks
