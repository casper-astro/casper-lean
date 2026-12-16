import CasperLean.Blocks.DelayTreeResolvedPlan
import CasperLean.Blocks.DelayTreeResolvedRegular
import CasperLean.Blocks.DelayTreeResolvedEnumeration

/-!
# Exact regular source-plan geometry

The source's ordered creation and connection requests agree with the ordinary
generated tree's actual block and wire lists. This is a list equality, retaining
every primitive parameter, name, port, order, and multiplicity.
-/
namespace Casper.Blocks.DelayTree.Resolved
open Casper.HW

def regularColumn (b c : ℕ) : Column :=
  ⟨Nat.repr (c+1), (List.range (b^c)).map (fun r => Nat.repr (r+1))⟩

def regularPlan (s : Shape) : Plan where
  columns := (List.range (s.columns+1)).map (regularColumn s.bfac)
  groups := s.bfac
  destination := fun _ parent group => Nat.repr ((parent-1)*s.bfac+group)
  finalColumn := Nat.repr (s.columns+1)
  terminals := (List.range s.leaves).map fun r =>
    ⟨Nat.repr (r+1), decide (r < s.fanout), r+1⟩
  cleanupOrder := none

theorem regular_terminal_node (s : Shape) (r : ℕ) :
    terminalNode ⟨Nat.repr (r+1), decide (r < s.fanout), r+1⟩ =
      embedVertex (Casper.Blocks.DelayTree.terminal s r) := by
  by_cases h : r < s.fanout <;>
    simp [terminalNode, Casper.Blocks.DelayTree.terminal, embedVertex, h]

theorem regular_terminal_prim (s : Shape) (r : ℕ) :
    terminalPrim ⟨Nat.repr (r+1), decide (r < s.fanout), r+1⟩ =
      Casper.Blocks.DelayTree.terminalPrim s r := by
  by_cases h : r < s.fanout <;>
    simp [terminalPrim, Casper.Blocks.DelayTree.terminalPrim, h]

theorem regularPlan_creations (s : Shape) :
    creations (regularPlan s) = (regularDrawing s true).blocks := by
  simp [creations, regularPlan, regularColumn, regularDrawing, transcribe,
    Casper.Blocks.DelayTree.drawing, List.flatMap_map, List.map_flatMap,
    List.map_map, Function.comp_def, regular_terminal_node, regular_terminal_prim,
    embedVertex]

/-- The source row index and its one-based name stay paired, in list order. -/
theorem regular_rows_zipIdx (N : ℕ) :
    ((List.range N).map (fun r => Nat.repr (r+1))).zipIdx 1 =
      (List.range N).map (fun r => (Nat.repr (r+1), r+1)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [List.getElem_zipIdx, Nat.add_comm]

theorem regular_column_edges (s : Shape) (c ci : ℕ) (hb : 0 < s.bfac) :
    ((regularColumn s.bfac c).rows.zipIdx 1).flatMap (fun ri =>
      (List.range (regularPlan s).groups).map (fun g =>
        (Node.reg (regularColumn s.bfac c).key ri.1,
          Node.reg (regularColumn s.bfac (c+1)).key ((regularPlan s).destination ci ri.2 (g+1))))) =
      (List.range (s.bfac^(c+1))).map (fun r =>
        (embedVertex (.reg c (r/s.bfac)), embedVertex (.reg (c+1) r))) := by
  simp only [regularColumn, regular_rows_zipIdx, regularPlan, List.flatMap_map,
    Nat.add_sub_cancel]
  have h := parent_group_map
    (fun parent child =>
      (Node.reg (Nat.repr (c+1)) (Nat.repr (parent+1)),
        Node.reg (Nat.repr (c+1+1)) (Nat.repr (child+1))))
    (s.bfac^c) s.bfac hb
  simpa [Nat.pow_succ, Nat.add_assoc, embedVertex] using h

/-- Every adjacent-column source phase agrees with child-row order, including
the original quotient-parent identity. `ci` is harmless because this profile's
resolved destination expression does not depend on the column argument. -/
theorem regular_branchEdges_from (s : Shape) (hb : 0 < s.bfac) (ci start count : ℕ) :
    branchEdges (regularPlan s) ci
      ((List.range' start (count+1)).map (regularColumn s.bfac)) =
      (List.range' start count).flatMap (fun c =>
        (List.range (s.bfac^(c+1))).map (fun r =>
          (embedVertex (.reg c (r/s.bfac)), embedVertex (.reg (c+1) r)))) := by
  induction count generalizing ci start with
  | zero => rfl
  | succ count ih =>
    change
      ((regularColumn s.bfac start).rows.zipIdx 1).flatMap (fun ri =>
        (List.range (regularPlan s).groups).map (fun g =>
          (Node.reg (regularColumn s.bfac start).key ri.1,
            Node.reg (regularColumn s.bfac (start+1)).key
              ((regularPlan s).destination ci ri.2 (g+1))))) ++
        branchEdges (regularPlan s) (ci+1)
          ((List.range' (start+1) (count+1)).map (regularColumn s.bfac)) =
      (List.range (s.bfac^(start+1))).map (fun r =>
        (embedVertex (.reg start (r/s.bfac)), embedVertex (.reg (start+1) r))) ++
        (List.range' (start+1) count).flatMap (fun c =>
          (List.range (s.bfac^(c+1))).map (fun r =>
            (embedVertex (.reg c (r/s.bfac)), embedVertex (.reg (c+1) r))))
    rw [regular_column_edges s start ci hb, ih (ci+1) (start+1)]

theorem regularPlan_branchEdges (s : Shape) (hb : 0 < s.bfac) :
    branchEdges (regularPlan s) 1 (regularPlan s).columns =
      (List.range s.columns).flatMap (fun c =>
        (List.range (s.bfac^(c+1))).map (fun r =>
          (embedVertex (.reg c (r/s.bfac)), embedVertex (.reg (c+1) r)))) := by
  simpa only [regularPlan, List.range_eq_range'] using regular_branchEdges_from s hb 1 0 s.columns

theorem tagRequests_wires (phase : SourcePhase) (es : List (Node × Node)) :
    (tagRequests phase es).map (fun q => (⟨q.src,1,q.dst,1⟩ : Wire Node)) =
      es.map (fun e => (⟨e.1,1,e.2,1⟩ : Wire Node)) := by
  have h := congrArg (List.map (fun e : Node × Node => (⟨e.1,1,e.2,1⟩ : Wire Node)))
    (List.zipIdx_map_fst 0 es)
  simpa only [tagRequests, List.map_map, Function.comp_def] using h

theorem regularPlan_requests_wires (s : Shape) (hb : 0 < s.bfac) :
    (requests (regularPlan s)).map (fun q => (⟨q.src,1,q.dst,1⟩ : Wire Node)) =
      (regularDrawing s true).wires := by
  simp only [requests, List.map_append, List.map_cons, List.map_nil, tagRequests_wires]
  rw [regularPlan_branchEdges s hb]
  simp [regularPlan, regularDrawing, transcribe, Casper.Blocks.DelayTree.drawing,
    List.range_succ_eq_map, List.map_flatMap, List.flatMap_map, List.map_map,
    Function.comp_def, Casper.Blocks.DelayTree.parent, embedVertex, regular_terminal_node]
  rfl

end Casper.Blocks.DelayTree.Resolved
