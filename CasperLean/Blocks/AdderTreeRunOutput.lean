/- Generated actual runner and physical streams for arbitrary adder-tree size. -/
import CasperLean.Blocks.AdderTreeRunProofs
import CasperLean.Blocks.AdderTreeRunCollect
import CasperLean.Blocks.AdderTreeRunNodeLaws

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

private theorem atr_output_nodes (N L : ℕ) (first : Bool) (impl : String) :
    (adderTreeDrawing N L first impl).blocks.toArray.findIdx? (·.1=.syncOut)=some 2 ∧
    (adderTreeDrawing N L first impl).blocks.toArray.findIdx? (·.1=.dout)=some (N+3) := by
  obtain ⟨extra,he⟩ := adderTreeLoop_blocks L (if impl="on" then true else first)
    (impl="Behavioral") (if impl="Behavioral" then "Fabric" else impl) (adderTreeInitial N L)
  change ((adderTreeLoop L _ _ _ (adderTreeInitial N L)).1.toArray).findIdx? _=_ ∧
    ((adderTreeLoop L _ _ _ (adderTreeInitial N L)).1.toArray).findIdx? _=_
  rw [he]
  have hz : (List.range N).findIdx? (fun _=>false)=none := by simp [List.findIdx?_eq_none_iff]
  simp [List.findIdx?_append,List.findIdx?_cons,adderTreeInitial,List.findIdx?_map,Function.comp_def,hz,Nat.add_assoc]

/-- Complete actual optional output arrays, including changing input types and
current-sample gates at every registered arithmetic or odd-tail delay node. -/
theorem adderTreeDrawing_run (N L : ℕ) (first : Bool) (impl : String) (hN : 0<N)
    (ins : Array ATRStream) (T : ℕ) :
    (adderTreeDrawing N L first impl).run ins T=
      #[adderTreeRunNodeStream N L first impl ins T .syncOut,
        adderTreeRunNodeStream N L first impl ins T .dout] := by
  rw [run_eq_schedule,adderTreeRun_schedule N L first impl hN ins T,adderTreeRun_collect]
  obtain ⟨hf1,hf2⟩ := atr_output_nodes N L first impl
  have hi1 : 2 < (adderTreeDrawing N L first impl).blocks.length := by
    exact (atr_find_index _ (adderTreeDrawing_ids_nodup N L first impl) .syncOut 2 hf1).1
  have hi2 : N+3 < (adderTreeDrawing N L first impl).blocks.length := by
    exact (atr_find_index _ (adderTreeDrawing_ids_nodup N L first impl) .dout (N+3) hf2).1
  simp [adderTreeRunNodeStream,adderTreeRunNode,adderTreeRunNodeIndex,hf1,hf2,
    atrTable,hi1,hi2]

/-- The source generator, original cleanup and optimized runner are connected
for every positive input count, every latency and both implementation flags. -/
theorem adderTree_run (N L : ℕ) (first : Bool) (impl : String) (hN : 0<N)
    (nl : Netlist AddV) (hg : adderTree (adderTreeParams N L first impl)=.ok nl)
    (ins : Array ATRStream) (T : ℕ) :
    nl.run ins T=#[adderTreeRunNodeStream N L first impl ins T .syncOut,
      adderTreeRunNodeStream N L first impl ins T .dout] := by
  rw [adderTree_generate N L first impl hN] at hg
  cases Except.ok.inj hg
  exact adderTreeDrawing_run N L first impl hN ins T

/-- Actual generated library semantics, with no evaluator/runner equivalence
premise and no replacement child implementation. -/
theorem adderTree_sem (N L : ℕ) (first : Bool) (impl : String) (hN : 0<N)
    (fuel : ℕ) (ins : Array ATRStream) (T : ℕ) :
    Netlist.sem fuel (adderTree (adderTreeParams N L first impl)) ins T=
      #[adderTreeRunNodeStream N L first impl ins T .syncOut,
        adderTreeRunNodeStream N L first impl ins T .dout] := by
  rw [adderTree_generate N L first impl hN]
  exact adderTreeDrawing_run N L first impl hN ins T

end Casper.Blocks
