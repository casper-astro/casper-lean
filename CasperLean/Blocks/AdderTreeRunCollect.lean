/- Exact physical output collection for the unchanged adder-tree drawing. -/
import CasperLean.Blocks.AdderTreeRunStreams

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def atrOutNum (p : Prim) : ℕ := match p with
  | .outport k => k
  | .tap b _ _ nin _ => b+nin-1
  | _ => 0

private theorem atrFoldZero (n z : ℕ) : (List.replicate n 0).foldl max z=z := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ] using ih

private theorem atrStage_nums (L : ℕ) (beh : Bool) (hw : String) (prev : List AddV) (cnt : ℕ) :
    ((adderStage L beh hw prev cnt).1.map (fun x=>atrOutNum x.2))=
      List.replicate (adderStageCount prev.length) 0 := by
  simp only [adderStage_eq,List.map_map]
  have hh : (fun q=>atrOutNum (adderStageBlock L beh hw prev cnt q).2)=(fun _=>0) := by
    funext q
    simp only [adderStageBlock]
    split <;> rfl
  simp only [Function.comp_def,hh,List.map_const',List.length_range]

private theorem atrLoop_nums (L : ℕ) (first beh : Bool) (hw : String) (s : AdderTreeState) :
    ((adderTreeLoop L first beh hw s).1.map (fun x=>atrOutNum x.2)).foldl max 0=
      (s.1.map (fun x=>atrOutNum x.2)).foldl max 0 := by
  rw [adderTreeLoop]
  split_ifs with h
  · rw [atrLoop_nums]
    simp only [adderTreeAdvance,List.map_append,List.foldl_append,atrStage_nums,atrFoldZero]
  · rfl
termination_by s.2.2.1.length
decreasing_by rw [adderTreeAdvance_length]; exact adderStageCount_lt _ h

theorem adderTreeRun_output_count (N L : ℕ) (first : Bool) (impl : String) :
    (((adderTreeDrawing N L first impl).blocks.map (fun x=>atrOutNum x.2)).foldl max 0)=2 := by
  change ((adderTreeLoop L _ _ _ (adderTreeInitial N L)).1.map _).foldl max 0=2
  rw [atrLoop_nums]
  simp [adderTreeInitial,atrOutNum,List.map_append,List.foldl_append,
    List.map_map,Function.comp_def,atrFoldZero]

private def atrIsOut (k : ℕ) (p : Prim) : Bool := match p with
  | .outport m => m=k
  | _ => false

theorem adderTreeRun_output_find (N L : ℕ) (first : Bool) (impl : String) :
    ((adderTreeDrawing N L first impl).blocks.toArray.map Prod.snd).findIdx? (atrIsOut 1)=some 2 ∧
    ((adderTreeDrawing N L first impl).blocks.toArray.map Prod.snd).findIdx? (atrIsOut 2)=some (N+3) := by
  obtain ⟨extra,he⟩ := adderTreeLoop_blocks L (if impl="on" then true else first)
    (impl="Behavioral") (if impl="Behavioral" then "Fabric" else impl) (adderTreeInitial N L)
  change ((adderTreeLoop L _ _ _ (adderTreeInitial N L)).1.toArray.map Prod.snd).findIdx? _=_ ∧
    ((adderTreeLoop L _ _ _ (adderTreeInitial N L)).1.toArray.map Prod.snd).findIdx? _=_
  rw [he]
  have hz : (List.range N).findIdx? (fun _=>false)=none := by simp [List.findIdx?_eq_none_iff]
  simp [List.map_toArray,List.findIdx?_append,List.findIdx?_cons,adderTreeInitial,
    atrIsOut,List.map_append,List.map_map,Function.comp_def,List.findIdx?_map,
    hz,Nat.add_assoc]

theorem adderTreeRun_collect (N L : ℕ) (first : Bool) (impl : String)
    (T : ℕ) (st : RunState) :
    runCollect (adderTreeDrawing N L first impl) T st=
      #[((st[2]!).bind (·[0]?)).getD (Array.replicate (T+1) none),
        ((st[N+3]!).bind (·[0]?)).getD (Array.replicate (T+1) none)] := by
  have hc := adderTreeRun_output_count N L first impl
  obtain ⟨hf1,hf2⟩ := adderTreeRun_output_find N L first impl
  unfold runCollect
  change ((List.range _).toArray.map _) = _
  have hc' : ((((adderTreeDrawing N L first impl).blocks.toArray.map Prod.snd).toList.map atrOutNum).foldl max 0)=2 := by
    simpa only [Array.toList_map,List.toList_toArray,List.map_map,Function.comp_def] using hc
  change ((List.range ((((adderTreeDrawing N L first impl).blocks.toArray.map Prod.snd).toList.map atrOutNum).foldl max 0)).toArray.map _) = _
  rw [hc']
  rw [List.map_toArray]
  simp only [show List.range 2=[0,1] from rfl,List.map_cons,List.map_nil]

  change #[
    (match ((adderTreeDrawing N L first impl).blocks.toArray.map Prod.snd).findIdx? (atrIsOut 1) with
      | some i => ((st[i]!).bind (·[0]?)).getD (Array.replicate (T+1) none)
      | none => _),
    (match ((adderTreeDrawing N L first impl).blocks.toArray.map Prod.snd).findIdx? (atrIsOut 2) with
      | some i => ((st[i]!).bind (·[0]?)).getD (Array.replicate (T+1) none)
      | none => _)] = _
  rw [hf1,hf2]

end Casper.Blocks
