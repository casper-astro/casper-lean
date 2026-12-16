/- A terminating characterization of the actual adder_tree while loop. -/
import CasperLean.Blocks.AdderTreeStageProofs
import CasperLean.Blocks.AdderTreeDepthLemmas

namespace Casper.Blocks
open Casper.HW

abbrev AdderTreeState :=
  List (AddV × Prim) × List (Wire AddV) × List AddV × ℕ × ℕ

/-- One actual stage transition, including block numbering and implementation metadata. -/
def adderTreeAdvance (lat : ℕ) (first beh : Bool) (hw : String) (s : AdderTreeState) : AdderTreeState :=
  let stage := s.2.2.2.2+1
  let r := adderStage lat (if stage = 1 then first else beh) hw s.2.2.1 s.2.2.2.1
  (s.1 ++ r.1,s.2.1 ++ r.2.1,r.2.2.1,r.2.2.2,stage)

theorem adderTreeAdvance_length (lat : ℕ) (first beh : Bool) (hw : String) (s : AdderTreeState) :
    (adderTreeAdvance lat first beh hw s).2.2.1.length = adderStageCount s.2.2.1.length := by
  simp only [adderTreeAdvance,adderStage_outputs_length]

/-- A well-founded characterization, proved below equal to the original `while`. -/
def adderTreeLoop (lat : ℕ) (first beh : Bool) (hw : String) (s : AdderTreeState) : AdderTreeState :=
  if _h : 1 < s.2.2.1.length then
    adderTreeLoop lat first beh hw (adderTreeAdvance lat first beh hw s)
  else s
termination_by s.2.2.1.length
decreasing_by
  rw [adderTreeAdvance_length]
  exact adderStageCount_lt _ _h

/-- The loop body is the original generator body, with its original branch. -/
def adderTreeLoopBody (lat : ℕ) (first beh : Bool) (hw : String)
    (_ : Unit) (s : AdderTreeState) : Except String (ForInStep AdderTreeState) :=
  pure (if 1 < s.2.2.1.length then .yield (adderTreeAdvance lat first beh hw s) else .done s)

/-- Exact equality to Lean's loop used by the generated `while`. No finite cutoff
or replacement runner is assumed; the proof unfolds the actual loop equation. -/
theorem adderTreeLoop_actual (lat : ℕ) (first beh : Bool) (hw : String) (s : AdderTreeState) :
    (forIn ({} : Lean.Loop) s (adderTreeLoopBody lat first beh hw)) =
      Except.ok (adderTreeLoop lat first beh hw s) := by
  change Lean.Loop.forIn {} s (adderTreeLoopBody lat first beh hw) = _
  rw [Lean.Loop.forIn_eq_of_monadTail]
  rw [adderTreeLoop]
  by_cases h : 1 < s.2.2.1.length
  · simp only [adderTreeLoopBody,h,↓reduceDIte,↓reduceIte,pure_bind]
    exact adderTreeLoop_actual lat first beh hw (adderTreeAdvance lat first beh hw s)
  · simp [adderTreeLoopBody,h]
    rfl
termination_by s.2.2.1.length
decreasing_by
  rw [adderTreeAdvance_length]
  exact adderStageCount_lt _ h

/-- Positive input counts terminate with exactly one operand, for every stage latency. -/
theorem adderTreeLoop_output_length (lat : ℕ) (first beh : Bool) (hw : String)
    (s : AdderTreeState) (hs : 0 < s.2.2.1.length) :
    (adderTreeLoop lat first beh hw s).2.2.1.length = 1 := by
  rw [adderTreeLoop]
  split_ifs with h
  · apply adderTreeLoop_output_length
    rw [adderTreeAdvance_length]
    exact adderStageCount_pos _ hs
  · omega
termination_by s.2.2.1.length
decreasing_by
  rw [adderTreeAdvance_length]
  exact adderStageCount_lt _ h

/-- Parameter family with positive natural input count and natural stage latency;
all implementation strings and first-stage behavioral settings remain arbitrary. -/
def adderTreeParams (N L : ℕ) (first : Bool) (impl : String) : AdderTreeP :=
  ⟨N,L,first,impl,false,false⟩

def adderTreeInitial (N L : ℕ) : AdderTreeState :=
  ([(.sync,.inport 1),(.syncDelay,.delay (ceilLog2 N*L) true),(.syncOut,.outport 1)] ++
    (List.range N).map (fun i => (.din (i+1),.inport (i+2))) ++ [(.dout,.outport 2)],
   [⟨.sync,1,.syncDelay,1⟩,⟨.syncDelay,1,.syncOut,1⟩],
   (List.range N).map (fun i => .din (i+1)),0,0)

private def atName : AddV → String
  | .sync => "sync" | .syncDelay => "sync_delay" | .syncOut => "sync_out"
  | .din i => s!"din{i}" | .dout => "dout" | .addr k => s!"addr{k}" | .dly k => s!"dly{k}"

/-- Raw drawing obtained by running the proved terminating version of the actual loop. -/
def adderTreeDrawing (N L : ℕ) (first : Bool) (impl : String) : Netlist AddV :=
  let s := adderTreeLoop L (if impl = "on" then true else first) (impl = "Behavioral")
    (if impl = "Behavioral" then "Fabric" else impl) (adderTreeInitial N L)
  ⟨s.1,s.2.1 ++ [⟨s.2.2.1[0]!,1,.dout,1⟩],atName⟩

/-- The actual generator succeeds for all positive counts, and is exactly the
loop drawing followed by its original cleanup pass. -/
theorem adderTree_generate_clean (N L : ℕ) (first : Bool) (impl : String) (hN : 0 < N) :
    adderTree (adderTreeParams N L first impl) = .ok (adderTreeDrawing N L first impl).clean := by
  have hlt : ¬ (N : ℤ) < 1 := by omega
  simp only [adderTree,adderTreeParams,Bool.false_eq_true,↓reduceIte,hlt,
    Int.toNat_natCast]
  by_cases hs : ceilLog2 N = 0
  · have hnone : N ≤ 1 := by
      by_contra h
      simp [ceilLog2,show ¬ N ≤ 1 from h] at hs
    have hn1 : N = 1 := by omega
    subst N
    simp [ceilLog2,adderTreeDrawing,adderTreeInitial,adderTreeLoop]
    rfl
  · simp only [hs,↓reduceIte]
    simp only [← apply_ite]
    change (do
      let s : AdderTreeState ← forIn ({} : Lean.Loop) (adderTreeInitial N L)
        (adderTreeLoopBody L (if impl = "on" then true else first) (impl = "Behavioral")
          (if impl = "Behavioral" then "Fabric" else impl))
      pure ({blocks := s.1,wires := s.2.1 ++ [(⟨s.2.2.1[0]!,1,.dout,1⟩ : Wire AddV)],name := atName} : Netlist AddV).clean : Except String (Netlist AddV)) = _
    rw [adderTreeLoop_actual]
    rfl

/-- The actual while loop executes exactly the advertised number of tree stages. -/
theorem adderTreeLoop_stage (lat : ℕ) (first beh : Bool) (hw : String) (s : AdderTreeState) :
    (adderTreeLoop lat first beh hw s).2.2.2.2 = s.2.2.2.2 + ceilLog2 s.2.2.1.length := by
  rw [adderTreeLoop]
  split_ifs with h
  · rw [adderTreeLoop_stage,adderTreeAdvance_length,ceilLog2_half _ h]
    simp [adderTreeAdvance,adderStageCount,Nat.add_assoc,Nat.add_comm]
  · simp [ceilLog2,show s.2.2.1.length ≤ 1 by omega]
termination_by s.2.2.1.length
decreasing_by
  rw [adderTreeAdvance_length]
  exact adderStageCount_lt _ h

/-- All previously drawn blocks remain in every subsequent actual loop state. -/
theorem adderTreeLoop_blocks (lat : ℕ) (first beh : Bool) (hw : String) (s : AdderTreeState) :
    ∃ extra, (adderTreeLoop lat first beh hw s).1 = s.1 ++ extra := by
  rw [adderTreeLoop]
  split_ifs with h
  · obtain ⟨extra,he⟩ := adderTreeLoop_blocks lat first beh hw (adderTreeAdvance lat first beh hw s)
    rw [he]
    exact ⟨_,List.append_assoc _ _ _⟩
  · exact ⟨[],by simp⟩
termination_by s.2.2.1.length
decreasing_by
  rw [adderTreeAdvance_length]
  exact adderStageCount_lt _ h

/-- All previously drawn wires remain in every subsequent actual loop state. -/
theorem adderTreeLoop_wires (lat : ℕ) (first beh : Bool) (hw : String) (s : AdderTreeState) :
    ∃ extra, (adderTreeLoop lat first beh hw s).2.1 = s.2.1 ++ extra := by
  rw [adderTreeLoop]
  split_ifs with h
  · obtain ⟨extra,he⟩ := adderTreeLoop_wires lat first beh hw (adderTreeAdvance lat first beh hw s)
    rw [he]
    exact ⟨_,List.append_assoc _ _ _⟩
  · exact ⟨[],by simp⟩
termination_by s.2.2.1.length
decreasing_by
  rw [adderTreeAdvance_length]
  exact adderStageCount_lt _ h

end Casper.Blocks
