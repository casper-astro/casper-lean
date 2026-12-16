/- Exact finite-stage structure of the actual adder_tree generator. -/
import CasperLean.Blocks.AdderTree
import CasperLean.Core.ArithmeticProofs
import CasperLean.Core.RegisteredCombLemmas
import Init.Internal.Order.While

namespace Casper.Blocks
open Casper.HW

/-- The number of operands remaining after pairing a stage, retaining an odd tail. -/
def adderStageCount (n : ℕ) : ℕ := n/2+n%2

def adderStageId (prev : List AddV) (cnt q : ℕ) : AddV :=
  if q < prev.length/2 then .addr (cnt+q+1) else .dly (cnt+q+1)

def adderStageBlock (lat : ℕ) (beh : Bool) (hw : String) (prev : List AddV)
    (cnt q : ℕ) : AddV × Prim :=
  (adderStageId prev cnt q,
    if q < prev.length/2 then .addTree lat beh hw else .delay lat true)

def adderStageWires (prev : List AddV) (cnt q : ℕ) : List (Wire AddV) :=
  if q < prev.length/2 then
    [⟨prev[2*q]!,1,.addr (cnt+q+1),1⟩,⟨prev[2*q+1]!,1,.addr (cnt+q+1),2⟩]
  else [⟨prev[2*q]!,1,.dly (cnt+q+1),1⟩]

private def atStageStep (lat : ℕ) (beh : Bool) (hw : String) (prev : List AddV)
    (q : ℕ) (s : List (AddV × Prim) × List (Wire AddV) × List AddV × ℕ) :=
  let c := s.2.2.2+1
  if q < prev.length/2 then
    (s.1 ++ [(.addr c,.addTree lat beh hw)],
      s.2.1 ++ [⟨prev[2*q]!,1,.addr c,1⟩,⟨prev[2*q+1]!,1,.addr c,2⟩],
      s.2.2.1 ++ [.addr c],c)
  else
    (s.1 ++ [(.dly c,.delay lat true)],
      s.2.1 ++ [⟨prev[2*q]!,1,.dly c,1⟩],s.2.2.1 ++ [.dly c],c)

private theorem atStage_fold (lat : ℕ) (beh : Bool) (hw : String) (prev : List AddV)
    (cnt n : ℕ) (bs : List (AddV × Prim)) (ws : List (Wire AddV)) (os : List AddV) :
    (List.range n).foldl (fun s q => atStageStep lat beh hw prev q s) (bs,ws,os,cnt) =
      (bs ++ (List.range n).map (adderStageBlock lat beh hw prev cnt),
       ws ++ (List.range n).flatMap (adderStageWires prev cnt),
       os ++ (List.range n).map (adderStageId prev cnt),cnt+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,ih,
      List.map_append,List.map_cons,List.map_nil,List.flatMap_append,List.flatMap_cons,List.flatMap_nil]
    by_cases h : n < prev.length/2 <;>
      simp [atStageStep,adderStageBlock,adderStageId,adderStageWires,h,List.append_assoc,Nat.add_assoc]

/-- Exact blocks, wires, outputs, and counter of the actual finite `for` loop. -/
theorem adderStage_eq (lat : ℕ) (beh : Bool) (hw : String) (prev : List AddV) (cnt : ℕ) :
    adderStage lat beh hw prev cnt =
      ((List.range (adderStageCount prev.length)).map (adderStageBlock lat beh hw prev cnt),
       (List.range (adderStageCount prev.length)).flatMap (adderStageWires prev cnt),
       (List.range (adderStageCount prev.length)).map (adderStageId prev cnt),
       cnt+adderStageCount prev.length) := by
  simp only [adderStage,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size]
  simp only [Nat.add_sub_cancel,Nat.div_one,List.range'_eq_map_range,List.forIn_map]
  have harith (q : ℕ) : 2*(1+q)-2 = 2*q ∧ 2*(1+q)-1 = 2*q+1 := by omega
  have hcond (q : ℕ) : 1+q ≤ prev.length/2 ↔ q < prev.length/2 := by omega
  simp only [harith,hcond,← apply_ite]
  change (Id.run (forIn (List.range (adderStageCount prev.length)) ([],[],[],cnt)
    (fun q s => pure (.yield (atStageStep lat beh hw prev q s))))) = _
  rw [List.forIn_pure_yield_eq_foldl]
  simpa using atStage_fold lat beh hw prev cnt (adderStageCount prev.length) [] [] []

/-- Every stage strictly decreases a nontrivial operand list. -/
theorem adderStageCount_lt (n : ℕ) (hn : 1 < n) : adderStageCount n < n := by
  simp only [adderStageCount]
  omega

theorem adderStageCount_pos (n : ℕ) (hn : 0 < n) : 0 < adderStageCount n := by
  simp only [adderStageCount]
  omega

/-- This shrinking law applies to the output of the actual stage implementation. -/
theorem adderStage_outputs_length (lat : ℕ) (beh : Bool) (hw : String)
    (prev : List AddV) (cnt : ℕ) :
    (adderStage lat beh hw prev cnt).2.2.1.length = adderStageCount prev.length := by
  rw [adderStage_eq]
  simp

end Casper.Blocks
