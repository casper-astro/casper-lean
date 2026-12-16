/- Actual runner and physical output API of the initialized bank graph. -/
import CasperLean.Blocks.BusSinglePortRamInitRunCore

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

private theorem bsz_fold_max_zero (n : ℕ) : (List.replicate n 0).foldl max 0=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ,List.foldl_cons,Nat.max_self] using ih

private theorem find_false {α : Type} (xs : List α) : xs.findIdx? (fun _ => false)=none := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.findIdx?_cons,ih]

set_option maxHeartbeats 800000 in
private theorem bsz_collect (p : BusSinglePortRamZeroP) (word : ℕ) (init : ℕ → Ty → List ℕ) (T : ℕ) (st : RunState) :
    runCollect (busSpramInitRaw p word init) T st =
      #[(st[busSpramZeroIndex p word .dout]!.bind (·[0]?)).getD (busSpramZeroNone T)] ++
      (if p.async then
        #[(st[busSpramZeroIndex p word .dvalid]!.bind (·[0]?)).getD (busSpramZeroNone T)] else #[]) ++
      (if p.misc then
        #[(st[busSpramZeroIndex p word .misco]!.bind (·[0]?)).getD (busSpramZeroNone T)] else #[]) := by
  cases ha : p.async <;> cases hm : p.misc <;>
    simp [runCollect,busSpramInitRaw,busSpramZeroNodes,busSpramZeroPrim,
      busSpramZeroRep,busSpramZeroEqual,busSpramZeroDataExpand,busSpramZeroRam,bussifyPrim,busSpramInitPrim,busSpramInitRam,
      busSpramZeroIndex,busSpramZeroNone,ha,hm,List.findIdx?_cons,Function.comp_def,
      bsz_fold_max_zero,Array.range_succ,Nat.add_comm]
  all_goals simp [find_false,← Nat.add_assoc,show Array.range 0=(#[] : Array ℕ) from rfl]

/-- Every raw input trace is evaluated by the original nested replication, split,
individual memory banks, and final packing runners. -/
theorem busSpramInitRaw_run (p : BusSinglePortRamZeroP) (word : ℕ) (init : ℕ → Ty → List ℕ)
    (ins : Array BszStream) (T : ℕ) :
    (busSpramInitRaw p word init).run ins T=busSpramInitOutputs p word init ins T := by
  rw [run_eq_schedule,busSpramInit_schedule,bsz_collect]
  have hout : BSR.dout∈busSpramZeroNodes p word := by simp [busSpramZeroNodes]
  have hv : p.async=true → BSR.dvalid∈busSpramZeroNodes p word := by
    intro ha; simp [busSpramZeroNodes,ha]
  have hm : p.misc=true → BSR.misco∈busSpramZeroNodes p word := by
    intro hm; simp [busSpramZeroNodes,hm]
  have hvg (ha : p.async=true) := busSpramInitTable_get p word init ins T .dvalid (hv ha)
  have hmg (hm' : p.misc=true) := busSpramInitTable_get p word init ins T .misco (hm hm')
  cases ha : p.async <;> cases hmis : p.misc <;>
    simp [busSpramInitOutputs,ha,hmis,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
      busSpramInitTable_get p word init ins T .dout hout,
      hvg,hmg,busSpramInitStreams,busSpramZeroStreams]


end Casper.Blocks
