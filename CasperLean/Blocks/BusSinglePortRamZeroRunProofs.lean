/- Actual generated runner and physical output API of the zero-initialized RAM bank graph. -/
import CasperLean.Blocks.BusSinglePortRamZeroRunCore
import CasperLean.Blocks.BusSinglePortRamZeroGenerator

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

private theorem bsz_fold_max_zero (n : ℕ) : (List.replicate n 0).foldl max 0=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ,List.foldl_cons,Nat.max_self] using ih

set_option maxHeartbeats 800000 in
private theorem bsz_collect (p : BusSinglePortRamZeroP) (word T : ℕ) (st : RunState) :
    runCollect (busSpramZeroRaw p word) T st =
      #[(st[busSpramZeroIndex p word .dout]!.bind (·[0]?)).getD (busSpramZeroNone T)] ++
      (if p.async then
        #[(st[busSpramZeroIndex p word .dvalid]!.bind (·[0]?)).getD (busSpramZeroNone T)] else #[]) ++
      (if p.misc then
        #[(st[busSpramZeroIndex p word .misco]!.bind (·[0]?)).getD (busSpramZeroNone T)] else #[]) := by
  cases ha : p.async <;> cases hm : p.misc <;>
    simp [runCollect,busSpramZeroRaw,busSpramZeroNodes,busSpramZeroPrim,
      busSpramZeroRep,busSpramZeroEqual,busSpramZeroDataExpand,busSpramZeroRam,bussifyPrim,
      busSpramZeroIndex,busSpramZeroNone,ha,hm,List.findIdx?_cons,Function.comp_def,
      bsz_fold_max_zero,Array.range_succ,Nat.add_comm]
  all_goals simp [← Nat.add_assoc,show Array.range 0=(#[] : Array ℕ) from rfl]

/-- Every raw input trace is evaluated by the original nested replication, split,
individual memory banks, and final packing runners. -/
theorem busSpramZeroRaw_run (p : BusSinglePortRamZeroP) (word : ℕ)
    (ins : Array BszStream) (T : ℕ) :
    (busSpramZeroRaw p word).run ins T=busSpramZeroOutputs p word ins T := by
  rw [run_eq_schedule,busSpramZero_schedule,bsz_collect]
  have hout : BSR.dout∈busSpramZeroNodes p word := by simp [busSpramZeroNodes]
  have hv : p.async=true → BSR.dvalid∈busSpramZeroNodes p word := by
    intro ha; simp [busSpramZeroNodes,ha]
  have hm : p.misc=true → BSR.misco∈busSpramZeroNodes p word := by
    intro hm; simp [busSpramZeroNodes,hm]
  have hvg (ha : p.async=true) := busSpramZeroTable_get p word ins T .dvalid (hv ha)
  have hmg (hm' : p.misc=true) := busSpramZeroTable_get p word ins T .misco (hm hm')
  cases ha : p.async <;> cases hmis : p.misc <;>
    simp [busSpramZeroOutputs,ha,hmis,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
      busSpramZeroTable_get p word ins T .dout hout,
      hvg,hmg,busSpramZeroStreams]

/-- Successful generated netlist semantics, with all optional samples preserved. -/
theorem busSinglePortRamZero_sem (p : BusSinglePortRamZeroP) (h : BusSpramZeroValid p)
    (word : ℕ) (hw : busSpramWordSize? p.depth (busSpramZeroBits p) p.optimization=some word)
    (fuel T : ℕ) (ins : Array BszStream) :
    Netlist.sem fuel (busSinglePortRamZero p) ins T=busSpramZeroOutputs p word ins T := by
  rw [busSinglePortRamZero_generate p h word hw]
  exact busSpramZeroRaw_run p word ins T

def busSpramZeroOutInputs (p : BusSinglePortRamZeroP) (inp : ℕ → ℕ → Option TV) (T : ℕ) :
    Array BszStream :=
  (List.range (3+(if p.async then 1 else 0)+(if p.misc then 1 else 0))).toArray.map fun k =>
    (List.range (T+1)).toArray.map fun t => inp (k+1) t

private theorem bsz_input_ports (p : BusSinglePortRamZeroP) (word : ℕ) :
    (busSpramZeroRaw p word).blocks.filterMap (fun x => match x.2 with
      | .inport n => some n | _ => none) =
      [1,2,3] ++ (if p.async then [4] else []) ++
      (if p.misc then [if p.async then 5 else 4] else []) := by
  cases ha : p.async <;> cases hm : p.misc <;>
    simp [busSpramZeroRaw,busSpramZeroNodes,busSpramZeroPrim,
      busSpramZeroRep,busSpramZeroEqual,busSpramZeroDataExpand,busSpramZeroRam,bussifyPrim,ha,hm]

/-- Physical source port numbers, without an assumed reference-evaluator correspondence. -/
theorem busSpramZeroRaw_out (p : BusSinglePortRamZeroP) (word : ℕ)
    (inp : ℕ → ℕ → Option TV) (fuel port t : ℕ) :
    (busSpramZeroRaw p word).out inp fuel port t =
      ((busSpramZeroOutputs p word (busSpramZeroOutInputs p inp t) t)[port-1]?.bind
        (·[t]?)).getD none := by
  have h : (busSpramZeroRaw p word).out inp fuel port t =
      (((busSpramZeroRaw p word).run (busSpramZeroOutInputs p inp t) t)[port-1]?.bind
        (·[t]?)).getD none := by
    unfold Netlist.out
    apply congrArg (fun source => (((busSpramZeroRaw p word).run source t)[port-1]?.bind
      (·[t]?)).getD none)
    change (List.range (((busSpramZeroRaw p word).blocks.filterMap (fun x => match x.2 with
      | .inport k => some k | _ => none)).foldl max 0)).toArray.map
        (fun k => (List.range (t+1)).toArray.map (fun s => inp (k+1) s)) = _
    rw [bsz_input_ports]
    cases ha : p.async <;> cases hm : p.misc <;> simp [busSpramZeroOutInputs,ha,hm]
  rw [h,busSpramZeroRaw_run]

theorem busSinglePortRamZero_out (p : BusSinglePortRamZeroP) (h : BusSpramZeroValid p)
    (word : ℕ) (hw : busSpramWordSize? p.depth (busSpramZeroBits p) p.optimization=some word)
    (nl : Netlist BSR) (hgen : busSinglePortRamZero p=.ok nl)
    (inp : ℕ → ℕ → Option TV) (fuel port t : ℕ) :
    nl.out inp fuel port t =
      ((busSpramZeroOutputs p word (busSpramZeroOutInputs p inp t) t)[port-1]?.bind
        (·[t]?)).getD none := by
  rw [busSinglePortRamZero_generate p h word hw] at hgen
  cases Except.ok.inj hgen
  exact busSpramZeroRaw_out p word inp fuel port t

end Casper.Blocks
