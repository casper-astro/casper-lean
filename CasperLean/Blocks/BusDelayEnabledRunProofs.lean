/- Actual generated enabled bus_delay runner, semantics and physical outputs. -/
import CasperLean.Blocks.BusDelayEnabledRunCore

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

private theorem fold_max_zero (n : ℕ) : (List.replicate n 0).foldl max 0=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ,List.foldl_cons,Nat.max_self] using ih

private theorem collect (ws : List ℕ) (L : ℕ) (m r : Bool) (T : ℕ) (st : RunState) :
    runCollect (busDelayEnabledDrawing ws L m r) T st =
      #[(st[bdeRunIndex ws m .dout]!.bind (·[0]?)).getD (bdeRunNone T)] ++
        if m then #[(st[bdeRunIndex ws m .misco]!.bind (·[0]?)).getD (bdeRunNone T)] else #[] := by
  cases m <;> simp [runCollect,bdeRun_blocks,bdeRunNodes,bdeRunPrim,debusPrim,bussifyPrim,
    bdeRunIndex,bdeRunNone,List.findIdx?_cons,Function.comp_def,fold_max_zero,Array.range_succ,Nat.add_comm]
  all_goals simp [← Nat.add_assoc,show Array.range 0=(#[] : Array ℕ) from rfl]
  all_goals simp [show 4+ws.length+1=ws.length+5 by omega,
    show 5+ws.length+2=ws.length+7 by omega,
    show 5+ws.length+3=ws.length+8 by omega]

/-- The actual parent executes both source splitters, every enabled lane delay,
and the actual packer, preserving all missing samples and changing input types. -/
theorem busDelayEnabledDrawing_run (ws : List ℕ) (L : ℕ) (m r : Bool)
    (ins : Array BdeStream) (T : ℕ) :
    (busDelayEnabledDrawing ws L m r).run ins T=bdeRunOutputs ws L m r ins T := by
  rw [run_eq_schedule,bdeRun_schedule,collect]
  cases m <;> simp [bdeRunOutputs,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    bdeRunTable_get ws L _ r ins T .dout (by simp [bdeRunNodes]),bdeRunStreams,
    bdeRunTable_get ws L true r ins T .misco (by simp [bdeRunNodes])]

theorem busDelayEnabled_sem (ws : List ℕ) (L : ℕ) (m r : Bool) (hL : 0<L)
    (fuel T : ℕ) (ins : Array BdeStream) :
    Netlist.sem fuel (busDelay (busDelayEnabledParams ws L m r)) ins T=bdeRunOutputs ws L m r ins T := by
  rw [busDelayEnabled_generate ws L m r hL]
  exact busDelayEnabledDrawing_run ws L m r ins T

theorem busDelayEnabledComplex_sem (ws : List ℕ) (L : ℕ) (m r : Bool) (hL : 0<L)
    (fuel T : ℕ) (ins : Array BdeStream) :
    Netlist.sem fuel (busDelay (busDelayEnabledComplexParams ws L m r)) ins T=
      bdeRunOutputs (ws.map (2*·)) L m r ins T := by
  rw [busDelayEnabledComplex_eq_real]
  exact busDelayEnabled_sem _ L m r hL fuel T ins

def bdeOutInputs (m : Bool) (inp : ℕ → ℕ → Option TV) (T : ℕ) : Array BdeStream :=
  (List.range (if m then 3 else 2)).toArray.map fun k =>
    (List.range (T+1)).toArray.map fun t => inp (k+1) t

private theorem input_ports (ws : List ℕ) (L : ℕ) (m r : Bool) :
    (busDelayEnabledDrawing ws L m r).blocks.filterMap (fun x => match x.2 with
      | .inport n => some n | _ => none) = [1,2] ++ (if m then [3] else []) := by
  cases m <;> simp [bdeRun_blocks,bdeRunNodes,bdeRunPrim,debusPrim,bussifyPrim]

theorem busDelayEnabledDrawing_out (ws : List ℕ) (L : ℕ) (m r : Bool)
    (inp : ℕ → ℕ → Option TV) (fuel port t : ℕ) :
    (busDelayEnabledDrawing ws L m r).out inp fuel port t =
      ((bdeRunOutputs ws L m r (bdeOutInputs m inp t) t)[port-1]?.bind (·[t]?)).getD none := by
  have h : (busDelayEnabledDrawing ws L m r).out inp fuel port t =
      (((busDelayEnabledDrawing ws L m r).run (bdeOutInputs m inp t) t)[port-1]?.bind (·[t]?)).getD none := by
    unfold Netlist.out
    apply congrArg (fun source => (((busDelayEnabledDrawing ws L m r).run source t)[port-1]?.bind
      (·[t]?)).getD none)
    change (List.range (((busDelayEnabledDrawing ws L m r).blocks.filterMap (fun x => match x.2 with
      | .inport k => some k | _ => none)).foldl max 0)).toArray.map
        (fun k => (List.range (t+1)).toArray.map (fun s => inp (k+1) s)) = _
    rw [input_ports]
    cases m <;> simp [bdeOutInputs]
  rw [h,busDelayEnabledDrawing_run]

theorem busDelayEnabled_out (ws : List ℕ) (L : ℕ) (m r : Bool) (hL : 0<L)
    (nl : Netlist BusDelayV) (hg : busDelay (busDelayEnabledParams ws L m r)=.ok nl)
    (inp : ℕ → ℕ → Option TV) (fuel port t : ℕ) :
    nl.out inp fuel port t=
      ((bdeRunOutputs ws L m r (bdeOutInputs m inp t) t)[port-1]?.bind (·[t]?)).getD none := by
  rw [busDelayEnabled_generate ws L m r hL] at hg
  cases Except.ok.inj hg
  exact busDelayEnabledDrawing_out ws L m r inp fuel port t

end Casper.Blocks
