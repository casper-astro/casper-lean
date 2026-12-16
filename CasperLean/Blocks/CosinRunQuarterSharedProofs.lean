/- Enclosing shared quarter-cycle cosin runner with original children and RAM initialization. -/
import CasperLean.Blocks.CosinRunQuarterSharedCore

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

private theorem csqs_collect (p : CosinP) (dist : Bool) (T : ℕ) (st : RunState) :
    runCollect (cosinRunQuarterSharedRaw p dist) T st =
      #[(st[17+(if dist then 0 else 2)]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
        (st[18+(if dist then 0 else 2)]!.bind (·[0]?)).getD (Array.replicate (T+1) none)] ++
        if p.misc then #[(st[19+(if dist then 0 else 2)]!.bind (·[0]?)).getD (Array.replicate (T+1) none)] else #[] := by
  cases dist <;> cases hm : p.misc <;> simp [runCollect,cosinRunQuarterSharedRaw,cosinRunQuarterSharedNodes,
    cosinRunQuarterSharedPrims,cosinRunPackedInvert,Prim.dualPortRam,hm,List.findIdx?_cons,List.range_succ]

/-- Actual parent scheduling, preserving missing samples, type changes, original child
semantics, and every generated Float ROM word. -/
theorem cosinRunQuarterSharedRaw_run (p : CosinP) (dist : Bool) (ins : Array (Array (Option TV))) (T : ℕ) :
    (cosinRunQuarterSharedRaw p dist).run ins T=cosinRunQuarterSharedStreams p dist ins T := by
  rw [run_eq_schedule,cosinRunQuarterSharedSchedule,csqs_collect]
  cases dist <;> cases hm : p.misc <;> simp [cosinRunQuarterSharedTable,cosinRunQuarterSharedNodes,cosinRunQuarterSharedValue,
    cosinRunQuarterSharedStreams,hm]

/-- The actual source initializer, for both block and distributed ROM and both misc settings. -/
theorem cosinRunQuarterShared_sem (p : CosinP) (dist : Bool) (h : CosinRunQuarterShared p) (ht : 2≤p.tableBits)
    (hb : p.bram=if dist then "distributed RAM" else "BRAM")
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (cosin p) ins T=cosinRunQuarterSharedStreams p dist ins T := by
  rw [cosinRunQuarterShared_eq p dist h ht hb]
  exact cosinRunQuarterSharedRaw_run p dist ins T

def cosinRunQuarterSharedOutInputs (p : CosinP) (inp : ℕ → ℕ → Option TV) (T : ℕ) :
    Array (Array (Option TV)) :=
  (List.range (if p.misc then 2 else 1)).toArray.map fun k =>
    (List.range (T+1)).toArray.map fun t => inp (k+1) t

private theorem csqs_input_ports (p : CosinP) (dist : Bool) :
    (cosinRunQuarterSharedRaw p dist).blocks.filterMap (fun x => match x.2 with
      | .inport n => some n | _ => none) = [1] ++ if p.misc then [2] else [] := by
  cases dist <;> cases hm : p.misc <;> simp [cosinRunQuarterSharedRaw,cosinRunQuarterSharedNodes,cosinRunQuarterSharedPrims,
    cosinRunPackedInvert,Prim.dualPortRam,hm]

/-- Exact physical output sampling of the actual shared drawing. -/
theorem cosinRunQuarterSharedRaw_out (p : CosinP) (dist : Bool) (inp : ℕ → ℕ → Option TV) (fuel q t : ℕ) :
    (cosinRunQuarterSharedRaw p dist).out inp fuel q t =
      ((cosinRunQuarterSharedStreams p dist (cosinRunQuarterSharedOutInputs p inp t) t)[q-1]?.bind (·[t]?)).getD none := by
  have h : (cosinRunQuarterSharedRaw p dist).out inp fuel q t =
      (((cosinRunQuarterSharedRaw p dist).run (cosinRunQuarterSharedOutInputs p inp t) t)[q-1]?.bind (·[t]?)).getD none := by
    unfold Netlist.out
    apply congrArg (fun source => (((cosinRunQuarterSharedRaw p dist).run source t)[q-1]?.bind (·[t]?)).getD none)
    change (List.range (((cosinRunQuarterSharedRaw p dist).blocks.filterMap (fun x => match x.2 with
      | .inport k => some k | _ => none)).foldl max 0)).toArray.map
        (fun k => (List.range (t+1)).toArray.map (fun s => inp (k+1) s)) = _
    rw [csqs_input_ports]
    cases dist <;> cases hm : p.misc <;> simp [cosinRunQuarterSharedOutInputs,hm]
  rw [h,cosinRunQuarterSharedRaw_run]

end Casper.Blocks
