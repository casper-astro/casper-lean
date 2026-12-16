/- Enclosing packed full-cycle cosin runner with original children and ROM constants. -/
import CasperLean.Blocks.CosinRunPackedCore

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

private theorem csp_collect (p : CosinP) (T : ℕ) (st : RunState) :
    runCollect (cosinRunPackedRaw p) T st =
      #[(st[17]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
        (st[18]!.bind (·[0]?)).getD (Array.replicate (T+1) none)] ++
        if p.misc then #[(st[19]!.bind (·[0]?)).getD (Array.replicate (T+1) none)] else #[] := by
  cases hm : p.misc <;> simp [runCollect,cosinRunPackedRaw,cosinRunPackedNodes,
    cosinRunPackedPrims,cosinRunPackedInvert,hm,List.findIdx?_cons,List.range_succ]

/-- Actual parent scheduling, preserving missing samples, type changes, original child
semantics, and every generated Float ROM word. -/
theorem cosinRunPackedRaw_run (p : CosinP) (ins : Array (Array (Option TV))) (T : ℕ) :
    (cosinRunPackedRaw p).run ins T=cosinRunPackedStreams p ins T := by
  rw [run_eq_schedule,cosinRunPackedSchedule,csp_collect]
  cases hm : p.misc <;> simp [cosinRunPackedTable,cosinRunPackedNodes,cosinRunPackedValue,
    cosinRunPackedStreams,hm]

/-- The actual source initializer, for both block and distributed ROM and both misc settings. -/
theorem cosinRunPacked_sem (p : CosinP) (h : CosinRunPackedDirect p) (ht : 3≤p.tableBits)
    (hb : p.bram="BRAM" ∨ p.bram="distributed RAM")
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (cosin p) ins T=cosinRunPackedStreams p ins T := by
  rw [cosinRunPacked_eq p h ht hb]
  exact cosinRunPackedRaw_run p ins T

def cosinRunPackedOutInputs (p : CosinP) (inp : ℕ → ℕ → Option TV) (T : ℕ) :
    Array (Array (Option TV)) :=
  (List.range (if p.misc then 2 else 1)).toArray.map fun k =>
    (List.range (T+1)).toArray.map fun t => inp (k+1) t

private theorem csp_input_ports (p : CosinP) :
    (cosinRunPackedRaw p).blocks.filterMap (fun x => match x.2 with
      | .inport n => some n | _ => none) = [1] ++ if p.misc then [2] else [] := by
  cases hm : p.misc <;> simp [cosinRunPackedRaw,cosinRunPackedNodes,cosinRunPackedPrims,
    cosinRunPackedInvert,hm]

/-- Exact physical output sampling of the actual packed drawing. -/
theorem cosinRunPackedRaw_out (p : CosinP) (inp : ℕ → ℕ → Option TV) (fuel q t : ℕ) :
    (cosinRunPackedRaw p).out inp fuel q t =
      ((cosinRunPackedStreams p (cosinRunPackedOutInputs p inp t) t)[q-1]?.bind (·[t]?)).getD none := by
  have h : (cosinRunPackedRaw p).out inp fuel q t =
      (((cosinRunPackedRaw p).run (cosinRunPackedOutInputs p inp t) t)[q-1]?.bind (·[t]?)).getD none := by
    unfold Netlist.out
    apply congrArg (fun source => (((cosinRunPackedRaw p).run source t)[q-1]?.bind (·[t]?)).getD none)
    change (List.range (((cosinRunPackedRaw p).blocks.filterMap (fun x => match x.2 with
      | .inport k => some k | _ => none)).foldl max 0)).toArray.map
        (fun k => (List.range (t+1)).toArray.map (fun s => inp (k+1) s)) = _
    rw [csp_input_ports]
    cases hm : p.misc <;> simp [cosinRunPackedOutInputs,hm]
  rw [h,cosinRunPackedRaw_run]

end Casper.Blocks
