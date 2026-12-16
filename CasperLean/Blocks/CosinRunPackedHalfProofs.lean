/- Enclosing packed half-cycle cosin runner with original children and ROM constants. -/
import CasperLean.Blocks.CosinRunPackedHalfCore

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

private theorem csph_collect (p : CosinP) (T : ℕ) (st : RunState) :
    runCollect (cosinRunPackedHalfRaw p) T st =
      #[(st[17]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
        (st[18]!.bind (·[0]?)).getD (Array.replicate (T+1) none)] ++
        if p.misc then #[(st[19]!.bind (·[0]?)).getD (Array.replicate (T+1) none)] else #[] := by
  cases hm : p.misc <;> simp [runCollect,cosinRunPackedHalfRaw,cosinRunPackedHalfNodes,
    cosinRunPackedHalfPrims,cosinRunPackedHalfInvert,hm,List.findIdx?_cons,List.range_succ]

/-- Actual parent scheduling, preserving missing samples, type changes, original child
semantics, and every generated Float ROM word. -/
theorem cosinRunPackedHalfRaw_run (p : CosinP) (ins : Array (Array (Option TV))) (T : ℕ) :
    (cosinRunPackedHalfRaw p).run ins T=cosinRunPackedHalfStreams p ins T := by
  rw [run_eq_schedule,cosinRunPackedHalfSchedule,csph_collect]
  cases hm : p.misc <;> simp [cosinRunPackedHalfTable,cosinRunPackedHalfNodes,cosinRunPackedHalfValue,
    cosinRunPackedHalfStreams,hm]

/-- The actual source initializer, for both block and distributed ROM and both misc settings. -/
theorem cosinRunPackedHalf_sem (p : CosinP) (h : CosinRunPackedHalf p) (ht : 2≤p.tableBits)
    (hb : p.bram="BRAM" ∨ p.bram="distributed RAM")
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (cosin p) ins T=cosinRunPackedHalfStreams p ins T := by
  rw [cosinRunPackedHalf_eq p h ht hb]
  exact cosinRunPackedHalfRaw_run p ins T

def cosinRunPackedHalfOutInputs (p : CosinP) (inp : ℕ → ℕ → Option TV) (T : ℕ) :
    Array (Array (Option TV)) :=
  (List.range (if p.misc then 2 else 1)).toArray.map fun k =>
    (List.range (T+1)).toArray.map fun t => inp (k+1) t

private theorem csph_input_ports (p : CosinP) :
    (cosinRunPackedHalfRaw p).blocks.filterMap (fun x => match x.2 with
      | .inport n => some n | _ => none) = [1] ++ if p.misc then [2] else [] := by
  cases hm : p.misc <;> simp [cosinRunPackedHalfRaw,cosinRunPackedHalfNodes,cosinRunPackedHalfPrims,
    cosinRunPackedHalfInvert,hm]

/-- Exact physical output sampling of the actual packed drawing. -/
theorem cosinRunPackedHalfRaw_out (p : CosinP) (inp : ℕ → ℕ → Option TV) (fuel q t : ℕ) :
    (cosinRunPackedHalfRaw p).out inp fuel q t =
      ((cosinRunPackedHalfStreams p (cosinRunPackedHalfOutInputs p inp t) t)[q-1]?.bind (·[t]?)).getD none := by
  have h : (cosinRunPackedHalfRaw p).out inp fuel q t =
      (((cosinRunPackedHalfRaw p).run (cosinRunPackedHalfOutInputs p inp t) t)[q-1]?.bind (·[t]?)).getD none := by
    unfold Netlist.out
    apply congrArg (fun source => (((cosinRunPackedHalfRaw p).run source t)[q-1]?.bind (·[t]?)).getD none)
    change (List.range (((cosinRunPackedHalfRaw p).blocks.filterMap (fun x => match x.2 with
      | .inport k => some k | _ => none)).foldl max 0)).toArray.map
        (fun k => (List.range (t+1)).toArray.map (fun s => inp (k+1) s)) = _
    rw [csph_input_ports]
    cases hm : p.misc <;> simp [cosinRunPackedHalfOutInputs,hm]
  rw [h,cosinRunPackedHalfRaw_run]

end Casper.Blocks
