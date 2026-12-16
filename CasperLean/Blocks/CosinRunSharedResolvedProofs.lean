/- Whole-circuit execution of the resolved shared-cosine drawing. -/
import CasperLean.Blocks.CosinRunSharedResolvedRun

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

private theorem crs_collect (p : CosinP) (dist : Bool) (words : Array ℕ)
    (T : ℕ) (st : RunState) :
    runCollect (cosinRunSharedResolvedRaw p dist words) T st =
      #[(st[17+(if dist then 0 else 2)]!.bind (·[0]?)).getD
          (Array.replicate (T+1) none),
        (st[18+(if dist then 0 else 2)]!.bind (·[0]?)).getD
          (Array.replicate (T+1) none)] ++
        if p.misc then #[(st[19+(if dist then 0 else 2)]!.bind (·[0]?)).getD
          (Array.replicate (T+1) none)] else #[] := by
  cases dist <;> cases hm : p.misc <;>
    simp [runCollect,cosinRunSharedResolvedRaw,cosinRunSharedNodes,
      cosinRunSharedResolvedPrims,cosinRunSharedPrims,cosinRunPackedInvert,
      Prim.dualPortRam,hm,List.findIdx?_cons,List.range_succ]

/-- The original two-scan order, including all optional samples and source sign
    reconstruction, executes with the declared ROM payload. -/
theorem cosinRunSharedResolvedRaw_run (p : CosinP) (dist : Bool)
    (words : Array ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    (cosinRunSharedResolvedRaw p dist words).run ins T =
      cosinRunSharedResolvedStreams p dist words ins T := by
  rw [run_eq_schedule,cosinRunSharedResolvedSchedule,crs_collect]
  cases dist <;> cases hm : p.misc <;>
    simp [cosinRunSharedResolvedTable,cosinRunSharedNodes,
      cosinRunSharedResolvedValue,cosinRunSharedResolvedStreams,hm]

theorem cosinRunSharedResolved_sem (p : CosinP) (dist : Bool)
    (words : Array ℕ) (fuel : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.sem fuel (.ok (cosinRunSharedResolvedRaw p dist words)) ins T =
      cosinRunSharedResolvedStreams p dist words ins T := by
  exact cosinRunSharedResolvedRaw_run p dist words ins T

end Casper.Blocks
