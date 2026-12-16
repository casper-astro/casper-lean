/- Actual source-ordered runner of the quarter-cycle add_convert child. -/
import CasperLean.Blocks.CosinRunQuarterCore

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

private theorem csq_collect (p : CosinP) (q : Bool) (T : ℕ) (st : RunState) :
    runCollect (cosinRunQuarterRaw p q) T st =
      #[(st[17]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
        (st[3]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
        (st[22]!.bind (·[0]?)).getD (Array.replicate (T+1) none)] := by
  simp [runCollect,cosinRunQuarterRaw,cosinRunQuarterNodes,cosinRunQuarterPrims,acAddSub,
    List.findIdx?_cons,List.range_succ]

/-- The original four scans, including its early address outport and conversion node. -/
theorem cosinRunQuarterRaw_run (p : CosinP) (q : Bool) (ins : Array (Array (Option TV))) (T : ℕ) :
    (cosinRunQuarterRaw p q).run ins T=cosinRunQuarterStreams p q ins T := by
  rw [run_eq_schedule,cosinRunQuarterSchedule,csq_collect]
  simp [cosinRunQuarterTable,cosinRunQuarterNodes,cosinRunQuarterValue,cosinRunQuarterStreams]

/-- The actual quarter-cycle translator initializer, with no assumptions on input traces. -/
theorem cosinRunQuarter_sem (p : CosinP) (q : Bool) (hb : 2≤p.tableBits)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel
      (addConvert p (p.tableBits+1) p.tableBits (p.tableBits-1) "sin" (if q then "-sin" else "cos")) ins T =
      cosinRunQuarterStreams p q ins T := by
  rw [cosinRunQuarter_generate p q hb]
  exact cosinRunQuarterRaw_run p q ins T

end Casper.Blocks
