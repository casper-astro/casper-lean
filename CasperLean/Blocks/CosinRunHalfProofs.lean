/- Actual source-ordered runner of the half-cycle add_convert child. -/
import CasperLean.Blocks.CosinRunHalfCore

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

private theorem csh_collect (p : CosinP) (q : Bool) (T : ℕ) (st : RunState) :
    runCollect (cosinRunHalfRaw p q) T st =
      #[(st[13]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
        (st[3]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
        (st[18]!.bind (·[0]?)).getD (Array.replicate (T+1) none)] := by
  simp [runCollect,cosinRunHalfRaw,cosinRunHalfNodes,cosinRunHalfPrims,acAddSub,
    List.findIdx?_cons,List.range_succ]

/-- The original four scans, including its early address outport and conversion node. -/
theorem cosinRunHalfRaw_run (p : CosinP) (q : Bool) (ins : Array (Array (Option TV))) (T : ℕ) :
    (cosinRunHalfRaw p q).run ins T=cosinRunHalfStreams p q ins T := by
  rw [run_eq_schedule,cosinRunHalfSchedule,csh_collect]
  simp [cosinRunHalfTable,cosinRunHalfNodes,cosinRunHalfValue,cosinRunHalfStreams]

/-- The actual half-cycle translator initializer, with no assumptions on input traces. -/
theorem cosinRunHalf_sem (p : CosinP) (q : Bool) (hb : 2≤p.tableBits)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel
      (addConvert p (p.tableBits+1) p.tableBits p.tableBits "cos" (if q then "-sin" else "cos")) ins T =
      cosinRunHalfStreams p q ins T := by
  rw [cosinRunHalf_generate p q hb]
  exact cosinRunHalfRaw_run p q ins T

end Casper.Blocks
