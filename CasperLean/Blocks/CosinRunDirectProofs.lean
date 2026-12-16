/- Actual source-ordered runner of the direct add_convert child. -/
import CasperLean.Blocks.CosinRunDirectCore

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

private theorem csd_collect (p : CosinP) (T : ℕ) (st : RunState) :
    runCollect (cosinRunDirectRaw p) T st =
      #[(st[6]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
        (st[1]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
        (st[10]!.bind (·[0]?)).getD (Array.replicate (T+1) none)] := by
  simp [runCollect,cosinRunDirectRaw,cosinRunDirectNodes,cosinRunDirectPrims,
    List.findIdx?_cons,List.range_succ]

/-- The original three scans, including its early address outport and conversion node. -/
theorem cosinRunDirectRaw_run (p : CosinP) (ins : Array (Array (Option TV))) (T : ℕ) :
    (cosinRunDirectRaw p).run ins T=cosinRunDirectStreams p ins T := by
  rw [run_eq_schedule,cosinRunDirectSchedule,csd_collect]
  simp [cosinRunDirectTable,cosinRunDirectNodes,cosinRunDirectValue,cosinRunDirectStreams]

/-- Both actual direct-address child initializers have this runner semantics. -/
theorem cosinRunDirect_sem (p : CosinP) (f : String) (hf : f="cos" ∨ f="-sin")
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (addConvert p p.tableBits p.tableBits p.tableBits f f) ins T =
      cosinRunDirectStreams p ins T := by
  rw [cosinRunDirect_generate p f hf]
  exact cosinRunDirectRaw_run p ins T

end Casper.Blocks
