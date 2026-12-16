import CasperLean.Candidates

/- A small public-import client: apply principal theorems, then execute the
actual runner on a four-clock history. No private module import is required. -/
open Casper.Blocks Casper.HW

#check @posedge_run_exact
#check @posedge_word_complete
#check @posedge_boolean_complete
#check @posedge_prefix_consistent
#check posedge_event_iff (fun t => decide (t % 2 = 1)) 0 37
#check posedge_events_exact (fun t => decide (t % 2 = 1)) 0 1000
#check posedge_isolated_witness 37 0 37
#check posedge_unbounded_progress
#check posedge_service_satisfiable

#guard (((posedge.run #[#[some (edgeBit false), some (edgeBit true),
    some (edgeBit true), some (edgeBit false)]] 3)[0]?.getD #[]).toList.map
      (Option.map TV.bits)) = [some 0, some 1, some 0, some 0]

-- Initial-high input, the precise startup convention of the Lean model.
#guard (((posedge.run #[#[some (edgeBit true)]] 0)[0]?.getD #[]).toList.map
      (Option.map TV.bits)) = [some 1]

-- An absent predecessor is neither a held enable nor a fabricated pulse.
#guard (((posedge.run #[#[none, some (edgeBit true)]] 1)[0]?.getD #[]).toList.map
      (Option.map TV.bits)) = [none, none]
