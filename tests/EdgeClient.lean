/- Public API client. All proof-bearing declarations live in the audited family
modules; these applications exercise the pending import without new axioms. -/
import CasperLean.Candidates

open Casper.HW Casper.Blocks

-- No private implementation import is needed by a downstream client.
#check edge_structure
#check edge_ports
#check edge_run_complete
#check edge_out_complete
#check edge_bool_complete
#check edge_state_complete
#check edge_run_prefix
#check edge_event_indices
#check edge_event_order
#check edge_run_eq_eval

-- Nontrivial instances of the universally quantified API.
#check edge_productive (fun t => decide (t % 2 = 1)) 0 1000000
#check edge_alternating_history 0 1000000
#check edge_event_iff (fun t => decide (t % 7 = 0)) 0 42
#check edge_positive_width_witness ({w := 17, arith := .signed, bp := -3} : Ty) (Nat.zero_lt_succ 16)
#check edge_zero_width ({w := 0, arith := .signed, bp := 12} : Ty) rfl 500 700
#check edge_boundary_trace
#check edge_absence_trace
#check edge_metadata_trace
#check edge_fuel_boundary

-- Executable examples supplement, and do not replace, the kernel proofs above.
#eval edge.run #[#[some (edgeBit false), some (edgeBit true),
  some (edgeBit true), some (edgeBit false)]] 3
#eval edge.run #[#[some (edgeBit false), none, some (edgeBit true),
  some (edgeBit false)]] 3
