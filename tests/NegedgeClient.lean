import CasperLean.Candidates

/- External client of the pending public API. These are elaborated applications
of the principal theorems, rather than a list of names or a second specification.
The client introduces no unaudited theorem declarations. -/
open Casper.HW
open Casper.Blocks
open Casper.Blocks.Negedge

-- Full optional-word runner and exact output dimensions, including horizon zero.
#check (run_complete #[#[]] 0)
#check (run_shape #[#[some (edgeBit true), none, some (edgeBit false)]] 2)
#check (sem_complete 0 2 #[#[some (edgeBit true), none, some (edgeBit false)]])

-- A present Boolean prefix has an output at every queried clock. At a falling
-- pair, the event is delivered at that pair's second clock with no extra latency.
#check (run_boolean (fun t => decide (t % 2 = 0)) 10 9 (by decide))
#check (falling_delivery (fun t => decide (t % 2 = 0)) 0 8 (by decide) (by decide))
#check (productive (fun t => decide (t % 2 = 0)) 0 1000)
#check (alternating_productive 0 1000)
#check (out_boolean (fun t => decide (t % 3 = 0)) 0 7)
-- Infinitely many output pulses exactly under infinitely many falling inputs.
#check (unbounded_progress (fun t => decide (t % 2 = 0)) 0)

-- Event identity is an index relation, and an arbitrary positive event clock
-- has a legal productive input witness. Repeated Boolean payloads cannot hide it.
#check (event_iff (fun t => decide (t ≤ 17)) 0 18)
#check (pulse_at_any_time 17 0 18)
#check (events_complete (fun t => decide (t % 2 = 0)) 100)
#check (events_no_duplicates (fun t => decide (t % 2 = 0)) 100)
#check (events_in_order (fun t => decide (t % 2 = 0)) 100)

-- The bridge to recursive eval needs enough path fuel, as recorded by its type.
#check (run_eq_eval #[#[some (edgeBit true), some (edgeBit false)]] 1 1 0 (by decide))

-- Boundary/control witnesses are part of the public API, not hidden test cases.
#check distinguishing_trace
#check absence_recovery_trace
#check noncanonical_counterexample

-- Clients can use the complete family over arbitrary optional typed histories.
section ArbitraryHistory
variable (a b : Array (Array (Option TV))) (T U t : Nat)
variable (ht : t ≤ T) (hu : t ≤ U) (h : ∀ s ≤ t, read a s = read b s)
#check (prefix_consistent a b T U t ht hu h)
#check (run_complete a T)
#check (startup a T)
end ArbitraryHistory

-- Execute the actual optimized runner (not only the theorem types).
#guard (((circuit.run #[#[some (edgeBit true), some (edgeBit false),
    some (edgeBit false), some (edgeBit true)]] 3)[0]?.getD #[]).toList.map
      (Option.map TV.bits)) = [some 0, some 1, some 0, some 0]

-- Initial-low startup even for an initially high input; no rising-edge pulse.
#guard (((circuit.run #[#[some (edgeBit true), some (edgeBit true),
    some (edgeBit false)]] 2)[0]?.getD #[]).toList.map
      (Option.map TV.bits)) = [some 0, some 0, some 1]

-- An absent predecessor yields absence, never a fabricated falling edge.
#guard (((circuit.run #[#[none, some (edgeBit false)]] 1)[0]?.getD #[]).toList.map
      (Option.map TV.bits)) = [none, none]
