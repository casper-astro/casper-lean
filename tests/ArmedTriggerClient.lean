import CasperLean.Candidates

/- A downstream client of the public pending-certificate API. These fully applied
theorem terms exercise inference, configuration, clock bounds and useful service
histories without adding unaudited anonymous theorem declarations. -/
open Casper.Blocks.ArmedTrigger Casper.HW

#check (family_contract Config.fixed
  (booleanInputs (fun _ => false) (fun t => decide (t=3))) 3 12 (by decide))
#check (execute_contract (fun _ _ => none) 100)
#check (run_shape (booleanInputs (fun _ => false) (fun _ => true)) 0)
#check (run_contract (booleanInputs (fun _ => false) (fun _ => true)) 8 5 (by decide))
#check (boolean_contract (fun t => decide (t%3=0)) (fun t => decide (t%5=0)) 37)
#check (delivery (fun t => decide (t=3)) (fun t => decide (t=5))
  3 5 (by decide) (by decide) (by decide))
#check (initial_delivery (fun _ => false) (fun t => decide (t=7)) 7 (by decide))
#check (event_identity periodicArm (fun _ => true) 200)
#check (productive_witness 100000)
#check (unbounded_delivery 100000)
#check consecutive_high_execution
#check (missing_trigger_poison (fun _ => none) (fun _ => none) 0 rfl)
#check (run_outside_horizon (fun _ _ => none) 0 1 (by decide))

/- Execute the actual public entry point (recursive Netlist.eval at the proved
sufficient fuel) on short distinguishing histories. -/

-- Arm and trigger held high from startup: the preserved two-high counterexample.
#guard ((List.range 4).map fun t =>
    (execute (booleanInputs (fun _ => true) (fun _ => true)) t).map TV.bits) =
  [some 1, some 1, some 0, some 0]

-- Two arm edges before service coalesce into one delivery (no queued credit).
#guard ((List.range 6).map fun t =>
    (execute (booleanInputs (fun t => decide (t = 0 ∨ t = 2))
      (fun t => decide (4 ≤ t))) t).map TV.bits) =
  [some 0, some 0, some 0, some 0, some 1, some 0]

-- Modeled absence is not a physical value: no fabricated output.
#guard (execute (fun _ _ => none) 0).isNone
