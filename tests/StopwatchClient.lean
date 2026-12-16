import CasperLean.Candidates

/- A downstream client of the public pending-certificate API for
   `casper_library_misc/stopwatch`. These fully applied theorem terms exercise
   configuration exhaustiveness, both Netlist.eval and Netlist.run contracts,
   elapsed-interval arithmetic, 32-bit wrap-around, simultaneous control
   priorities, active-clock identity/order, optional-word poison boundaries,
   and constructive progress witnesses without adding unaudited theorem
   declarations. -/
open Casper.Blocks.Stopwatch Casper.HW

#check (configurations_exhaustive Config.fixed)
#check (generated_structure Config.fixed)
#check public_ports
#check source_primitives
#check source_wiring
#check (family_contract Config.fixed
  (booleanInputs elapsedStart (elapsedStop 5) (fun _ => false)) 6 12 (by decide))
#check (execute_contract (fun _ _ => none) 10)
#check (run_shape (booleanInputs periodicStart periodicStop periodicReset) 8)
#check (run_contract (booleanInputs periodicStart periodicStop periodicReset) 8 3 (by decide))
#check (netlist_run_shape (booleanStreams periodicStart periodicStop periodicReset 8) 8)
#check (netlist_run_contract (booleanStreams periodicStart periodicStop periodicReset 8) 8 3 (by decide))
#check (netlist_run_eq_eval (booleanStreams periodicStart periodicStop periodicReset 8) 8 3 9 (by decide) (by decide))
#check (netlist_out_eq_eval (booleanInputs periodicStart periodicStop periodicReset) 0 9 3 (by decide))
#check (boolean_contract periodicStart periodicStop periodicReset 15)
#check (boolean_netlist_run_contract periodicStart periodicStop periodicReset 15 15 (by decide))
#check (boolean_netlist_out_contract periodicStart periodicStop periodicReset 0 15)
#check (initialization (fun _ _ => none) periodicStart periodicStop periodicReset)
#check (active_clock_identity periodicStart periodicStop periodicReset 12)
#check (arbitrary_elapsed_witness 100000 (by decide) (by decide) 100001 (by decide))
#check (unbounded_periodic_progress 100000)
#check (fair_measurement_progress periodicStart periodicStop periodicReset fair_measurement_witness 1000)
#check register_four_states_reachable
#check stop_independent_type_allowed
#check (missing_reset_poison (fun _ _ => none) 0 rfl)
#check (run_outside_horizon (fun _ _ => none) 0 1 (by decide))

/- Execute both `execute` (recursive `Netlist.eval`) and `drawing.run`
   (optimized `Netlist.run`) on distinguishing short traces. -/

-- Single start at t=0, stop at t=5: counts 0, 0, 1, 2, 3, 4, 5, 5, 5.
#guard ((List.range 9).map fun t =>
    (execute (booleanInputs elapsedStart (elapsedStop 5) (fun _ => false)) t).map TV.bits) =
  [some 0, some 0, some 1, some 2, some 3, some 4, some 5, some 5, some 5]

-- Actual `Netlist.run` agrees identically on the same trace.
#guard (((drawing.run (booleanStreams elapsedStart (elapsedStop 5) (fun _ => false) 8) 8)[0]!).toList.map
    (Option.map TV.bits)) =
  [some 0, some 0, some 1, some 2, some 3, some 4, some 5, some 5, some 5]

-- Periodic start/stop/reset (period 4): reaches 2 at t=3, resets to 0 at t=4, repeats.
#guard ((List.range 9).map fun t =>
    (execute (booleanInputs periodicStart periodicStop periodicReset) t).map TV.bits) =
  [some 0, some 0, some 1, some 2, some 0, some 0, some 1, some 2, some 0]

-- Resume without reset: [0..2] (+2), hold at 3, [4..6] (+2) -> holds 4 at t=7,8.
#guard ((List.range 9).map fun t =>
    (execute (booleanInputs (fun t => decide (t = 0 ∨ t = 4))
      (fun t => decide (t = 2 ∨ t = 6)) (fun _ => false)) t).map TV.bits) =
  [some 0, some 0, some 1, some 2, some 2, some 2, some 3, some 4, some 4]

-- Simultaneous start & stop at t=0: stop wins on Register3, counter stays 0.
#guard ((List.range 4).map fun t =>
    (execute (booleanInputs (fun t => decide (t = 0)) (fun t => decide (t = 0))
      (fun _ => false)) t).map TV.bits) =
  [some 0, some 0, some 0, some 0]

-- Startup output is 0 even when all inputs are none; missing reset poisons t=1.
#guard (execute (fun _ _ => none) 0) = some ⟨countTy, 0⟩
#guard (execute (fun _ _ => none) 1).isNone
