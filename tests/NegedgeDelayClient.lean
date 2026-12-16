import CasperLean.Candidates

/- Downstream checks deliberately use only the public pending-family import.
The applied theorem terms exercise all configuration classes, interpreter
scope, input-side progress, exact state and child composition. -/
open Casper.Blocks.NegedgeDelay Casper.HW

#check (family_contract 3 3 (fun _ _ => some (bit false)) 100 (fuel 100) (Nat.le_refl _))
#check (execute_contract 0 (-2) (fun _ => none) 100)
#check (run_shape 3 3 (fun _ => some (bit true)) 17)
#check (run_contract 3 3 (fun _ => some (bit false)) 17 11 (by decide))
#check (configuration_partition (-7))
#check (configuration_partition (-1))
#check default_configuration
#check minimum_configuration
#check small_configurations
#check (width_eq_clog 100000)
#check (legal_contract 37 (by decide) (fun t => decide (t%11=0)) 100)
#check (legal_state 37 (by decide) (fun t => decide (t%11=0)) 100 204 (by decide))
#check (wrapping_output 2 9 (by decide) (fun _ => false) 100)
#check (wrapping_state 2 9 (by decide) (fun _ => false) 4 12 (by decide))
#check (resolved_nonwrapping_contract 2 2 (by decide) (fun t => decide (t=4)) 8)
#check (resolved_history_contract 0 (-2) (fun _ => false) 100)
#check (zero_configuration_contract (fun t => decide (t%2=0)) 100)
#check (one_configuration_contract (fun t => decide (t=4)) 7)
#check (two_configuration_contract (fun t => decide (t=4)) 7)
#check (short_productive_witness 1 (Or.inl rfl) 100 (by decide))
#check (short_after_startup 2 (Or.inr rfl) 100 (by decide))
#check (short_falling_interval 1 (Or.inl rfl) (fun t => decide (t=4)) 5
  (by decide) (by intro i hi _; simp [show i≠4 by omega]))
#check (productive_witness 100000 (by decide))
#check (unbounded_delivery 2 1 (fun i => decide (i%2=0)) service_satisfiable 100)
#check (startup_boundary 37 (by decide))
#check (startup_obstruction 37 (by decide))
#check (reset_over_disabled 3 3 4 (by decide))
#check expired_retrigger_witness
#check (child_falling_witness 3 3)
#check (child_composition 3 3 (fun _ => none) 0 8 5 (by decide))
#check (missing_edge_output 3 3 (fun _ => none) 0 100 (by decide) rfl)
#check (input_prefix 3 3 (fun _ => none) (fun _ => none) 100 (by intros; rfl))
#check (run_prefix 3 3 (fun _ => some (bit false)) 100 120 70 (by decide) (by decide))

/- Execute the actual public API, which calls recursive Netlist.eval with its
proved sufficient fuel. These are distinguishing small traces, not substitutes
for the quantified contract proofs. -/

-- Default L=5: all-low input preserves its four-clock startup pulse.
#guard ((List.range 7).map fun t =>
  (execute 3 3 (fun _ => some (bit false)) t).map TV.bits) =
  [some 1,some 1,some 1,some 1,some 0,some 0,some 0]

-- L=3, an isolated high after expiry. Falling at5 resets despite enable=false.
#guard ((List.range 9).map fun t =>
  (execute 2 1 (fun u => some (bit (decide (u=4)))) t).map TV.bits) =
  [some 1,some 1,some 0,some 0,some 1,some 1,some 1,some 1,some 0]

-- The short integer configurations agree: one startup clock, window length2.
#guard ((List.range 8).map fun t =>
  (execute 1 (-1) (fun u => some (bit (decide (u=4)))) t).map TV.bits) =
  [some 1,some 0,some 0,some 0,some 1,some 1,some 1,some 0]
#guard ((List.range 8).map fun t =>
  (execute 2 0 (fun u => some (bit (decide (u=4)))) t).map TV.bits) =
  [some 1,some 0,some 0,some 0,some 1,some 1,some 1,some 0]

-- Zero width and saturated maximum thresholds remain represented cases.
#guard ((List.range 5).map fun t => (execute 0 (-2) (fun _ => some (bit false)) t).map TV.bits) =
  [some 1,some 1,some 1,some 1,some 1]
#guard ((List.range 5).map fun t => (execute 2 9 (fun _ => some (bit false)) t).map TV.bits) =
  [some 1,some 1,some 1,some 1,some 1]

-- Noncanonical Boolean words retain natural-subtraction complement semantics.
-- Word3 at4 then word2 at5 gives no falling reset: extension ends at6.
#guard ((List.range 9).map fun t =>
  (execute 2 1 (fun u =>
    if u=4 then some ⟨boolTy,3⟩ else if u=5 then some ⟨boolTy,2⟩
    else some (bit false)) t).map TV.bits) =
  [some 1,some 1,some 0,some 0,some 1,some 1,some 0,some 0,some 0]

-- Incompatible metadata, modeled absence and subsequent state poisoning.
#guard (execute 3 3 (fun _ => some ⟨{w:=2},1⟩) 0).isNone
#guard (execute 3 3 (fun _ => none) 0).isNone
#guard (execute 3 3 (fun u => if u=2 then none else some (bit true)) 4).isNone

-- The public run wrapper exposes one complete finite prefix, including clock0.
#guard ((run 2 1 (fun u => some (bit (decide (u=4)))) 8)[0]!).map (Option.map TV.bits) =
  #[some 1,some 1,some 0,some 0,some 1,some 1,some 1,some 1,some 0]
#guard (run 2 1 (fun _ => some (bit false)) 0).size = 1
#guard ((run 2 1 (fun _ => some (bit false)) 0)[0]!).size = 1
#guard (run 2 1 (fun _ => some (bit false)) 0)[1]? = none
