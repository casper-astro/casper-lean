import CasperLean.Candidates

/- Downstream client of the public pending-family API. The checks exercise
quantified theorems and actual short recursive-netlist executions. -/
open Casper.SampleAndHold Casper.HW

def sampleHoldClientData (t : ℕ) : TV := ⟨{ w := 8 }, t % 256⟩

#check (configurations_exhaustive ⟨0,-7⟩)
#check (resolve_exhaustive (-1))
#check (resolved_width_minimal 3 ⟨2,2⟩ (by decide) 10)
#check (family_contract ⟨2,2⟩ (fun _ _ => none) 100 (fuel 100) (Nat.le_refl _))
#check (execute_history ⟨2,2⟩ (fun t => decide (t%5=0)) sampleHoldClientData 100000)
#check (resolved_execute_history 1024 ⟨10,1023⟩ (by decide)
  (fun _ => false) sampleHoldClientData 100000)
#check (run_shape ⟨0,0⟩ (inputs (fun _ => false) sampleHoldClientData) 0)
#check (run_history_sample ⟨2,2⟩ (fun _ => false) sampleHoldClientData 20 10 (by decide))
#check (execute_progress ⟨2,2⟩ (fun t => decide (t%7=0)) sampleHoldClientData 100000)
#check (productive_witness ⟨2,2⟩ 100000)
#check (resolved_one_productive (fun _ => false) sampleHoldClientData 100000)
#check (equal_payload_distinct_events ⟨2,2⟩ (bit true) 100000)
#check (delayed_control_counterexample ⟨2,2⟩)
#check (missing_data_poison ⟨2,2⟩ (fun _ _ => none) 0 rfl)
#check (missing_sync_poison ⟨2,2⟩ (fun _ _ => none) 0 rfl)
#check (run_outside_horizon ⟨2,2⟩ (fun _ _ => none) 0 1 (by decide))

-- Nonpower-of-two period: capture clock 3 first appears at output clock 4.
#guard ((List.range 8).map fun t =>
  (execute ⟨2,2⟩ (inputs (fun _ => false) sampleHoldClientData) t).map TV.bits) =
  [some 0,some 0,some 0,some 0,some 3,some 3,some 3,some 6]

-- Repeated sync is level-sensitive; data, rather than control, is not delayed twice.
#guard ((List.range 5).map fun t =>
  (execute ⟨2,2⟩ (inputs (fun _ => true) sampleHoldClientData) t).map TV.bits) =
  [some 0,some 0,some 1,some 2,some 3]

-- Explicit zero-width and saturation cases remain productive model cases.
#guard (execute ⟨0,-7⟩ (inputs (fun _ => false) sampleHoldClientData) 3).map TV.bits = some 2
#guard (execute ⟨2,100⟩ (inputs (fun _ => false) sampleHoldClientData) 5).map TV.bits = some 4

-- A sync at the next clock does not cancel the earlier pending capture.
#guard (execute ⟨2,2⟩
  (inputs (fun t => decide (t=0 ∨ t=1)) sampleHoldClientData) 2).map TV.bits = some 1

-- Signed fixed-point metadata and the complete raw word are copied exactly.
#guard execute ⟨2,2⟩
  (inputs (fun _ => true) (fun _ => ⟨{w:=8,arith:=.signed,bp:=4},255⟩)) 2 =
  some ⟨{w:=8,arith:=.signed,bp:=4},255⟩

-- Missing data poisons even a hold cycle in the shared optional-value model.
#guard (execute ⟨2,2⟩ (fun p t => if p=1 then some (bit false)
  else if p=2 ∧ t≠1 then some (sampleHoldClientData t) else none) 2).isNone

-- Wrong Boolean metadata is an error, while noncanonical Boolean bits use the low bit.
#guard (execute ⟨2,2⟩ (fun p t => if p=1 then some ⟨{w:=1},1⟩
  else if p=2 then some (sampleHoldClientData t) else none) 1).isNone
#guard (execute ⟨2,2⟩ (fun p t => if p=1 then some ⟨boolTy,3⟩
  else if p=2 then some (sampleHoldClientData t) else none) 2).map TV.bits = some 1
