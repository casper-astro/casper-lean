import CasperLean.Candidates
import CasperLean.Verification.Audit

-- A client imports only the public candidate API, plus the independent audit command.
#check Casper.Blocks.DelaySrl.configuration_partition
#check Casper.Blocks.DelaySrl.rational_partition
#check Casper.Blocks.DelaySrl.run_eq_spec
#check Casper.Blocks.DelaySrl.sample_eq_spec
#check Casper.Blocks.DelaySrl.rational_sem
#check Casper.Blocks.DelaySrl.scalar_sem
#check Casper.Blocks.DelaySrl.numeric_partition
#check Casper.Blocks.DelaySrl.numeric_sem
#check Casper.Blocks.DelaySrl.numeric_output_shape
#check Casper.Blocks.DelaySrl.value
#check Casper.Blocks.DelaySrl.numerical
#check Casper.Blocks.DelaySrl.async_event_contract
#check Casper.Blocks.DelaySrl.async_unique_progress
#check Casper.Blocks.DelaySrl.async_tagged_identity
#check Casper.Blocks.DelaySrl.productive
#check Casper.Blocks.DelaySrl.productive_legal
#check Casper.Blocks.DelaySrl.numeric_productive
#check Casper.Blocks.DelaySrl.numeric_productive_legal
#check Casper.Blocks.DelaySrl.large_delay_subtraction_exact
#check Casper.Blocks.DelaySrl.explicit_redraw_and_port_requests
#check Casper.Blocks.DelaySrl.sameState_iff
#check Casper.Blocks.DelaySrl.collision_miss
#check Casper.Blocks.DelaySrl.typed_snapshot_miss
#check Casper.Blocks.DelaySrl.isequal_version3_all_classes
#check Casper.Blocks.DelaySrl.isequaln_complex_nan_and_inf
#check Casper.Blocks.DelaySrl.sameValues_class_and_shape_strict
#check Casper.Blocks.DelaySrl.strcmpOn_exact
#check Casper.Blocks.DelaySrl.scalar_cell_async_contract
#check Casper.Blocks.DelaySrl.reuse_block_preserves_omitted_params
#check Casper.Blocks.DelaySrl.child_error_short_circuits
#check Casper.Blocks.DelaySrl.initialized_run_eq_spec

namespace DelaySrlClient
open Casper.HW Casper.Blocks Casper.Blocks.DelaySrl

theorem arbitrary_integer_family (p : Config) (ins : Inputs) (T : ℕ) :
    (drawing p).run ins T =
      if p.delayLen < 0 then #[] else
        #[(List.range (T + 1)).toArray.map (spec p.delayLen.toNat p.async ins)] :=
  run_eq_spec p ins T

theorem arbitrary_numeric_family (a : NumericArray) (async : Bool) (fuel : ℕ)
    (ins : Inputs) (T : ℕ) :
    Netlist.sem fuel (resolveNumeric a async) ins T = numericSpec a async ins T :=
  numeric_sem a async fuel ins T

theorem fractional_rejected (async : Bool) :
    resolveRational (1 / 2) async = .error nonintegralDelayLenError :=
  (fractional_rejected_witnesses async).1

theorem above_max_rejected (async : Bool) :
    resolve ⟨(maxDelayLen : ℤ) + 1, async⟩ = .error delayLenRangeError :=
  (over_max_rejected_witnesses async).1

theorem signed_delivery (D : ℕ) (async : Bool) :
    let ty : Ty := {w := 8, arith := .signed, bp := -3}
    delayEnInput ((active D async).run (constantInputs D ty 255 true) D) 0 D =
      some ⟨ty, 255⟩ :=
  constant_delivery D async _ 255

theorem collision_forces_miss (hash : HashFn) :
    sameStateCheck hash (saveState hash false [("DelayLen", numDouble 1), ("async", charVec "off")])
      [("DelayLen", numScalar .int32 (.finite 1)), ("async", charVec "off")] = false :=
  typed_snapshot_miss hash .double .int32 (by decide)

theorem port_binding_and_events (D : ℕ) (hD : 0 < D) (hMax : D ≤ maxDelayLen)
    (ins : Inputs) (T t : ℕ) (ht : t ≤ T) :
    (active D true).prim .din = some (.inport 1) ∧
    (active D true).prim .en = some (.inport 2) ∧
    delayEnInput ((active D true).run ins T) 0 t =
      ((eventAt D (delayEnEnabled ins) t).map (delayEnInput ins 0)).getD
        (initial (delayEnInput ins 0)) := by
  have h := async_event_contract D hD hMax ins T t ht
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

end DelaySrlClient

-- The client's own theorems use only the permitted transitive axioms.
#audit_theorems ["DelaySrlClient.arbitrary_integer_family",
  "DelaySrlClient.arbitrary_numeric_family", "DelaySrlClient.fractional_rejected",
  "DelaySrlClient.above_max_rejected", "DelaySrlClient.signed_delivery",
  "DelaySrlClient.collision_forces_miss", "DelaySrlClient.port_binding_and_events"]
