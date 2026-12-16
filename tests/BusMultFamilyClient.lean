/- Downstream client of the pending bus_mult API. -/
import CasperLean.Candidates

namespace Casper.BusMultFamily.PublicClient

example (r : Resolved) (input : Inputs) (t : Nat) :
    execute r input t = ⟨dataSpec r input t, miscSpec r input t⟩ :=
  complete_contract r input t

example (r : Resolved) (input : Inputs) (length : Nat) :
    run r input length = (List.range length).map fun t =>
      Observation.mk (dataSpec r input t) (miscSpec r input t) :=
  run_contract r input length

example (r : Resolved) (input : Inputs) (n m : Nat) (h : n ≤ m) :
    (run r input m).take n = run r input n :=
  prefix_consistency r input n m h

example (r : Resolved) (input : Inputs) (event : Nat) :
    executeData r input (event + r.dataDelay) = (do
      let a ← input.a event
      let b ← input.b event
      pure ⟨event, busSpec r (a, b)⟩) :=
  delivery r input event

example (r : Resolved) (input : Inputs) (t : Nat)
    (packet : Packet (Except EvalError Word)) (h : executeData r input t = some packet) :
    packet.origin + r.dataDelay = t :=
  output_identity r input t packet h

example (r : Resolved) (input : Inputs) (d event : Nat)
    (h : r.miscDelay = some d) :
    executeMisc r input (event + d) = some (input.misc event) :=
  misc_delivery r input d event h

example (p : Params) (r : Resolved)
    (hr : resolve p = .ok (some r)) (hm : p.misc = true) :
    r.miscDelay = some r.dataDelay :=
  misc_aligned_with_data p r hr hm

example (p : Params) (r : Resolved) (input : Inputs) (event : Nat)
    (hr : resolve p = .ok (some r)) (hm : p.misc = true) :
    executeMisc r input (event + r.dataDelay) = some (input.misc event) :=
  misc_data_event_aligned p r hr hm input event

example (p : Params) :
    (∃ issue, resolve p = .error issue) ∨ resolve p = .ok none ∨
      ∃ circuit, resolve p = .ok (some circuit) :=
  resolve_partition p

example (f : LaneFormat) (a b : Nat) :
    arithmeticImpl f a b = arithmeticSpec f a b :=
  arithmeticImpl_contract f a b

example (r : Resolved) (wa wb event : Nat) (legal : ZeroFrameLegal r wa wb) :
    executeData r ⟨fun _ => some ⟨wa, 0⟩, fun _ => some ⟨wb, 0⟩, fun _ => some 0⟩
      (event + r.dataDelay) =
      some ⟨event, .ok ⟨(r.lanes.map fun lane => lane.format.outputWidth).sum, 0⟩⟩ :=
  execute_zero_productive_all_modes r wa wb event legal

example (latency event : Nat) :
    resolve (latencyParams latency) = .ok (some (latencyCircuit latency)) ∧
      executeData (latencyCircuit latency) (zeroInputs 8 8) (event + latency) =
        some ⟨event, .ok ⟨16, 0⟩⟩ :=
  latency_family_productive latency event

example (mode : WitnessMode) (complexA complexB misc pipeline : Bool)
    (backend : WitnessBackend) :
    constructed (sourceWitness mode complexA complexB misc pipeline backend) = true :=
  source_witness_partition mode complexA complexB misc pipeline backend

example (r : Resolved) (input : Inputs) (t : Nat)
    (packet : Packet (Except EvalError Word)) (output : Word)
    (h : executeData r input t = some packet) (hv : packet.value = .ok output) :
    output.width = (r.lanes.map fun lane => lane.format.outputWidth).sum ∧
      output.bits < 2 ^ output.width :=
  executeData_success_shape r input t packet output h hv

example (event : Nat) :
    ∃ r, resolve (sourceWitness .fixed true true false false .hdl) = .ok (some r) ∧
      executeData r (constInputs ⟨16, 3 * 256 + 2⟩ ⟨16, 5 * 256 + 255⟩) (event + r.dataDelay) =
        some ⟨event, .ok ⟨32, 17 * 65536 + 7⟩⟩ :=
  (nonzero_payloads_delivered event).1

example :
    portsProbe mixedPairWitness =
      some ([0, 0, 1, 1, 1, 5, 2, 2, 3, 3], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) :=
  mixed_pair_routing_preserved

example (hash : Mask.Hash) (saved : Mask.Cache) (args : Mask.Pairs)
    (h : Mask.sameState hash saved args = true) :
    Mask.isequal saved.version (Mask.num 3) = true ∧
    saved.state = some (hash (Mask.asCell (Mask.serialize args))) ∧
    Mask.key true saved.snapshot = Mask.key true (Mask.asCell (Mask.serialize args)) :=
  Mask.collision_safe hash saved args h

example (env : Mask.Environment) (old : Mask.Editor) (args : Mask.Pairs)
    (h : (Mask.runInit env old args).1 = .redrawError) :
    (Mask.runInit env old args).2.cache = Mask.invalidate old.cache :=
  Mask.failure_expires env old args h

#check @Casper.BusMultFamily.resolve_partition
#check @Casper.BusMultFamily.lane_arithmetic_contract
#check @Casper.BusMultFamily.packing_roundtrip
#check @Casper.BusMultFamily.family_contract
#check @Casper.BusMultFamily.run_contract
#check @Casper.BusMultFamily.delivery
#check @Casper.BusMultFamily.output_identity
#check @Casper.BusMultFamily.prefix_consistency
#check @Casper.BusMultFamily.complete_contract
#check @Casper.BusMultFamily.no_duplicate_origin
#check @Casper.BusMultFamily.no_loss_no_reordering
#check @Casper.BusMultFamily.startup_absent
#check @Casper.BusMultFamily.bankState_shape
#check @Casper.BusMultFamily.arithmetic_output_bounded
#check @Casper.BusMultFamily.typed_complex_widening_exact
#check @Casper.BusMultFamily.typed_complex_headroom
#check @Casper.BusMultFamily.fixed_complex_respects_type_flags
#check @Casper.BusMultFamily.fan_latency_sum_exact
#check @Casper.BusMultFamily.misc_aligned_with_data
#check @Casper.BusMultFamily.misc_data_event_aligned
#check @Casper.BusMultFamily.no_discard_fields_in_resolved
#check @Casper.BusMultFamily.laneSources_pair_gains_intact
#check @Casper.BusMultFamily.laneSources_fanout_bound
#check @Casper.BusMultFamily.defaults_distinct
#check @Casper.BusMultFamily.row_column_mixed_identical
#check @Casper.BusMultFamily.resolve_column_row_mixed_identical
#check @Casper.BusMultFamily.negative_fan_latency_rejected
#check @Casper.BusMultFamily.unequal_nonscalar_widths_resolve
#check @Casper.BusMultFamily.partial_zero_width_rejected
#check @Casper.BusMultFamily.all_zero_nonscalar_placeholder_empty
#check @Casper.BusMultFamily.floating_overrides_zero_placeholder
#check @Casper.BusMultFamily.floating_quantization_all_codes_valid
#check @Casper.BusMultFamily.discard_type9_rejected_upfront
#check @Casper.BusMultFamily.invalid_selector_rejected_at_any_lane
#check @Casper.BusMultFamily.slice_offset_flintmax_rejected
#check @Casper.BusMultFamily.fixed_cmult_negative_bin_pt_rejected
#check @Casper.BusMultFamily.busSpec_shape
#check @Casper.BusMultFamily.packing_roundtrip_at
#check @Casper.BusMultFamily.frame_stage_lengths
#check @Casper.BusMultFamily.bankState_initial
#check @Casper.BusMultFamily.bankState_cell_step
#check @Casper.BusMultFamily.fixed_choices_zero_productive
#check @Casper.BusMultFamily.fixed_pipeline_succeeds_all_modes
#check @Casper.BusMultFamily.source_witness_zero_delivery
#check @Casper.BusMultFamily.floating_misc_aligned
#check @Casper.BusMultFamily.fixed_embedded_cc_pipeline_aligned
#check @Casper.BusMultFamily.floating_misc_event_aligned
#check @Casper.BusMultFamily.custom_float_b_row_vector
#check @Casper.BusMultFamily.custom_float_replicated_constructs
#check @Casper.BusMultFamily.custom_float_multi_lane_delivery
#check @Casper.BusMultFamily.mixed_pair_routing_preserved
#check @Casper.BusMultFamily.mixed_pair_intact_witness
#check @Casper.BusMultFamily.floating_cc_labels_normalized
#check @Casper.BusMultFamily.floating_scalar_ignores_invalid_quant_overflow
#check @Casper.BusMultFamily.floating_overrides_stale_output_descriptors
#check @Casper.BusMultFamily.floating_mixed_multi_lane_constructs
#check @Casper.BusMultFamily.later_invalid_overflow_rejected
#check @Casper.BusMultFamily.later_invalid_quantization_rejected
#check @Casper.BusMultFamily.nonpositive_floating_count_rejected
#check @Casper.BusMultFamily.source_overflow_distinction
#check @Casper.BusMultFamily.fixed_complex_payload
#check @Casper.BusMultFamily.fixed_complex_unsigned_payload
#check @Casper.BusMultFamily.mixed_payload
#check @Casper.BusMultFamily.floating_scalar_payload
#check @Casper.BusMultFamily.floating_complex_payload
#check @Casper.BusMultFamily.payload_probe_delivery
#check @Casper.BusMultFamily.nonzero_payloads_delivered
#check @Casper.BusMultFamily.Mask.collision_safe
#check @Casper.BusMultFamily.Mask.invalidated_misses
#check @Casper.BusMultFamily.Mask.invalidate_preserves_metadata
#check @Casper.BusMultFamily.Mask.saved_hit
#check @Casper.BusMultFamily.Mask.rejection_preserves
#check @Casper.BusMultFamily.Mask.failure_expires
#check @Casper.BusMultFamily.Mask.class_change_misses
#check @Casper.BusMultFamily.Mask.empty_shapes
#check @Casper.BusMultFamily.Mask.text_code_units
#check @Casper.BusMultFamily.Mask.unicode_surrogate_pairs
#check @Casper.BusMultFamily.Mask.nan_and_inf_parts
#check @Casper.BusMultFamily.Mask.snapshot_collision
#check @Casper.BusMultFamily.Mask.getVar_recursive_defaults
#check @Casper.BusMultFamily.Mask.getVar_no_nested_cell_key
#check @Casper.BusMultFamily.Mask.getVar_no_column_char_key
#check @Casper.BusMultFamily.Mask.floating_drawing_args_strips_raw_overflow_quant
#check @Casper.BusMultFamily.Mask.evaluated_checkbox_mask_reachable
#check @Casper.BusMultFamily.Mask.scalar_cell_controls_accepted
#check @Casper.BusMultFamily.Mask.nested_cell_control_rejected_as_false
#check @Casper.BusMultFamily.Mask.nonscalar_cell_control_error
#check @Casper.BusMultFamily.Mask.cmult_child_explicit_float_fields
#check @Casper.BusMultFamily.Mask.cmult_fixed_overwrites_floating_settings
#check @Casper.BusMultFamily.Mask.reused_expand_preserved_outputNum_hit
#check @Casper.BusMultFamily.Mask.reused_expand_preserved_outputNum_miss
#check @Casper.BusMultFamily.Mask.redraw_child_short_circuit_error
#check @Casper.BusMultFamily.Mask.redraw_child_short_circuit_ambiguous
#check @Casper.BusMultFamily.Mask.decode_evaluated_mask_checkboxes
#check @Casper.BusMultFamily.Mask.floating_hit_persists_disabled_params

end Casper.BusMultFamily.PublicClient
