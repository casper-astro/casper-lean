import CasperLean.Candidates

namespace Casper.BusMaddsub.Client

example (r : Resolved) (input : Inputs) (t : Nat) :
    execute r input t = ⟨dataSpec r input t, validSpec r input t⟩ :=
  complete_contract r input t

example (p : Params) (r : Resolved) (success : resolve p = .ok (some r)) :
    ∃ input : Inputs, ∃ t packet,
      executeData r input t = some packet ∧
      packet.value = .ok ⟨(r.lanes.map Lane.widthOut).sum, 0⟩ :=
  every_resolved_configuration_productive p r success

example (p : Params) (r : Resolved) (success : resolve p = .ok (some r))
    (aligned : p.alignC = true) (input : Inputs) (t : Nat) (packet : Packet)
    (present : executeData r input t = some packet) : packet.abOrigin = packet.cOrigin :=
  resolved_aligned_output_origins p r success aligned input t packet present

example (r : Resolved) (input : Inputs) (t u : Nat) (p q : Packet)
    (ordered : t ≤ u) (hp : executeData r input t = some p)
    (hq : executeData r input u = some q) :
    p.sampledAt ≤ q.sampledAt ∧ p.abOrigin ≤ q.abOrigin ∧ p.cOrigin ≤ q.cOrigin :=
  output_no_reordering r input t u p q ordered hp hq

example (p : Params) (r : Resolved) (success : resolve p = .ok (some r))
    (zero : p.multLatency = 0) :
    r.enDelay = 0 ∧ r.validDelay = r.addDelay ∧ productValid r = "en_bool" :=
  zero_multiplier_valid_path p r success zero

#check Casper.BusMaddsub.resolve_partition
#check Casper.BusMaddsub.resolve_source_structure
#check Casper.BusMaddsub.successful_resolve_formats
#check Casper.BusMaddsub.successful_resolve_fields
#check Casper.BusMaddsub.successful_resolve_lane_order
#check Casper.BusMaddsub.successful_resolve_nonempty
#check Casper.BusMaddsub.successful_resolve_replications
#check Casper.BusMaddsub.successful_resolve_delays
#check Casper.BusMaddsub.same_state_collision_safe
#check Casper.BusMaddsub.hash_collision_does_not_reuse
#check Casper.BusMaddsub.mask_replication_controls
#check Casper.BusMaddsub.canonical_replication_precedence
#check Casper.BusMaddsub.legacy_replication_fallback
#check Casper.BusMaddsub.expanded_disabled_replication
#check Casper.BusMaddsub.single_descriptor_copy
#check Casper.BusMaddsub.replication_off_is_identity
#check Casper.BusMaddsub.successful_input_types
#check Casper.BusMaddsub.successful_mode_codes
#check Casper.BusMaddsub.lane_modes_independent
#check Casper.BusMaddsub.invalid_quantization_cannot_inherit
#check Casper.BusMaddsub.invalid_overflow_cannot_inherit
#check Casper.BusMaddsub.successful_enable_product_alignment
#check Casper.BusMaddsub.successful_c_alignment
#check Casper.BusMaddsub.zero_multiplier_valid_path
#check Casper.BusMaddsub.generated_interface
#check Casper.BusMaddsub.lane_multiply_add_wiring
#check Casper.BusMaddsub.lane_input_wiring
#check Casper.BusMaddsub.generated_wire_endpoints
#check Casper.BusMaddsub.generated_input_drivers
#check Casper.BusMaddsub.generated_public_output_drivers
#check Casper.BusMaddsub.generated_data_paths
#check Casper.BusMaddsub.generated_valid_path
#check Casper.BusMaddsub.arithmetic_composition
#check Casper.BusMaddsub.frame_composition
#check Casper.BusMaddsub.pack_width_and_bound
#check Casper.BusMaddsub.busSpec_width_and_bound
#check Casper.BusMaddsub.output_width_and_bound
#check Casper.BusMaddsub.output_bits_normalized
#check Casper.BusMaddsub.complete_contract
#check Casper.BusMaddsub.family_contract
#check Casper.BusMaddsub.run_contract
#check Casper.BusMaddsub.prefix_consistency
#check Casper.BusMaddsub.state_shape
#check Casper.BusMaddsub.state_initial
#check Casper.BusMaddsub.state_stage_contract
#check Casper.BusMaddsub.sample_identity
#check Casper.BusMaddsub.output_identity
#check Casper.BusMaddsub.output_no_reordering
#check Casper.BusMaddsub.no_spontaneous_sample
#check Casper.BusMaddsub.different_sample_clocks_distinguish_observations
#check Casper.BusMaddsub.hold_input_contract
#check Casper.BusMaddsub.hold_input_bubble
#check Casper.BusMaddsub.arithmetic_pipeline_free_running
#check Casper.BusMaddsub.admitted_clocked_delivery
#check Casper.BusMaddsub.resolved_admitted_delivery
#check Casper.BusMaddsub.aligned_admitted_delivery
#check Casper.BusMaddsub.resolved_aligned_output_origins
#check Casper.BusMaddsub.valid_event_clock
#check Casper.BusMaddsub.valid_aligned_output_identity
#check Casper.BusMaddsub.valid_clock_identity
#check Casper.BusMaddsub.zero_latency_valid_bypass
#check Casper.BusMaddsub.all_formats_zero_productive
#check Casper.BusMaddsub.every_resolved_configuration_productive
#check Casper.BusMaddsub.productive_admitted_delivery
#check Casper.BusMaddsub.productive_clocked_delivery
#check Casper.BusMaddsub.positive_width_configuration
#check Casper.BusMaddsub.positive_width_useful_operation
#check Casper.BusMaddsub.control_class_productive
#check Casper.BusMaddsub.numeric_class_productive
#check Casper.BusMaddsub.backend_class_productive

#check Casper.BusMaddsub.generated_structure_nonempty
#check Casper.BusMaddsub.successful_async_valid_latency

end Casper.BusMaddsub.Client
