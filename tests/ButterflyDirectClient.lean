import CasperLean.Candidates

/-! A downstream user of the pending public butterfly_direct API. These applied
theorem checks and executable guards add no new unaudited theorem declarations.
They exercise the independent contract, exact source outcomes, event identity,
arbitrary finite histories, numeric flags, and distinguishing physical traces. -/
namespace Casper.ButterflyDirectFamily.PublicClient

section ArbitraryHistory
variable (c : Config) (data : TwiddleEnvironment c.twiddle) (input : Nat → Input)
variable (p : Parameters) (resolved : resolve p = .ready c)
variable (length event t : Nat) (origin : Contributors)
variable (present : contributors c (executeTwiddle c data input) t = some origin)
variable (identified : origin.bReal = some event)

#check (family_contract c data input)
#check (represented_circuit_contract c data input)
#check (resolved_family_contract p c resolved data input)
#check (resolved_source_contract p c resolved data input)
#check (data_delivery c data input event)
#check (event_identity c data input t origin event present identified)
#check (no_event_loss c data input event)
#check (run_prefix c data input length)
#check (run_length c data input length)
#check (public_data_shape c data input t)
#check (twiddle_delivery_sidebands c data input event)
#check (source_adder_wiring c)
#check (dynamic_mux_wiring c)
#check (enable_only_enters_twiddle c)
#check (fixed_banks_counted c)
#check (floating_pipeline_alignment c)
#check (source_resolution_partition p)

#check (compiled_netlist_contract c)
#check (generated_nodes_exact c)
#check (generated_wires_exact c)
#check (generated_wire_endpoints c)
#check (all_inputs_driven_once c)
#check (public_output_drivers c)
#check (config_packing_bounds c)
#check (generated_dsp48_adders c)
#check (coeff_one_parameters c)
#check (aligned_event_delivery c data input event)
#check (aligned_sample_delivery c data input event)
#check (selector_delivery c data input event)
#check (final_converter_lanes c)
#check (resolved_error_and_round_even c)
#check (resolved_rounding_flag c)
#check (floating_overflow_per_input c)

end ArbitraryHistory

#check (request_partition libraryDefaults)
#check library_default_is_empty
#check initializer_and_library_defaults_differ
#check initializer_floating_fallback_fixed
#check coeff_one_declared_mask
#check (fixed_routes_resolve .passThrough true)
#check (fixed_routes_resolve .coeffZero false)
#check (fixed_routes_resolve .stageTwo true)
#check (fixed_routes_resolve .general false)
#check (floating_routes_resolve .stageTwo true true)
#check (floating_routes_resolve .general false false)
#check (scaling_modes_resolve .dynamic true)
#check (rounding_overflow_modes_resolve true true)
#check stage_encode_decode
#check rounding_carry_converter_contract
#check rounded_overflow_reaches_public_port
#check round_even_child_popup_resolves
#check fixed_pipeline_aligned_execution
#check overflow_grouping_retains_lane_identity
#check stage_two_nonzero_execution
#check general_nonzero_execution
#check custom_float_nonzero_execution
#check (standard_float_present_execution 0 0)
#check constant_overflow_survives_absent_startup_data
#check floating_twiddle_width_alignment

#check coefficient_one_nonzero_execution
#check floating_coefficient_one_rotation
#check fixed_coeff_one_delivery
#check mask_error_mode_resolves
#check internal_error_label_resolves
#check dynamic_shift_pulse_delivery
#check packing_limit_examples

-- Real execution distinguishes the two arithmetic outputs and both shift paths.
#guard (execute usefulPassConfig () onePlusOneInputs 2).plus = some ⟨8, 2⟩
#guard (execute usefulPassConfig () onePlusOneInputs 2).minus = some ⟨8, 0⟩
#guard (execute usefulDynamicConfig () onePlusOneInputs 3).plus = some ⟨6, 2⟩
#guard (execute usefulDynamicConfig () shiftedOnePlusOneInputs 3).plus = some ⟨6, 1⟩

-- Enable controls the delayed validity payload while downstream arithmetic runs.
#guard (execute usefulPassConfig () disabledOnePlusOneInputs 2).plus = some ⟨8, 2⟩
#guard (execute usefulPassConfig () disabledOnePlusOneInputs 2).valid = some (some false)

-- Both banks carry the pulse to the same clock as the original arithmetic result.
#guard (execute pipelineWitnessConfig () pulseWitnessInputs 2).sync = some false
#guard (execute pipelineWitnessConfig () pulseWitnessInputs 2).plus = some ⟨8, 0⟩
#guard (execute pipelineWitnessConfig () pulseWitnessInputs 4).plus = some ⟨8, 2⟩
#guard (execute pipelineWitnessConfig () pulseWitnessInputs 4).valid = some (some true)

#guard (execute pipelineWitnessConfig () pulseWitnessInputs 4).sync = some true
#guard (execute roundingCarryConfig negativeOneCoefficientData carryInputs 8).overflow = some ⟨1, 1⟩

end Casper.ButterflyDirectFamily.PublicClient
