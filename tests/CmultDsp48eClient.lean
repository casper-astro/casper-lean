import CasperLean.Candidates

/- Public client: only the combined submitted-family API is imported. -/
namespace Casper.CmultDsp48e.Client

example : Structure.nodes.length = 48 := Structure.node_count

example : Structure.wires.length = 50 := Structure.edge_count

example (c : Cfg) : generatedDspCycles c = some 4 := generated_dsp_cycles c

example (c : Cfg) (h : Valid c) (input : Nat → Inputs) (t : Nat) :
    run c input t = spec c input t := run_contract c h input t

example (c : Cfg) (h : Valid c) (input : Inputs) :
    converterHardware c (normalize c input) = polynomial c.conjugated (normalize c input) :=
  converter_dsp_composition c h input

example (c : Cfg) (h : Valid c) (input : Nat → Inputs) (n : Nat) :
    run c input (n + latency c) = some ⟨n, contractValue c (input n)⟩ :=
  run_delivery c h input n

example (c : Cfg) (h : Valid c) (hf : c.fullPrecision = true)
    (input : Nat → Inputs) (q o : String) (t : Nat) :
    run { c with quantization := q, overflow := o } input t = run c input t :=
  full_precision_fixed_modes c h hf q o input t

#check Structure.public_interface
#check Structure.operand_routing
#check Structure.cascade_output_routing
#check Structure.dsp_register_alignment
#check Structure.latency_for_every_cast
#check Structure.both_casts_written

#check configuration_coverage
#check configuration_partition
#check source_failure_iff
#check source_acceptance_iff
#check cache_after_validation
#check negative_latency_rejected
#check all_valid_represented
#check parameterized_legal_witness
#check full_shape
#check custom_shape
#check dsp_composition
#check full_precision_exact
#check output_range
#check truncation_formula
#check truncation_remainder
#check normalized_sign_extension
#check normalized_converter_paths
#check converter_hardware_eq
#check converter_dsp_composition
#check product_headroom
#check full_precision_headroom
#check dsp_headroom
#check state_initial
#check state_step
#check state_delivery
#check run_contract
#check run_startup
#check run_delivery
#check run_origin
#check run_no_duplication
#check run_order
#check run_prefix
#check run_output_metadata
#check run_values
#check no_external_controls
#check productive_witness
#check full_precision_fixed_modes
#check saturation_and_flag
#check rounding_ties
#check conjugate_witness
#check full_precision_delivery
#check generated_topology
#check generated_public_interface
#check generated_input_settings
#check generated_output_settings
#check generated_cast_modes
#check generated_alu_settings
#check generated_extension_formats
#check generated_latency
#check generated_register_paths
#check generated_dsp_cycles
#check generated_timing_bridge
#check generated_constant_controls
#check run_generated_metadata

example (c : Cfg) (hp : c.fullPrecision = false) :
    generatedParameter c "cast_c_re" "overflow" = some c.overflow ∧
    generatedParameter c "cast_c_im" "quantization" = some c.quantization := by
  exact ⟨by simpa [hp] using (generated_cast_modes c).2.2.1,
         by simpa [hp] using (generated_cast_modes c).2.1⟩

#check full_precision_ignores_c
#check disabled_c_accepted_example
#check inputs_accepted_iff
#check scalar_cell_strcmp
#check typed_integer
#check active_integer_domain
#check exact_small_double
#check typed_latency_examples
#check first_key_wins
#check values_are_not_keys
#check full_edits_bypass
#check custom_edits_required
#check inactive_key
#check empty_fallback
#check cache_hit_iff
#check full_save_misses
#check custom_save_reuses
#check changed_key_misses
#check failed_write_invalidates
#check full_mask_active_only
#check bad_edit_preserves_cache
#check cell_full_example
#check mask_binding
#check redraw_contract
#check custom_mask_active
#check custom_delivery
#check custom_conversion
#check round_away_formula
#check round_even_formula
#check no_fractional_loss
#check flag_iff
#check saturate_formula
#check Structure.primitive_identities
#check Structure.dsp_configuration
#check Structure.complete_routes
#check generated_connectivity
#check generated_drawing_exact
#check saved_drawing_exact

#check edit_success_iff
#check custom_read_iff
#check redraw_valid
#check redraw_delivery

#check strcmp_on_iff
#check popup_text_exact
#check logical_edit
#check logical_latency
#check binary64_grid
#check annotation_rounding
#check annotation_half_steps
#check initializer_defaults_exact
#check get_var_missing
#check edit_result
#check mask_call_order
#check common_edit_order
#check state_args_exact
#check custom_key_injective
#check full_key_fields
#check retained_fallback
#check retained_supplied
#check saved_fields
#check retained_width_example
#check saved_userdata_exact
#check update_cached_iff
#check changed_custom_request
#check legacy_userdata_miss
#check hit_parameters
#check miss_failed
#check wrong_mask
#check input_diagnostic
#check custom_edit_failure
#check custom_error_order
#check char_full_empty_width
#check overflow_change_redraw
#check annotation_arguments
#check annotation_examples
#check invalid_cached_custom_width

example (v : MaskValue) : strcmpOn v = true ↔
    v = .text "on" ∨ v = .stringScalar "on" ∨ v = .cellText "on" := strcmp_on_iff v

example : readCommon [("cast_latency", .logical true)] = .ok { castLatency := 1 } ∧
    readCommon [("cast_latency", .logical false)] = .ok { castLatency := 0 } :=
  ⟨logical_latency true, logical_latency false⟩

example (env : Environment) (a old : Arguments) (c : Cfg)
    (hc : c.fullPrecision = false) (hs : env.ud.snapshot = some (stateArgs false old))
    (h : old ≠ a) : (updateDrawing env a c).1 ≠ .cached :=
  changed_custom_request env a old c hc hs h

example : annotationLatency { castLatency := 36028797018963968 } = 36028797018963968 :=
  annotation_half_steps.1

end Casper.CmultDsp48e.Client
