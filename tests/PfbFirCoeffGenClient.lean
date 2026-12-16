import CasperLean.Candidates

/- Public API client: this file consumes the generated pending facade only.
The verifier compiles it after the canonical family capture and seal. -/
namespace Casper.PfbFirCoeffGen.Client

#check Casper.PfbFirCoeffGen.configuration_partition
#check Casper.PfbFirCoeffGen.empty_priority
#check Casper.PfbFirCoeffGen.validation_min_before_odd
#check Casper.PfbFirCoeffGen.raw_odd_rejection
#check Casper.PfbFirCoeffGen.raw_ram_layout_overflow
#check Casper.PfbFirCoeffGen.raw_munge_slice_limit
#check Casper.PfbFirCoeffGen.raw_ready
#check Casper.PfbFirCoeffGen.one_row_source_ready
#check Casper.PfbFirCoeffGen.phys_addr_bits_positive
#check Casper.PfbFirCoeffGen.layout_search_total
#check Casper.PfbFirCoeffGen.single_bank_layout_fits
#check Casper.PfbFirCoeffGen.source_layout_terminates
#check Casper.PfbFirCoeffGen.source_layout_stops
#check Casper.PfbFirCoeffGen.fwidth_sprintf_17g_contract
#check Casper.PfbFirCoeffGen.bohamwin_canonical_dispatch
#check Casper.PfbFirCoeffGen.all_advertised_windows_supported
#check Casper.PfbFirCoeffGen.pfb_fir_window_fallback_complete
#check Casper.PfbFirCoeffGen.quantize_bounds
#check Casper.PfbFirCoeffGen.quantize_exact
#check Casper.PfbFirCoeffGen.quantize_no_uint64_clipping
#check Casper.PfbFirCoeffGen.quantize_signed_roundtrip
#check Casper.PfbFirCoeffGen.lowBitsMask_exact
#check Casper.PfbFirCoeffGen.doubles2unsigned_w55_exact
#check Casper.PfbFirCoeffGen.doubles2unsigned_w64_exact
#check Casper.PfbFirCoeffGen.doubles2unsigned_wide_negative_exact
#check Casper.PfbFirCoeffGen.computeFolded_iff_quantized_symmetric
#check Casper.PfbFirCoeffGen.folded_quantize_eq_direct
#check Casper.PfbFirCoeffGen.source_reversed_half_global_index
#check Casper.PfbFirCoeffGen.explicit_AB_address_implementations
#check Casper.PfbFirCoeffGen.bank_write_decode_no_onehot_rom
#check Casper.PfbFirCoeffGen.rom_plan_unused_add_latency
#check Casper.PfbFirCoeffGen.unused_add_latency
#check Casper.PfbFirCoeffGen.phase_zero_wiring
#check Casper.PfbFirCoeffGen.unfolded_wiring
#check Casper.PfbFirCoeffGen.sourceNodes_nodup
#check Casper.PfbFirCoeffGen.sourceNodes_mem_iff
#check Casper.PfbFirCoeffGen.sourceWires_nodup
#check Casper.PfbFirCoeffGen.sourceWires_endpoints_in_sourceNodes
#check Casper.PfbFirCoeffGen.sourceWires_complete_spec
#check Casper.PfbFirCoeffGen.public_output_drivers_complete
#check Casper.PfbFirCoeffGen.source_netlist_complete
#check Casper.PfbFirCoeffGen.matlab_value_equality_contracts
#check Casper.PfbFirCoeffGen.strcmp_and_get_var_contracts
#check Casper.PfbFirCoeffGen.invalidate_state_clears_general_cache
#check Casper.PfbFirCoeffGen.rom_invalidation_clears_general_cache
#check Casper.PfbFirCoeffGen.cache_lifecycle_contracts
#check Casper.PfbFirCoeffGen.reuse_block_preserves_omitted_params
#check Casper.PfbFirCoeffGen.callback_short_circuit_contracts
#check Casper.PfbFirCoeffGen.counter_history
#check Casper.PfbFirCoeffGen.phase_zero_counter_eq
#check Casper.PfbFirCoeffGen.port_refinement
#check Casper.PfbFirCoeffGen.run_contract
#check Casper.PfbFirCoeffGen.packed_roundtrip
#check Casper.PfbFirCoeffGen.pipeline_alignment
#check Casper.PfbFirCoeffGen.event_identity_injective
#check Casper.PfbFirCoeffGen.productive_delivery
#check Casper.PfbFirCoeffGen.unbounded_progress
#check Casper.PfbFirCoeffGen.deep_bank_aligned
#check Casper.PfbFirCoeffGen.asymmetric_window_exact_unfolded
#check Casper.PfbFirCoeffGen.direct_coefficients_both_modes
#check Casper.PfbFirCoeffGen.productive_witness
#check Casper.PfbFirCoeffGen.productive_witness_source_geometry
#check Casper.PfbFirCoeffGen.runtime_witness_valid
#check Casper.PfbFirCoeffGen.event_count_prefix
#check Casper.PfbFirCoeffGen.resolved_coefficients_contract
#check Casper.PfbFirCoeffGen.resolved_packed_values
#check Casper.PfbFirCoeffGen.bank_readonly_composition
#check Casper.PfbFirCoeffGen.reset_stall_policy_witness
#check Casper.PfbFirCoeffGen.reset_stall_state_witness

example (r : Casper.PfbFirCoeffGen.RawConfig) (h : r.taps = 0) :
    Casper.PfbFirCoeffGen.plan r = .empty :=
  Casper.PfbFirCoeffGen.empty_priority r h

example (policy : Casper.PfbFirCoeffGen.ResetPolicy)
    (c : Casper.PfbFirCoeffGen.Config) (rom : Casper.PfbFirCoeffGen.ROM c)
    (initialData : α) (data : Nat → α) (sync en : Nat → Bool) (t : Nat) :
    Casper.PfbFirCoeffGen.run policy c rom initialData data sync en t =
      Casper.PfbFirCoeffGen.specification policy c rom initialData data sync en t :=
  Casper.PfbFirCoeffGen.run_contract policy c rom initialData data sync en t

example (policy : Casper.PfbFirCoeffGen.ResetPolicy)
    (c : Casper.PfbFirCoeffGen.Config) (hv : c.Valid)
    (coefficients : Casper.PfbFirCoeffGen.Coefficients)
    (hmode : c.folded = Casper.PfbFirCoeffGen.computeFolded c coefficients)
    (initialData : α) (data : Nat → α) (sync en : Nat → Bool)
    (t : Nat) (ht : c.latency ≤ t) :
    Casper.PfbFirCoeffGen.unpackWords c.width c.count
      (Casper.PfbFirCoeffGen.run policy c
        (Casper.PfbFirCoeffGen.resolveROM c coefficients) initialData data sync en t).coefficients.toNat =
    (List.range c.count).map (fun j =>
      Casper.PfbFirCoeffGen.quantize c.width
        (coefficients (Casper.PfbFirCoeffGen.columnIndex c j
          (Casper.PfbFirCoeffGen.phaseSpec policy c sync en (t - c.latency)))).1
        (coefficients (Casper.PfbFirCoeffGen.columnIndex c j
          (Casper.PfbFirCoeffGen.phaseSpec policy c sync en (t - c.latency)))).2) :=
  Casper.PfbFirCoeffGen.direct_coefficients_both_modes policy c hv coefficients hmode
    initialData data sync en t ht

example (c : Casper.PfbFirCoeffGen.Config) :
    (Casper.PfbFirCoeffGen.sourceNodes c).Nodup ∧
    (Casper.PfbFirCoeffGen.sourceWires c).Nodup ∧
    (∀ w ∈ Casper.PfbFirCoeffGen.sourceWires c,
      w.1.1 ∈ Casper.PfbFirCoeffGen.sourceNodes c ∧
      w.2.1 ∈ Casper.PfbFirCoeffGen.sourceNodes c) :=
  let h := Casper.PfbFirCoeffGen.source_netlist_complete c
  ⟨h.1, h.2.1, h.2.2.1⟩

end Casper.PfbFirCoeffGen.Client
