import CasperLean.Candidates

/- Public-client boundary: all family names must be available through the
generated pending-candidate import, without private proof-module imports. -/
namespace CasperLean.ComplexConjFull.Client

#check CasperLean.ComplexConjFull.resolve
#check CasperLean.ComplexConjFull.resolution_partition
#check CasperLean.ComplexConjFull.resolve_valid
#check CasperLean.ComplexConjFull.active_success
#check CasperLean.ComplexConjFull.child_valid
#check CasperLean.ComplexConjFull.pair_correct
#check CasperLean.ComplexConjFull.pair_fixed_decoded
#check CasperLean.ComplexConjFull.pair_fixed_residual
#check CasperLean.ComplexConjFull.pair_fixed_error_iff
#check CasperLean.ComplexConjFull.pair_floating_payload
#check CasperLean.ComplexConjFull.pair_floating_sign
#check CasperLean.ComplexConjFull.pair_floating_involution
#check CasperLean.ComplexConjFull.routing_bijection
#check CasperLean.ComplexConjFull.path_correct
#check CasperLean.ComplexConjFull.drawing_correct
#check CasperLean.ComplexConjFull.packed_fields
#check CasperLean.ComplexConjFull.output_width
#check CasperLean.ComplexConjFull.compile_interface
#check CasperLean.ComplexConjFull.compile_latency
#check CasperLean.ComplexConjFull.register_stage_history
#check CasperLean.ComplexConjFull.register_lane_projection
#check CasperLean.ComplexConjFull.complete_contract
#check CasperLean.ComplexConjFull.resolved_contract
#check CasperLean.ComplexConjFull.data_delivery
#check CasperLean.ComplexConjFull.startup
#check CasperLean.ComplexConjFull.event_origin
#check CasperLean.ComplexConjFull.no_duplication
#check CasperLean.ComplexConjFull.event_order
#check CasperLean.ComplexConjFull.all_events_delivered
#check CasperLean.ComplexConjFull.prefix_consistency
#check CasperLean.ComplexConjFull.public_metadata
#check CasperLean.ComplexConjFull.child_resolves
#check CasperLean.ComplexConjFull.imag_bus_eq_child_busExec
#check CasperLean.ComplexConjFull.imag_bus_eq_child_busSpec
#check CasperLean.ComplexConjFull.matlab_11_classes_and_values
#check CasperLean.ComplexConjFull.strcmp_positive_and_negative
#check CasperLean.ComplexConjFull.get_var_positive_and_negative
#check CasperLean.ComplexConjFull.ui_callbacks_exact
#check CasperLean.ComplexConjFull.beginBusRedraw_clears_cache
#check CasperLean.ComplexConjFull.invalidateState_clears_populated
#check CasperLean.ComplexConjFull.invalidateState_clears_saved
#check CasperLean.ComplexConjFull.casper_395_negative_lanes_preserve_wiring
#check CasperLean.ComplexConjFull.munge_limit_error_invalidates_cache
#check CasperLean.ComplexConjFull.duplicate_child_invalidates_cache
#check CasperLean.ComplexConjFull.preserved_munge_bin_pt_error_invalidates_saved_cache
#check CasperLean.ComplexConjFull.reuse_preserves_omitted_params
#check CasperLean.ComplexConjFull.expand_sameStateExact_class_sensitivity
#check CasperLean.ComplexConjFull.typed_clock_contract

example : resolve libraryDefaults = .ok none := library_empty

example : resolve initializerDefaults =
    .ok (some ⟨1, 18, 17, .fixed, .wrap, 1, 8, 24⟩) := initializer_active

example : pairExec .fixed ⟨4, 3, .wrap⟩ ⟨5, 8⟩ = .ok ⟨5, 8⟩ :=
  minimum_wrap_witness

example : pairExec .fixed ⟨4, 3, .saturate⟩ ⟨5, 8⟩ = .ok ⟨5, 7⟩ :=
  minimum_saturate_witness

example : pairExec .fixed ⟨4, 3, .flagError⟩ ⟨5, 8⟩ = .error .overflow :=
  minimum_error_witness

-- Distinct words expose lane order and the untouched real sign/value.
example : eval 16 (witnessCircuit .wrap) 0x1234 = .ok 0x1e3c := routing_witness

-- Wider input uses the actual MSB; the extra low nibble is not a new lane.
example : eval 20 (witnessCircuit .wrap) 0x1234f = .ok 0x1e3c := wide_input_witness

example (width : Nat) (c : Circuit) (hc : c.Valid) (hw : c.totalWidth ≤ width)
    (input : Nat → Option Nat) (t : Nat) :
    run width c input t = specification width c input t :=
  complete_contract width c hc hw input t

-- No valid-configuration hypothesis is needed for the whole frontend theorem.
example (r : RawConfig) (width : Nat) (input : Nat → Option Nat) (t : Nat) :
    executeResolved r width input t = resolvedSpecification r width input t :=
  resolved_contract r width input t

example (width : Nat) (c : Circuit) (hc : c.Valid) (input : Nat → Option Nat)
    (s bits current : Nat) (hs : input s = some bits)
    (hn : input (s + c.latency) = some current) :
    run width c input (s + c.latency) = some ⟨some s, busSpec width c bits⟩ :=
  data_delivery width c hc input s bits current hs hn

example (width : Nat) (c : Circuit) (hc : c.Valid) (input : Nat → Option Nat)
    (service : ∀ t, ∃ bits, input t = some bits) (s : Nat) :
    ∃ bits, input s = some bits ∧
      run width c input (s + c.latency) = some ⟨some s, busSpec width c bits⟩ :=
  all_events_delivered width c hc input service s

example (r : RawConfig) (hn : r.nInputs = 0) (width : Nat)
    (input : Nat → Option Nat) (t : Nat) : executeResolved r width input t = .ok [] :=
  empty_no_ports r hn width input t

example (r : RawConfig) (c : Circuit) (hr : resolve r = .ok (some c))
    (width : Nat) (hw : width < c.totalWidth) (input : Nat → Option Nat) (t : Nat) :
    executeResolved r width input t = .error (.inheritedWidth width c.totalWidth) :=
  narrow_input_rejected r c hr width hw input t

-- CASPER-395: negative n_inputs rejects before same_state and before delete_lines, preserving any cache.
example (env : HostEnv) (old : CacheState) (n : Int) (hn : n < 0) (rest : Args) :
    initializeBlock env old (("n_inputs", Casper.BusNegateFull.num n) :: rest) =
      .refused (.negativeLaneCount n) old :=
  casper_395_negative_lanes_preserve_wiring env old n hn rest

-- True Level-1 -> Level-0 composition through evaluated MATLAB args.
example (args : Args) (c : Circuit) (h : resolveArgs args = .ok (some c))
    (inputWidth : Nat) (hw : c.totalWidth ≤ inputWidth)
    (input : Nat → Option Nat) (t : Nat) :
    c.Valid ∧
    Casper.BusNegateFull.resolve (childRawConfig c) = .ok (some (childCircuit c)) ∧
    (∀ bits, imagOutputBus inputWidth c bits =
      Casper.BusNegateFull.busExec (childCircuit c) (imagBus inputWidth c bits)) ∧
    run inputWidth c input t = specification inputWidth c input t :=
  typed_clock_contract args c h inputWidth hw input t

end CasperLean.ComplexConjFull.Client
