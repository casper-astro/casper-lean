import CasperLean.Candidates

namespace Casper.BusAdderTree.Client

open Casper.BusAdderTree Casper.HW

example (p : Config) : ConfigurationPartition p := full_configuration_partition p

example (p : Config) (r : Resolved) (h : resolve p = .ready r)
    (x : Nat → Nat → Nat) (miscIn : Nat → TV) (t : Nat) :
    run r (fullHistory x) (fun s => some (miscIn s)) t = publicSpec r x miscIn t :=
  (family_contract p r h x miscIn t).2

example (r : Resolved) (hr : r.Valid) (x : Nat → Nat → Nat) (s : Nat) :
    (dataExec r (fullHistory x) (s + totalLatency r)).isSome :=
  useful_output_every_frame r hr x s

example (r : Resolved) (hf : r.floating = false) (i : Nat) :
    retainedFloating true r i = false := (fixed_child_clears_mode r hf true i).2

example (r : Resolved) (hr : r.Valid) (hf : r.floating = true)
    (ho : r.nBusses % 2 = 1) (j : Fin r.lanes.length) (x : Nat → Nat → Nat) (s : Nat) :
    dataExec r (fullHistory x) (s + totalLatency r) =
      some (floatSpecOutput r x (s + totalLatency r)) :=
  (floating_odd_delivery r hr hf ho j x s).2.2.1

example (h : Key → Nat) (cs : List Check) (old : Drawing) :
    invoke h false true cs [("n_busses",scalar 2), ("dtypes",scalar 9)] old =
      ([.rejected (.dtype 1 9)], old) :=
  (precheck_preserves h false cs _ old _ (by decide)).1

example (h : Key → Nat) :
    sameState h (some ⟨scalar 3, some (h (stateArgs [])), some (stateArgs [("misc",.text "on")])⟩)
      [] = false := argument_change_misses h _ _ _ (by decide)

example : (readConfig [("float_type",.text "custom")]).floatType = 2 := by decide
example : (readConfig [("float_type",.numbers "single" 1 1 [2])]).floatType = 2 := by decide

example (v : String → Value) :
    (maskCall v).map Prod.fst =
      ["n_busses","n_bits","bin_pts","dtypes","add_latency","floating_point","float_type",
       "exp_width","frac_width","num_float_vec","first_stage_hdl","adder_imp","misc"] := by
  rw [callback_order]
  rfl

example : callbackWrites true "on" "custom" =
    [("float_type",true),("num_float_vec",true),("exp_width",true),("frac_width",true),
     ("n_bits",false),("bin_pts",false),("dtypes",false)] := callbacks_exact true "on" "custom"

example : callbackWrites false "off" "custom" = [("exp_width",true),("frac_width",true)] :=
  callbacks_exact false "off" "custom"

example : readConfig [] = fallbackDefaults := source_defaults_distinct.1

example (a : Args) : (stateArgs a).2 = a := by rw [state_args_exact]

example : (stateArgs (maskCall evaluatedMask)).2 =
    [("n_busses", .numbers "double" 1 1 [0]),
     ("n_bits", .numbers "double" 1 1 [8]),
     ("bin_pts", .numbers "double" 1 1 [0]),
     ("dtypes", .numbers "double" 1 1 [0]),
     ("add_latency", .numbers "double" 1 1 [1]),
     ("floating_point", .numbers "logical" 1 1 [0]),
     ("float_type", .numbers "double" 1 1 [1]),
     ("exp_width", .numbers "double" 1 1 [0]),
     ("frac_width", .numbers "double" 1 1 [0]),
     ("num_float_vec", .numbers "double" 1 1 [1]),
     ("first_stage_hdl", .text "on"),
     ("adder_imp", .text "Behavioral"),
     ("misc", .text "off")] := evaluated_mask_call_exact

example (hash : Key → Nat) (a : Args) (g : Option Resolved) :
    sameState hash (save hash false a g).cache a = true ∧
    sameState hash (save hash true a g).cache a = false := (save_exact hash a g).2.2

example (h : Key → Nat) (lib : Bool) (old : Drawing) (cs : List Check) :
    invoke h lib true cs [("n_bits",.numbers "double" 1 2 [8,7])] old =
      ([.rejected (.shape 2 4 4)],old) :=
  (precheck_preserves h lib cs _ old _ (by decide)).1

example (h : Key → Nat) (a : Args) (old : Drawing) (r : Resolved)
    (hr : resolve (readConfig a) = .ready r) (miss : sameState h old.cache a = false) :
    invoke h false true [] a (invoke h false true [] a old).2 =
      ([.check (stateArgs a), .hit], save h false a (some r)) :=
  (cache_round_trip h a old r hr miss).2

example (r : Resolved) (hr : r.Valid) :
    r.lanes.filter (fun a => a.dtype != 9) = r.lanes := (no_missing_expansion_port r hr).1

example (p : Config) (hf : p.floatFlag.enabled = true) :
    resolve {p with widths := [], binPts := [1,2], dtypes := [9], vectors := false} = resolve p :=
  disabled_descriptors_ignored p hf _ _ _ _

example (r : Resolved) (hr : r.Valid) (hf : r.floating = true) (k : Nat)
    (hk : r.nBusses = 2^k) (x : Nat → Nat → Nat) (s : Nat) :
    dataExec r (fullHistory x) (s+k*r.latency) = some (floatSpecOutput r x (s+k*r.latency)) :=
  (balanced_delivery r hr hf k hk x s).2

-- Instantiate the public laws at their full generality, including all controls.
example := @Casper.BusAdderTree.initialized_family_partition
example := @Casper.BusAdderTree.resolved_complete_contract
example := @Casper.BusAdderTree.resolved_valid
example := @Casper.BusAdderTree.cache_exact
example := @Casper.BusAdderTree.collision_miss
example := @Casper.BusAdderTree.typed_snapshot_examples
example := @Casper.BusAdderTree.child_request_exact
example := @Casper.BusAdderTree.child_overrides_exact
example := @Casper.BusAdderTree.precheck_order
example := @Casper.BusAdderTree.descriptor_order
example := @Casper.BusAdderTree.miss_redraw_order
example := @Casper.BusAdderTree.invalidated_misses
example := @Casper.BusAdderTree.all_floating_leaves_cast
example := @Casper.BusAdderTree.floating_complete_contract
example := @Casper.BusAdderTree.frame_output
example := @Casper.BusAdderTree.single_normalization
example := @Casper.BusAdderTree.custom_normalization
example := @Casper.BusAdderTree.floating_lanes
example := @Casper.BusAdderTree.config_ignores_disabled
example := @Casper.BusAdderTree.type_nine_rejected
example := @Casper.BusAdderTree.no_omitted_lanes
example := @Casper.BusAdderTree.redraw_delivery
example := @Casper.BusAdderTree.public_port_counts
example := @Casper.BusAdderTree.fixed_complete_contract
example := @Casper.BusAdderTree.fixed_pack_decodes
example := @Casper.BusAdderTree.floating_pack_decodes
example := @Casper.BusAdderTree.fixed_prefix_consistent
example := @Casper.BusAdderTree.floating_prefix_consistent
example := @Casper.BusAdderTree.constant_request_attributes
example := @Casper.BusAdderTree.pack_request_input_count
example := @Casper.BusAdderTree.misc_delay_request_attributes
example := @Casper.BusAdderTree.misc_delay_request_count
example := @Casper.BusAdderTree.fixed_component_numerical
example := @Casper.BusAdderTree.floating_primitive_numerical
example := @Casper.BusAdderTree.valid_float_format
example := @Casper.BusAdderTree.slice_exact
example := @Casper.BusAdderTree.component_inputs_exact
example := @Casper.BusAdderTree.floating_component_contract
example := @Casper.BusAdderTree.child_contributors
example := @Casper.BusAdderTree.fixed_event_value
example := @Casper.BusAdderTree.delivery_events
example := @Casper.BusAdderTree.delivery_clock_injective
example := @Casper.BusAdderTree.delivery_clock_order
example := @Casper.BusAdderTree.child_event_correspondence
example := @Casper.BusAdderTree.delivery_event_ids_nodup
example := @Casper.BusAdderTree.wires_exact
example := @Casper.BusAdderTree.child_latency_exact
example := @Casper.BusAdderTree.fixed_component_optional_presence
example := @Casper.BusAdderTree.misc_contract
example := @Casper.BusAdderTree.misc_optional_presence
example := @Casper.BusAdderTree.misc_delivery
example := @Casper.BusAdderTree.misc_startup
example := @Casper.BusAdderTree.fixed_component_startup
example := @Casper.BusAdderTree.floating_component_startup
example := @Casper.BusAdderTree.misc_request_latency_exact
example := @Casper.BusAdderTree.child_leaf_clock
example := @Casper.BusAdderTree.empty_priority
example := @Casper.BusAdderTree.one_bus_not_identity
example := @Casper.BusAdderTree.child_dvalid_omitted
example := @Casper.BusAdderTree.hit_preserves
example := @Casper.BusAdderTree.fixed_delivery
example := @Casper.BusAdderTree.floating_delivery
example := @Casper.BusAdderTree.ready_of_parameters
example := @Casper.BusAdderTree.fixed_configuration_witness
example := @Casper.BusAdderTree.floating_configuration_witness
example := @Casper.BusAdderTree.floating_zero_witness
example := @Casper.BusAdderTree.unsigned_productive_witness
example := @Casper.BusAdderTree.lookup_first
example := @Casper.BusAdderTree.read_config_exact
example := @Casper.BusAdderTree.parse_values
example := @Casper.BusAdderTree.isequal_number_exact
example := @Casper.BusAdderTree.selector_examples
example := @Casper.BusAdderTree.mask_table_exact
example := @Casper.BusAdderTree.numeric_enabled_iff
example := @Casper.BusAdderTree.text_enabled_iff
example := @Casper.BusAdderTree.text_empty_enabled
example := @Casper.BusAdderTree.text_control_enabled
example := @Casper.BusAdderTree.numeric_empty_enabled
example := @Casper.BusAdderTree.mask_first
example := @Casper.BusAdderTree.empty_check_order
example := @Casper.BusAdderTree.empty_check_preserves
example := @Casper.BusAdderTree.mask_default_empty
example := @Casper.BusAdderTree.rejected_examples
example := @Casper.BusAdderTree.child_error_examples
example := @Casper.BusAdderTree.fixed_normalization
example := @Casper.BusAdderTree.floating_nonpositive_repetition_empty
example := @Casper.BusAdderTree.shape_exact
example := @Casper.BusAdderTree.descriptor_success
example := @Casper.BusAdderTree.resolution_order
example := @Casper.BusAdderTree.child_validation_order
example := @Casper.BusAdderTree.expansion_step
example := @Casper.BusAdderTree.expansion_success_iff
example := @Casper.BusAdderTree.lanes_exact
example := @Casper.BusAdderTree.resolved_fields
example := @Casper.BusAdderTree.child_config_exact
example := @Casper.BusAdderTree.child_reuse
example := @Casper.BusAdderTree.requests_exact
example := @Casper.BusAdderTree.floating_child_float_enabled
example := @Casper.BusAdderTree.child_sync_is_constant
example := @Casper.BusAdderTree.every_input_expanded
example := @Casper.BusAdderTree.every_component_connected
example := @Casper.BusAdderTree.every_component_packed
example := @Casper.BusAdderTree.broadcast_scalar
example := @Casper.BusAdderTree.broadcast_nonscalar
example := @Casper.BusAdderTree.fixed_child_run_bridge
example := @Casper.BusAdderTree.packExec_eq_spec
example := @Casper.BusAdderTree.unpack_pack_roundtrip

end Casper.BusAdderTree.Client
