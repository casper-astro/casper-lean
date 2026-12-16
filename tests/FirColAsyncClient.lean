import CasperLean.Candidates

namespace CasperLean.FirColAsync.PublicClient

open CasperLean.FirColAsync

example (width : Nat) (fields : List Nat)
    (h : ∀ x ∈ fields, x < 2 ^ width) :
    unpackBus width fields.length (packBus width fields) = fields :=
  packed_bus_roundtrip width fields h

example (n i : Nat) (h : i < n) : reverseLane n (reverseLane n i) = i :=
  reverse_lane_involution n i h

example (n : Nat) (h : 0 < n) : (makeTree n).leaves = List.range n :=
  makeTree_leaves n h

-- Public API, including the complete exported initialization partition.
example (h : ColumnHash) (old : ColumnCache) (p : ColumnParams)
    (bad : old.snapshot ≠ some (columnKey p)) : columnHit h old p = false :=
  column_no_stale_hit h old p bad

example (c : ColumnConfig) (dv : Nat → Bool) (ha : c.asyncOps) :
    columnTreeEnable c dv = dv := by
  rw [(all_tree_common_enable c dv).2, ha]
  rfl

example (n : Nat) (hn : 0 < n) (d : Nat) :
    (makeTree n).height ≤ d ↔ n ≤ 2^d := tree_depth_nextpow2 n hn d

example (h : ColumnHash) (a b : ColumnParams) (ha : a.nInputs ≠ 0) (hb : b.nInputs = 0) :
    columnHit h (saveColumn h false a) b = false :=
  clear_after_active_save h a b ha hb

example (h : ColumnHash) :
    let p := {librarySeed with nInputs := 1, coefficients := [⟨1, 1⟩]}
    let old := saveColumn h false p
    let other := {p with coefficients := [⟨3, 2⟩]}
    planColumn "fir_col_async" h old {p with coefficients := [⟨2, 2⟩]} = .retain ∧
    planColumn "fir_col_async" h old other = .rebuild false (callbackArgs other) :=
  ⟨(dyadic_plan_regression h).2.1, (dyadic_plan_regression h).2.2.2⟩

example : exactColumnPolicies.sliceOffsets 4 8 0 = 24 ∧
    exactColumnPolicies.sliceOffsets 4 8 3 = 0 :=
  ⟨(msb_pair_offsets 2 8 0 (by decide)).1, (msb_pair_offsets 2 8 1 (by decide)).2⟩

example :
    let c := witnessColumnConfig 2 false false true 0 0
    let x : ColumnInput := ⟨fun _ => pairAtZero 0 0, fun _ => pairAtZero 0 0, 0x01020304, 0⟩
    inputPair c x false 0 = ⟨⟨1, 0⟩, ⟨2, 0⟩⟩ ∧
    inputPair c x false 1 = ⟨⟨3, 0⟩, ⟨4, 0⟩⟩ ∧
    (executeColumn c columnZeroInitial (fun _ => true) (fun _ => x) 1).sum =
      ⟨⟨4, 0⟩, ⟨6, 0⟩⟩ :=
  ⟨two_lane_packed_witness.2.1, two_lane_packed_witness.2.2.1,
   two_lane_packed_witness.2.2.2.2.1⟩

example : (makeTree 3).internalNodes.length = 3 ∧
    (makeTree 3).internalNodes[2]? = some (.delay (0, 1) (.leaf 2)) := by
  rw [three_lane_internal_nodes]
  decide

example (s d : TreeSite) (child : ReductionTree) (lane : Nat) :
    (ReductionTree.add s (.delay d child) (.leaf lane)).internalNodes =
      .add s (.delay d child) (.leaf lane) :: .delay d child :: child.internalNodes := by
  rw [internal_nodes_add, internal_nodes_delay, internal_nodes_leaf, List.append_nil]

example :
    let c := witnessColumnConfig 5 false true false 1 0
    let input := fun t : Nat => (⟨fun i => pairAtZero (if i = 4 ∧ t = 0 then 1 else 0) 0,
      fun _ => pairAtZero 0 0, 0, 0⟩ : ColumnInput)
    let slots := fun t => (columnState c columnZeroInitial (fun _ => true) input t).treeNodes.map
      (fun node => node 0)
    (slots 1)[4]? = some (some (pairAtZero 0 0)) ∧
    (slots 2)[4]? = some (some (pairAtZero 1 0)) := by
  let outer := fun xs : List (Option CasperLean.FirTapAsync.Pair) => xs[4]?
  exact ⟨congrArg outer five_lane_nested_delay_impulse.1,
    congrArg outer five_lane_nested_delay_impulse.2.1⟩

example (c : ColumnConfig) (initial : ColumnInitial) (dv : Nat → Bool)
    (input : Nat → ColumnInput) (t : Nat) :
    (columnState c initial dv input t).treeNodes.length = (stageEnables (makeTree c.size)).length := by
  simpa only [columnState, List.length_map] using
    congrArg List.length (internal_nodes_stage_enables (makeTree c.size))

example : (makeTree 6).internalNodes.length = 6 ∧
    (makeTree 6).internalNodes.drop 4 =
      [.delay (1, 1) (.add (0, 2) (.leaf 4) (.leaf 5)), .add (0, 2) (.leaf 4) (.leaf 5)] := by
  rw [six_lane_internal_nodes]
  decide

example : mixedColumnEnable 3 = false ∧ mixedColumnEnable 4 = true ∧
    (executeColumn (witnessColumnConfig 3 true true false 1 0) columnZeroInitial
      mixedColumnEnable mixedColumnInput 5).sum = pairAtZero 1 0 :=
  ⟨(regression_stall_schedule 3).mpr rfl, odd_delay_stall_separation.2.1,
    odd_delay_stall_separation.2.2.2.2.2.2.2⟩

#check CasperLean.FirColAsync.msb_pair_offsets
#check CasperLean.FirColAsync.raw_field_exact
#check CasperLean.FirColAsync.msb_lane_unpacking
#check CasperLean.FirColAsync.two_lane_packed_witness
#check CasperLean.FirColAsync.internal_nodes_leaf
#check CasperLean.FirColAsync.internal_nodes_delay
#check CasperLean.FirColAsync.internal_nodes_add
#check CasperLean.FirColAsync.five_lane_nested_delay_impulse
#check CasperLean.FirColAsync.internal_nodes_stage_enables
#check CasperLean.FirColAsync.three_lane_internal_nodes
#check CasperLean.FirColAsync.six_lane_internal_nodes
#check CasperLean.FirColAsync.regression_stall_schedule
#check CasperLean.FirColAsync.odd_delay_stall_separation
#check CasperLean.FirColAsync.cache_dyadic_value
#check CasperLean.FirColAsync.cache_dyadic_iff
#check CasperLean.FirColAsync.cache_vector_iff
#check CasperLean.FirColAsync.floating_vector_cache_iff
#check CasperLean.FirColAsync.coefficient_metadata_miss
#check CasperLean.FirColAsync.dyadic_plan_regression
#check CasperLean.FirColAsync.scalar_serialization
#check CasperLean.FirColAsync.integer_forwarding
#check CasperLean.FirColAsync.wide_selection
#check CasperLean.FirColAsync.active_validation
#check CasperLean.FirColAsync.direct_double_partition
#check CasperLean.FirColAsync.direct_double_zero_rejected
#check CasperLean.FirColAsync.body_partition
#check CasperLean.FirColAsync.before_cache_partition
#check CasperLean.FirColAsync.miss_dispatch
#check CasperLean.FirColAsync.configuration_partition
#check CasperLean.FirColAsync.zero_inputs_precede_all_body_checks
#check CasperLean.FirColAsync.mask_mismatch_precedes_empty
#check CasperLean.FirColAsync.negative_input_count_rejected
#check CasperLean.FirColAsync.resolved_active_count
#check CasperLean.FirColAsync.defaults_differ_only_input_type
#check CasperLean.FirColAsync.all_tree_common_enable
#check CasperLean.FirColAsync.doubled_tree_common_enable
#check CasperLean.FirColAsync.tap_enable_matches_child
#check CasperLean.FirColAsync.reverse_lane_in_range
#check CasperLean.FirColAsync.reverse_lane_involution
#check CasperLean.FirColAsync.reverse_lane_injective
#check CasperLean.FirColAsync.configured_column_coefficient_range
#check CasperLean.FirColAsync.defaults_complete
#check CasperLean.FirColAsync.lookup_contract
#check CasperLean.FirColAsync.callback_order
#check CasperLean.FirColAsync.ordered_column_key
#check CasperLean.FirColAsync.column_hit_iff
#check CasperLean.FirColAsync.column_miss_iff
#check CasperLean.FirColAsync.saved_column_contract
#check CasperLean.FirColAsync.expired_column_misses
#check CasperLean.FirColAsync.plan_column_contract
#check CasperLean.FirColAsync.zero_width_before_hit
#check CasperLean.FirColAsync.unpackDigits_length
#check CasperLean.FirColAsync.unpackDigits_packDigits
#check CasperLean.FirColAsync.packed_bus_roundtrip
#check CasperLean.FirColAsync.packDigits_bound
#check CasperLean.FirColAsync.packed_bus_width
#check CasperLean.FirColAsync.unpackBus_length
#check CasperLean.FirColAsync.encodeField_width
#check CasperLean.FirColAsync.rawField_width
#check CasperLean.FirColAsync.decodeField_format
#check CasperLean.FirColAsync.pairFields_length
#check CasperLean.FirColAsync.packedPairs_width
#check CasperLean.FirColAsync.scalar_input_routes
#check CasperLean.FirColAsync.bus_input_has_declared_format
#check CasperLean.FirColAsync.bus_slices_preserve_pair_order
#check CasperLean.FirColAsync.pairRound_length_le
#check CasperLean.FirColAsync.pairRound_length_lt
#check CasperLean.FirColAsync.pairRound_nonempty
#check CasperLean.FirColAsync.pairRound_leaves
#check CasperLean.FirColAsync.reduceForest_leaves
#check CasperLean.FirColAsync.reduceForest_length_le_one
#check CasperLean.FirColAsync.reduceForest_nonempty
#check CasperLean.FirColAsync.generatedForest_leaves
#check CasperLean.FirColAsync.generatedForest_singleton
#check CasperLean.FirColAsync.generatedTree_complete
#check CasperLean.FirColAsync.makeTree_leaves
#check CasperLean.FirColAsync.makeTree_leaf_count
#check CasperLean.FirColAsync.ReductionTree.addCount_leaves
#check CasperLean.FirColAsync.makeTree_adder_count
#check CasperLean.FirColAsync.UniformTree.height_eq
#check CasperLean.FirColAsync.pairRound_uniform
#check CasperLean.FirColAsync.reduceForest_uniform
#check CasperLean.FirColAsync.makeTree_uniform
#check CasperLean.FirColAsync.executeTree_contract
#check CasperLean.FirColAsync.generatedTree_contract
#check CasperLean.FirColAsync.nodeState_contract
#check CasperLean.FirColAsync.executeTree_prefix
#check CasperLean.FirColAsync.executeTree_uniform_all_true
#check CasperLean.FirColAsync.generatedTree_all_true
#check CasperLean.FirColAsync.pipeOut_always_at
#check CasperLean.FirColAsync.executeTree_constant_progress
#check CasperLean.FirColAsync.executeTree_map
#check CasperLean.FirColAsync.treeOrigins_value
#check CasperLean.FirColAsync.historyRead_preserves
#check CasperLean.FirColAsync.pipeOut_preserves
#check CasperLean.FirColAsync.treeOrigins_lanes_sublist
#check CasperLean.FirColAsync.generatedTree_origin_order
#check CasperLean.FirColAsync.generated_three_topology
#check CasperLean.FirColAsync.three_lane_aligned_clocks
#check CasperLean.FirColAsync.three_lane_continuous_clocks
#check CasperLean.FirColAsync.executeTree_zero_latency
#check CasperLean.FirColAsync.pairing_inventory
#check CasperLean.FirColAsync.pairRound_count
#check CasperLean.FirColAsync.forest_depth
#check CasperLean.FirColAsync.tree_depth_nextpow2
#check CasperLean.FirColAsync.pipe_at_origin
#check CasperLean.FirColAsync.origin_split
#check CasperLean.FirColAsync.tree_uniform_service
#check CasperLean.FirColAsync.sumLane_eq_spec
#check CasperLean.FirColAsync.sumPair_eq_spec
#check CasperLean.FirColAsync.graph_inventory
#check CasperLean.FirColAsync.graph_ports
#check CasperLean.FirColAsync.graph_taps
#check CasperLean.FirColAsync.graph_buses
#check CasperLean.FirColAsync.graph_enables
#check CasperLean.FirColAsync.graph_trees
#check CasperLean.FirColAsync.graph_sums
#check CasperLean.FirColAsync.graph_data
#check CasperLean.FirColAsync.public_output_order
#check CasperLean.FirColAsync.helper_cache_iff
#check CasperLean.FirColAsync.helper_ordered_key
#check CasperLean.FirColAsync.helper_fallbacks
#check CasperLean.FirColAsync.helper_callback_order
#check CasperLean.FirColAsync.tapOutputs_contract
#check CasperLean.FirColAsync.column_contract
#check CasperLean.FirColAsync.family_contract
#check CasperLean.FirColAsync.column_state_contract
#check CasperLean.FirColAsync.ColumnOutput.ext_fields
#check CasperLean.FirColAsync.tapOutputs_prefix
#check CasperLean.FirColAsync.column_prefix
#check CasperLean.FirColAsync.runColumnFamily_prefix
#check CasperLean.FirColAsync.column_output_shape
#check CasperLean.FirColAsync.flatMap_two_length
#check CasperLean.FirColAsync.laneNames_length
#check CasperLean.FirColAsync.column_public_shape
#check CasperLean.FirColAsync.column_graph_ports_and_children
#check CasperLean.FirColAsync.empty_column_family
#check CasperLean.FirColAsync.column_tap_latency
#check CasperLean.FirColAsync.column_tree_continuous_enable
#check CasperLean.FirColAsync.tapTerm_value
#check CasperLean.FirColAsync.column_source_identity
#check CasperLean.FirColAsync.tapTerm_lane
#check CasperLean.FirColAsync.columnOriginTree_order
#check CasperLean.FirColAsync.column_origin_order
#check CasperLean.FirColAsync.column_tap_always_delivery
#check CasperLean.FirColAsync.column_bypass_always_delivery
#check CasperLean.FirColAsync.column_sum_always_delivery
#check CasperLean.FirColAsync.column_bypass_lane_order
#check CasperLean.FirColAsync.column_productive_all_sizes
#check CasperLean.FirColAsync.tapTerm_always_delivery
#check CasperLean.FirColAsync.column_origin_always_delivery
#check CasperLean.FirColAsync.folded_origin_lanes
#check CasperLean.FirColAsync.column_complete_event_delivery
#check CasperLean.FirColAsync.column_tap_event_identity
#check CasperLean.FirColAsync.column_tap_input_service_progress
#check CasperLean.FirColAsync.column_tap_startup
#check CasperLean.FirColAsync.column_tap_hold
#check CasperLean.FirColAsync.witness_column_size
#check CasperLean.FirColAsync.legal_productive_configurations
#check CasperLean.FirColAsync.witness_one_coefficient
#check CasperLean.FirColAsync.witness_tap_config
#check CasperLean.FirColAsync.witness_scalar_product
#check CasperLean.FirColAsync.witness_sum_pair
#check CasperLean.FirColAsync.foldTree_congr_leaves
#check CasperLean.FirColAsync.witness_fold_nonzero
#check CasperLean.FirColAsync.nonzero_scalar_all_sizes
#check CasperLean.FirColAsync.doubled_async_column_aligned_identity
#check CasperLean.FirColAsync.doubled_async_column_aligned_value
#check CasperLean.FirColAsync.one_lane_packed_signed_witness
#check CasperLean.FirColAsync.complete_service_delivery
#check CasperLean.FirColAsync.column_service_progress
#check CasperLean.FirColAsync.combinational_column
#check CasperLean.FirColAsync.latency_contract
#check CasperLean.FirColAsync.sync_service
#check CasperLean.FirColAsync.tree_control_contract
#check CasperLean.FirColAsync.stage_enable_ports
#check CasperLean.FirColAsync.distinct_tree_inputs
#check CasperLean.FirColAsync.rebuild_inputs
#check CasperLean.FirColAsync.column_dispatch_fields
#check CasperLean.FirColAsync.tap_forwarding
#check CasperLean.FirColAsync.forwarded_coefficient
#check CasperLean.FirColAsync.selection_contract
#check CasperLean.FirColAsync.child_cache_dispatch
#check CasperLean.FirColAsync.column_initialization
#check CasperLean.FirColAsync.clear_stale_column
#check CasperLean.FirColAsync.tap_instance_outcome
#check CasperLean.FirColAsync.new_tap_outcome
#check CasperLean.FirColAsync.positive_width_tap
#check CasperLean.FirColAsync.column_no_stale_hit
#check CasperLean.FirColAsync.clear_after_active_save
#check CasperLean.FirColAsync.validated_tap_active
#check CasperLean.FirColAsync.redraw_outcome
#check CasperLean.FirColAsync.reuse_outcome
#check CasperLean.FirColAsync.failed_rebuild_misses
#check CasperLean.FirColAsync.aligned_service_order
end CasperLean.FirColAsync.PublicClient
