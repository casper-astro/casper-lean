import CasperLean.Candidates

namespace Casper.FirDblColClient
open Casper.FirDblCol

#check Casper.FirDblCol.generated_mask_contract
#check Casper.FirDblCol.saved_tree_contract
#check Casper.FirDblCol.lookup_contract
#check Casper.FirDblCol.fallback_contract
#check Casper.FirDblCol.parse_contract
#check Casper.FirDblCol.callback_reads
#check Casper.FirDblCol.source_complete
#check Casper.FirDblCol.source_control_expected_exact
#check Casper.FirDblCol.source_expected_exact
#check Casper.FirDblCol.source_positive_matched_plan
#check Casper.FirDblCol.source_zero_bypasses_coefficient_count
#check Casper.FirDblCol.source_negative_count_rejected
#check Casper.FirDblCol.invalid_lane_rejected
#check Casper.FirDblCol.active_width_required
#check Casper.FirDblCol.zero_width_before_cache
#check Casper.FirDblCol.planned_taps_have_ports
#check Casper.FirDblCol.ordered_key
#check Casper.FirDblCol.callback_key
#check Casper.FirDblCol.cache_iff
#check Casper.FirDblCol.save_contract
#check Casper.FirDblCol.expired_misses
#check Casper.FirDblCol.collision_misses
#check Casper.FirDblCol.source_cache_precedes_rebuild
#check Casper.FirDblCol.expression_contract
#check Casper.FirDblCol.exact_coefficient
#check Casper.FirDblCol.wide_contract
#check Casper.FirDblCol.tap_binding
#check Casper.FirDblCol.source_multilane_checked_interface_accepts
#check Casper.FirDblCol.prune_contract
#check Casper.FirDblCol.tree_reuse_contract
#check Casper.FirDblCol.tree_key_contract
#check Casper.FirDblCol.child_tree_contract
#check Casper.FirDblCol.child_tap_contract
#check Casper.FirDblCol.draw_on_miss
#check Casper.FirDblCol.run_contract
#check Casper.FirDblCol.redraw_contract
#check Casper.FirDblCol.lane_geometry
#check Casper.FirDblCol.tree_geometry
#check Casper.FirDblCol.generated_graph
#check Casper.FirDblCol.wiring_contract
#check Casper.FirDblCol.fixed_tree_contract
#check Casper.FirDblCol.stage_cell_contract
#check Casper.FirDblCol.level_contract
#check Casper.FirDblCol.source_back_bijection
#check Casper.FirDblCol.source_back_passthrough_restores_lane
#check Casper.FirDblCol.source_default_count_distinction
#check Casper.FirDblCol.resolved_tap
#check Casper.FirDblCol.source_single_lane_complete
#check Casper.FirDblCol.source_args_single_lane_complete
#check Casper.FirDblCol.complete_contract
#check Casper.FirDblCol.source_graph_contract
#check Casper.FirDblCol.single_column_interface
#check Casper.FirDblCol.initialized_pipeline_state
#check Casper.FirDblCol.pipeline_state_step
#check Casper.FirDblCol.add_last_state_connection
#check Casper.FirDblCol.mult_last_state_connection
#check Casper.FirDblCol.add_zero_latency_bypass
#check Casper.FirDblCol.mult_zero_latency_bypass
#check Casper.FirDblCol.forward_delivery
#check Casper.FirDblCol.sum_delivery
#check Casper.FirDblCol.sum_productive
#check Casper.FirDblCol.output_origins
#check Casper.FirDblCol.no_duplicate_events
#check Casper.FirDblCol.event_order
#check Casper.FirDblCol.finite_prefix_contract
#check Casper.FirDblCol.prefix_causality
#check Casper.FirDblCol.pair_numerical_contract
#check Casper.FirDblCol.coefficient_numerical_contract
#check Casper.FirDblCol.full_precision_exact
#check Casper.FirDblCol.productive_configuration_witness
#check Casper.FirDblCol.current_gap_delivery
#check Casper.FirDblCol.negative_routing_latency_witness
#check Casper.FirDblCol.zero_latency_witness
#check Casper.FirDblCol.current_gap_witness
#check Casper.FirDblCol.equal_payload_distinct_event_witness
#check Casper.FirDblCol.row_contract
#check Casper.FirDblCol.reduction_contract
#check Casper.FirDblCol.column_forward
#check Casper.FirDblCol.column_sum_contract
#check Casper.FirDblCol.column_delivery
#check Casper.FirDblCol.planned_column
#check Casper.FirDblCol.depth_minimal
#check Casper.FirDblCol.depth_step
#check Casper.FirDblCol.stage_has_drivers
#check Casper.FirDblCol.tree_last_cell
#check Casper.FirDblCol.row_present
#check Casper.FirDblCol.tree_productive
#check Casper.FirDblCol.column_productive
#check Casper.FirDblCol.changed_callback_draws
#check Casper.FirDblCol.empty_callback_clears
#check Casper.FirDblCol.planned_tap_prepares
#check Casper.FirDblCol.lane_connected
#check Casper.FirDblCol.resolved_column
#check Casper.FirDblCol.cell_connections
#check Casper.FirDblCol.fixed_tree_geometry
#check Casper.FirDblCol.evaluate_factor_contract
#check Casper.FirDblCol.accepted_plan_width
#check Casper.FirDblCol.config_fields
#check Casper.FirDblCol.source_tap_parameter_keys_valid
#check Casper.FirDblCol.source_mask_precedes_cache
#check Casper.FirDblCol.lane_inputs
#check Casper.FirDblCol.row_spec_contract
#check Casper.FirDblCol.forward_lane_contract

example (args : SourceArgs) (extra : Arguments) :
    parse (callback args ++ extra) = some args := callback_reads args extra

example (c : SourceControl) (xs : Arguments) :
    SourceControlExpected c xs (sourceDispatch c xs) := source_complete c xs

example (hash : HashFn) (a b : SourceArgs) (diff : a ≠ b) :
    cacheHit hash (saveColumn hash false (callback a) a) (callback b) b = false :=
  collision_misses hash a b diff

example (hash : HashFn) (s : Saved) (xs : Arguments) (a : SourceArgs)
    (h : cacheHit hash s xs a = true) :
    s.snapshot = some (stateArgs xs a) ∧
    s.parameters.bind (fun ps => ps.reverse.lookup "coeff_text") = some (.text (expression a)) :=
  ((cache_iff hash s xs a).mp h).2.2

example (a : SourceArgs) :
    (stateArgs (callback a) a).map Prod.fst =
      ["defaults","fir_draw_version","n_inputs","coeff","mult_latency","add_latency",
       "coeff_bit_width","coeff_bin_pt","first_stage_hdl","adder_imp","coeff_text"] := by
  rw [callback_key]
  rfl

example (x : Casper.FirDblTap.Scalar) :
    evaluateFactor (Casper.FirDblTap.coeffText true x) = some (emitted x) ∧
    Casper.FirDblTap.scalarValue (emitted x) = Casper.FirDblTap.scalarValue x :=
  ⟨(exact_coefficient x).1,(exact_coefficient x).2.1⟩

example : evaluateFactor (.shifted "uint64" 4294967295 4294967295) =
    some (.uint64 18446744073709551615) := by decide

example (c : SourceControl) (a : SourceArgs) (n : Int)
    (hm : c.maskType = "fir_dbl_col") (hn : a.lanes.number = some n)
    (hp : 0 < n) (hw : a.width.number = some 0) :
    sourceDispatch c (callback a) = .invalidWidth := zero_width_before_cache c a n hm hn hp hw

example (a : SourceArgs) (p : SourcePlan) (h : sourceResolve a = .graphPlan p) :
    sourceTapPortCounts p = (4,6) := planned_taps_have_ports a p h

example (p : SourcePlan) (h : 1 < p.laneCount) :
    sourceCheckedInterfaceAccepts (sourcePlanTreeKeys p) source_tree_mask_keys = true :=
  (source_multilane_checked_interface_accepts p h).2.2

example : pruneTrees 2 (some ["latency"]) (some ["csp_latency"]) = ["adder_tree1"] := by decide
example : pruneTrees 2 (some ["latency"]) (some []) = ["adder_tree1","adder_tree2"] := by decide

example (p : SourcePlan) (n : p.laneCount = 3) :
    ((fixedTree p 2).cells.map Cell.name) = ["addr1","dly2","addr3"] ∧
    ((fixedTree p 2).cells.map Cell.left) = ["din1","din3","addr1"] ∧
    ((fixedTree p 2).cells.map Cell.right) = [some "din2",none,some "dly2"] ∧
    (fixedTree p 2).syncDelay = some 4 ∧ (fixedTree p 0).syncDelay = none := by
  simp [fixedTree,n,depth,levels,stageCell,List.range_succ, show Nat.log2 2 = 1 by decide]
  decide

example {n : Nat} (i : Fin n) : sourceBackLane (sourceBackLane i) = i :=
  source_back_involution i

example (cfg : Config) (inputs : Inputs) (port : OutputPort) (t : Nat) :
    execute cfg inputs port t = specification cfg inputs port t :=
  complete_contract cfg inputs port t

example {n : Nat} (cfg : Fin n → Config) (x : ColumnInputs n) (pair : Pair)
    (lat a m t : Nat) (ha : ∀ i, (cfg i).addLatency = a) (hm : ∀ i, (cfg i).multLatency = m) :
    columnSum cfg x pair lat (t+(a+m)+depth n*lat) =
      treeSpec (depth n) (List.ofFn fun i =>
        (pairAt (cfg i) (routed x i) pair t).map Token.value) :=
  column_delivery cfg x pair lat a m t ha hm

example (a : SourceArgs) (p : SourcePlan) (x : Casper.FirDblTap.Scalar)
    (valid : sourceResolve a = .graphPlan p) (member : x ∈ a.coeff.values) :
    Casper.FirDblTap.prepare (Casper.FirDblTap.maskArgs (tapMask p x)) =
      .draw (Casper.FirDblTap.selectFeed (emitted x)) :=
  planned_tap_prepares a p x valid member

example (n : Nat) : n ≤ 2^(depth n) := (depth_minimal n _).mp (Nat.le_refl _)

example {n : Nat} (cfg : Fin n → Config) (x : ColumnInputs n)
    (pair : Pair) (lat a m t : Nat) (hn : 0 < n)
    (ha : ∀ i, (cfg i).addLatency = a) (hm : ∀ i, (cfg i).multLatency = m)
    (present : ∀ i port, x i port t ≠ none) :
    ∃ w, columnSum cfg x pair lat (t+(a+m)+depth n*lat) = some w :=
  column_productive cfg x pair lat a m t hn ha hm present

end Casper.FirDblColClient
