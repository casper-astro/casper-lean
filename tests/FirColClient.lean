import CasperLean.Candidates

namespace Casper.FirCol.PublicClient

example (p : Casper.FirCol.RawParams) := Casper.FirCol.configuration_coverage p
example (c : Casper.FirCol.Config) (r : Casper.FirCol.TapInheritance)
    (x : Casper.FirCol.Inputs) (s : Casper.FirTap.Lane → Casper.FirCol.Stream)
    (o : Casper.FirCol.Output) (t : Nat) :
    Casper.FirCol.execute c r x s o t = Casper.FirCol.spec c r x o t :=
  Casper.FirCol.execute_correct c r x s o t

example (c : Config) (r : TapInheritance) (x : Inputs)
    (sync : Casper.FirTap.Lane → Stream) (T : Nat) :
    (run c r x sync T).size = (if c.nInputs = 0 then 0 else 2 * c.nInputs + 2) ∧
      ∀ row ∈ run c r x sync T, row.size = T + 1 :=
  run_shape c r x sync T

example (c : Config) (r : TapInheritance) (x : Inputs)
    (sync : Casper.FirTap.Lane → Stream) (T : Nat) (o : Output) (t : Nat)
    (ho : o.present c) (ht : t ≤ T) :
    ((run c r x sync T)[Output.port c o - 1]?.bind (·[t]?)) =
      some (spec c r x o t) :=
  run_sample_optional c r x sync T o t ho ht

example (c : Config) (r : TapInheritance) (ty : InputTypes) (bits : InputBits)
    (sync : Casper.FirTap.Lane → Stream) (lane : Casper.FirTap.Lane) (t : Nat)
    (hn : 0 < c.nInputs) (hw : 0 < c.coeffWidth) :
    execute c r (typedInputs ty bits) sync (.sum lane) t =
      some (sumWord c r ty bits lane t) :=
  sum_word_contract c r ty bits sync lane t hn hw

example (c : Config) (r : TapInheritance) (x : Inputs)
    (sync : Casper.FirTap.Lane → Stream) (lane : Casper.FirTap.Lane) (s : Nat)
    (hn : 0 < c.nInputs) (hx : TotalInputs c x) :
    ∃ v, execute c r x sync (.sum lane) (s + sumLatency c) = some v ∧
      (tracedSum c r x lane).origins (s + sumLatency c) =
        some (originFrame (List.range c.nInputs) lane s) :=
  sum_delivery_with_identity c r x sync lane s hn hx

-- Exercise the general contracts as well as literal callback, hit and validation cases.
example (a : Args) : (readFields a).width =
    (a.lookup "coeff_bit_width").getD (number 25) := by rw [fallback_fields]

example (e : Environment) (s : Saved) (old : Drawing) (f : Fields)
    (hm : e.mask = "fir_col") :
    initializeGraph e s old (callback { f with count := number 2, width := number 0 }) =
      .failure .width s :=
  active_width_required _ _ _ _ hm 2 rfl (by decide) (le_refl (0 : Int))

example (hash : Hash) (f : Fields) :
    hit (save false hash (callback f)) hash (callback f) = true :=
  cache_round_trip false hash _

example : coefficientText true (.numeric "int64" 1 1 [.integer 9007199254740993]) =
    "bitshift(int64(2097152),32)+int64(1)" := by decide

example (d : DirectCode) (c : Config) :
    laneCode d c.coeffWidth c.coeffBP (.decimal "single" "0.125") =
      d "0.125" c.coeffWidth c.coeffBP :=
  (decimal_forwarding d c "single" "0.125").2.2

example : staleTrees (fun s => if s = .real then some ["latency"] else some ["csp_latency"]) 2 =
    [.real] := by decide

example (hash : Hash) (s : Saved) (a b : Args) (hne : a ≠ b)
    (h : s.snapshot = some (stateArgs b)) : hit s hash a = false :=
  typed_collision_misses s hash a b hne h

-- A constant hash forces a collision. Version and saved text admit numeric
-- equivalents, while the snapshot retains the class of the original edit.
example :
    let a : Args := [("coeff", number 7)]
    let b : Args := [("coeff", .numeric "uint8" 1 1 [.integer 7])]
    let s := save false (fun _ => 0) a
    let params : Key := (("defaults", directDefaults),
      [("coeff_text", .numeric "uint8" 1 1 [.integer 55])])
    let old := {s with
      version := some (.numeric "uint8" 1 1 [.integer 3])
      parameters := some params}
    hit old (fun _ => 0) a = true ∧ keyText a = keyText b ∧
      hit old (fun _ => 0) b = false := by decide

example : textEqual "12" (.stringScalar "12") = true ∧
    textEqual "12" (.numeric "uint16" 1 2 [.integer 49, .integer 50]) = true ∧
    textEqual "12" (.numeric "uint16" 2 1 [.integer 49, .integer 50]) = false ∧
    textEqual "" (.numeric "double" 0 0 []) = true ∧
    textEqual "" (.numeric "double" 1 0 []) = false := by decide

example :
    coefficientText true (.numeric "int64" 2 1 [.integer (-1), .integer 9007199254740993]) =
      "bitshift(int64([-1;2097152]),32)+int64([4294967295;1])" ∧
    coefficientText true (.numeric "uint64" 1 2 [.integer 0, .integer 18446744073709551615]) =
      "bitshift(uint64([0 4294967295]),32)+uint64([0 4294967295])" := by decide

example (p : RawParams) :
    let c := sourceConfig {p with coeff := CoefficientArray.column [7,-3,11]}
    [(tapSettings c 0).coefficient, (tapSettings c 1).coefficient,
      (tapSettings c 2).coefficient] = [7,-3,11] := rfl

example (k s : String) : (Value.other k [2,2,0] s).empty = true ∧
    (Value.other k [2,2,1] s).empty = false :=
  ⟨(empty_all_dimensions k s [] 0 0 []).2.1, (empty_all_dimensions k s [] 0 0 []).2.2.1⟩

example (x : Nat → Stream) (i t : Nat) :
    fromPhysical canonicalInputPorts x i .b t = x (2*i+2) t :=
  (physical_lane_exact canonicalInputPorts x i .b t).2.2

example (products : Nat → Stream) (t : Nat) :
    ((treeInputs 3 (fun _ => none) products t)[0]?.bind (·[t]?)) = some none :=
  (tree_input_rows 3 t t _ products le_rfl).2.1

example (ch : Children) (i h : Nat) (c : Config) (x : Casper.FirTap.Edit)
    (hr : reuseChild ch.workspace (.tap i) "casper_library_downconverter/fir_tap" false =
      .retain h true) :
    tapDraw ch i c x = some (initializeRetainedTap (ch.tapEnv i) (ch.tapSaved h)
      (ch.tapOld h) (tapCallback c x)) := by
  rw [tap_cache_policy, hr]

example : tapTextEqual "1" (.integral "double" 49) = true ∧
    tapTextEqual "1" (.integral "double" 50) = false := by decide

example (s t : String) (ds : List Nat) :
    tapTextEqual s (.raw "char" ds t) = true ↔
      ds = [if s = "" then 0 else 1, s.length] ∧ s = t := by
  simpa using tap_raw_text_iff s "char" t ds

example (s t : String) (ds : List Nat) :
    tapTextEqual s (.raw "string" ds t) = true ↔ ds = [1,1] ∧ s = t := by
  simpa using tap_raw_text_iff s "string" t ds

example : tapTextEqual "12" (.raw "uint16" [1,2] "[49 50]") = true ∧
    tapTextEqual "12" (.raw "uint16" [1,2] "[49 51]") = false :=
  ⟨tap_text_regressions.2.2.2.2.2.2.1, tap_text_regressions.2.2.2.2.2.2.2.1⟩

example (s k t : String) : tapTextEqual s (.decimal k t) = false :=
  (tap_text_exclusions s k t).1

-- Elaborate the complete public statements, keeping every argument and premise.
example := @Casper.FirCol.library_call_order
example := @Casper.FirCol.vector_lane_order
example := @Casper.FirCol.empty_all_dimensions
example := @Casper.FirCol.tree_input_rows
example := @Casper.FirCol.physical_lane_exact
example := @Casper.FirCol.tree_typed_cache
example := @Casper.FirCol.tap_text_comparison
example := @Casper.FirCol.tap_raw_text_iff
example := @Casper.FirCol.tap_text_exclusions
example := @Casper.FirCol.tap_text_regressions
example := @Casper.FirCol.retained_tap_hit_iff
example := @Casper.FirCol.retained_tap_order
example := @Casper.FirCol.retained_tap_regression
example := @Casper.FirCol.resolved_defaults
example := @Casper.FirCol.resolve_width_error
example := @Casper.FirCol.matrix_rejected
example := @Casper.FirCol.parent_names
example := @Casper.FirCol.parent_components
example := @Casper.FirCol.parent_wiring
example := @Casper.FirCol.drawing_order
example := @Casper.FirCol.callback_fields
example := @Casper.FirCol.library_defaults
example := @Casper.FirCol.get_first
example := @Casper.FirCol.fallback_fields
example := @Casper.FirCol.scalar_classification
example := @Casper.FirCol.vector_classification
example := @Casper.FirCol.validation_priority
example := @Casper.FirCol.wide_selection
example := @Casper.FirCol.vector_precision
example := @Casper.FirCol.orientation_and_precision
example := @Casper.FirCol.key_exact
example := @Casper.FirCol.sentinel_values
example := @Casper.FirCol.cache_hit_iff
example := @Casper.FirCol.collision_misses
example := @Casper.FirCol.ordered_args_injective
example := @Casper.FirCol.typed_collision_misses
example := @Casper.FirCol.save_fields
example := @Casper.FirCol.cache_round_trip
example := @Casper.FirCol.invalidation
example := @Casper.FirCol.failed_redraw_misses
example := @Casper.FirCol.inspect_exact
example := @Casper.FirCol.parsed_factor_exact
example := @Casper.FirCol.precise_factor_forwarding
example := @Casper.FirCol.decimal_forwarding
example := @Casper.FirCol.ordinary_integer_forwarding
example := @Casper.FirCol.assembled_lane
example := @Casper.FirCol.prepare_exact
example := @Casper.FirCol.mask_mismatch_priority
example := @Casper.FirCol.initialization_order
example := @Casper.FirCol.active_width_required
example := @Casper.FirCol.cache_preserves_old
example := @Casper.FirCol.redraw_order
example := @Casper.FirCol.finish_order
example := @Casper.FirCol.empty_initialization
example := @Casper.FirCol.active_initialization
example := @Casper.FirCol.stale_tree_policy
example := @Casper.FirCol.plan_exact
example := @Casper.FirCol.atom_and_shape
example := @Casper.FirCol.validated_vector
example := @Casper.FirCol.prepared_active
example := @Casper.FirCol.tree_callback_exact
example := @Casper.FirCol.tree_limits
example := @Casper.FirCol.tree_pair_and_tail
example := @Casper.FirCol.odd_delays_and_order
example := @Casper.FirCol.column_timing
example := @Casper.FirCol.expanded_tap_execution
example := @Casper.FirCol.expanded_column_correct
example := @Casper.FirCol.child_ports
example := @Casper.FirCol.generated_tree_execution
example := @Casper.FirCol.tree_sync_path
example := @Casper.FirCol.lane_selection
example := @Casper.FirCol.delegated_order
example := @Casper.FirCol.reuse_policy
example := @Casper.FirCol.tap_cache_policy
example := @Casper.FirCol.tree_cache_policy
example := @Casper.FirCol.legacy_tree_recreated
example := @Casper.FirCol.child_state_keys
example := @Casper.FirCol.plan_execution
example := @Casper.FirCol.default_resolution
example := @Casper.FirCol.validation_edges
example := @Casper.FirCol.resolve_negative_count
example := @Casper.FirCol.resolve_count_error
example := @Casper.FirCol.resolve_zero
example := @Casper.FirCol.resolve_active
example := @Casper.FirCol.sourceConfig_count
example := @Casper.FirCol.resolved_active_domain
example := @Casper.FirCol.resolved_active_positive
example := @Casper.FirCol.selected_coefficient
example := @Casper.FirCol.positive_request_admissible
example := @Casper.FirCol.positive_request_resolves
example := @Casper.FirCol.singleton_ignores_negative_add_latency
example := @Casper.FirCol.singleton_no_tree_settings
example := @Casper.FirCol.singleton_bypass
example := @Casper.FirCol.multiple_lane_product_wiring
example := @Casper.FirCol.tree_composition
example := @Casper.FirCol.configuration_coverage
example := @Casper.FirCol.drawing_sizes
example := @Casper.FirCol.executePrefix_correct
example := @Casper.FirCol.execute_correct
example := @Casper.FirCol.run_correct
example := @Casper.FirCol.resolved_contract
example := @Casper.FirCol.prefix_consistent
example := @Casper.FirCol.sum_presence_iff
example := @Casper.FirCol.sum_progress
example := @Casper.FirCol.internal_sync_irrelevant
example := @Casper.FirCol.sum_numeric_contract
example := @Casper.FirCol.sum_word_contract
example := @Casper.FirCol.product_user_rounding
example := @Casper.FirCol.full_precision_delivery
example := @Casper.FirCol.cell_history
example := @Casper.FirCol.sum_state_bridge
example := @Casper.FirCol.instrumentation_refines_execute
example := @Casper.FirCol.source_generated_order
example := @Casper.FirCol.traced_sum_shape
example := @Casper.FirCol.sum_identity
example := @Casper.FirCol.sum_delivery_with_identity
example := @Casper.FirCol.no_loss_duplicate_or_lane_reordering
example := @Casper.FirCol.no_duplicate_delivery_clock
example := @Casper.FirCol.no_frame_reordering
example := @Casper.FirCol.forward_delivery_with_identity
example := @Casper.FirCol.zero_coefficient_preserves_identity
example := @Casper.FirCol.equal_payloads_keep_every_identity
example := @Casper.FirCol.run_shape
example := @Casper.FirCol.output_order_membership
example := @Casper.FirCol.no_control_ports
example := @Casper.FirCol.forward_identity
example := @Casper.FirCol.forward_startup_has_no_origin
example := @Casper.FirCol.productive_zero_coefficient_witness
example := @Casper.FirCol.output_order_ports
example := @Casper.FirCol.run_sample_optional
example := @Casper.FirCol.optional_bubble_counterexample

end Casper.FirCol.PublicClient
