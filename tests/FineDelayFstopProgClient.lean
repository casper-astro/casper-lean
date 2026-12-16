import CasperLean.Candidates

/- Public client: the only family support module importing the combined API. -/
namespace Casper.Blocks.FineDelayFstopProg.Client

example (r : RawConfig) :
    resolution r = .invalidGeometry ∨ resolution r = .missingSincosPorts ∨
      resolution r = .vendorResolution ∨ resolution r = .populated :=
  configurations_exhaustive r

example (c : Config) (table : Table c.thetaBits c.sineCosBits)
    (u : Nat → Input c) (lane : Fin c.lanes) (j : Nat) :
    ((execute c table u (j + 9)).data lane).isSome = ((u j).data lane).isSome :=
  output_presence c table u lane j

example (w : Nat) (x : ComplexWord) :
    unpack w (pack w x) = ⟨x.re % modulus w, x.im % modulus w⟩ :=
  unpack_pack w x

#check Casper.Blocks.FineDelayFstopProg.complete_contract
#check Casper.Blocks.FineDelayFstopProg.Control.control_contract
#check Casper.Blocks.FineDelayFstopProg.Control.sync_output_identity
#check Casper.Blocks.FineDelayFstopProg.unbounded_progress
#check Casper.Blocks.FineDelayFstopProg.productive_witness
#check Casper.Blocks.FineDelayFstopProg.no_duplication
#check Casper.Blocks.FineDelayFstopProg.no_reordering
#check Casper.Blocks.FineDelayFstopProg.truncation_error

example (c : Config) (table : Table c.thetaBits c.sineCosBits)
    (u : Nat → PackedInput c) (lane : Fin c.lanes) (t : Nat) (e : Event Nat)
    (h : (executePacked c table u t).data lane = some e) :
    e.payload < modulus (2 * c.fftBits) :=
  packed_output_width c table u lane t e h

example (lanes : Nat) : (drawingEdges lanes).length = 48 * lanes + 2 :=
  drawing_edge_count lanes

#check Casper.Blocks.FineDelayFstopProg.packed_output_contract
#check Casper.Blocks.FineDelayFstopProg.integral_configuration_resolves
#check Casper.Blocks.FineDelayFstopProg.full_precision_headroom
#check Casper.Blocks.FineDelayFstopProg.Control.all_state_widths

example (c : Config) : ResolvedInputWidths c (fun _ => 2 * c.fftBits) :=
  resolved_widths_uniform c

example (c : Config) (table : Table c.thetaBits c.sineCosBits)
    (widths : Fin c.lanes → Nat) (u : Nat → ResolvedPackedInput c widths)
    (lane : Fin c.lanes) (j : Nat) :
    ((executeResolvedPacked c table widths u (j + 9)).data lane).isSome =
      ((u j).data lane).isSome :=
  resolved_packed_output_presence c table widths u lane j

example (c : Config) (table : Table c.thetaBits c.sineCosBits)
    (widths : Fin c.lanes → Nat) (u : Nat → ResolvedPackedInput c widths)
    (lane : Fin c.lanes) (t : Nat) (e : Event Nat)
    (h : (executeResolvedPacked c table widths u t).data lane = some e) :
    e.payload < modulus (2 * c.fftBits) :=
  resolved_packed_output_width c table widths u lane t e h

#check Casper.Blocks.FineDelayFstopProg.unpackWithWidth
#check Casper.Blocks.FineDelayFstopProg.unpackWithWidth_uniform
#check Casper.Blocks.FineDelayFstopProg.wide_input_slice_witness
#check Casper.Blocks.FineDelayFstopProg.overlapping_input_slice_witness
#check Casper.Blocks.FineDelayFstopProg.resolved_packed_output_contract
#check Casper.Blocks.FineDelayFstopProg.resolved_packed_sync_contract
#check Casper.Blocks.FineDelayFstopProg.resolved_uniform_adapter

example (c : Context) (args : Args) (hm : c.correctMask = false) :
    planDisposition c args ≠ .cachedNoop := mask_blocks_saved_hit c args hm

example (c : Context) :
    planDisposition c (callback (fieldsOf ⟨2,6,4,3,3,3⟩)) = .invalid .fringeGeometry :=
  non_power_two_rejected c

example (p : PeriodInfo) (h : supportsExplicit p = false) (hd : p.defaultValue = "off") :
    periodToken p = "on" := checkbox_period p h (.inr hd)

example (old : Saved) (key : Args) (hash : Option Nat)
    (h : old.snapshot ≠ some (argCell (keyArgs key))) :
    hit old (keyArgs key) hash = false := collision_miss old key hash h

#check Casper.Blocks.FineDelayFstopProg.binarySize_iff
#check Casper.Blocks.FineDelayFstopProg.geometry_iff
#check Casper.Blocks.FineDelayFstopProg.validation_order
#check Casper.Blocks.FineDelayFstopProg.populated_iff
#check Casper.Blocks.FineDelayFstopProg.geometry_boundary_examples
#check Casper.Blocks.FineDelayFstopProg.ceilLog2_power
#check Casper.Blocks.FineDelayFstopProg.exact_counter_widths
#check Casper.Blocks.FineDelayFstopProg.mask_precedes_redraw
#check Casper.Blocks.FineDelayFstopProg.redraw_partition
#check Casper.Blocks.FineDelayFstopProg.validated_counter_contract
#check Casper.Blocks.FineDelayFstopProg.version_contract
#check Casper.Blocks.FineDelayFstopProg.snapshot_contract
#check Casper.Blocks.FineDelayFstopProg.numeric_class_contract
#check Casper.Blocks.FineDelayFstopProg.nested_class_and_nan
#check Casper.Blocks.FineDelayFstopProg.callback_key_order
#check Casper.Blocks.FineDelayFstopProg.saved_mask_arguments
#check Casper.Blocks.FineDelayFstopProg.first_key_wins
#check Casper.Blocks.FineDelayFstopProg.ignore_value_positions
#check Casper.Blocks.FineDelayFstopProg.callback_resolves
#check Casper.Blocks.FineDelayFstopProg.fallback_resolves
#check Casper.Blocks.FineDelayFstopProg.field_conversion
#check Casper.Blocks.FineDelayFstopProg.attribute_cases
#check Casper.Blocks.FineDelayFstopProg.hit_iff
#check Casper.Blocks.FineDelayFstopProg.save_contract
#check Casper.Blocks.FineDelayFstopProg.save_hit_iff
#check Casper.Blocks.FineDelayFstopProg.collision_miss
#check Casper.Blocks.FineDelayFstopProg.parameters_ignored
#check Casper.Blocks.FineDelayFstopProg.last_saved_duplicate
#check Casper.Blocks.FineDelayFstopProg.skip_write_iff
#check Casper.Blocks.FineDelayFstopProg.ordinary_write
#check Casper.Blocks.FineDelayFstopProg.parameter_class_examples
#check Casper.Blocks.FineDelayFstopProg.empty_guard_iff
#check Casper.Blocks.FineDelayFstopProg.validation_first
#check Casper.Blocks.FineDelayFstopProg.template_iff
#check Casper.Blocks.FineDelayFstopProg.reuse_iff
#check Casper.Blocks.FineDelayFstopProg.mask_blocks_saved_hit
#check Casper.Blocks.FineDelayFstopProg.non_power_two_rejected
#check Casper.Blocks.FineDelayFstopProg.guard_lifetime
#check Casper.Blocks.FineDelayFstopProg.early_preservation
#check Casper.Blocks.FineDelayFstopProg.failure_clears_cache
#check Casper.Blocks.FineDelayFstopProg.successful_redraw
#check Casper.Blocks.FineDelayFstopProg.missing_ports_no_save
#check Casper.Blocks.FineDelayFstopProg.reference_contract
#check Casper.Blocks.FineDelayFstopProg.reuse_paths
#check Casper.Blocks.FineDelayFstopProg.reuse_examples
#check Casper.Blocks.FineDelayFstopProg.period_paths
#check Casper.Blocks.FineDelayFstopProg.explicit_enum_iff
#check Casper.Blocks.FineDelayFstopProg.checkbox_period
#check Casper.Blocks.FineDelayFstopProg.enum_period
#check Casper.Blocks.FineDelayFstopProg.token_examples
#check Casper.Blocks.FineDelayFstopProg.fringe_counter_alignment
#check Casper.Blocks.FineDelayFstopProg.channel_and_rate_settings
#check Casper.Blocks.FineDelayFstopProg.phase_and_output_settings
#check Casper.Blocks.FineDelayFstopProg.control_settings
#check Casper.Blocks.FineDelayFstopProg.generated_drawing
#check Casper.Blocks.FineDelayFstopProg.shared_inventory
#check Casper.Blocks.FineDelayFstopProg.interface_inventory
#check Casper.Blocks.FineDelayFstopProg.sincos_contract
#check Casper.Blocks.FineDelayFstopProg.lane_inventory
#check Casper.Blocks.FineDelayFstopProg.all_lane_wires
#check Casper.Blocks.FineDelayFstopProg.drawing_on_redraw
#check Casper.Blocks.FineDelayFstopProg.source_counter_geometry
#check Casper.Blocks.FineDelayFstopProg.nonpositive_inputs_rejected
#check Casper.Blocks.FineDelayFstopProg.insufficient_frame_rejected
#check Casper.Blocks.FineDelayFstopProg.zero_depth_obstruction
#check Casper.Blocks.FineDelayFstopProg.unlatched_theta_data_witness
#check Casper.Blocks.FineDelayFstopProg.Control.live_theta_load_witness
#check Casper.Blocks.FineDelayFstopProg.Control.quiet_pulse_exact

/- The public redraw API also exposes the child and the cache transitions. -/
example (c : Context) (args : Args) (hr : ready c args)
    (changed : c.saved.snapshot ≠ some (argCell (keyArgs args))) :
    planDisposition c args = .redraw (resolution (rawFields (resolveFields args))) :=
  changed_snapshot_redraw c args hr changed

example (h : Nat) (args : Args) :
    hit {save false h args with version := some (scalar "uint32" 3)} (keyArgs args) (some h) = true :=
  updated_key_hit h args "uint32" (by decide)

example (c : Config) (i : Nat) :
    (request c ⟨"off", none⟩ (.lane i .fringeCount)).settings =
      [("cnt_type","Free Running"),("n_bits",toString c.thetaBits),("bin_pt","0"),
       ("arith_type","Unsigned"),("cnt_by_val","1"),("operation","Up"),
       ("explicit_period","on"),("period","1"),("load_pin","on"),("en","on")] := by
  rw [generated_checkbox c _ i (by decide) (by decide)]

example (r : RawConfig) (hg : validateGeometry r = none) :
    (sourceConfig r 0 0).terminal + 1 =
      (sourceConfig r 0 0).fftLength / (sourceConfig r 0 0).lanes := by
  have h := (source_counter_geometry r 0 0 hg).2.2.2
  exact h.2.trans h.1

#check Casper.Blocks.FineDelayFstopProg.ordered_cell
#check Casper.Blocks.FineDelayFstopProg.empty_outcomes
#check Casper.Blocks.FineDelayFstopProg.updated_key_hit
#check Casper.Blocks.FineDelayFstopProg.legacy_miss
#check Casper.Blocks.FineDelayFstopProg.typed_callback_collision
#check Casper.Blocks.FineDelayFstopProg.typed_defaults_collision
#check Casper.Blocks.FineDelayFstopProg.ready_decision
#check Casper.Blocks.FineDelayFstopProg.redraw_then_recheck
#check Casper.Blocks.FineDelayFstopProg.changed_snapshot_redraw
#check Casper.Blocks.FineDelayFstopProg.redraw_graph_contract
#check Casper.Blocks.FineDelayFstopProg.generated_checkbox
#check Casper.Blocks.FineDelayFstopProg.accepted_counter_run
#check Casper.Blocks.FineDelayFstopProg.latency_alignment
#check Casper.Blocks.FineDelayFstopProg.invalidate_contract
#check Casper.Blocks.FineDelayFstopProg.munge_paths
#check Casper.Blocks.FineDelayFstopProg.sincos_lifecycle
#check Casper.Blocks.FineDelayFstopProg.complete_initializer

#check Casper.Blocks.FineDelayFstopProg.numeric_classes_exact
#check Casper.Blocks.FineDelayFstopProg.supported_scalar
#check Casper.Blocks.FineDelayFstopProg.character_array_comparison
#check Casper.Blocks.FineDelayFstopProg.utf16_character_row
#check Casper.Blocks.FineDelayFstopProg.character_code_examples
#check Casper.Blocks.FineDelayFstopProg.singleton_shapes
#check Casper.Blocks.FineDelayFstopProg.direct_lookup_precedence
#check Casper.Blocks.FineDelayFstopProg.munge_direct_override
#check Casper.Blocks.FineDelayFstopProg.munge_nested_defaults
#check Casper.Blocks.FineDelayFstopProg.munge_outer_override

example : numericClass "int16" = true :=
  (numeric_classes_exact _).mpr (by decide)

example : readInteger (scalar "int16" 17) = 17 :=
  (supported_scalar "int16" (by decide) 17).2.1

example (d e : List Nat) (x y : List Atom) :
    equalN [.array "char" d x] [.array "logical" e y] = true ↔ d = e ∧ x = y :=
  (character_array_comparison "logical" (by decide) d e x y).1

example : chars "😀" = [.array "char" [1,2] [.integer 55357,.integer 56832]] :=
  utf16_character_row "😀"

example : equalN (chars "A") (number 65) = true :=
  character_code_examples.2.2.2.1

example : equalN (number 65) [.array "char" [1,1] [.integer 65]] = true :=
  singleton_shapes.2.1

example (v : Value) (xs : Args) :
    getVarRecursive "munge" (("other",number 1) :: ("munge",v) :: xs) = some v :=
  direct_lookup_precedence "munge" [("other",number 1)] xs v (by simp)

example (v : Value) :
    munge false [("defaults",v),("munge",chars "unmask")] = [.unlink,.removeMask] :=
  (munge_direct_override [("defaults",v)] [] (by simp)).1

example :
    munge false [("defaults",argCell [("munge",chars "unmask")])] = [.unlink,.removeMask] :=
  munge_nested_defaults.1

example :
    munge false [("defaults",argCell [("munge",chars "unmask")]),("munge",chars "unknown")] =
      [.unlink] :=
  munge_outer_override.2.2.1

#check Casper.Blocks.FineDelayFstopProg.defaults_depth_sufficient
#check Casper.Blocks.FineDelayFstopProg.nested_defaults_first
#check Casper.Blocks.FineDelayFstopProg.munge_defaults_depth
#check Casper.Blocks.FineDelayFstopProg.munge_defaults_order

example (v : Value) :
    lookupDefaults "munge" (v.length + 1) v = lookupDefaults "munge" v.length v :=
  defaults_depth_sufficient "munge" v _ _ (Nat.le_succ _) (Nat.le_refl _)

example (shape : List Nat) (arity : Nat) (xs first second : Value)
    (h : encodedPairs (arity / 2) xs =
      [(chars "defaults",first),(chars "defaults",second)]) :
    getVarRecursive "munge" [("defaults",.cell shape arity :: xs)] =
      getVarRecursive "munge" [("defaults",first)] := by
  apply nested_defaults_first shape arity xs first [] [(chars "defaults",second)] h
  · simp only [List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
      forall_const, and_true]
    decide
  · simp

example (depth : Nat) :
    munge false [("defaults",Nat.repeat (fun v => argCell [("defaults",v)]) depth
      (argCell [("munge",chars "unmask")]))] = [.unlink,.removeMask] :=
  munge_defaults_depth depth

example :
    munge false [("defaults",argCell [
      ("defaults",argCell [("munge",chars "unmask")]),
      ("defaults",argCell [("munge",chars "ignore")])])] = [.unlink,.removeMask] :=
  munge_defaults_order.1

example :
    munge false [("defaults",argCell []),
      ("defaults",argCell [("munge",chars "unmask")])] = [.unlink] :=
  munge_defaults_order.2.2.1

end Casper.Blocks.FineDelayFstopProg.Client
