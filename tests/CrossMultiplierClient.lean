import CasperLean.Candidates

namespace CasperCrossMultiplierClient

open Casper.Blocks.CrossMultiplier

example (c : Config) (inp : Inputs) (t : Nat) :
    execute c inp t = specification c inp t := complete_contract c inp t

example (p : Parameters) :
    (∃ d, resolve p = .error d ∧
      (sourceClass p ≠ .data ∨ p.multLatency < 0 ∨ p.addLatency < 0 ∨ p.convLatency < 0)) ∨
    (p.streams ≤ 0 ∧ sourceClass p = .syncOnly ∧ 0 ≤ sourceSyncLatency p ∧
      resolve p = .ok (.syncOnly (sourceSyncLatency p).toNat)) ∨
    (Active p ∧ sourceClass p = .data ∧
      Casper.ConvertOfFamily.Productive p.toConfig.convertConfig ∧
      resolve p = .ok (.data p.toConfig)) :=
  integer_configuration_coverage p

example : resolve maskDefaults = .ok (.syncOnly 4) := defaults_sync_only

-- CASPER-412 positive contracts
example : functionDeclaration = maskCallback ∧ functionDeclaration = "cross_multiplier_init" :=
  function_declaration_matches_callback

example : initializerDefaults = [("drawing_version", "1")] ∧
    ∀ k ∈ maskParameterNames, initializerDefaults.lookup k = none :=
  initializer_defaults_exact

-- CASPER-212 positive contracts (including all-fractional output formats)
example (c : Config) (h : c.Valid) (ho : c.outputPoint = c.outputWidth) :
    Casper.ConvertOfFamily.Productive c.convertConfig ∧
    (Casper.ConvertOfFamily.detector c.convertConfig = .raw ↔ c.inputPoint = 0) ∧
    ((Casper.ConvertOfFamily.detector c.convertConfig = .direct ∨
      Casper.ConvertOfFamily.detector c.convertConfig = .rounded) →
      2 ≤ Casper.ConvertOfFamily.sliceCount c.convertConfig ∧
      Casper.ConvertOfFamily.sliceCount c.convertConfig ≤
        (Casper.ConvertOfFamily.sourceWidth c.convertConfig).toNat) :=
  all_fractional_conversion c h ho

-- Direct structural/parameter contracts
#check @Casper.Blocks.CrossMultiplier.node_names_exact
#check @Casper.Blocks.CrossMultiplier.primitive_source_blocks_exact
#check @Casper.Blocks.CrossMultiplier.parameter_expressions_exact
#check @Casper.Blocks.CrossMultiplier.primitive_map_exact
#check @Casper.Blocks.CrossMultiplier.node_inventory_exact
#check @Casper.Blocks.CrossMultiplier.wire_routing_exact
#check @Casper.Blocks.CrossMultiplier.all_fractional_witness
#check @Casper.Blocks.CrossMultiplier.all_fractional_delivery_witness

-- Mask / initializer contracts
#check @Casper.Blocks.CrossMultiplier.Mask.all_eleven_classes_exact
#check @Casper.Blocks.CrossMultiplier.Mask.signed_infinities_distinct
#check @Casper.Blocks.CrossMultiplier.Mask.imaginary_nan_handling
#check @Casper.Blocks.CrossMultiplier.Mask.empty_shapes_exact
#check @Casper.Blocks.CrossMultiplier.Mask.utf16_code_units_exact
#check @Casper.Blocks.CrossMultiplier.Mask.scalar_cell_strcmp_exact
#check @Casper.Blocks.CrossMultiplier.Mask.callback_order_exact
#check @Casper.Blocks.CrossMultiplier.Mask.defaults_exact
#check @Casper.Blocks.CrossMultiplier.Mask.double_widening_exact
#check @Casper.Blocks.CrossMultiplier.Mask.reuse_preserves_omitted
#check @Casper.Blocks.CrossMultiplier.Mask.reuse_updates_explicit
#check @Casper.Blocks.CrossMultiplier.Mask.create_or_replace_uses_ref_defaults
#check @Casper.Blocks.CrossMultiplier.Mask.same_state_exact_contract
#check @Casper.Blocks.CrossMultiplier.Mask.bus_expand_validation_before_cache
#check @Casper.Blocks.CrossMultiplier.Mask.bus_create_validation_before_cache
#check @Casper.Blocks.CrossMultiplier.Mask.convert_of_validation_before_cache
#check @Casper.Blocks.CrossMultiplier.Mask.parent_cache_hit_and_version
#check @Casper.Blocks.CrossMultiplier.Mask.parent_short_circuit_unpack
#check @Casper.Blocks.CrossMultiplier.Mask.parent_short_circuit_convert
#check @Casper.Blocks.CrossMultiplier.Mask.parent_short_circuit_cleared_convert
#check @Casper.Blocks.CrossMultiplier.Mask.parent_sync_only_redraw
#check @Casper.Blocks.CrossMultiplier.Mask.parent_productive_redraw

#guard Mask.strcmpText (.cell [1,1] [.text "divisions of equal size"]) "divisions of equal size"
#guard !(Mask.strcmpText (.cell [1,1] [.cell [1,1] [.text "divisions of equal size"]]) "divisions of equal size")
#guard Casper.ConvertOfFamily.Mask.utf16 "A𝄞" = [65, 55348, 56606]
#guard !(Casper.ConvertOfFamily.Mask.isequal (.numeric .double [1,1] false [(.infinity false, .finite 0)])
                      (.numeric .double [1,1] false [(.infinity true, .finite 0)]))
#guard !(Casper.ConvertOfFamily.Mask.isequal (.numeric .double [1,1] true [(.finite 3, .nan)])
                      (.numeric .double [1,1] true [(.finite 3, .nan)]))
#guard Casper.ConvertOfFamily.Mask.isequaln (.numeric .double [1,1] true [(.finite 3, .nan)])
                     (.numeric .double [1,1] true [(.finite 3, .nan)])

end CasperCrossMultiplierClient
