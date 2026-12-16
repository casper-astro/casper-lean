import CasperLean.Candidates

namespace Casper.Blocks.BiplexCoreFamily.PublicClient

open Casper.Blocks.BiplexCoreFamily

#check @family_contract
#check @resolved_float_buffers
#check @normalized_membership
#check @retained_selector_rejection
#check @Config.first_width
#check @numeric_bram_exact
#check @ready_stage_bram
#check @stage_edit_paths
#check @stage_delegated_wide_rom
#check @stage_delegated_shared_memory
#check @stage_delegated_stage_widths
#check @stage_delegated_general_widths
#check @wideband_group_bus
#check @every_link_connected
#check @all_nodes
#check @all_wires
#check @every_wire_connected
#check @every_output_driven

example : resolve { initializerDefaults with maxBits := 17 } = .sourceFailure 0 .maxBitsBelowInput := by rfl
example : resolve { initializerDefaults with multSpec := [0, 8, 1] } = .sourceFailure 2 .invalidMultiplier := by rfl
example : delayChoice { initializerDefaults with fftSize := 5, delaysBitLimit := 0, bramLatency := 10 } 0 = true := by decide

#check @planner_iff_independent_contract
#check @configurations_exhaustive
#check @Config.stage_count
#check @Config.stage_async
#check @Config.stage_binary_point
#check @all_small_configuration_classes_resolve
#check @all_small_configuration_numeric_progress
#check @bram_configuration_numeric_progress
#check @public_admitted_rooted_production
#check @public_eventual_admitted_rooted_production
#check @public_overflow_lane_count
#check @public_valid_port_shape
#check @useful_original_input_ancestry
#check @custom_three_codes_are_finite
#check @custom_three_execution_exact
#check @custom_three_nonzero_execution

example : publicMaskParameters.length = 29 := public_mask_inventory_complete

example : resolve libraryDefaults = .empty := library_default_is_empty

example (p : Parameters) (h : p.nInputs = 0 ∨ p.fftSize = 0) :
    resolve p = .empty := resolve_empty_priority p h

example (c : Config) (environment : Environment c.stages)
    (total : EndpointAdmissible c.stages) (input : Nat → Input) (event : Nat) :
    let normalized := normalizeEnvironment c.source.nInputs.toNat environment
    ((execute c environment input).values
      (event + finalArithmeticLatency normalized)).plus.isSome = true ∧
    ((execute c environment input).values
      (event + finalArithmeticLatency normalized)).minus.isSome = true :=
  public_numeric_progress c environment total input event

example :
    (execute usefulConfig (zeroCoefficientEnvironment usefulConfig.stages) usefulInput).values 14 =
      { plus := some ⟨10, 97⟩
        minus := some ⟨10, 127⟩
        overflow := some ⟨1, 0⟩
        sync := some true
        valid := some (some true) } := useful_execution_exact

end Casper.Blocks.BiplexCoreFamily.PublicClient
