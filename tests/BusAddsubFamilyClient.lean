import CasperLean.Candidates

/-! A downstream consumer imports only the public candidate surface. -/
namespace Casper.BusAddsubFamily.Client

#check Casper.BusAddsubFamily.resolveConfig
#check Casper.BusAddsubFamily.resolveConfig_wellFormed
#check Casper.BusAddsubFamily.generated_circuit_contract
#check Casper.BusAddsubFamily.arithmeticEval_contract
#check Casper.BusAddsubFamily.runCircuit
#check Casper.BusAddsubFamily.runCircuit_origin
#check Casper.BusAddsubFamily.runCircuit_eventual_delivery
#check Casper.BusAddsubFamily.runCircuit_continuous_delivery
#check Casper.BusAddsubFamily.History.compose_correct

end Casper.BusAddsubFamily.Client

#check Casper.BusAddsubFamily.generated_present_progress
#check Casper.BusAddsubFamily.every_positive_width_productive

open Casper.BusAddsubFamily

#check Mask.collision_safe
#check Mask.decode_rejection
#check Mask.failure_expires
#check Mask.recursive_defaults
#check Mask.getVar_no_nested_cell_key
#check Mask.scalar_cell_pipeline_enabled
#check Mask.scalar_cell_custom_float
#check Mask.scalar_cell_implementation
#check Mask.nonscalar_cell_control_rejected
#check Mask.reused_expand_preserved_outputNum_hit
#check Mask.reused_expand_preserved_outputNum_miss
#check Mask.redraw_child_short_circuit_error
#check Mask.redraw_child_short_circuit_ambiguous
#check Mask.validate_empty_row_selector_precedence
#check Mask.validate_empty_row_conflicting_lengths
#check child_single_pass_type_short_circuit
#check empty_vector_selector_before_length
#check empty_vector_conflicting_lengths
#check normalized_quantization
#check render_exact
#check expandOutputs_step
#check aligned_delivery
#check bubble_holds_data

example : prepare { initializerFallback with typeB := row [0,9] } =
    .error (.invalidMode "type_b" 2) := rfl

example : childFields "a" ⟨[8, -1], 1⟩ ⟨[0, 0], 1⟩ ⟨[7, 0], 1⟩ =
    .error (.childType "a" 0) := rfl

example : Mask.decode [("pipeline_en", Mask.asCell [.text "on", .text "off"])] =
    .error (.control "pipeline_en") := Mask.nonscalar_cell_control_rejected.1

example : dataOrigin (compileCircuit (scalarProductiveConfig 2 0 true true false))
    { a := fun _ => some 1, b := fun _ => some 0, misc := some,
      enable := fun t => decide (t = 0 ∨ t = 2) } 4 = some 2 := by decide
