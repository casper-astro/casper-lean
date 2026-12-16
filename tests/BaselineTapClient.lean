import CasperLean.Candidates
import CasperLean.Blocks.BaselineTapWitnesses

namespace CasperLean.BaselineTap.Client

example (c : CasperLean.BaselineTap.Config) (h : CasperLean.BaselineTap.Legal c)
    (initial : CasperLean.BaselineTap.Startup c) (input : Nat → CasperLean.BaselineTap.Input c) (t : Nat) :
    CasperLean.BaselineTap.execute c initial input t = CasperLean.BaselineTap.specification c initial input t :=
  CasperLean.BaselineTap.complete_contract c h initial input t
example := @CasperLean.BaselineTap.configuration_coverage
example := @CasperLean.BaselineTap.forwarding_contract
example := @CasperLean.BaselineTap.selection_contract
example := @CasperLean.BaselineTap.child_composition
example := @CasperLean.BaselineTap.productive_witness
example := @CasperLean.BaselineTap.arbitrary_reset_numerical
example := @CasperLean.BaselineTap.child_state_contract
example := @CasperLean.BaselineTap.local_progress
example := @CasperLean.BaselineTap.Delay.bram_state_refinement

example (c : CasperLean.BaselineTap.Config) (h : CasperLean.BaselineTap.Legal c)
    (initial : CasperLean.BaselineTap.Startup c)
    (a b : Nat → CasperLean.BaselineTap.Input c) (t : Nat)
    (same : ∀ k, k ≤ t → a k = b k) :
    CasperLean.BaselineTap.execute c initial a t = CasperLean.BaselineTap.execute c initial b t :=
  CasperLean.BaselineTap.execute_input_prefix c h initial a b t same

example (c : CasperLean.BaselineTap.Config) (h : CasperLean.BaselineTap.Legal c)
    (initial : CasperLean.BaselineTap.Startup c) (input : Nat → CasperLean.BaselineTap.Input c)
    (start : Nat) (pulse : (input start).rst = true)
    (quiet : ∀ k, (input (start + 1 + k)).rst = false) (frame : Nat) :
    (CasperLean.BaselineTap.execute c initial input (CasperLean.BaselineTap.frameOutputTick c start frame)).validOut = true ∧
    ∀ lane, CasperLean.BaselineTap.decodeOutput c
      (CasperLean.BaselineTap.execute c initial input (CasperLean.BaselineTap.frameOutputTick c start frame)) lane =
      CasperLean.BaselineTap.window c initial input lane (start + 2 + c.accLen * frame) c.accLen :=
  CasperLean.BaselineTap.after_reset_decoded_contract c h initial input start pulse quiet frame

example :
    (CasperLean.BaselineTap.execute CasperLean.BaselineTap.signedWitnessConfig
      (CasperLean.BaselineTap.zeroStartup _) CasperLean.BaselineTap.signedWitnessTrace 9).validOut = true :=
  CasperLean.BaselineTap.signed_parent_output_witness.2.1

example :
    CasperLean.BaselineTap.decodeOutput CasperLean.BaselineTap.signedWitnessConfig
      (CasperLean.BaselineTap.execute CasperLean.BaselineTap.signedWitnessConfig
        (CasperLean.BaselineTap.zeroStartup _) CasperLean.BaselineTap.signedWitnessTrace 9) .hh = (-27, 21) :=
  CasperLean.BaselineTap.signed_parent_output_witness.2.2.1

example : CasperLean.BaselineTap.multiplierImplementation 2 = .standard :=
  CasperLean.BaselineTap.multiplier_standard

example : CasperLean.BaselineTap.usesBram (-1) = true :=
  CasperLean.BaselineTap.bram_negative

example : CasperLean.BaselineTap.sourceNodes.length = 25 ∧
    CasperLean.BaselineTap.sourceWires.length = 24 ∧
    CasperLean.BaselineTap.sourceNodes.length + CasperLean.BaselineTap.storedDelayNodes.length = 30 ∧
    CasperLean.BaselineTap.storedDelayWires.length = 4 :=
  CasperLean.BaselineTap.source_graph_size


/-- Fixed-source positive contracts and universal graph completeness. -/
example := @CasperLean.BaselineTap.validation_success_iff
example := @CasperLean.BaselineTap.legal_source_validation
example := @CasperLean.BaselineTap.zero_latency_rejected
example := @CasperLean.BaselineTap.validated_sync_delay_nonnegative
example := @CasperLean.BaselineTap.child_caller_guard
example := @CasperLean.BaselineTap.child_sync_delay_nonnegative
example := @CasperLean.BaselineTap.cache_cannot_bypass_latency_guard
example := @CasperLean.BaselineTap.reuse_requires_intact_children
example := @CasperLean.BaselineTap.explicit_numeric_preserved
example := @CasperLean.BaselineTap.expression_uses_block_context
example := @CasperLean.BaselineTap.root_mask_value_preserved
example := @CasperLean.BaselineTap.unresolved_override_rejected
example := @CasperLean.BaselineTap.ant_sep_default_resolution
example := @CasperLean.BaselineTap.ant_sep_override_resolution
example := @CasperLean.BaselineTap.fallback_defaults_resolved
example := @CasperLean.BaselineTap.replacement_delay_numeric_bindings
example := @CasperLean.BaselineTap.generated_wire_endpoints
example := @CasperLean.BaselineTap.generated_node_inventory
example := @CasperLean.BaselineTap.generated_nodes_unique
example := @CasperLean.BaselineTap.generated_input_driver_complete
example := @CasperLean.BaselineTap.public_outputs_have_drivers
example := @CasperLean.BaselineTap.generated_graph_complete

example := @CasperLean.BaselineTap.explicit_field_resolution
example := @CasperLean.BaselineTap.numeric_mask_normalization
example := @CasperLean.BaselineTap.numeric_mask_roundtrip
example := @CasperLean.BaselineTap.Delay.bram_checked

example := @CasperLean.BaselineTap.delegated_cmac_graph_complete
example := @CasperLean.BaselineTap.delegated_bram_graph_complete
example := @CasperLean.BaselineTap.delegated_slr_graph_complete

-- This period fits the counter width, but binary64 rounds period - 1 back to period.
example : ¬ Legal { defaultConfig with nAnts := 3, accLen := 2 ^ 52 } := by
  intro h
  have bound : 3 * (2 ^ 52 : Nat) ≤ 2 ^ 53 := h.2.2.2.2.2.2.2.1
  exact (by decide : ¬ (3 * (2 ^ 52 : Nat) ≤ 2 ^ 53)) bound

-- The products fit binary64, but log2 can round down to an integer before ceil.
example : ¬ Legal { defaultConfig with nAnts := 2 ^ 50 + 1, accLen := 4 } := by
  intro h
  exact (by decide : ¬ ((2 : Nat) ^ 50 + 1 ≤ 2 ^ 48)) h.2.2.2.2.2.2.2.2.2.1

example : ¬ Legal { defaultConfig with nAnts := 2 ^ 49 + 1, accLen := 4 } := by
  intro h
  exact (by decide : ¬ ((2 : Nat) ^ 49 + 1 ≤ 2 ^ 48)) h.2.2.2.2.2.2.2.2.2.1

end CasperLean.BaselineTap.Client

