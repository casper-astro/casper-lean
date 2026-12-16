import CasperLean.Candidates

/- The client reaches the entire family only through the pending public API. -/
namespace Casper.VaccTvg.PublicClient

example (cfg : Config) (input : Nat → Input) (t : Nat) :
    output cfg input t = Specification.result cfg input t :=
  full_contract cfg input t

#check resolveLength_coverage
#check numerical_contract
#check numeric_contract
#check identity_order
#check six_cycle_latency
#check pipeline_fill
#check counter_control_priority
#check vector_control_timing
#check delivery
#check unbounded_delivery
#check productive_witness
#check processor_witness
#check counter_witness
#check vector_witness
#check generated_witness
#check all_running_modes_productive
#check all_bypass_modes_productive
#check source_vector_misalignment
#check source_reset_parity_pulse
#check initial_state
#check state_contract
#check output_prefix_consistency
#check structure_contract

end Casper.VaccTvg.PublicClient
