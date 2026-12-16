import CasperLean.Candidates

namespace Casper.Mixer.Client

example (p : Casper.Mixer.Request) :
    Casper.Mixer.resolve p = .emptyEarly ∨ (∃ err, Casper.Mixer.resolve p = .rejected err) ∨
    Casper.Mixer.resolve p = .constants ∨ Casper.Mixer.resolve p = .oscillators :=
  Casper.Mixer.resolve_partition p

example (p : Casper.Mixer.Request) (data : Casper.Mixer.ResolvedData p)
    (ins : Casper.Mixer.Inputs) (port : Casper.Mixer.Port) (t : Nat) :
    (Casper.Mixer.assemble p data).map (fun g => Casper.Mixer.outputAt g ins port t) =
      Casper.Mixer.requestSpec p data ins port t :=
  Casper.Mixer.resolve_executable_contract p data ins port t

example (c : Casper.Mixer.Resolved) (ins : Casper.Mixer.Inputs) :
    ∀ port t, Casper.Mixer.outputAt (Casper.Mixer.generate c) ins port t =
      Casper.Mixer.publicSpec c ins port t :=
  (Casper.Mixer.complete_contract c ins).1

example (p : Casper.Mixer.Request) (data : Casper.Mixer.ResolvedData p)
    (hn : 0 < p.nstreams) (hb : p.nBits ≤ 0)
    (ins : Casper.Mixer.Inputs) (port : Casper.Mixer.Port) (t : Nat) :
    Casper.Mixer.resolve p = .rejected .nonpositiveBits ∧ Casper.Mixer.assemble p data = none ∧
      Casper.Mixer.requestSpec p data ins port t = none :=
  Casper.Mixer.zero_width_no_drawing p data hn hb ins port t

#check @Casper.Mixer.defaults_distinct
#check @Casper.Mixer.dds_forwarded_fields
#check @Casper.Mixer.validation_order_exact
#check @Casper.Mixer.zero_width_rejected
#check @Casper.Mixer.zero_width_aborts_before_munge
#check @Casper.Mixer.oscillator_zero_bram_rejected
#check @Casper.Mixer.constant_zero_bram_allowed
#check @Casper.Mixer.phase_data_alignment_invariant
#check @Casper.Mixer.zero_mult_latency_resolved
#check @Casper.Mixer.invalid_requests_rejected_witnesses
#check @Casper.Mixer.fixtures_valid
#check @Casper.Mixer.multiplier_combinational
#check @Casper.Mixer.oscillator_dds_latency
#check @Casper.Mixer.aligned_oscillator_coefficient
#check @Casper.Mixer.bram_latency_shift_invariance
#check @Casper.Mixer.data_and_phase_timing
#check @Casper.Mixer.reference_constant_coefficients
#check @Casper.Mixer.combinational_output_delivery
#check @Casper.Mixer.combinational_sign_witness
#check @Casper.Mixer.zero_mult_latency_rcmult_init_called
#check @Casper.Mixer.source_delay_blocks_exact
#check @Casper.Mixer.multiplier_child_structure
#check @Casper.Mixer.multiplier_control_absence
#check @Casper.Mixer.standalone_vs_cell_strcmp_and_values
#check @Casper.Mixer.getVar_nested_cell_key_rejected
#check @Casper.Mixer.nested_cell_bram_latency_falls_back_to_default
#check @Casper.Mixer.same_state_exact_examples
#check @Casper.Mixer.delete_invalidates
#check @Casper.Mixer.ordinary_save
#check @Casper.Mixer.evaluated_param_keys
#check @Casper.Mixer.validateTypedArgs_evaluated
#check @Casper.Mixer.callback_order
#check @Casper.Mixer.scalar_cell_mask_type_accepted
#check @Casper.Mixer.nested_cell_mask_type_rejected
#check @Casper.Mixer.invalid_even_on_hit
#check @Casper.Mixer.validation_precedes_munge_and_delete
#check @Casper.Mixer.child_error_short_circuits
#check @Casper.Mixer.reuse_preserves_omitted
#check @Casper.Mixer.fixture_callback_contract

#guard Casper.Mixer.resolve Casper.Mixer.maskDefault = .emptyEarly
#guard Casper.Mixer.resolve ⟨8, 1, 4, 10, 2, 3⟩ = .oscillators
#guard Casper.Mixer.resolve ⟨8, 1, 1, 10, 5, 3⟩ = .oscillators
#guard Casper.Mixer.resolve ⟨4, 2, 4, 10, 0, 0⟩ = .constants
#guard Casper.Mixer.resolve ⟨8, 1, 1, 10, 1, 0⟩ = .oscillators
#guard Casper.Mixer.resolve ⟨8, 1, 2, 0, 2, 3⟩ = .rejected .nonpositiveBits
#guard Casper.Mixer.resolve ⟨8, 1, 2, 8, 0, 3⟩ = .rejected .zeroOscillatorBramLatency
#guard Casper.Mixer.resolve ⟨8, -1, 3, 8, 2, 3⟩ = .rejected .negativeFreq
#guard Casper.Mixer.dataDelay ⟨8, 1, 1, 10, 5, 3⟩ = 3
#guard Casper.Mixer.coeffDelay ⟨8, 1, 1, 10, 1, 3⟩ = 1
#guard Casper.Mixer.syncLatency ⟨8, 1, 1, 10, 5, 3⟩ = 6
#guard Casper.Mixer.annotationText 1 8 = "lo at -1/8"

end Casper.Mixer.Client
