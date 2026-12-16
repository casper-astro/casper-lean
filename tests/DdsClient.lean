import CasperLean.Candidates

namespace Casper.Dds.Client

example (p : Casper.Dds.Request) :
    Casper.Dds.resolve p = .emptyEarly ∨ (∃ err, Casper.Dds.resolve p = .rejected err) ∨
    Casper.Dds.resolve p = .constants ∨ Casper.Dds.resolve p = .oscillators :=
  Casper.Dds.resolve_partition p

example (p : Casper.Dds.Request) (d : Casper.Dds.ResolvedData p)
    (ins : Casper.Dds.Inputs) (port : Casper.Dds.Port) (t : Nat) :
    (Casper.Dds.assemble p d).map (fun g => Casper.Dds.outputAt g ins port t) =
      Casper.Dds.requestSpec p d ins port t :=
  Casper.Dds.resolve_executable_contract p d ins port t

example (p : Casper.Dds.Request) (h : Casper.Dds.OscillatorDomain p)
    (reset : Casper.Dds.Reset) (lane t : Nat) :
    Casper.Blocks.LoOscFamily.counter (Casper.Dds.oscillatorParams p h).width
      ((Casper.Dds.oscillatorParams p h).start lane)
      (Casper.Dds.oscillatorParams p h).step reset t =
    Casper.Dds.phaseScale p * Casper.Dds.originalPhase p reset lane t :=
  Casper.Dds.effective_counter_phase p h reset lane t

example (p : Casper.Dds.Request) (d : Casper.Dds.ResolvedData p)
    (hl : 0 < p.numLo) (hw : p.nBits ≤ 0)
    (ins : Casper.Dds.Inputs) (port : Casper.Dds.Port) (t : Nat) :
    Casper.Dds.resolve p = .rejected .nonpositiveBits ∧ Casper.Dds.assemble p d = none ∧
      Casper.Dds.requestSpec p d ins port t = none :=
  Casper.Dds.zero_width_no_drawing p d hl hw ins port t

example (lanes sample : Nat) (h : 0 < lanes) :
    sample % lanes < lanes ∧
      Casper.Dds.eventIndex lanes (sample % lanes) (sample / lanes) = sample :=
  Casper.Dds.eventIndex_complete lanes sample h

#check @Casper.Dds.defaults_distinct
#check @Casper.Dds.validation_order_exact
#check @Casper.Dds.zero_width_rejected
#check @Casper.Dds.zero_width_aborts_before_munge
#check @Casper.Dds.constant_ignores_latency
#check @Casper.Dds.phaseAccum_eq_counterStart
#check @Casper.Dds.dds_counter_params_bitshift
#check @Casper.Dds.dds_counter_params_high_width
#check @Casper.Dds.dds_integer_expression_roundtrip
#check @Casper.Dds.constant_word_contract
#check @Casper.Dds.constant_reduced_phase_range
#check @Casper.Dds.constant_reduced_phase_trig_eq
#check @Casper.Dds.raw_constant_reduced_reference
#check @Casper.Dds.manual_agreement
#check @Casper.Dds.fixtures_valid
#check @Casper.Dds.fixture_callback_contract
#check @Casper.Dds.constantLaneOps_exact
#check @Casper.Dds.oscillatorLaneOps_exact
#check @Casper.Dds.legacy_child_deleted_before_reuse
#check @Casper.Dds.constantDrawing_counts
#check @Casper.Dds.oscillatorDrawing_counts
#check @Casper.Dds.same_state_exact_contract
#check @Casper.Dds.same_state_exact_examples
#check @Casper.Dds.same_state_exact_imaginary_change_miss
#check @Casper.Dds.invalid_even_on_hit
#check @Casper.Dds.callback_order
#check @Casper.Dds.validation_precedes_munge_and_delete
#check @Casper.Dds.child_error_short_circuits
#check @Casper.Dds.reuse_preserves_omitted
#check @Casper.Dds.utf16_surrogate_cases
#check @Casper.Dds.numeric_logical_classes
#check @Casper.Dds.complex_examples
#check @Casper.Dds.arbitrary_empty
#check @Casper.Dds.scalar_cell_strcmp
#check @Casper.Dds.hasOddKey_nested_cell_rejected
#check @Casper.Dds.nested_cell_csp_latency_fallback
#check @Casper.Dds.scalar_cell_mask_type_accepted

#guard Casper.Dds.resolve Casper.Dds.maskDefault = .emptyEarly
#guard Casper.Dds.resolve ⟨4, 1, 2, 8, 3⟩ = .oscillators
#guard Casper.Dds.resolve ⟨4, 2, 4, 10, 1⟩ = .constants
#guard Casper.Dds.resolve ⟨8, 1, 2, 0, 2⟩ = .rejected .nonpositiveBits
#guard Casper.Dds.resolve ⟨8, -1, 2, 8, 2⟩ = .rejected .negativeFreq
#guard Casper.Dds.resolve ⟨8, 1, 2, 8, 0⟩ = .rejected .nonpositiveLatency
#guard Casper.Dds.annotationText 1 4 = "lo at -1/4"
#guard Casper.Dds.ddsIntegerExpression (Casper.Dds.flintmax + 1) true =
  "bitor(bitshift(uint64(2097152),32),uint64(1))"

end Casper.Dds.Client
