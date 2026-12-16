import CasperLean.Candidates

namespace Casper.TwiddleGeneralFamily.PublicClient

example (c : Config) (data : CoeffGenFamily.ResolvedData) (input : Nat → Input) :
    FamilyContract c data input (execute c data input) := family_contract c data input

example (d : Drawing) (data : CoeffGenFamily.ResolvedData) (input : Nat → Input) :
    DrawingContract d data input (executeDrawing d data input) ∧
    generatedNodes d ≠ [] ∧ generatedWires d ≠ [] ∧
    (∀ w ∈ generatedWires d,
      w.source.node ∈ generatedNodes d ∧ w.target.node ∈ generatedNodes d) ∧
    (∀ w ∈ generatedWires d, PortsValid d w) ∧ PubliclyDriven d :=
  complete_drawing_contract d data input

example (d : Drawing) :
    ∀ w ∈ generatedWires d,
      w.source.node ∈ generatedNodes d ∧ w.target.node ∈ generatedNodes d :=
  generatedWires_endpoints_in_nodes d

example (d : Drawing) : ∀ w ∈ generatedWires d, PortsValid d w :=
  generatedWires_ports_valid d

example (d : Drawing) : PubliclyDriven d := public_outputs_reachable d

example (c : QuarterTurnConfig) (lane : Nat) (h : lane < c.source.nInputs.toNat) :
    Node.invertSign lane ∈ generatedNodes (.quarterTurn c) ∧
    wire .rotationSplit (3 * lane + 1) (.invertSign lane) 1 ∈ generatedWires (.quarterTurn c) ∧
    wire .rotationSplit (3 * lane + 3) .rotationPack (3 * lane + 1) ∈ generatedWires (.quarterTurn c) ∧
    wire (.invertSign lane) 1 .rotationPack (3 * lane + 2) ∈ generatedWires (.quarterTurn c) ∧
    wire .rotationSplit (3 * lane + 2) .rotationPack (3 * lane + 3) ∈ generatedWires (.quarterTurn c) :=
  quarter_turn_lane_wiring c lane h

example (c : QuarterTurnConfig) (bits : Nat) :
    quarterTurnWord c.source bits = quarterTurnWordSpec c.source bits ∧
    (quarterTurnWord c.source bits).width = c.source.dataWidth ∧
    (quarterTurnWord c.source bits).bits < 2 ^ c.source.dataWidth :=
  quarter_turn_word_contract c bits

example (c : QuarterTurnConfig) (input : Nat → Input) (t : Nat) :
    executeQuarterTurn c input t = quarterTurnSpecification c input t :=
  quarter_turn_contract c input t

example (c : Config) (data : CoeffGenFamily.ResolvedData)
    (hf : c.source.floating = false) (hs : c.source.coeffs.length = 1) :
    totalDataLatency c data =
      1 + c.source.multLatency.toNat + c.source.addLatency.toNat +
      (effectiveMultPipeLatency c.source).toNat + c.source.addPipeLatency.toNat +
      c.source.convLatency.toNat ∧ c.multiplier.miscDelay = some c.multiplier.dataDelay :=
  fixed_singleton_latency_exact c data hf hs

example (c : Config) (data : CoeffGenFamily.ResolvedData) (input : Nat → Input) (n : Nat) :
    (run c data input n).length = n := run_shape c data input n

example : resolve libraryDefaults = .empty := library_empty

example : parseOverflow "Error" = some 2 ∧ parseOverflow "Flag as error" = some 2 :=
  error_overflow_decoded

example (c : Config) (data : CoeffGenFamily.ResolvedData) (input : Nat → Input)
    (t : Nat) (packet : BusMultFamily.Packet DataResult) (word : BusMultFamily.Word)
    (present : (execute c data input t).bwo = some packet)
    (value : packet.value = .word word) :
    word.width = outputDataWidth c ∧ word.bits < 2 ^ word.width :=
  public_word_shape c data input t packet word present value

example (c : Config) (data : CoeffGenFamily.ResolvedData) (input : Nat → Input) (event : Nat) :
    ∃ packet, executeData c data input (event + totalDataLatency c data) = some packet ∧
      inputOrigin c data packet = some event := source_delivery c data input event

#check general_internal_wiring
#check general_async_wiring
#check general_post_pipeline_wiring
#check general_conversion_wiring
#check general_public_drivers
#check quarter_turn_public_drivers
#check coefficient_phase_precision
#check coefficient_phase_propagation
#check coefficient_wide_storage_exact
#check coefficient_singleton_floating_format
#check coefficient_singleton_split_exact
#check coefficient_oscillator_floating_format
#check coefficient_progression_complete
#check coefficient_oscillator_feasible_child
#check coefficient_sharing_memory
example (c : CoeffGenFamily.OscConfig) (h : c.stepPeriod ≠ 0) :
    ∃ block, oscillatorPeriodCounter c = some block ∧
      (block.name, block.source) ∈ CoeffGenFamily.generatedNodes (.oscillator c) ∧
      CoeffGenFamily.getParamStr block.params "implementation" = some "Fabric" := by
  obtain ⟨block, hb, hn, hf, _⟩ := coefficient_period_counter_configured c h
  exact ⟨block, hb, hn, hf⟩

#check coefficient_period_counter_bypassed
#check coefficient_period_counter_configured
#check total_data_latency_exact
#check floating_routing_widths
#check floating_even_selector_forwarded
#check fixed_redraw_resets_floating
#check normalize_floating_exact
#check quarter_turn_signed_zero_execution
#check quarter_turn_nan_payload_execution
#check quarter_turn_custom_lanes_and_pipeline_execution
#check fixed_mult_and_add_pipeline_execution
#check floating_mult_and_add_pipeline_execution

end Casper.TwiddleGeneralFamily.PublicClient
