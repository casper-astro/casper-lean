import CasperLean.Candidates

namespace Casper.BiRealUnscr4x.Client

example (delay time : Nat) (input : Nat → Nat) :
    Controls.tap delay 0 input (time + delay) = input time :=
  Controls.tap_progress delay time 0 input

example (width : Nat) (reset enabled : Nat → Bool) (time : Nat) :
    Controls.counter width reset enabled time =
      Controls.counterSpec width reset enabled time :=
  Controls.counter_correct width reset enabled time

example (c : Config) (input : Inputs) : SourceContract c input (execute c input) :=
  complete_contract c input

example (c : Config) (input : Inputs) (s : Nat) :
    (run c input (s + validLatency c)).valid =
      (if c.mirror.async then some (inputEnable c input s) else none) :=
  (productive_history c input s).1

example (c : Config) (input : Inputs) (time : Nat) :
    (run c input time).sync = Controls.tapSpec c.mirror.totalLatency false
      (fun s => if asynchronous c.raw then
        syncSpecification c (execute c input).front (execute c input).hilberts s &&
          (execute c input).hilberts.enable s
        else syncSpecification c (execute c input).front (execute c input).hilberts s) time :=
  sync_timing c input time

example (raw : RawConfig) (input : Inputs) (t : Nat)
    (hc : raw.cached = false) (hm : raw.maskMatches = true)
    (hz : raw.fftSize = 0 ∨ raw.nInputs = 0) :
    runResolved raw input t = .empty :=
  empty_has_no_public_outputs raw input t hc hm hz

example (delay : Nat) (initial : Nat) (input : Nat → Nat)
    (enabled : Nat → Bool) (time : Nat) :
    Controls.holdDelay delay initial enabled input time =
      Casper.DelayBram.historySpec delay initial input enabled time :=
  holdDelay_history_bridge delay initial input enabled time

example (c : Config) (h : usesBram c.raw = true) :
    Casper.DelayBram.HasOutput (halfBramConfig c) :=
  parent_bram_obligation c h

example : isLive (compile { numericFallback with
    floatingPoint := 1, expWidth := 40, fracWidth := -8 }) = true :=
  single_signed_dimensions_live

example : isLive (compile { numericFallback with
    floatingPoint := 1, floatType := 2, expWidth := 1, fracWidth := 2 }) = false :=
  custom_exponent_one_rejected

example : isLive (compile { numericFallback with
    floatingPoint := 1, floatType := 2, expWidth := 2, fracWidth := 1 }) = false :=
  custom_precision_one_rejected

example (c : Config) (input : Inputs) (k : Stream) (time : Nat)
    (events : Identity.PublicEvents)
    (h : Identity.publicIdentity c input k time = some events) :
    Identity.Admitted c input events.component.pair ∧ events.mirror.stream = k ∧
      ((run c input time).data k).value = Identity.publicValue c input events :=
  Identity.publicIdentity_correct c input k time events h

example : Identity.allStreamsIdentified fixedConfig 32 = true :=
  Identity.fixed_sync_original_inputs

example (c : Config) (input : Inputs) (service : Progress.InputService c input)
    (cutoff : Nat) :
    ∃ fill, ∀ time, fill ≤ time → ∀ k : Stream,
      ∃ events : Identity.PublicEvents,
        Identity.publicIdentity c input k time = some events ∧
        Progress.PairAfter cutoff events.component.pair ∧
        Identity.Admitted c input events.component.pair ∧ events.mirror.stream = k ∧
        ((run c input time).data k).value = Identity.publicValue c input events :=
  Progress.whole_parent_productive_contract c input service cutoff

example (c : Config) (input : Inputs) (enabled : ∀ time, input.en time = true)
    (cutoff : Nat) :
    ∃ fill, ∀ time, fill ≤ time → ∀ k : Stream,
      ∃ events : Identity.PublicEvents,
        Identity.publicIdentity c input k time = some events ∧
        Progress.PairAfter cutoff events.component.pair :=
  Progress.whole_parent_cofinal_ancestry c input
    (Progress.continuously_enabled_service c input enabled) cutoff

example (even odd : Nat → Nat) (side : Bool) (time : Nat) :
    ((Counterexamples.childWires side even odd).output time).origin ≠ some 1 :=
  (Counterexamples.repeated_resync_loses_original_events even odd).2.1 side time

example (even odd : Nat → Nat) (k : Stream) (time : Nat)
    (events : Identity.PublicEvents)
    (h : Identity.publicIdentity fixedConfig (Counterexamples.resyncInput even odd)
      k time = some events) :
    events.component.pair.left.clock ≠ 1 ∧ events.component.pair.right.clock ≠ 1 :=
  (Counterexamples.repeated_resync_loses_original_events even odd).2.2 k time events h

example (c : Config) (value : Int)
    (h : Casper.Blocks.HilbertFamily.SignedRange
      (Casper.Blocks.HilbertFamily.halfRange (c.hilbert.width - 1)) value) :
    signedComponent c.hilbert.width (encodeSignedWord c.hilbert.width value) = value :=
  signedComponent_encodeSignedWord c.hilbert.width
    (parent_hilbert_metadata c).2.1 value h

example (n width : Nat) (values : Fin n → Casper.Blocks.HilbertFamily.Complex Int)
    (lane : Fin n) (hw : 0 < width)
    (hr : Casper.Blocks.HilbertFamily.SignedRange
      (Casper.Blocks.HilbertFamily.halfRange (width - 1)) (values lane).re)
    (hi : Casper.Blocks.HilbertFamily.SignedRange
      (Casper.Blocks.HilbertFamily.halfRange (width - 1)) (values lane).im) :
    (fixedBus n width (packBus n width (encodeSignedWord width) values) lane).re =
      (values lane).re ∧
    (fixedBus n width (packBus n width (encodeSignedWord width) values) lane).im =
      (values lane).im :=
  fixed_packed_components n width values lane hw hr hi

example (c : Config) (a b : Nat) (hm : c.hilbert.mode = .fixed) :
    Casper.Blocks.HilbertFamily.FixedContract
      (Casper.Blocks.HilbertFamily.halfRange (c.hilbert.width - 1))
      (fixedFrame c.hilbert.lanes c.hilbert.width a b)
      ⟨fixedBus c.hilbert.lanes c.hilbert.width (hilbertPair c.hilbert a b).1,
       fixedBus c.hilbert.lanes c.hilbert.width (hilbertPair c.hilbert a b).2⟩ :=
  parent_fixed_packed_contract c a b hm

example (c : Config) (a b : Nat) (hm : c.hilbert.mode ≠ .fixed) :
    FloatingPackedContract c.hilbert a b (hilbertPair c.hilbert a b) :=
  parent_floating_packed_contract c a b hm

example (c : Config) : GeneratedStructuralContract c :=
  complete_structural_contract c

example (c : Config) (input : Inputs) :
    GeneratedStructuralContract c ∧ SourceContract c input (execute c input) :=
  structural_and_semantic_contract c input

example (c : Config) :
    Casper.ReorderFamily.outputDelay c.even = Casper.ReorderFamily.outputDelay c.odd :=
  front_reorder_latencies_aligned c

example (c : Config) :
    GraphNode.d2 ∈ (generatedGraph c).nodes ∧
    generatedLatency c.raw .d2 = some
      ((childLatency c : Int) + 1 + if asynchronous c.raw then 1 else 0) :=
  generated_sync_data_alignment c

#check Casper.BiRealUnscr4x.complete_structural_contract
#check Casper.BiRealUnscr4x.structural_and_semantic_contract
#check Casper.BiRealUnscr4x.generated_nodes_exact
#check Casper.BiRealUnscr4x.generated_nodes_nodup
#check Casper.BiRealUnscr4x.generated_wire_endpoints
#check Casper.BiRealUnscr4x.generated_input_drivers
#check Casper.BiRealUnscr4x.generated_unique_drivers
#check Casper.BiRealUnscr4x.public_output_drivers
#check Casper.BiRealUnscr4x.public_output_paths
#check Casper.BiRealUnscr4x.enabled_sideband_drivers
#check Casper.BiRealUnscr4x.generated_mux_execution_bridge
#check Casper.BiRealUnscr4x.generated_child_parameters
#check Casper.BiRealUnscr4x.generated_delay_parameters
#check Casper.BiRealUnscr4x.generated_bram_latency_forwarded
#check Casper.BiRealUnscr4x.generated_mirror_binary_point
#check Casper.BiRealUnscr4x.mirror_structural_composition
#check Casper.BiRealUnscr4x.front_reorder_latencies_aligned
#check Casper.BiRealUnscr4x.synchronous_float_phase_aligned
#check Casper.BiRealUnscr4x.sync_arithmetic_alignment
#check Casper.BiRealUnscr4x.resolved_hilbert_latency
#check Casper.BiRealUnscr4x.generated_sync_data_alignment
#check Casper.BiRealUnscr4x.generated_fixed_packed_contract
#check Casper.BiRealUnscr4x.generated_floating_packed_contract
#check Casper.BiRealUnscr4x.generated_fixed_full_scale_half_difference
#check Casper.BiRealUnscr4x.floating_finite_halving
#check Casper.BiRealUnscr4x.floating_half_sum_witness
#check Casper.BiRealUnscr4x.asynchronous_bram_one_live
#check Casper.BiRealUnscr4x.long_delay_forwards_latency
#check Casper.BiRealUnscr4x.automatic_bram_falls_back_to_srl
#check Casper.BiRealUnscr4x.small_fft_latency_aligned
#check Casper.BiRealUnscr4x.dsp_parameter_inert
#check Casper.BiRealUnscr4x.compileWithState

#check Casper.BiRealUnscr4x.configuration_partition
#check Casper.BiRealUnscr4x.complete_contract
#check Casper.BiRealUnscr4x.child_obligations
#check Casper.BiRealUnscr4x.valid_timing
#check Casper.BiRealUnscr4x.productive_history
#check Casper.BiRealUnscr4x.hilbert_fixed_contract
#check Casper.BiRealUnscr4x.hilbert_float_contract
#check Casper.BiRealUnscr4x.encoded_component_contract
#check Casper.BiRealUnscr4x.exponent_one_half_sum_preserves_subnormal
#check Casper.BiRealUnscr4x.precision_one_nan_to_zero
#check Casper.BiRealUnscr4x.parent_float_metadata
#check Casper.BiRealUnscr4x.packBus_component_fields

#check Casper.BiRealUnscr4x.static_sync_nodes_exact
#check Casper.BiRealUnscr4x.static_sync_graph_counts
#check Casper.BiRealUnscr4x.static_sync_wire_endpoints
#check Casper.BiRealUnscr4x.static_sync_input_drivers
#check Casper.BiRealUnscr4x.static_sync_unique_drivers
#check Casper.BiRealUnscr4x.static_sync_zero_port_cells
#check Casper.BiRealUnscr4x.static_sync_output_driver
#check Casper.BiRealUnscr4x.long_sync_structural_contract

namespace Casper.BiRealUnscr4x.Client

example (c : Config) (long : 52 < halfSize c.raw) : StaticSyncStructuralContract c.raw :=
  long_sync_structural_contract c long

example (enabled : Bool) (node : StaticSyncNode) :
    (node ∈ staticSyncNodes enabled ∧ staticSyncInputArity node = 0 ∧
      staticSyncOutputArity node = 0) ↔
    (node = .warningLogical ∨ node = .warningRelational ∨
      (enabled = true ∧ node = .warningLogical1)) :=
  static_sync_zero_port_cells enabled node

end Casper.BiRealUnscr4x.Client

end Casper.BiRealUnscr4x.Client

