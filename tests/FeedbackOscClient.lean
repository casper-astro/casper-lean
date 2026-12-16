import CasperLean.Candidates

/-!
Public client for the exact feedback_osc family. This file consumes the public
candidate import; it neither imports implementation modules directly nor adds
any axiom or output-behavior premise. Coefficient words are compile-time data.
-/

open Casper.FeedbackOsc

namespace Casper.FeedbackOsc.Client

example : fallbackParameters = ⟨18, 25, 0, 8, 8, 1, 3, 2, 1, 1, .distributed, .nearestAway⟩ :=
  fallback_parameters_exact

example : libraryParameters = ⟨0, 25, 0, 8, 8, 1, 2, 2, 1, 2, .distributed, .nearestEven⟩ :=
  library_parameters_exact

example (s : Shape) (xs : List Matlab) (h : firstKey "n_bits" xs = some (number 0)) :
    getVar "n_bits" (.cell s xs) = number 0 :=
  getVar_present _ _ _ _ h

example (s : Shape) (xs : List Matlab) (miss : firstKey "n_bits" xs = none)
    (last : firstKey "defaults" xs = none) :
    getVar "n_bits" (.cell s xs) = .numeric .double ⟨1,1⟩ false [{re := .nan}] :=
  getVar_absent _ _ _ miss last

example (name : String) (args : Matlab) :
    lookupDepth name 0 args = .numeric .double ⟨1,1⟩ false [{re := .nan}] :=
  lookup_exhausted name args

example :
    let key := serializeArgs [("defaults", serializeArgs [("defaults",
      serializeArgs [("x", number 0)])])]
    getVar "x" key = number 0 ∧ getVar "y" key = missingValue :=
  recursive_zero_and_miss

example :
    freshAction (serializeArgs (stateArgs oscillatorDefaults [("n_bits", number 0)])) =
      .placeholder := zero_width_override.2

example (c : ClockConfig) (n : Nat) :
    c.segment n = n / 2 ^ (c.phaseBits - c.refBits) % 2 ^ c.refBits ∧
    c.referenceAddress n =
      (n / 2 ^ (c.phaseBits - c.refBits) % 2 ^ c.refBits) * 2 ^ c.addressBits +
        n % 2 ^ c.addressBits ∧
    c.useFeedback n =
      (n / 2 ^ c.addressBits % 2 ^ (c.phaseBits - c.refBits - c.addressBits) != 0) :=
  ⟨segment_bits c n, reference_address_bits c n, feedback_middle_bits c n⟩

example (rotation : ComplexCode) (references : Nat → ComplexCode) :
    let c := toClockConfig (effective fallbackParameters (fullTiming fallbackParameters))
      rotation references
    c.referenceAddress 128 = 16 ∧ c.useFeedback 128 = false ∧ c.useFeedback 144 = true := by
  obtain ⟨_, addr, rom, _, _, _, feedback⟩ := fallback_counter_slices rotation references
  exact ⟨addr, rom, feedback⟩

example (p : Parameters) (e : Effective) :
    resolveConfig p = .ready e ↔
      ∃ t, chooseTiming p = .chosen t ∧ PrimitiveDomain p t ∧ e = effective p t :=
  resolved_configuration_iff p e

example (p : Parameters) : TimingSpecification p (chooseTiming p) :=
  timing_configuration_contract p

example (p : Parameters) (e : Effective) (h : resolveConfig p = .ready e)
    (rotation : ComplexCode) (references : Nat → ComplexCode)
    (input : Nat → ClockInput) :
    ClockContract (toClockConfig e rotation references) input
      (clockTrace (toClockConfig e rotation references) input) :=
  (resolved_family_complete p e h rotation references input).2.1

example (p : Parameters) (e : Effective) (h : resolveConfig p = .ready e)
    (rotation : ComplexCode) (references : Nat → ComplexCode)
    (input : Nat → ClockInput) :
    CoefficientContract (toClockConfig e rotation references) input
      (clockTrace (toClockConfig e rotation references) input) :=
  resolved_coefficient_contract p e h rotation references input

example (p : Parameters) (e : Effective) (h : resolveConfig p = .ready e)
    (rotation : ComplexCode) (references : Nat → ComplexCode)
    (input : Nat → ClockInput)
    (referenceWords : ∀ a, CodeFits p.nBits.toNat (references a)) (t : Nat) :
    FrameFits (toClockConfig e rotation references).nBits
      (clockTrace (toClockConfig e rotation references) input t) :=
  (resolved_physical_words p e h rotation references input referenceWords t).1

example (p : Parameters) (e : Effective) (h : resolveConfig p = .ready e)
    (rotation : ComplexCode) (references : Nat → ComplexCode)
    (input : Nat → ClockInput) (event : Nat) :
    let trace := clockTrace (toClockConfig e rotation references) input
    (trace (event + e.timing.wcl + 1)).valid = (input event).enable ∧
    (trace (event + e.timing.wcl + 1)).syncOut = (input event).sync ∧
    (trace (event + e.timing.wcl + 1)).miscOut = (input event).misc :=
  resolved_event_delivery p e h rotation references input event

example (nBits rBits : Nat) (mode : Rounding) (a b : ComplexCode) :
    ComplexMultiplySpec nBits rBits mode a b (complexMultiply nBits rBits mode a b) :=
  complexMultiply_contract nBits rBits mode a b

example (c : ClockConfig) (signal : Nat → ComplexCode) (event : Nat) :
    ComplexMultiplySpec c.nBits c.rotationBits c.rounding (signal event) c.rotation
      (sourceMultiplierPipeline c signal (event + c.multiplyLatency)) :=
  source_multiplier_numeric_contract c signal event

example (e : Effective) (rotation : ComplexCode) (references : Nat → ComplexCode)
    (input : Nat → ClockInput) (t : Nat) :
    let c := toClockConfig e rotation references
    (clockTrace c input t).product =
      sourceMultiplierPipeline c (fun k => (clockTrace c input k).ramOut) t :=
  resolved_multiplier_composition e rotation references input t

example (c : ClockConfig) (input : Nat → ClockInput) (event : Nat)
    (enabled : (input event).enable = true) :
    eventOrigin c input (event + c.outputLatency) = some event ∧
    (clockTrace c input (event + c.outputLatency)).valid = true :=
  every_enabled_event_delivered c input event enabled

example (c : ClockConfig) (input : Nat → ClockInput) (t : Nat)
    (startup : t < c.outputLatency) :
    (clockTrace c input t).valid = false ∧
    (clockTrace c input t).syncOut = false ∧
    (clockTrace c input t).miscOut = 0 :=
  public_startup c input t startup

example (format : MiscFormat) (c : ClockConfig) (input : Nat → ClockInput)
    (event : Nat) :
    outputMisc format c input (event + c.outputLatency) =
      miscPort format (input event).misc :=
  misc_delivery format c input event

example (format : MiscFormat) (c : ClockConfig) (input : Nat → ClockInput)
    (t : Nat) : (outputMisc format c input t).format = format :=
  misc_metadata format c input t

example (format : MiscFormat) (c : ClockConfig) (input : Nat → ClockInput)
    (inputWords : ∀ k, 0 ≤ (input k).misc ∧ (input k).misc < pow2 format.payloadWidth)
    (t : Nat) :
    0 ≤ (outputMisc format c input t).packedCode ∧
      (outputMisc format c input t).packedCode < pow2 format.payloadWidth :=
  misc_word_fits format c input inputWords t

example (n r : Int) (q : Rounding) (m : MemoryKind)
    (hn : 0 < n) (hnmax : n ≤ 32) (hr : 0 < r) (hs : 4 * r ≤ 9007199254740992) :
    resolveConfig (widthWitness n r q m) =
      .ready (effective (widthWitness n r q m) (fullTiming (widthWitness n r q m))) :=
  widths_productive n r q m hn hnmax hr hs

example : resolveConfig libraryParameters = .empty := library_is_empty

example (rotation : ComplexCode) (references : Nat → ComplexCode)
    (input : Nat → ClockInput) :
    familyTrace libraryParameters rotation references input = none ∧
    familyInputs libraryParameters = [] ∧ familyOutputs libraryParameters = [] :=
  empty_family libraryParameters library_is_empty rotation references input

#check configuration_partition
#check rejected_family
#check boundary_family
#check output_metadata
#check output_packed_roundtrip
#check counter_reset_priority
#check counter_stall
#check event_order
#check no_duplicate_event
#check reference_and_feedback_witness
#check reset_alignment_witness
#check ram_collision_reads_old_witness
#check stall_clock_alignment_witness
#check disabled_reset_witness
#check full_precision_headroom
#check actual_multiplier_headroom
#check full_precision_guard_bit_witness

end Casper.FeedbackOsc.Client

namespace Casper.FeedbackOsc.Client

example (p : Parameters) (e : Effective) (h : resolveConfig p = .ready e) :
    0 ≤ addressDelay e := (ready_address_delay p e h).2.2.1

example (p : Parameters) (e : Effective) (h : resolveConfig p = .ready e)
    (s : Nat → Sample) (a : Nat) :
    physicalTable e s a = quantizedPair p.nBits.toNat (s (burstIndex e a)) :=
  (physical_table_exact p e h s a).1

example (n : Nat) (hn : 0 < n) (hw : n ≤ 32) (a : Sample) :
    unpack n (doubles2unsigned n a) = quantizedPair n a :=
  (doubles2unsigned_contract n hn hw a).2.2.2.2.2

#check wide_low_bit
#check bram_rejection_iff
#check failed_retry_priority
#check physical_rom_trace
#check graph_for_ready
#check inventory_unfold
#check planVisits_unfold
#check preflight_preserves_wiring
#check validation_precedes_cache
#check equality_examples
#check recursive_defaults
#check typed_mask_failures
#check typed_ready_action
#check invalid_edit_before_redraw
#check drawn_rom_exact
#check rejected_bram_no_drawing

end Casper.FeedbackOsc.Client
