import CasperLean.Candidates

namespace CasperLean.OfDetectBusClient
open CasperLean.OfDetectBus

example (pairs : Nat) (layout : Layout) (input : Input) (output : Nat) :
    runEvent pairs layout input output = some (publicCount pairs layout input output : Rat) :=
  runEvent_contract pairs layout input output

example (pairs : Nat) (positive : 0 < pairs) (width : Int)
    (widthPositive : 0 < width) (layout : Layout) (input : Input) (output : Nat) :
    runFamily ⟨2 * (pairs : Int), width⟩ layout input output =
      some (publicCount pairs layout (withWidth width input) output : Rat) :=
  runFamily_contract pairs positive width widthPositive layout input output

example (parameters : Parameters) :
    configurationClass parameters = .ready (pairCount parameters) ↔
      (∃ pairs : Nat, 0 < pairs ∧ parameters.nStreams = 2 * (pairs : Int)) ∧
        0 < parameters.bit_width :=
  ready_iff_positive_even parameters

example (pairs : Nat) (layout : Layout) (input : Nat → Input) (event output : Nat) :
    runStream pairs layout input event output = some
      ⟨event, output, origins pairs layout output,
        (publicCount pairs layout (input event) output : Rat)⟩ :=
  runStream_contract pairs layout input event output

example (width : Int) (pairs index : Nat) :
    (configuredChild width pairs index).n_adc_bits = width ∧
    (configuredChild width pairs index).bit_num = index ∧
    (configuredChild width pairs index).first = index ∧
    (configuredChild width pairs index).second = index + pairs :=
  width_and_pair_parameters width pairs index

example (pairs lanes output : Nat) (left right : Input)
    (same : publicCount pairs (.elementwise lanes) left output =
      publicCount pairs (.elementwise lanes) right output)
    (pair : Nat) (bound : pair < pairs) :
    pairOverflows pairs left ⟨pair, output⟩ ↔
      pairOverflows pairs right ⟨pair, output⟩ :=
  elementwise_pair_identity pairs lanes output left right same pair bound

example (parameters : Parameters) (odd : parameters.nStreams % 2 = 1)
    (emptyValidationFailed cacheMatches maskMatches : Bool) :
    initializePlan parameters emptyValidationFailed cacheMatches maskMatches =
      .streamValidationError :=
  odd_rejected_before_cache parameters odd emptyValidationFailed cacheMatches maskMatches

example : namedWiring 4 = defaultSourceWiring := source_wiring

end CasperLean.OfDetectBusClient
