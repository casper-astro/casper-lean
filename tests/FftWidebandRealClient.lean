import CasperLean.Candidates

/- Public API client: only the generated candidate umbrella is imported. -/
namespace Casper.FftWidebandRealClient

open FftWidebandReal

example (network : Network) (env : Environment network) (input : Nat → Input) :
    FamilyContract network env input (execute network env input) :=
  Casper.FftWidebandReal.family_contract network env input

example (p : Parameters) :
    SourcePlanContract p (requestedPlan p) := Casper.FftWidebandReal.source_planner_contract p

example (context : InitializationContext) (p : Parameters) (outcome : RequestOutcome) :
    buildRequest context p = outcome ↔ SourceOutcome context p outcome ∧
      ∀ plan, outcome = .planned plan →
        ReadyForChildren p ∧ plan = requestedPlan p ∧ SourcePlanContract p plan :=
  Casper.FftWidebandReal.complete_configuration_contract context p outcome

example (depth event : Nat) (input : Nat → Nat) :
    clockPipe depth 0 input (event + depth) = input event :=
  clockPipe_delivery depth 0 input event

example (network : Network) (env : Environment network) (input : Nat → Input)
    (length : Nat) : (run network env input length).length = length :=
  Casper.FftWidebandReal.run_length network env input length

example (network : Network) (env : Environment network) (input : Nat → Input)
    (time : Nat) :
    (execute network env input time).data.length = outputLaneCount network.source :=
  Casper.FftWidebandReal.public_data_shape network env input time

example (mode : WitnessMode) (asynchronous wide : Bool) :
    ReadyForChildren (witnessParameters mode asynchronous wide) :=
  Casper.FftWidebandReal.witness_requests_ready mode asynchronous wide

example (p : Parameters) (one : p.nInputs = 1) : effectiveUnscramble p = false :=
  Casper.FftWidebandReal.single_parallel_exponent_disables_unscrambler p one

example (mode : WitnessMode) (asynchronous wide : Bool) :
    FamilyContract (witnessNetwork mode asynchronous wide)
      (witnessEnvironment (witnessNetwork mode asynchronous wide)) (constantInputs 1)
      (execute (witnessNetwork mode asynchronous wide)
        (witnessEnvironment (witnessNetwork mode asynchronous wide)) (constantInputs 1)) :=
  Casper.FftWidebandReal.family_contract _ _ _

example (mode : WitnessMode) (asynchronous wide : Bool) :
    FinalOutputFits (witnessNetwork mode asynchronous wide) :=
  Casper.FftWidebandReal.witness_final_output_fits mode asynchronous wide

example (twoStreams : Bool) : RealOutputFits (cappedSingleNetwork twoStreams) :=
  Casper.FftWidebandReal.capped_single_float_real_output_fits twoStreams

example (p : Parameters) : generatedWires p = requiredParentWires p :=
  Casper.FftWidebandReal.all_parent_wires p

example (p : Parameters) (input : Nat → Input) (event : Nat) :
    (coreInput p input (event + inputCycles p)).shift = (input event).shift :=
  Casper.FftWidebandReal.input_shift_delivery p input event

end Casper.FftWidebandRealClient
