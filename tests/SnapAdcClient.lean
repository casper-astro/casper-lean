import CasperLean.Candidates

namespace Casper.Blocks.SnapAdc.Client

example (p : Parameters) (policies : Policies) (i : InputHistory) (t : Nat) (l : Lane) :
    fixedSimulationState p policies i t = .running ↔ FixedInputsSafeBefore p policies i t :=
  (fixed_complete_execution_contract p policies i t l).2.1

example (p : Parameters) (policies : Policies) (i : InputHistory) (t : Nat) (l : Lane) :
    fixedCheckedOutputAt p policies i t l = fixedCheckedSpecification p policies i t l :=
  fixed_complete_simulation_contract p policies i t l

example {Time : Type} (p : Parameters) (policies : Policies)
    (input : InputTimeline Time) (schedule : SamplingSchedule Time) (t : Nat) (l : Lane) :
    fixedScheduledCheckedOutputAt p policies input schedule t l =
      fixedScheduledCheckedSpecification p policies input schedule t l :=
  fixed_scheduled_complete_contract p policies input schedule t l

example (p : Parameters) (m : GatewayModes) (i : InputHistory) (t : Nat) (l : Lane) :
    fixedOutputAt p m i t l = fixedSpecificationAt p m i t l ∧ stateAt i t = () :=
  fixed_simulation_contract p m i t l

example (p : Parameters) :
    fixedNodes p = fixedNodesSpec p ∧ fixedWires p = fixedWiresSpec p :=
  fixed_graph_contract p

example (p : Parameters) (n d : FixedNode) :
    fixedDriver p n = some d ↔ (d, n) ∈ fixedWires p :=
  fixed_driver_wire_equivalence p n d

example (q : QuantMode) (z : Int) (hl : -2048 ≤ z) (hu : z ≤ 2047) :
    twelveGatewayCode q ⟨z, 11⟩ = z ∧ twelveOutputCode q ⟨z, 11⟩ = 16 * z :=
  fixed_twelve_grid_contract q z hl hu

example (q : QuantMode) (bits : Fin 4096) :
    twelveOutputCode q ⟨decodeTwelveBits bits, 11⟩ =
      16 * decodeBits .w16 (signExtendTwelve bits) ∧
    twelveOutputCode q ⟨decodeTwelveBits bits, 11⟩ * 2048 =
      decodeBits .w16 (signExtendTwelve bits) * 32768 :=
  hardware_simulation_normalization q bits

example (p : Parameters) (policies : Policies) (i : InputHistory)
    (t : Nat) (hr : p.resolution = .finite 12) :
    fixedSimulationState p policies i t = .running :=
  fixed_twelve_all_histories_running p policies i t hr

example (p : Parameters) (policies : Policies) (t : Nat) (l : Lane) :
    fixedSimulationState p policies (fixedNonzeroInput p) t = .running ∧
    fixedStoppedOutputAt p policies (fixedNonzeroInput p) t l =
      some (.ok ⟨t, l, fixedSpecificationWord p (policySetting p policies l)
        (fixedNonzeroSample p)⟩) :=
  fixed_unbounded_nonzero_operation p policies t l

example (p : Parameters) (m : GatewayModes) (i : InputHistory) (n : Nat) :
    fixedRun p m i n = (List.range n).map (fun t l => fixedSpecificationAt p m i t l) :=
  fixed_unbounded_history_contract p m i n

/-- Existing arithmetic component clients remain supported at their explicit boundary. -/
example (g : GatewaySetting) (s : Sample) :
    convertCode g s = gatewaySpecCode g s := convertCode_eq_spec g s

example : selectedWidth (.finite 17) = .w16 ∧ backendWidth (.finite 17) = .w8 :=
  backend_17_discrepancy

example (ctx : CacheContext) (p : Parameters)
    (valid : ValidResolution p.resolution) (miss : exactCacheHit p ctx = false)
    (policies : Policies) (i : InputHistory) (t : Nat) (l : Lane) :
    initializeExactGraph ctx true p = .drawn (selectedWidth p.resolution) :=
  (fixed_validated_contract ctx p valid miss policies i t l).1

end Casper.Blocks.SnapAdc.Client
