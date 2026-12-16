import CasperLean.Candidates

namespace Casper.OneHundredGbe.Client

example {Debug : Type} (latency : Nat) (initial : RegisterState GatewayInput)
    (gateway : Nat → GatewayInput) (user : Nat → WrapperInput Debug) (clock : Nat) :
    wrapperRun latency initial gateway user clock = wrapperSpec latency initial gateway user clock :=
  fixedWrapper_contract latency initial gateway user clock

example (latency : Nat) (initial : RegisterState GatewayInput)
    (input : Nat → GatewayInput) (clock : Nat) :
    receiveOutput latency initial input (clock + latency) = input clock :=
  receiveOutput_delivery latency initial input clock

example (targets : List (String × Nat)) (target : String × Nat) (h : target ∈ targets) :
    drawLink (rxValidityNodes targets) ⟨"rx_debug_valid", 1, target.1, target.2⟩ = .connected :=
  rx_validity_links_connected targets target h

example : rxValidityTargets defaultConfig = [] := default_configuration.2.2

example (config : ResolvedConfig) (resetInit andInit : Bool)
    (inputs : Nat → WrapperInput Bool) (gateways pipeline : Nat → GatewayInput)
    (counter : DebugCounter) (enable : Nat → Bool)
    (hselected : counterEnabled config.debug counter = true)
    (hsource : counterEnable config andInit inputs gateways pipeline counter = some enable)
    (sample : Nat) :
    counterRegisterOutput config resetInit andInit inputs gateways pipeline counter (sample + 2) =
      some (some ⟨some sample, Casper.SoftwareRegister.specificationWord
        [counterBits config.debugWidth.toNat
          (configuredDebugCountSpec config counter resetInit (fun clock => (inputs clock).debugRst)
            enable sample)]⟩) :=
  counterRegisterOutput_contract config resetInit andInit inputs gateways pipeline counter enable
    hselected hsource sample

example (config : ResolvedConfig) : debugBuild config = .missingRxValidity ↔ False :=
  debugBuild_missing_iff config

example (config : ResolvedConfig) (h : config.debugWidth ≤ 0) : debugBuild config = .rejected :=
  nonpositive_parent_width_rejected config h

example (config : ResolvedConfig) (h : config.inputLatency < 0) : debugBuild config = .rejected :=
  negative_latency_rejected config h

example (config : ResolvedConfig) (hbuild : debugBuild config = .built) :
    resolveLatency config.inputLatency = .ok (configLatency config) :=
  (built_latency_resolves config hbuild).1

example (initial : TxSnapshotDrive) (inputs : Nat → WrapperInput Bool) (latency : Nat)
    (registers : RegisterState GatewayInput) (gateways : Nat → GatewayInput) (sample : Nat) :
    txSnapshotDrive initial inputs (receiveOutput latency registers gateways)
        (sample + latency + 1) = txSnapshotSample (inputs (sample + latency)) (gateways sample) :=
  txSnapshot_pipeline_delivery initial inputs latency registers gateways sample

example (config : ResolvedConfig) (initial : RxSnapshotDrive) (latency : Nat)
    (registers : RegisterState GatewayInput) (gateways : Nat → GatewayInput) (sample : Nat) :
    rxSnapshotDrive config initial (receiveOutput latency registers gateways)
        (sample + latency + 1) = rxSnapshotSample config (gateways sample) :=
  rxSnapshot_pipeline_delivery config initial latency registers gateways sample

example (word : BitVec 512) :
    (((payloadSlice 0 word ++ payloadSlice 128 word) ++ payloadSlice 256 word) ++
      payloadSlice 384 word) = word := payload_slices_full_width word

example (config : ResolvedConfig) :
    generatedDebugNodes config = requiredDebugNodes config ∧
    generatedDebugWires config = requiredDebugWires config := generated_debug_graph_contract config

example (path suffix : String) : jasperGatewayName path suffix = matlabGatewayName path suffix :=
  gateway_names_agree path suffix

example (length : Int) (h : 0 < length) :
    resolveFrameLength length = .ok (frameWidth length.toNat, length - 1) :=
  txerrctr_frame_limit_resolution length h

example : frameError (frameWidth 2) 1 (frameWitnessInput 5) 5 = false :=
  six_word_frame_alias_witness.2

example : debugBuild producibleDebugConfig = .built := producible_debug_witness.1

end Casper.OneHundredGbe.Client
