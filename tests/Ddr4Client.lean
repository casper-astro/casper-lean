import CasperLean.Candidates

namespace Casper.Blocks.Ddr4.Client

example : burstWidthAllowed (some (Hardware.parsedInteger 27)) = true := by decide
example : burstWidthAllowed (some (Hardware.parsedInteger 28)) = false := by decide

example (cfg : MaskConfig) (history : Nat → Sim.Inputs Nat)
    (users : Nat → Hardware.UserInput) (vendors : Nat → Hardware.VendorObservation)
    (t : Nat) :
    Sim.Contract (Sim.trace cfg history t).outputs ∧
    Hardware.Contract (users t) (vendors t) (Hardware.run users vendors t) :=
  family_contract cfg history users vendors t

example (w m : Int) : Hardware.resolveConfig (some m) (some w) = .ok (Hardware.plan w m) ↔
    w = 512 ∧ m = 64 := Hardware.initialize_contract w m

example (cfg : MaskConfig) (outs : List InputPort) (ins : List OutputPort) :
    (Mask.runMask cfg (outs.map (Mask.knownGateway inputSuffix))
      (ins.map (Mask.knownGateway outputSuffix))).error = none :=
  (Mask.parameterized_success cfg outs ins).1

example (users : Nat → Hardware.UserInput) (vendors : Nat → Hardware.VendorObservation) (t : Nat) :
    Hardware.Contract (users t) (vendors t) (Hardware.run users vendors t) :=
  Hardware.trace_contract users vendors t

example : (Hardware.executeControl {Hardware.serviceObservation 1 with receiveReady := false}).pop = false :=
  Hardware.read_stalled_when_receive_fifo_full.2.1

example : (Hardware.executeControl {Hardware.serviceObservation 1 with receiveProgFull := true}).pop = false :=
  Hardware.read_stalled_when_receive_fifo_full.2.2.2.2.1

example (vs : Nat → Hardware.VendorObservation) (released : Nat → Nat)
    (hw : ∀ t, Hardware.RxWellFormed (Hardware.rxCreditTrace vs released t) (vs t))
    (t : Nat) : (vs t).returnedValid = true → (vs t).receiveReady = true :=
  (Hardware.rx_lossless_backpressure_safety vs released hw t).2

example : (Hardware.executeControl {Hardware.serviceObservation 1 with readsPending := 64}).pop =
    false := by decide

example (cfg : MaskConfig) (history : Nat → Sim.Inputs Bool) :
    ¬ ∃ t data, Sim.delivery (Sim.trace cfg history t) = some data :=
  Sim.no_memory_progress cfg history

example (w m : Hardware.ParsedWidth) :
    Hardware.resolveParsedConfig (some m) (some w) = .ok Hardware.fixedPlan ↔
      Hardware.ExactWidth w 512 ∧ Hardware.ExactWidth m 64 :=
  Hardware.parsed_initialize_contract w m

example (offset : Int) (denominator : Nat) (h : offset ≠ 0) :
    Hardware.matchesWidth (.number (512 * (denominator : Int) + offset) denominator) 512 = false :=
  Hardware.nonzero_fraction_offset_rejected 512 offset denominator h

example (path : String) (port : Gateway.Port) :
    Gateway.candidate path port = Gateway.maskName path port :=
  Gateway.naming_contract path port

example (path : String) (references : Gateway.Port → String) (port : Gateway.Port) :
    Gateway.signal path (Gateway.registeredBindings references) port = references port :=
  Gateway.registered_reference path references port

example (cfg : MaskConfig) (stem : String) (bindings : Gateway.Bindings)
    (w m : Hardware.ParsedWidth) (h : Hardware.ExactWidth w 512 ∧ Hardware.ExactWidth m 64) :
    RepairedBackendContract cfg stem bindings w m :=
  repaired_backend_contract cfg stem bindings w m h

end Casper.Blocks.Ddr4.Client
