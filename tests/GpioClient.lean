import CasperLean.Candidates

namespace Casper.Blocks.Gpio.Client

example (c : Source.Config) (old : List String) :
    MaskContract c old (Source.normalInitialize c old) := initializer_contract c old

example (d : Trace.Direction) (f : Trace.Format) (r : Trace.Resolution)
    (input : Nat → Option Trace.Dyadic) (t : Nat) :
    execute d f r input t = Trace.streamSpec f r input t :=
  family_contract d f r input t

example (d : Trace.Direction) (f : Trace.Format) (r : Trace.Resolution)
    (x : Trace.Dyadic) (t : Nat) :
    Trace.observe d f r (fun _ => some x) (t + r.latency) =
      some (Trace.numericalSpec f r t x) := Trace.productive_witness d f r x t

example (c : Source.Config) (p : Source.BackendPlan) (h : Source.backend c = .ok p) :
    RepairedBackendContract c p := repaired_backend_contract c p h

example (path : String) : Source.gatewayName path = Source.maskGatewayName path :=
  gateway_naming_contract path

example (width : Nat) (ddr : Bool) :
    Source.inputDelayWidth width ddr = Source.inputPadWidth width ddr :=
  (input_delay_shape_contract width ddr).1

example (ddr bypass : Bool) : (Source.padDrivers ddr bypass).length = 1 :=
  unique_pad_driver ddr bypass

example (edges : Nat → Source.OutputEdge) (samples : Nat → Bool × Bool) (t : Nat) :
    Source.fabricOutput (Source.fabricRun edges samples (t + 1)) =
      Source.sampleOnEdge (edges t) (samples t).1 (samples t).2 :=
  fabric_run_contract edges samples t

example (n : Nat) : ∃ p, Source.backend (ddrWitness (n + 1) .output) = .ok p :=
  positive_backend_ddr n

end Casper.Blocks.Gpio.Client
