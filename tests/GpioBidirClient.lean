import CasperLean.Candidates

namespace Casper.GpioBidir.Client

open Casper.GpioBidir

example (c : Config) (initial : Initial c.bitwidth.toNat)
    (inputs : Nat → Input) (external : Nat → Bus c.bitwidth.toNat) (edge : Nat) :
    runConfigured c initial inputs external edge =
      configuredSpec c initial inputs external edge :=
  configured_contract c initial inputs external edge

example {w : Nat} (initial : Initial w) (inputs : Nat → Input)
    (external : Nat → Bus w) (edge : Nat) :
    observe (run initial inputs external edge) (external edge) =
      publicSpec initial inputs external edge :=
  (run_contract initial inputs external edge).2

example (group : IOGroup) (n : Nat) :
    Usable (productiveConfig group n) := productive_config_usable group n

example (w : Nat) (x : RawSample) :
    (convertWord w x).toNat = x.bits.toNat % (2 ^ w) := numerical_modulo w x

example {w : Nat} (initial : Initial w) (inputs : Nat → Input)
    (external : Nat → Bus w) (source delivery : Nat) :
    (run initial inputs external delivery).rxEvent = some source ↔
      delivery = source + 1 :=
  sample_delivery_exact_iff initial inputs external source delivery

example (c : Config) (h : Usable c) (fullname sourcePath : String)
    (bindings : GatewayBindings) : RepairedBackendContract c fullname sourcePath bindings :=
  repaired_backend_contract c h fullname sourcePath bindings

example (path : String) (port : GatewayPort) :
    gatewayCandidate path port = maskGatewayName path port :=
  gateway_naming_contract path port

example (w : Nat) (fullname sourcePath data receive direction : String) :
    (hdlBindings w fullname sourcePath ⟨some data, some receive, some direction⟩).map
      HdlBinding.signal = ["user_clk", fullname ++ "_ext", data, receive, direction] :=
  registered_hdl_preserves_references w fullname sourcePath data receive direction

example (c : Config) (h : ¬ Usable c) (outs ins : List GatewayRole) :
    ∃ error, maskActions c outs ins = .error error ∧ backendPlan c = .error error :=
  mask_hard_error_before_mutation c h outs ins

example (c : Config) (h : c.bitwidth ≤ 0) (initial : Initial c.bitwidth.toNat)
    (inputs : Nat → Input) (external : Nat → Bus c.bitwidth.toNat) (edge : Nat) :
    runConfigured c initial inputs external edge = .rejected .invalidBitwidth :=
  nonpositive_configuration_rejected c h initial inputs external edge

end Casper.GpioBidir.Client
