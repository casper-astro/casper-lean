import CasperLean.Candidates

namespace Casper.Blocks.VlaDts.Client
open Casper.Blocks.VlaDts

example (c : Config) (rst : Bool) (p : OutputPort) :
    runOutput c rst p = some (publicSpec c p) := family_contract c rst p

example (config : Nat → Config) (reset : Nat → Bool) (t : Nat) (p : OutputPort) :
    runStream config reset t p = some ⟨t, p, publicSpec (config t) p⟩ :=
  stream_contract config reset t p

example (m : Int) (w : Nat) :
    resolveIntegerWidth m = some w ↔ IntegralWidth m w := integer_width_complete m w

example (config : Nat → Config) (reset : Nat → Bool) (n m : Nat)
    (h : n ≤ m) (port : OutputPort) :
    (runPrefix config reset m port).take n = runPrefix config reset n port :=
  prefix_consistency config reset n m h port

example (p : Backend.Parameters) (raw : Option Backend.DtsConfig) :
    Backend.InitializeSpecification p raw (Backend.initializeBlock p raw) :=
  Backend.initialize_contract p raw

example (p : Backend.Parameters)
    (instanceOk : p.instanceNumber = 0 ∨ p.instanceNumber = 1)
    (muxOk : p.muxFactorBits = 2) :
    ∃ top, Backend.planBlock p (some Backend.suppliedDtsConfig) = .ok top :=
  Backend.supplied_generation_exists p instanceOk muxOk

example (p : Backend.Parameters) (config : Backend.IPConfig) :
    Backend.IPContract p config (Backend.ipCommands p config) := Backend.ip_contract p config

example (path : String) (ins outs : List String) :
    (runMask path ins outs).gatewayIns.length = ins.length ∧
    (runMask path ins outs).gatewayOuts.length = outs.length :=
  callback_preserves_counts path ins outs

example : circuit = circuitSpec ∧ circuitWires = circuitWiresSpec :=
  full_graph_contract

example (s : Hardware.ControlState) (events : List Hardware.ControlEvent)
    (event : Hardware.ControlEvent) :
    Hardware.ControlContract (Hardware.runControl s events) event
      (Hardware.runControl s (events ++ [event])) :=
  Hardware.control_history_contract s events event

example (s : Hardware.SlipState) (request : Hardware.Lanes) (l : Hardware.Lane) :
    Hardware.slipStrobe s request l = (!s.reset.far && request l && !(s.previous l)) ∧
    Hardware.bitslipSignal s request l =
      (!s.reset.far && (s.delayed l || (request l && !(s.previous l)))) :=
  Hardware.bitslip_lane_contract s request l

example (s : Hardware.SlipState) (request : Hardware.Lanes) :
    Hardware.bitslipSignal
      (Hardware.slipStep (Hardware.slipStep (Hardware.slipAssertReset s) false request)
        false request) request = Hardware.lowLanes :=
  (Hardware.bitslip_held_reset_release s request).2

example (s : Hardware.UserState) (first second : Hardware.Lanes)
    (released : s.reset = Hardware.releasedPipe) :
    Hardware.locked (Hardware.userStep (Hardware.userStep s false first) false second) = first :=
  Hardware.locked_two_user_edges s first second released

example (data : Hardware.Bits 128) (flags : Hardware.Sidebands) :
    Hardware.HalfWidthPacking data flags (Hardware.halfWidthPack data flags) :=
  Hardware.half_width_packing_contract data flags

example (data : Hardware.Bits 128) (flags : Hardware.Sidebands) :
    Hardware.QuarterWidthPacking data flags (Hardware.quarterWidthPack data flags) :=
  Hardware.quarter_width_packing_contract data flags

example (p : Parameters) (supported : p.muxBits = 2) (rst : Bool) (port : OutputPort) :
    admitIntegerConfiguration p = some ⟨p, 384⟩ ∧
    resolveInteger p = some ⟨p, 384⟩ ∧
    runOutput ⟨p, 384⟩ rst port = some (publicSpec ⟨p, 384⟩ port) :=
  admitted_simulation_contract p supported rst port

example (path suffix : String) :
    clearName (path ++ "_" ++ suffix) = Backend.gatewayName path suffix :=
  gateway_name_agreement path suffix

example (state : Backend.PlatformState) (p : Backend.Parameters)
    (mux : Backend.ResolvedMux) (raw : Option Backend.DtsConfig) (supported : Bool) :
    Backend.ConstructionTransactionContract state mux supported
      (Backend.constructBlock state p mux raw supported) :=
  Backend.construction_transaction_contract state p mux raw supported

example (p : Backend.Parameters) (raw : Option Backend.DtsConfig) (rst : Bool)
    (port : OutputPort) (state : Hardware.ControlState) (event : Hardware.ControlEvent)
    (data : Hardware.Bits 128) (flags : Hardware.Sidebands) :
    Backend.GenerationSpecification p raw (Backend.planBlock p raw) :=
  (supported_generation_contract p raw rst port state event data flags).1

end Casper.Blocks.VlaDts.Client

