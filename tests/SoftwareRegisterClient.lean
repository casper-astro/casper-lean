import CasperLean.Candidates

namespace Casper.SoftwareRegister.PublicClient
open Casper.SoftwareRegister

example (c : Config) (input : Nat → Option Frame) (n : Nat) :
    runTo c input n = toSpecification c input n := runTo_refines c input n

example (c : Config) (input : Signal Bits) (n : Nat) :
    runFrom c input n = fromSpecification c input n := runFrom_refines c input n

example (c : Config) (input : Nat → Option Frame) (t : Nat) :
    run c input t = specification c input t := complete_contract c input t

example (c : Config) (input : Nat → Option Frame) (s : Nat) (value : Frame)
    (hne : c.fields ≠ []) (hin : input s = some value) :
    (runToAt c input (s + (c.ioDelay + 1))).gateway =
      some ⟨some s, specificationWord value⟩ := to_event_delivery c input s value hne hin

example (c : Config) (frame : Frame) (hc : c.Legal) (h : Shaped c.fields frame) :
    unpackSpec c.fields (specificationWord frame) = frame := field_roundtrip c frame hc h

example : resolve libraryDefaults = .ok defaultConfig := library_defaults_resolve

example (c : Config) :
    generatedNodes c = specifiedSharedNodes c ++ (layout c).flatMap (specifiedLaneNodes c) ∧
    generatedWires c = specifiedSharedWires c ++ (layout c).flatMap (specifiedLaneWires c) :=
  generated_graph_complete c

example (p : Resolved) (n : Normalized) (h : checkMask p = .ok n)
    (w t : Int) (hm : (w, t) ∈ n.widths.zip n.types) :
    0 < w ∧ (t = 2 → w = 1) := mask_success_individual_widths p n h w t hm

example (a : Arith) (width : Nat) (binPoint : Int) :
    (simulationConversion a width binPoint = .convertSimulationSigned width binPoint) ↔
      a = .signed := simulation_conversion_preserves_signedness a width binPoint

example : storedConversionSaturates = false := stored_conversion_wraps

example (c : Config) (a b : LayoutEntry) (hd : c.direction = .toProcessor)
    (hs : c.simPort = true) (ha : a ∈ layout c) (hb : b ∈ layout c) (hne : a ≠ b) :
    (lanePlan c a).declaredOutputPort ≠ (lanePlan c b).declaredOutputPort :=
  to_source_distinct_outports c a b hd hs ha hb hne


example (initVal : BitVec 32) (events : List WishboneCdc.CdcEvent)
    (hnr : ∀ e ∈ events, WishboneCdc.nonResetEvent e) :
    (WishboneCdc.cdcRun initVal (events ++ [.user, .user, .user])).deliveredWrites =
      (WishboneCdc.cdcRun initVal events).ackedWrites ∧
    (WishboneCdc.cdcRun initVal events).state.userDataOut ∈
      initVal :: (WishboneCdc.cdcRun initVal events).ackedWrites :=
  ⟨(WishboneCdc.lossless_tearing_free_cdc_contract initVal events hnr).2.2.2.1,
   (WishboneCdc.lossless_tearing_free_cdc_contract initVal events hnr).2.1⟩

#check WishboneCdc.slave_delivery
#check WishboneCdc.read_during_cdc
#check WishboneCdc.pending_ack_bound
#check WishboneCdc.slave_invariant
#check WishboneCdc.queued_service
#check WishboneCdc.pulse_retained

#guard resolvedInit "dec2hex(42)" == some 42
#guard resolvedInit "42" == some 42

end Casper.SoftwareRegister.PublicClient
