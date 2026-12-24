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


example (initVal : BitVec 32) (events : List WishboneCdc.CdcEvent) :
    let tr := WishboneCdc.cdcRun initVal events
    let drained := WishboneCdc.cdcRun initVal (events ++ WishboneCdc.quiescentDrain)
    tr.state.pending.length ≤ 4 ∧
    tr.state.userDataOut ∈ initVal :: tr.committedWords ∧
    drained.state.userDataOut = tr.state.regBuffer ∧
    drained.state.pending = [] ∧
    WishboneCdc.cdcIdle drained.state = true := by
  have h := WishboneCdc.nonblocking_coalescing_cdc_contract initVal events
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

#check WishboneCdc.shiftQueue_refines_listQueue
#check WishboneCdc.zero_wait_ack_and_no_phantom_ack
#check WishboneCdc.in_flight_freezes_cdc_data
#check WishboneCdc.nonblocking_coalescing_cdc_contract
#check WishboneCdc.idle_write_flushes_in_three_user_clks
#check WishboneCdc.three_write_arm_pulse_delivered_in_order
#check WishboneCdc.five_write_burst_delivered_in_order
#check WishboneCdc.cdcRun_invariant

#guard resolvedInit "dec2hex(42)" == some 42
#guard resolvedInit "42" == some 42

end Casper.SoftwareRegister.PublicClient
