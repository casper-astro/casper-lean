import CasperLean.Candidates

namespace Casper.ReorderFamilyClient

open Casper.ReorderFamily

example (raw : RawConfig) (c : Resolved) (ready : resolve raw = .ready c) :
    WellFormed c ∧ c.repLatency = ceilBits c.lanes :=
  resolve_wellFormed raw c ready

example (c : Resolved) (trace : Nat → Input) (initial : Nat → LaneData) :
    TraceContract c trace initial (executionWires c trace initial) :=
  circuit_refines_source c trace initial

example (c : Resolved) (trace : Nat → Input) (initial : Nat → LaneData)
    (time event : Nat) (produced : (circuitAt c trace initial time).origin = some event) :
    (trace event).en = true ∧
    (circuitAt c trace initial time).data =
      (List.range c.lanes).map (encodeLanes c (trace event).data) :=
  output_has_input_event c trace initial time event produced

example (c : Resolved) (trace : Nat → Input) (initial : Nat → LaneData)
    (event : Nat) (enabled : (trace event).en = true) :
    (circuitAt c trace initial (event + outputDelay c)).valid = true :=
  valid_event_delivery c trace initial event enabled

example (sync : Nat → Bool) (data : Nat → LaneData) (initial : Nat → LaneData)
    (time : Nat) :
    (circuitAt deliveryIdentityConfig (continuousInput sync data) initial (time + 3)).origin =
      some time ∧
    (circuitAt deliveryIdentityConfig (continuousInput sync data) initial (time + 3)).data =
      [data time 0] ∧
    (circuitAt deliveryIdentityConfig (continuousInput sync data) initial (time + 3)).valid = true :=
  singleton_identity_every_clock sync data initial time

example {α : Type} {length : Nat} (initial : Memory (Bool × Nat) α)
    (bank : Bool) (frame : Nat) (data : Nat → α) (mapping : Fin length → Fin length)
    (slot : Fin length) :
    memoryRun initial (frameWrites bank length frame data) (bank, (mapping slot).val) =
      gatherCell frame data mapping slot :=
  completed_bank_gather initial bank frame data mapping slot

example (c : Resolved) (word : Word) (wide : isWide c = true) :
    (encodeData c word).bits =
      word.bits / 2 ^ (word.width - c.raw.nBits.toNat) % 2 ^ c.raw.nBits.toNat ∧
    (encodeData c word).width = c.raw.nBits.toNat ∧
    (encodeData c word).signed = false ∧ (encodeData c word).binaryPoint = 0 :=
  packed_word_exact c word wide

-- CASPER-061 & CASPER-062 positive contracts
example (c : Resolved) (trace : Nat → Input) (initial : Nat → LaneData)
    (time : Nat) (ready : c.mapLatency ≤ time) :
    sourceForwardedMap c (executionWires c trace initial) time =
      (historyCell (initialMapMemory c)
        (fun k => (actualSample c trace initial k).mapWrite)
        (time + 1)
        (clockDelay 0 (c.mapLatency + 1) (executionWires c trace initial).low time %
          frameLength c)).value :=
  sourceForwardedMap_eq_latest c trace initial time ready

example (bits address : Nat) (pos : 0 < bits) (lt : address < 2 ^ bits) :
    signedPackBits bits (signedInitialMapEntry (2 ^ bits) address) = address :=
  signed_initial_map_exact bits address pos lt

example :
    (circuitAt feedbackConfig feedbackTrace feedbackVendor 11).origin = some 3 ∧
    (circuitAt feedbackConfig feedbackTrace feedbackVendor 11).valid = true :=
  ⟨feedback_event_three_now_delivered.1, feedback_event_three_now_delivered.2.1⟩

example :
    (List.range 4).map (fun slot =>
      (circuitAt generalConfig taggedTrace zeroVendor (8 + slot)).origin) =
        [some 1, some 2, some 0, some 3] :=
  higher_order_forwarded_frame_produces.1

-- CASPER-170, CASPER-263, CASPER-330, CASPER-343, CASPER-361, CASPER-400, CASPER-401
example (c : Resolved) :
    getParamStr (sharedBramParams c) "desc_str" = none ∧
    getParamStr (sharedBramParams c) "type_desc" = none :=
  ⟨(shared_bram_stock_mask_fields_exact c).1, (shared_bram_stock_mask_fields_exact c).2.1⟩

example (c : Resolved) :
    (currentMapParams c).filter (fun kv => kv.1 == "addra_implementation") =
      [("addra_implementation", "core")] ∧
    (currentMapParams c).filter (fun kv => kv.1 == "addrb_implementation") =
      [("addrb_implementation", "behavioral")] :=
  ⟨(current_map_port_implementations_exact c).1, (current_map_port_implementations_exact c).2.1⟩

example : resolve threeLaneWitness = .ready threeLaneConfig ∧ threeLaneConfig.repLatency = 2 :=
  ⟨three_lane_resolves_and_produces.1, three_lane_resolves_and_produces.2.1⟩

example : resolve { map := [1, 0], nBits := 7345 } = .sourceError .packedLayout :=
  oversized_packed_memory_error.1

example (raw : RawConfig) (c : Resolved) (ready : resolve raw = .ready c) :
    inputDelay c ≤ maxDelay ∧ postDelay c ≤ maxDelay :=
  resolved_delays_within_max raw c ready

example :
    resolveFractional halfDoubleRaw = .integerOutcome (.sourceError .doubleBufferOutsideRange) :=
  half_double_buffer_rejected.2.1

example (values : List Int) (bad : permutation values = false) :
    computeOrder values = .invalid :=
  invalid_permutation_rejected values bad

-- Service & uniqueness contracts
example (raw : RawConfig) (c : Resolved) (ready : resolve raw = .ready c)
    (mode : c.mode = .identity) (trace : Nat → Input) (initial : Nat → LaneData)
    (enabled : ∀ time, (trace time).en = true) (event : Nat) :
    (circuitAt c trace initial
      (inputDelay c + frameLength c + event + c.readLatency)).origin = some event :=
  (resolved_identity_continuous_delivery raw c ready mode trace initial enabled event).1

example (raw : RawConfig) (c : Resolved) (ready : resolve raw = .ready c)
    (mode : c.mode = .inplaceTwo) (trace : Nat → Input) (initial : Nat → LaneData)
    (enabled : ∀ time, (trace time).en = true)
    (quiet : ∀ time, (trace time).sync = false) (event : Nat) :
    ∃ time, (circuitAt c trace initial time).origin = some event ∧
      (circuitAt c trace initial time).data =
        (List.range c.lanes).map (encodeLanes c (trace event).data) ∧
      (circuitAt c trace initial time).valid = true :=
  resolved_two_continuous_every_event raw c ready mode trace initial enabled quiet event

example (raw : RawConfig) (c : Resolved) (ready : resolve raw = .ready c)
    (mode : c.mode = .doubleBuffer) (data : Nat → LaneData) (initial : Nat → LaneData)
    (frame slot : Nat) (slotBound : slot < frameLength c) :
    (circuitAt c (doubleServiceTrace data) initial
      (inputDelay c + ((frame + 1) * frameLength c + slot) + c.readLatency + 2)).origin =
      some (frame * frameLength c + mapAt c slot) :=
  (resolved_double_service_every_frame raw c ready mode data initial frame slot slotBound).1

example (raw : RawConfig) (c : Resolved) (ready : resolve raw = .ready c)
    (mode : c.mode = .inplaceGeneral) (trace : Nat → Input) (initial : Nat → LaneData)
    (enabled : ∀ time, (trace time).en = true)
    (quiet : ∀ time, (trace time).sync = false) (later : Nat) :
    ∃ event, (trace event).en = true ∧
      (circuitAt c trace initial (frameLength c + outputDelay c + later)).origin = some event ∧
      (circuitAt c trace initial (frameLength c + outputDelay c + later)).data =
        (List.range c.lanes).map (encodeLanes c (trace event).data) ∧
      (circuitAt c trace initial (frameLength c + outputDelay c + later)).valid = true :=
  resolved_general_continuous_production raw c ready mode trace initial enabled quiet later

example (c : Resolved) (trace : Nat → Input) (initial : Nat → LaneData)
    (mode : c.mode ≠ .doubleBuffer) (first second event : Nat)
    (firstValid : (circuitAt c trace initial first).valid = true)
    (secondValid : (circuitAt c trace initial second).valid = true)
    (firstOrigin : (circuitAt c trace initial first).origin = some event)
    (secondOrigin : (circuitAt c trace initial second).origin = some event) : first = second :=
  nondouble_valid_origins_unique c trace initial mode first second event
    firstValid secondValid firstOrigin secondOrigin

example (drawing : FractionalReady) (trace : Nat → Input) (initial : Nat → LaneData) :
    FractionalTraceContract drawing trace initial (executionWires drawing.core trace initial)
      (fractionalAt drawing trace initial) :=
  fractional_refines_source drawing trace initial

example (raw : FractionalRaw) (drawing : FractionalReady)
    (ready : resolveFractional raw = .ready drawing)
    (trace : Nat → Input) (initial : Nat → LaneData) (time : Nat) :
    fractionalAt drawing trace initial time = circuitAt drawing.core trace initial time :=
  resolved_fractional_equals_circuit raw drawing ready trace initial time

-- Shaped array, MATLAB equality/cache, reuse_block, topology, and callback lifecycle
example : resolveShapedMap {} matrix2x2Witness = .integerOutcome (.sourceError .invalidPermutation) :=
  matrix_2x2_rejected_single_buffer

example : allNumericClasses.length = 11 :=
  matlab_equality_contracts.1

example :
    matlabStrcmp "on" (.cell [1, 1] [matlabChar "on"]) = true :=
  strcmp_and_get_var_contracts.2.1

example :
    (generatedWires (resolveEmission (makeRawPlan generalWitness 3))).contains
      ("map_forward_0/1", "map_mux/3") = true :=
  generated_topology_and_routing_exact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

example :
    (runReorderCallback generalWitness false (fun name => name == "current_map")).failedChild =
      some "current_map" :=
  short_circuit_child_error_contract.2.1

end Casper.ReorderFamilyClient
