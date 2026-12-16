import CasperLean.Candidates

namespace Casper.FftUnscramblerClient

open Casper.FftUnscrambler

example : maskDefaults ≠ initializerDefaults := defaults_distinct

example (p : Parameters) :
    scalarReorderParameters (normalizeParameters p) = reorderParameters p :=
  normalize_reorder_parameters p

example (ctx : Context) (p : ScalarParameters) (constant : Bool)
    (c : CircuitConfig) (ready : resolveScalarCircuit ctx p constant = .ok c) :
    ConfigCompatible c :=
  (resolved_scalar_family_source ctx p constant c ready).2.1

example (ctx : Context) (p : ScalarParameters) (constant : Bool)
    (input : Input) (initial : Nat → Casper.ReorderFamily.LaneData)
    (c : CircuitConfig) (ready : resolveScalarCircuit ctx p constant = .ok c) :
    UsefulModeContract c :=
  (resolved_scalar_family_complete ctx p constant input initial c ready).2.2.1

example (ctx : Context) (p : Parameters) (constant : Bool)
    (input : Input) (initial : Nat → Casper.ReorderFamily.LaneData)
    (c : CircuitConfig) (ready : resolveCircuit ctx p constant = .ok c) (time : Nat) :
    runFamily ctx p constant input initial time = .ok (runAt c input initial time) :=
  (resolved_family_contract ctx p constant input initial c ready).1 time

example (c : CircuitConfig) (input : Input)
    (initial : Nat → Casper.ReorderFamily.LaneData) (time : Nat)
    (async : c.async = true) :
    (runAt c input initial time).valid =
      some (Casper.ReorderFamily.clockDelay false
        (Casper.ReorderFamily.outputDelay c.reorder + c.logLanes) input.enable time) :=
  asynchronous_valid_latency c input initial time async

example (width : Nat) (words : List Nat) :
    unpackMSB width words.length (packMSB width words) =
      words.map (fun word => word % radix width) :=
  unpackMSB_packMSB width words

example (c : CircuitConfig) (input : Input)
    (initial : Nat → Casper.ReorderFamily.LaneData)
    (async : c.async = false) (constant : c.synchronousEnable = false)
    (time stream lane : Nat) :
    originalEvent c input initial time stream lane = none :=
  synchronous_false_constant_no_events c input initial async constant time stream lane

example (c : CircuitConfig) (input : Input)
    (initial : Nat → Casper.ReorderFamily.LaneData) (time stream lane : Nat)
    (compatible : ConfigCompatible c) (streamBound : stream < c.streams)
    (laneBound : lane < laneCount c) :
    (runAt c input initial time).data[stream * laneCount c + lane]? =
      some (publicLane c input initial time stream lane) :=
  public_lane_data_index c input initial time stream lane compatible streamBound laneBound

example :
    ¬ ParentValid { fftSize := 7, logLanes := 4 } ∧
    plan { fftSize := 7, logLanes := 4 } = .parentError ∧
    callback { cacheHit := true } { fftSize := 7, logLanes := 4 } = .parentError :=
  parent_rejects_empty_map

example (streams lanes : Nat) (hs : 12 ≤ streams) (hl : 11 ≤ lanes) :
    payloadName streams lanes "in" 1 10 = "in1_10" ∧
    payloadName streams lanes "in" 11 0 = "in11_0" ∧
    payloadName streams lanes "in" 1 10 ≠ payloadName streams lanes "in" 11 0 ∧
    payloadName streams lanes "out" 1 10 = "out1_10" ∧
    payloadName streams lanes "out" 11 0 = "out11_0" ∧
    payloadName streams lanes "out" 1 10 ≠ payloadName streams lanes "out" 11 0 :=
  disambiguated_stream_one_lane_ten_distinct streams lanes hs hl

example (m : Nat) (hm : 11 ≤ m) :
    Casper.Blocks.SquareTransposer.validMuxLocation m 1 11 ∧
    Casper.Blocks.SquareTransposer.validMuxLocation m 2 1 ∧
    Casper.Blocks.SquareTransposer.muxName 1 11 = "Mux1_11" ∧
    Casper.Blocks.SquareTransposer.muxName 2 1 = "Mux2_1" ∧
    Casper.Blocks.SquareTransposer.muxName 1 11 ≠
      Casper.Blocks.SquareTransposer.muxName 2 1 :=
  inherited_barrel_stage_eleven_distinct m hm

example (oldC : SavedUserData) (args : List MatlabValue) (h : Nat) :
    sameStateCheck (invalidateStateRecord (some oldC)) args h = false :=
  invalidate_state_forces_miss oldC args h

example (streams lanes : Nat) (async : Bool) :
    (generatedBlocks streams lanes async).Nodup ∧
    (∀ b, b ∈ generatedBlocks streams lanes async ↔ ExpectedBlock streams lanes async b) ∧
    (generatedWires streams lanes async).Nodup ∧
    (∀ w, w ∈ generatedWires streams lanes async ↔ ExpectedWire streams lanes async w) ∧
    (∀ w ∈ generatedWires streams lanes async,
      w.sourceBlock ∈ generatedBlocks streams lanes async ∧
      w.targetBlock ∈ generatedBlocks streams lanes async) ∧
    (∀ p ∈ outputPorts lanes streams async,
      ∃ w ∈ generatedWires streams lanes async, w.targetBlock = p.name ∧ w.targetPort = 1) :=
  generated_netlist_complete streams lanes async

example (streams lanes stream lane : Nat) (async : Bool)
    (hs : stream < streams) (hl : lane < lanes) :
    Wire.mk (payloadName streams lanes "in" stream lane) 1 ("bus" ++ Nat.repr lane) (stream + 1)
      ∈ generatedWires streams lanes async ∧
    Wire.mk ("bus" ++ Nat.repr lane) 1 "square_transposer" (lane + 2)
      ∈ generatedWires streams lanes async ∧
    Wire.mk "square_transposer" (lane + 2) "reorder" (lane + 3)
      ∈ generatedWires streams lanes async ∧
    Wire.mk "reorder" (lane + 3) ("debus" ++ Nat.repr lane) 1
      ∈ generatedWires streams lanes async ∧
    Wire.mk ("debus" ++ Nat.repr lane) (stream + 1) (payloadName streams lanes "out" stream lane) 1
      ∈ generatedWires streams lanes async :=
  generated_data_path_connected streams lanes stream lane async hs hl

example (streams lanes : Nat) (async : Bool) :
    Wire.mk "sync" 1 "square_transposer" 1 ∈ generatedWires streams lanes async ∧
    Wire.mk "square_transposer" 1 "reorder" 1 ∈ generatedWires streams lanes async ∧
    (async = true →
      Wire.mk "en" 1 "square_transposer" (lanes + 2) ∈ generatedWires streams lanes true ∧
      Wire.mk "square_transposer" (lanes + 2) "reorder" 2 ∈ generatedWires streams lanes true ∧
      Wire.mk "reorder" 1 "logical" 1 ∈ generatedWires streams lanes true ∧
      Wire.mk "reorder" 2 "logical" 2 ∈ generatedWires streams lanes true ∧
      Wire.mk "logical" 1 "sync_out" 1 ∈ generatedWires streams lanes true ∧
      Wire.mk "reorder" 2 "dvalid" 1 ∈ generatedWires streams lanes true) ∧
    (async = false →
      Wire.mk "en" 1 "reorder" 2 ∈ generatedWires streams lanes false ∧
      Wire.mk "reorder" 1 "sync_out" 1 ∈ generatedWires streams lanes false ∧
      Wire.mk "reorder" 2 "ten" 1 ∈ generatedWires streams lanes false) :=
  generated_control_paths_connected streams lanes async

example (streams lanes : Nat) (async : Bool) :
    (∀ s < streams, ∀ l < lanes,
      Wire.mk ("debus" ++ Nat.repr l) (s + 1) (payloadName streams lanes "out" s l) 1
        ∈ generatedWires streams lanes async) ∧
    (async = true →
      Wire.mk "logical" 1 "sync_out" 1 ∈ generatedWires streams lanes true ∧
      Wire.mk "reorder" 2 "dvalid" 1 ∈ generatedWires streams lanes true) ∧
    (async = false →
      Wire.mk "reorder" 1 "sync_out" 1 ∈ generatedWires streams lanes false) ∧
    (∀ p ∈ outputPorts lanes streams async,
      ∃ w ∈ generatedWires streams lanes async, w.targetBlock = p.name ∧ w.targetPort = 1) :=
  generated_public_output_drivers streams lanes async

end Casper.FftUnscramblerClient
