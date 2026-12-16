import CasperLean.Candidates

/- Public client: only the combined submitted-family API is imported. -/
namespace Casper.SharedBram.Client

example (w : Width) :
    w = .w8 ∨ w = .w16 ∨ w = .w32 ∨ w = .w64 ∨ w = .w128 :=
  width_partition w

example {w : Width} (x : Word w) : reverseLanes (reverseLanes x) = x :=
  reverseLanes_involutive x

example (prim core : Bool) :
    (requestedLatency prim core = 1 ∧ maskLatency prim core = .one) ∨
    (requestedLatency prim core = 2 ∧ maskLatency prim core = .two) ∨
    (requestedLatency prim core = 3 ∧ maskLatency prim core = .three) :=
  latency_partition prim core

example : resolveDepthBits (-1) = none :=
  resolveDepthBits_negative (-1) (by decide)

example : resolveDepthBits 0 = some 0 := resolveDepthBits_zero

example (signed : Bool) (bp : Int) {w : Width} (x : Word w) :
    (decodedValue signed bp x).binaryPoint = bp :=
  decodedValue_preserves_binaryPoint signed bp x

/-- The public executable result is obtained through the independent contract. -/
example (c : ResolvedConfig) (initial : List Nat)
    (h : List (Request Nat c.depth)) :
    (blockRun c 0 initial h).output =
      publicOutputSpec 0 initial c.config.bus (pipeline c.config) h :=
  (complete_contract c 0 initial h).2.2.2.2

/-- Exact delivery remains usable for arbitrary, unbounded legal input streams. -/
example (bus : Bus) (latency : Latency) (initial : List Nat)
    (input : Nat → Request Nat depth) (t : Nat) :
    (scalarRun 0 bus latency initial (history input (t + lag latency + 1))).output =
      some (observedSample 0 initial bus input t).cell.value :=
  scalar_event_delivery 0 bus latency initial input t

/-- The client sees ghost-event identity without assuming payload distinctness. -/
example (bus : Bus) (initial : List Nat) (input : Nat → Request Nat depth) (t u : Nat)
    (h : observedSample 0 initial bus input t = observedSample 0 initial bus input u) :
    t = u := event_identity_injective 0 initial bus input t u h

/-- The separate exact-word profile delivers decoded signed/fixed-point values. -/
example (c : ResolvedConfig) (initial : List (Word c.config.width))
    (input : Nat → Request (Word c.config.width) c.depth) (t : Nat)
    (hw : (input t).write = true) (writeFirst : c.config.bus ≠ .wishbone) :
    (wordOutput (wordRun c initial
      (history input (t + callbackDelay c.config.bus c.config.prim c.config.core + 1)))).map
      (decodedValue c.config.signed c.config.binPoint) =
        some (decodedValue c.config.signed c.config.binPoint (input t).data) :=
  decoded_write_delivery c initial input t hw writeFirst

example (c : ResolvedConfig) (initial : List Nat) (t : Nat) :
    ∃ input : Nat → Request Nat c.depth,
      (blockRun c 0 initial
        (history input (t + 1 + callbackDelay c.config.bus c.config.prim c.config.core + 1))).output =
          some 7 := all_configurations_productive c 0 7 initial t

#check Casper.SharedBram.configuration_coverage
#check Casper.SharedBram.resolveIndex_partition
#check Casper.SharedBram.wishbone_read_during_write_contract
#check Casper.SharedBram.single_register_delay_fixed

/-- The independent public specification reads the original, unmodified history. -/
example (c : ResolvedConfig) (initial : List (Word c.config.width))
    (h : List (Request (Word c.config.width) c.depth)) :
    wordOutput (wordRun c initial h) = rawWordOutputSpec initial c.config.bus (pipeline c.config) h :=
  word_raw_history_contract c initial h

/-- Arbitrary read events, including read-only accesses, have an exact value. -/
example (c : ResolvedConfig) (initial : List (Word c.config.width))
    (input : Nat → Request (Word c.config.width) c.depth) (t : Nat) :
    wordOutput (wordRun c initial
      (history input (t + callbackDelay c.config.bus c.config.prim c.config.core + 1))) =
      some (rawWordCellSpec initial (readHistory c.config.bus (history input (t + 1))) (input t).address) :=
  word_read_event_delivery c initial input t

example (c : Config) (s : ScalarState Nat depth) :
    (sourceFifo (pipeline c) s).length = callbackDelay c.bus c.prim c.core :=
  sourceFifo_length c s

example (bus : Bus) (latency : Latency) (initial : List Nat) (input : Nat → Request Nat depth) (k : Nat) :
    (memoryRun 0 bus latency initial (history input k)).output =
      if k ≤ lag latency then none
      else some (observedSample 0 initial bus input (k - lag latency - 1)) :=
  all_output_events 0 bus latency initial input k


example (prim core : Bool) :
    effectiveLatency .axi prim core = .one ∧ callbackDelay .axi prim core = 1 :=
  axi_latency_independent prim core

example (latency : Latency) (s : ScalarState Nat depth) (q : Request Nat depth)
    (write : q.write = true) :
    (scalarStep .wishbone latency s q).newest = s.memory q.address ∧
    (scalarStep .wishbone latency s q).memory q.address = q.data ∧
    (scalarStep .wishbone latency s q).output = some (scalarOutput latency s) :=
  wishbone_read_during_write_contract latency s q write

example (bus : Bus) (latency : Latency) (s : ScalarState Nat depth) (q : Request Nat depth) :
    (scalarStep bus latency s q).output = (sourceFifo latency s).getLast? :=
  sourceFifo_output_before_update bus latency s q

example (depth : Nat) (wasSingle : Bool) (raw : Int)
    (doublePlusOne : ResolvedAddress)
    (increment : doublePlusOne = .integer (raw + 1))
    (nonnegative : 0 ≤ raw) (bounded : raw < (depth : Int)) :
    ∃ address : Fin depth,
      resolveCallbackIndex depth wasSingle (.integer raw) doublePlusOne = .ok address ∧
      (address.val : Int) = raw :=
  callback_index_exact_represented depth wasSingle raw doublePlusOne increment nonnegative bounded

example (depth : Nat) (large : 16777216 < depth) (doublePlusOne : ResolvedAddress) :
    ∃ address : Fin depth,
      resolveCallbackIndex depth true (.integer (depth : Int)) doublePlusOne = .ok address ∧
      address.val = depth - 1 := callback_index_rounded_last depth large doublePlusOne

end Casper.SharedBram.Client
