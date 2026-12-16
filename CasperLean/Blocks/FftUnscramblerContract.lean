import CasperLean.Blocks.FftUnscramblerCircuit
import CasperLean.Blocks.ReorderFamilyDelivery
import CasperLean.Blocks.ReorderFamilyNoDup
import CasperLean.Blocks.ReorderFamilyService
import CasperLean.Blocks.SquareTransposerFiniteIdentity
import CasperLean.Blocks.SquareTransposerDelivery

/-!
# Independent public contract and composed event identities

The specification supplies the transposer's backwards input-event history and
the reorder's independent clock-indexed wire equations and latest-write memory
history. Neither specification executes a child transition. The principal
theorem supplies both child proofs for the actual composed interpreter.

The public valid signal is a delayed service signal; it does not mean that all
RAM locations contain real input events. Original event identities are separate
ghost observations. Resealed `reorder` adds `forward_map_writes` (`CASPER-061`)
and signed two's-complement `initial_map` (`CASPER-062`), eliminating the former
stall-loss hazard while retaining the exact represented clock-indexed circuit.
-/

namespace Casper.FftUnscrambler

open Casper.Blocks

theorem radix_pos (width : Nat) : 0 < radix width := by
  have h := Nat.one_le_two_pow (n := width)
  unfold radix
  omega

theorem unpackLow_length (width count bits : Nat) :
    (unpackLow width count bits).length = count := by
  induction count generalizing bits with
  | zero => rfl
  | succ count ih => simp [unpackLow, ih]

/-- Every digit is recovered; normalization is precisely the finite-word modulus. -/
theorem unpackLow_packLow (width : Nat) (words : List Nat) :
    unpackLow width words.length (packLow width words) =
      words.map (fun word => word % radix width) := by
  induction words with
  | nil => rfl
  | cons word rest ih =>
    simp only [List.length_cons, packLow, unpackLow, List.map_cons]
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod,
      Nat.add_mul_div_left _ _ (radix_pos width),
      Nat.div_eq_of_lt (Nat.mod_lt word (radix_pos width)), Nat.zero_add, ih]

theorem unpackMSB_packMSB (width : Nat) (words : List Nat) :
    unpackMSB width words.length (packMSB width words) =
      words.map (fun word => word % radix width) := by
  unfold unpackMSB packMSB
  have reversed := congrArg List.reverse (unpackLow_packLow width words.reverse)
  simpa only [List.length_reverse, List.map_reverse, List.reverse_reverse] using reversed

theorem packLow_bound (width : Nat) (words : List Nat) :
    packLow width words < radix width ^ words.length := by
  induction words with
  | nil => simp [packLow]
  | cons word rest ih =>
    have digit := Nat.mod_lt word (radix_pos width)
    have restBound : packLow width rest + 1 ≤ radix width ^ rest.length := by omega
    calc
      packLow width (word :: rest) =
          word % radix width + radix width * packLow width rest := rfl
      _ < radix width + radix width * packLow width rest := Nat.add_lt_add_right digit _
      _ = radix width * (packLow width rest + 1) := by
        simp [Nat.mul_add, Nat.add_comm]
      _ ≤ radix width * radix width ^ rest.length := Nat.mul_le_mul_left _ restBound
      _ = radix width ^ (word :: rest).length := by
        simp [Nat.pow_succ, Nat.mul_comm]

theorem packedInput_bound (c : CircuitConfig) (input : Input) (time lane : Nat) :
    packedInput c input time lane < 2 ^ busWidth c := by
  simpa [packedInput, packMSB, radix, busWidth, Nat.pow_mul] using
    packLow_bound (complexWidth c)
      (((List.range c.streams).map (fun stream => input.data time stream lane)).reverse)

theorem unpackLow_digit_bound (width count bits word : Nat)
    (member : word ∈ unpackLow width count bits) : word < radix width := by
  induction count generalizing bits with
  | zero => simp [unpackLow] at member
  | succ count ih =>
    simp only [unpackLow, List.mem_cons] at member
    rcases member with rfl | member
    · exact Nat.mod_lt _ (radix_pos width)
    · exact ih _ member

theorem getD_zero_bound (bound : Nat) (positive : 0 < bound) (words : List Nat)
    (bounded : ∀ word ∈ words, word < bound) (index : Nat) :
    (words[index]?).getD 0 < bound := by
  induction words generalizing index with
  | nil => simpa using positive
  | cons word rest ih =>
    cases index with
    | zero => simpa using bounded word (by simp)
    | succ index =>
      exact ih (fun x hx => bounded x (by simp [hx])) index

/-- All public data ports carry exactly the source's unsigned raw word format. -/
theorem debus_metadata (c : CircuitConfig) (stream : Nat) (word : ReorderFamily.Word) :
    (debusWord c stream word).width = complexWidth c ∧
    (debusWord c stream word).signed = false ∧
    (debusWord c stream word).binaryPoint = 0 ∧
    (debusWord c stream word).bits < 2 ^ complexWidth c := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  apply getD_zero_bound (radix (complexWidth c)) (radix_pos _) _
  intro x hx
  apply unpackLow_digit_bound (complexWidth c) c.streams word.bits x
  simpa [unpackMSB] using hx

theorem unpack_packedInput (c : CircuitConfig) (input : Input) (time lane : Nat) :
    unpackMSB (complexWidth c) c.streams (packedInput c input time lane) =
      (List.range c.streams).map (fun stream => input.data time stream lane % radix (complexWidth c)) := by
  simpa [packedInput, List.map_map, Function.comp_def] using
    unpackMSB_packMSB (complexWidth c)
      ((List.range c.streams).map (fun stream => input.data time stream lane))

/-- Stream identity survives MSB-first packing and equal-width output slicing. -/
theorem stream_pack_roundtrip (c : CircuitConfig) (input : Input)
    (time lane stream : Nat) (streamBound : stream < c.streams) :
    debusWord c stream (packedWord c (packedInput c input time lane)) =
      (⟨input.data time stream lane % radix (complexWidth c),
        complexWidth c, false, 0⟩ : ReorderFamily.Word) := by
  simp only [debusWord, packedWord]
  rw [unpack_packedInput]
  simp [streamBound]

/-- Input-side service; synchronous operation ignores the external enable history. -/
def inputService (c : CircuitConfig) (input : Input) : Nat → Bool :=
  if c.async then input.enable else fun _ => true

def historyTransposer (c : CircuitConfig) (input : Input) (time : Nat) :
    SquareTransposer.CircuitOutput Nat c.logLanes :=
  SquareTransposer.contractAt c.logLanes c.async 0 (transposerInput c input) time

def historyReorderInput (c : CircuitConfig) (input : Input) (time : Nat) : ReorderFamily.Input :=
  { sync := (historyTransposer c input time).sync
    en := if c.async then (historyTransposer c input time).valid.getD false else c.synchronousEnable
    data := fun lane => packedWord c ((historyTransposer c input time).data (laneIndex c lane)) }

def intermediateEnable (c : CircuitConfig) (input : Input) (time : Nat) : Bool :=
  if c.async then SquareTransposer.outputService c.logLanes (inputService c input) time
  else c.synchronousEnable

theorem transposer_refines_history (c : CircuitConfig) (input : Input) (time : Nat) :
    transposerAt c input time = historyTransposer c input time :=
  SquareTransposer.runAt_refines_contract c.logLanes c.async 0 (transposerInput c input) time

theorem reorderInput_refines_history (c : CircuitConfig) (input : Input) :
    reorderInput c input = historyReorderInput c input := by
  funext time
  unfold reorderInput historyReorderInput
  rw [transposer_refines_history]

theorem history_enable_exact (c : CircuitConfig) (input : Input) (time : Nat) :
    (historyReorderInput c input time).en = intermediateEnable c input time := by
  cases async : c.async <;>
    simp [historyReorderInput, historyTransposer, SquareTransposer.contractAt,
      SquareTransposer.inputService, transposerInput, intermediateEnable, inputService, async]

theorem intermediate_enable_exact (c : CircuitConfig) (input : Input) (time : Nat) :
    (reorderInput c input time).en = intermediateEnable c input time := by
  rw [reorderInput_refines_history]
  exact history_enable_exact c input time

/-- Independent child equations plus the literal parent output wiring.
This proposition does not call runAt, transposerAt, reorderAt, or any child
transition. Every child-correctness obligation is a conclusion, not a premise. -/
structure TraceContract (c : CircuitConfig) (input : Input)
    (vendorInitial : Nat → ReorderFamily.LaneData)
    (transposer : Nat → SquareTransposer.CircuitOutput Nat c.logLanes)
    (reorder : ReorderFamily.WireTrace) (output : Nat → Output) : Prop where
  transposer_history : ∀ time, transposer time = historyTransposer c input time
  reorder_history : ReorderFamily.TraceContract c.reorder (historyReorderInput c input)
    vendorInitial reorder
  output_data : ∀ time, (output time).data = decodeData c (reorder.output time).data
  output_sync : ∀ time, (output time).sync =
    if c.async then (reorder.output time).syncOut && (reorder.output time).valid
    else (reorder.output time).syncOut
  output_valid : ∀ time, (output time).valid =
    if c.async then some (reorder.output time).valid else none

/-- Complete represented-circuit refinement for all clocks, all payloads,
initial memories, enable/stall histories, and simultaneous sync/enable events. -/
theorem circuit_refines_source (c : CircuitConfig) (input : Input)
    (vendorInitial : Nat → ReorderFamily.LaneData) :
    TraceContract c input vendorInitial (transposerAt c input)
      (ReorderFamily.executionWires c.reorder (reorderInput c input) vendorInitial)
      (runAt c input vendorInitial) := by
  refine ⟨transposer_refines_history c input, ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  rw [reorderInput_refines_history]
  exact ReorderFamily.circuit_refines_source c.reorder (historyReorderInput c input) vendorInitial

theorem decodeData_length (c : CircuitConfig) (words : List ReorderFamily.Word) :
    (decodeData c words).length = c.streams * words.length := by
  have lengths : ∀ streams : List Nat,
      (streams.flatMap (fun stream => words.map (debusWord c stream))).length =
        streams.length * words.length := by
    intro streams
    induction streams with
    | nil => simp
    | cons stream rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, ih,
        List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  simpa [decodeData] using lengths (List.range c.streams)

theorem public_data_shape (c : CircuitConfig) (input : Input)
    (vendorInitial : Nat → ReorderFamily.LaneData) (time : Nat)
    (compatible : ConfigCompatible c) :
    (runAt c input vendorInitial time).data.length = c.streams * laneCount c := by
  change (decodeData c (reorderAt c input vendorInitial time).data).length = _
  rw [decodeData_length, reorderAt, ReorderFamily.circuit_lane_count, compatible.lanes]

theorem stream_rows_length {α β : Type} (words : List α) (row : Nat → α → β)
    (streams : Nat) :
    ((List.range streams).flatMap (fun stream => words.map (row stream))).length =
      streams * words.length := by
  induction streams with
  | zero => simp
  | succ streams ih =>
    simp [List.range_succ, List.flatMap_append, ih, Nat.add_mul]

theorem stream_rows_get {α β : Type} (words : List α) (row : Nat → α → β)
    (streams stream lane : Nat) (streamBound : stream < streams) (laneBound : lane < words.length) :
    ((List.range streams).flatMap (fun index => words.map (row index)))[stream * words.length + lane]? =
      (words[lane]?).map (row stream) := by
  induction streams with
  | zero => omega
  | succ streams ih =>
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases earlier : stream < streams
    · have within : stream * words.length + lane <
          ((List.range streams).flatMap (fun index => words.map (row index))).length := by
        rw [stream_rows_length]
        have multiple := Nat.mul_le_mul_right words.length (show stream + 1 ≤ streams by omega)
        rw [Nat.add_mul, Nat.one_mul] at multiple
        omega
      rw [List.getElem?_append_left within]
      exact ih earlier
    · have same : stream = streams := by omega
      subst stream
      have after : ((List.range streams).flatMap (fun index => words.map (row index))).length ≤
          streams * words.length + lane := by
        rw [stream_rows_length]
        omega
      rw [List.getElem?_append_right after, stream_rows_length]
      simp

/-- The named stream/lane observation is the actual stream-major public data
entry. This bridge fixes the physical ordering used by all event payload claims. -/
theorem public_lane_data_index (c : CircuitConfig) (input : Input)
    (vendorInitial : Nat → ReorderFamily.LaneData) (time stream lane : Nat)
    (compatible : ConfigCompatible c) (streamBound : stream < c.streams)
    (laneBound : lane < laneCount c) :
    (runAt c input vendorInitial time).data[stream * laneCount c + lane]? =
      some (publicLane c input vendorInitial time stream lane) := by
  have childShape : (reorderAt c input vendorInitial time).data.length = laneCount c := by
    rw [reorderAt, ReorderFamily.circuit_lane_count, compatible.lanes]
  have childLane : lane < (reorderAt c input vendorInitial time).data.length := by
    rw [childShape]
    exact laneBound
  unfold publicLane
  change (decodeData c (reorderAt c input vendorInitial time).data)[stream * laneCount c + lane]? = _
  rw [← childShape]
  unfold decodeData
  rw [stream_rows_get _ _ c.streams stream lane streamBound childLane]
  simp only [List.getElem?_eq_getElem childLane, Option.map_some, Option.getD_some]

theorem publicValues_data_index (output : Output) (index : Nat) (bound : index < output.data.length) :
    (publicValues output)[index + 1]? = (output.data[index]?).map PublicValue.word := by
  unfold publicValues
  simp only [List.cons_append, List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by simpa using bound)]
  exact List.getElem?_map

/-- Zero-based public port indexing includes synchronization at index zero;
the data port for `(stream,lane)` is the next entry plus its stream-major offset. -/
theorem public_lane_port_index (c : CircuitConfig) (input : Input)
    (vendorInitial : Nat → ReorderFamily.LaneData) (time stream lane : Nat)
    (compatible : ConfigCompatible c) (streamBound : stream < c.streams)
    (laneBound : lane < laneCount c) :
    (publicValues (runAt c input vendorInitial time))[1 + stream * laneCount c + lane]? =
      some (.word (publicLane c input vendorInitial time stream lane)) := by
  have bound : stream * laneCount c + lane < (runAt c input vendorInitial time).data.length := by
    rw [public_data_shape c input vendorInitial time compatible]
    have multiple := Nat.mul_le_mul_right (laneCount c) (show stream + 1 ≤ c.streams by omega)
    rw [Nat.add_mul, Nat.one_mul] at multiple
    omega
  have index : 1 + stream * laneCount c + lane = (stream * laneCount c + lane) + 1 := by omega
  rw [index, publicValues_data_index _ _ bound,
    public_lane_data_index c input vendorInitial time stream lane compatible streamBound laneBound]
  rfl

theorem public_interface_shape (c : CircuitConfig) (input : Input)
    (vendorInitial : Nat → ReorderFamily.LaneData) (time : Nat)
    (compatible : ConfigCompatible c) :
    (publicValues (runAt c input vendorInitial time)).length =
      1 + c.streams * laneCount c + if c.async then 1 else 0 := by
  have shape := public_data_shape c input vendorInitial time compatible
  cases async : c.async <;>
    simp [publicValues, runAt, observe, async, decodeData_length,
      reorderAt, ReorderFamily.circuit_lane_count, compatible.lanes] at * <;> omega

theorem public_valid_exact (c : CircuitConfig) (input : Input)
    (vendorInitial : Nat → ReorderFamily.LaneData) (time : Nat) :
    (runAt c input vendorInitial time).valid =
      if c.async then some (ReorderFamily.clockDelay false (ReorderFamily.outputDelay c.reorder)
        (intermediateEnable c input) time) else none := by
  change (if c.async then some (ReorderFamily.circuitAt c.reorder
    (reorderInput c input) vendorInitial time).valid else none) = _
  rw [ReorderFamily.public_valid_exact]
  have enables : (fun k => (reorderInput c input k).en) = intermediateEnable c input :=
    funext (intermediate_enable_exact c input)
  rw [enables]

/-- Exact physical-clock valid latency, including startup and every stalled history. -/
theorem asynchronous_valid_latency (c : CircuitConfig) (input : Input)
    (vendorInitial : Nat → ReorderFamily.LaneData) (time : Nat) (async : c.async = true) :
    (runAt c input vendorInitial time).valid =
      some (ReorderFamily.clockDelay false
        (ReorderFamily.outputDelay c.reorder + c.logLanes) input.enable time) := by
  rw [public_valid_exact]
  simp only [async, ↓reduceIte]
  have enables : intermediateEnable c input =
      ReorderFamily.clockDelay false c.logLanes input.enable := by
    funext k
    simp [intermediateEnable, inputService, SquareTransposer.outputService,
      ReorderFamily.clockDelay, async]
  rw [enables, ReorderFamily.clockDelay_nested]

/-- Every asserted input-enable event produces its exact delayed dvalid pulse.
This is sideband progress; memory-event delivery is tracked separately. -/
theorem asynchronous_valid_progress (c : CircuitConfig) (input : Input)
    (vendorInitial : Nat → ReorderFamily.LaneData) (event : Nat)
    (async : c.async = true) (enabled : input.enable event = true) :
    (runAt c input vendorInitial
      (event + (ReorderFamily.outputDelay c.reorder + c.logLanes))).valid = some true := by
  rw [asynchronous_valid_latency c input vendorInitial _ async]
  simp [ReorderFamily.clockDelay, enabled]

theorem synchronous_no_valid (c : CircuitConfig) (input : Input)
    (vendorInitial : Nat → ReorderFamily.LaneData) (time : Nat) (async : c.async = false) :
    (runAt c input vendorInitial time).valid = none := by
  simp [runAt, observe, async]

/-- The parent suppresses async synchronization whenever dvalid is low. -/
theorem asynchronous_sync_requires_valid (c : CircuitConfig) (input : Input)
    (vendorInitial : Nat → ReorderFamily.LaneData) (time : Nat)
    (async : c.async = true) (sync : (runAt c input vendorInitial time).sync = true) :
    (runAt c input vendorInitial time).valid = some true := by
  cases valid : (reorderAt c input vendorInitial time).valid with
  | false => simp [runAt, observe, async, valid] at sync
  | true => simp [runAt, observe, async, valid]

theorem prefix_length (c : CircuitConfig) (input : Input)
    (vendorInitial : Nat → ReorderFamily.LaneData) (length : Nat) :
    (runPrefix c input vendorInitial length).length = length := by
  simp [runPrefix]

theorem prefix_consistency (c : CircuitConfig) (input : Input)
    (vendorInitial : Nat → ReorderFamily.LaneData) (length : Nat) :
    runPrefix c input vendorInitial (length + 1) =
      runPrefix c input vendorInitial length ++ [runAt c input vendorInitial length] := by
  simp [runPrefix, List.range_succ]

/-- Original transposer source event, including startup without a supplying input. -/
def laneOrigin (c : CircuitConfig) (input : Input) (time lane : Nat) : Option (Nat × Nat) :=
  SquareTransposer.sourceOrigin c.logLanes c.async (inputService c input) input.sync
    time (laneIndex c lane).val

theorem transposer_data_history (c : CircuitConfig) (input : Input) (time lane : Nat) :
    (transposerAt c input time).data (laneIndex c lane) =
      ((laneOrigin c input time lane).map (fun source => packedInput c input source.1 source.2)).getD 0 := by
  exact SquareTransposer.runAt_data_history c.logLanes c.async 0
    (transposerInput c input) time (laneIndex c lane)

theorem transposer_data_bound (c : CircuitConfig) (input : Input) (time lane : Nat) :
    (transposerAt c input time).data (laneIndex c lane) < 2 ^ busWidth c := by
  rw [transposer_data_history]
  cases origin : laneOrigin c input time lane with
  | none =>
    simp only [Option.map_none, Option.getD_none]
    have h := Nat.one_le_two_pow (n := busWidth c)
    omega
  | some source =>
    simpa only [Option.map_some, Option.getD_some] using packedInput_bound c input source.1 source.2

theorem encode_packedWord_identity (c : CircuitConfig) (bits : Nat)
    (width : c.reorder.raw.nBits.toNat = busWidth c) (bounded : bits < 2 ^ busWidth c) :
    ReorderFamily.encodeData c.reorder (packedWord c bits) = packedWord c bits := by
  unfold ReorderFamily.encodeData
  split <;> simp [packedWord, width, Nat.mod_eq_of_lt bounded]

theorem encode_transposer_word (c : CircuitConfig) (input : Input) (time lane : Nat)
    (compatible : ConfigCompatible c) :
    ReorderFamily.encodeData c.reorder ((reorderInput c input time).data lane) =
      (reorderInput c input time).data lane := by
  exact encode_packedWord_identity c _ compatible.bits (transposer_data_bound c input time lane)

/-- An observed RAM event is exactly one previously serviced transposer event;
no data equality is used to infer its clock identity. -/
theorem output_has_intermediate_event (c : CircuitConfig) (input : Input)
    (vendorInitial : Nat → ReorderFamily.LaneData) (time event : Nat)
    (produced : (reorderAt c input vendorInitial time).origin = some event) :
    intermediateEnable c input event = true ∧
    (runAt c input vendorInitial time).data = decodeData c
      ((List.range c.reorder.lanes).map
        (ReorderFamily.encodeLanes c.reorder (reorderInput c input event).data)) := by
  have child := ReorderFamily.output_has_input_event c.reorder
    (reorderInput c input) vendorInitial time event produced
  refine ⟨(intermediate_enable_exact c input event).symm.trans child.1, ?_⟩
  change decodeData c (reorderAt c input vendorInitial time).data = _
  rw [reorderAt, child.2]

/-- Every source-bearing public word is the specified original stream/clock/lane,
with exact finite bits and the source's unsigned binary-point-zero output format. -/
theorem public_word_from_original_event (c : CircuitConfig) (input : Input)
    (vendorInitial : Nat → ReorderFamily.LaneData) (time event stream lane sourceTime sourceLane : Nat)
    (compatible : ConfigCompatible c) (streamBound : stream < c.streams)
    (laneBound : lane < c.reorder.lanes)
    (produced : (reorderAt c input vendorInitial time).origin = some event)
    (source : laneOrigin c input event lane = some (sourceTime, sourceLane)) :
    publicLane c input vendorInitial time stream lane =
      (⟨input.data sourceTime stream sourceLane % radix (complexWidth c),
        complexWidth c, false, 0⟩ : ReorderFamily.Word) := by
  have child := ReorderFamily.output_has_input_event c.reorder
    (reorderInput c input) vendorInitial time event produced
  have laneWord :
      (((reorderAt c input vendorInitial time).data[lane]?).getD (packedWord c 0)) =
        ReorderFamily.encodeData c.reorder ((reorderInput c input event).data lane) := by
    rw [reorderAt, child.2]
    simp [ReorderFamily.encodeLanes, laneBound]
  have transposerWord : (reorderInput c input event).data lane =
      packedWord c (packedInput c input sourceTime sourceLane) := by
    change packedWord c ((transposerAt c input event).data (laneIndex c lane)) = _
    rw [transposer_data_history, source]
    rfl
  unfold publicLane
  rw [laneWord, encode_transposer_word c input event lane compatible, transposerWord]
  exact stream_pack_roundtrip c input sourceTime sourceLane stream streamBound

structure InputEvent where
  clock : Nat
  stream : Nat
  lane : Nat
  deriving DecidableEq, Repr

/-- Ghost original event identity; this is neither a physical port nor dvalid. -/
def originalEvent (c : CircuitConfig) (input : Input)
    (vendorInitial : Nat → ReorderFamily.LaneData) (time stream lane : Nat) : Option InputEvent :=
  (reorderAt c input vendorInitial time).origin.bind fun event =>
    (laneOrigin c input event lane).map fun source => ⟨source.1, stream, source.2⟩

theorem originalEvent_decomposition (c : CircuitConfig) (input : Input)
    (vendorInitial : Nat → ReorderFamily.LaneData) (time stream lane : Nat) (original : InputEvent)
    (present : originalEvent c input vendorInitial time stream lane = some original) :
    ∃ event, (reorderAt c input vendorInitial time).origin = some event ∧
      laneOrigin c input event lane = some (original.clock, original.lane) ∧ original.stream = stream := by
  unfold originalEvent at present
  cases child : (reorderAt c input vendorInitial time).origin with
  | none => simp [child] at present
  | some event =>
    simp only [child, Option.bind_some] at present
    obtain ⟨source, sourceEq, eventEq⟩ := Option.map_eq_some_iff.mp present
    cases eventEq
    exact ⟨event, rfl, sourceEq, rfl⟩

theorem original_event_payload (c : CircuitConfig) (input : Input)
    (vendorInitial : Nat → ReorderFamily.LaneData) (time stream lane : Nat) (original : InputEvent)
    (compatible : ConfigCompatible c) (streamBound : stream < c.streams)
    (laneBound : lane < c.reorder.lanes)
    (present : originalEvent c input vendorInitial time stream lane = some original) :
    original.stream = stream ∧ publicLane c input vendorInitial time stream lane =
      (⟨input.data original.clock original.stream original.lane % radix (complexWidth c),
        complexWidth c, false, 0⟩ : ReorderFamily.Word) := by
  obtain ⟨event, produced, source, streams⟩ :=
    originalEvent_decomposition c input vendorInitial time stream lane original present
  refine ⟨streams, ?_⟩
  rw [streams]
  exact public_word_from_original_event c input vendorInitial time event stream lane
    original.clock original.lane compatible streamBound laneBound produced source

/-- The transposer has no duplicate original event at serviced intermediate
coordinates, even after arbitrary resynchronization or permanently stopped input. -/
theorem intermediate_origin_unique (c : CircuitConfig) (input : Input)
    (first second : Nat) (lane firstLane : Fin (laneCount c)) (source : Nat × Nat)
    (enabled : intermediateEnable c input first = true)
    (enabled' : intermediateEnable c input second = true)
    (origin : laneOrigin c input first lane.val = some source)
    (origin' : laneOrigin c input second firstLane.val = some source) :
    first = second ∧ lane = firstLane := by
  have laneNorm : (laneIndex c lane.val).val = lane.val :=
    Nat.mod_eq_of_lt lane.isLt
  have laneNorm' : (laneIndex c firstLane.val).val = firstLane.val :=
    Nat.mod_eq_of_lt firstLane.isLt
  unfold laneOrigin at origin origin'
  rw [laneNorm] at origin
  rw [laneNorm'] at origin'
  cases async : c.async with
  | false =>
    have sourceFirst : SquareTransposer.sourceOrigin c.logLanes false
        (fun _ => true) input.sync first lane.val = some source := by
      simpa [async, inputService] using origin
    have sourceSecond : SquareTransposer.sourceOrigin c.logLanes false
        (fun _ => true) input.sync second firstLane.val = some source := by
      simpa [async, inputService] using origin'
    have unique := SquareTransposer.sourceOrigin_continuous_physical_no_duplication
      false input.sync lane.isLt firstLane.isLt source sourceFirst sourceSecond
    exact ⟨unique.1, Fin.ext unique.2⟩
  | true =>
    have serviceFirst : SquareTransposer.outputService c.logLanes input.enable first = true := by
      simpa [intermediateEnable, inputService, async] using enabled
    have serviceSecond : SquareTransposer.outputService c.logLanes input.enable second = true := by
      simpa [intermediateEnable, inputService, async] using enabled'
    have sourceFirst : SquareTransposer.sourceOrigin c.logLanes true
        input.enable input.sync first lane.val = some source := by
      simpa [async, inputService] using origin
    have sourceSecond : SquareTransposer.sourceOrigin c.logLanes true
        input.enable input.sync second firstLane.val = some source := by
      simpa [async, inputService] using origin'
    have unique := SquareTransposer.sourceOrigin_valid_no_duplication_finite input.enable input.sync
      lane.isLt firstLane.isLt serviceFirst serviceSecond source sourceFirst sourceSecond
    exact ⟨unique.1, Fin.ext unique.2⟩

/-- No original stream/clock/lane event can be delivered twice by the parent's
single-buffer drawing. `valid` is the reorder delivery gate, exposed publicly
in async mode; synchronous clients discard the explicitly known startup clocks.
This is a safety theorem and requires no infinite-service premise. -/
theorem original_event_no_duplication (c : CircuitConfig) (input : Input)
    (vendorInitial : Nat → ReorderFamily.LaneData) (first second stream stream' : Nat)
    (lane lane' : Fin (laneCount c)) (original : InputEvent)
    (singleBuffer : c.reorder.mode ≠ .doubleBuffer)
    (valid : (reorderAt c input vendorInitial first).valid = true)
    (valid' : (reorderAt c input vendorInitial second).valid = true)
    (present : originalEvent c input vendorInitial first stream lane.val = some original)
    (present' : originalEvent c input vendorInitial second stream' lane'.val = some original) :
    first = second ∧ stream = stream' ∧ lane = lane' := by
  obtain ⟨event, produced, source, streams⟩ :=
    originalEvent_decomposition c input vendorInitial first stream lane.val original present
  obtain ⟨event', produced', source', streams'⟩ :=
    originalEvent_decomposition c input vendorInitial second stream' lane'.val original present'
  have enabled := (output_has_intermediate_event c input vendorInitial first event produced).1
  have enabled' := (output_has_intermediate_event c input vendorInitial second event' produced').1
  have intermediate := intermediate_origin_unique c input event event' lane lane'
    (original.clock, original.lane) enabled enabled' source source'
  rw [← intermediate.1] at produced'
  have clocks := ReorderFamily.nondouble_valid_origins_unique c.reorder
    (reorderInput c input) vendorInitial singleBuffer first second event valid valid' produced produced'
  exact ⟨clocks, streams.symm.trans streams', intermediate.2⟩

/-- The represented transposer uses zero-filled initial registers under the
accepted child/vendor interpretation. RAM initialization is the child model's
zero or explicit vendor memory, retained by the wire contract. -/
theorem reorder_initial_state (c : CircuitConfig) (input : Input)
    (vendorInitial : Nat → ReorderFamily.LaneData) :
    ReorderFamily.stateAt c.reorder (reorderInput c input) vendorInitial 0 =
      ReorderFamily.initialState c.reorder (reorderInput c input 0) vendorInitial := rfl

theorem asynchronous_startup_invalid (c : CircuitConfig) (input : Input)
    (vendorInitial : Nat → ReorderFamily.LaneData) (time : Nat) (async : c.async = true)
    (early : time < ReorderFamily.outputDelay c.reorder + c.logLanes) :
    (runAt c input vendorInitial time).valid = some false := by
  rw [asynchronous_valid_latency c input vendorInitial time async]
  simp [ReorderFamily.clockDelay, early]

/-- Synchronous mode's internal delivery gate after its fixed startup delay. -/
theorem synchronous_delivery_gate (c : CircuitConfig) (input : Input)
    (vendorInitial : Nat → ReorderFamily.LaneData) (time : Nat)
    (async : c.async = false) (constant : c.synchronousEnable = true)
    (ready : ReorderFamily.outputDelay c.reorder ≤ time) :
    (reorderAt c input vendorInitial time).valid = true := by
  rw [reorderAt, ReorderFamily.public_valid_exact]
  have service : (fun k => (reorderInput c input k).en) = fun _ => true := by
    funext k
    rw [intermediate_enable_exact]
    simp [intermediateEnable, async, constant]
  rw [service]
  simp [ReorderFamily.clockDelay, show ¬time < ReorderFamily.outputDelay c.reorder by omega]

/-- The identity-map source class delivers every original event. The only
assumptions are resolved configuration facts, its actual synchronous Constant,
and input coordinates. Sync may change on every clock; payloads are arbitrary.
The source class is nonempty (F=2*m, m≥3 gives an identity parent map).
-/
theorem identity_mode_every_input_delivered (c : CircuitConfig) (raw : ReorderFamily.RawConfig)
    (input : Input) (vendorInitial : Nat → ReorderFamily.LaneData)
    (compatible : ConfigCompatible c)
    (resolved : ReorderFamily.resolve raw = .ready c.reorder)
    (identity : c.reorder.mode = .identity) (async : c.async = false)
    (constant : c.synchronousEnable = true) (event stream : Nat)
    (lane : Fin (laneCount c)) (streamBound : stream < c.streams) :
    ∃ time outputLane,
      outputLane < laneCount c ∧
      originalEvent c input vendorInitial time stream outputLane = some ⟨event, stream, lane.val⟩ ∧
      publicLane c input vendorInitial time stream outputLane =
        (⟨input.data event stream lane.val % radix (complexWidth c),
          complexWidth c, false, 0⟩ : ReorderFamily.Word) ∧
      (reorderAt c input vendorInitial time).valid = true := by
  let transTime := SquareTransposer.deliveryClock c.logLanes (fun _ => true) input.sync
    (fun j => j) event lane
  let transLane := SquareTransposer.deliveryLane c.logLanes (fun _ => true) input.sync
    (fun j => j) event lane
  have transOrigin : laneOrigin c input transTime transLane.val = some (event, lane.val) := by
    unfold laneOrigin
    have normalized : (laneIndex c transLane.val).val = transLane.val :=
      Nat.mod_eq_of_lt transLane.isLt
    rw [normalized]
    simpa [inputService, async, transTime, transLane] using
      SquareTransposer.sourceOrigin_delivery_continuous c.logLanes false input.sync event lane
  have enabled : ∀ time, (reorderInput c input time).en = true := by
    intro time
    rw [intermediate_enable_exact]
    simp [intermediateEnable, async, constant]
  have delivered := ReorderFamily.resolved_identity_continuous_delivery raw c.reorder
    resolved identity (reorderInput c input) vendorInitial enabled transTime
  let time := ReorderFamily.inputDelay c.reorder + ReorderFamily.frameLength c.reorder +
    transTime + c.reorder.readLatency
  have produced : (reorderAt c input vendorInitial time).origin = some transTime := delivered.1
  refine ⟨time, transLane.val, transLane.isLt, ?_, ?_, delivered.2.2⟩
  · unfold originalEvent
    rw [produced, Option.bind_some, transOrigin]
    rfl
  · exact public_word_from_original_event c input vendorInitial time transTime stream
      transLane.val event lane.val compatible streamBound
      (by rw [compatible.lanes]; exact transLane.isLt) produced transOrigin

end Casper.FftUnscrambler
