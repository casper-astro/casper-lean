import CasperLean.Blocks.FftUnscramblerContract
import CasperLean.Blocks.ReorderFamilyTwoService
import CasperLean.Blocks.ReorderFamilyGeneralService

/-!
# Productive source service, including async startup

The service witnesses use input-side controls only. Constant sync and enable
exercise the specified reset-before-enable convention; reset does not erase RAM
or suppress writes. In each nonidentity single-buffer drawing the address
pipelines eventually select cell zero, after which every clock reads the word
written on the preceding clock. This gives exact original-event production in
all stream/lane/width classes without assuming a desired output schedule.

This constant-sync service is therefore a fixed-latency cell-zero passthrough:
it never exercises the source permutation and is not an assertion of ordinary
FFT frame order. Arbitrary histories retain the general contract with resealed
`reorder` map write forwarding (`CASPER-061`). The synchronous Constant must
resolve to true for production.

Separately, the synchronous drawing with Constant true and parent sync held
low feeds the accepted reorder child a continuously enabled, never-reset trace.
The child's no-sync service theorems then apply directly: order two delivers
every reorder input clock's packed lane vector through its actual permuted
gather, and general mode produces real enabled events at every late clock.
These are reorder-input-clock statements; the async drawing's m-clock enable
startup is not covered by them.
-/

namespace Casper.FftUnscrambler

open Casper.Blocks

def Eventually (predicate : Nat → Prop) : Prop :=
  ∃ cutoff, ∀ time, cutoff ≤ time → predicate time

theorem eventually_and {left right : Nat → Prop}
    (hl : Eventually left) (hr : Eventually right) : Eventually (fun time => left time ∧ right time) := by
  obtain ⟨a, ha⟩ := hl
  obtain ⟨b, hb⟩ := hr
  refine ⟨a + b, fun time bound => ⟨ha time (by omega), hb time (by omega)⟩⟩

theorem eventually_clockDelay {α : Type} (fill value : α) (delay : Nat) (signal : Nat → α)
    (settled : Eventually (fun time => signal time = value)) :
    Eventually (fun time => ReorderFamily.clockDelay fill delay signal time = value) := by
  obtain ⟨cutoff, after⟩ := settled
  refine ⟨cutoff + delay, ?_⟩
  intro time bound
  rw [ReorderFamily.clockDelay, ite_eq_right (fun h => False.elim (by omega))]
  exact after (time - delay) (by omega)

def constantService (data : Nat → Nat → Nat → Nat) : Input :=
  { data := data, sync := fun _ => true, enable := fun _ => true }

theorem constant_service_enable (c : CircuitConfig) (data : Nat → Nat → Nat → Nat)
    (constant : c.async = false → c.synchronousEnable = true) :
    Eventually (fun time => (reorderInput c (constantService data) time).en = true) := by
  refine ⟨c.logLanes, ?_⟩
  intro time ready
  rw [intermediate_enable_exact]
  cases async : c.async with
  | false => simp [intermediateEnable, async, constant async]
  | true =>
    simp [intermediateEnable, inputService, constantService, SquareTransposer.outputService,
      async, show ¬time < c.logLanes by omega]

theorem constant_service_sync (c : CircuitConfig) (data : Nat → Nat → Nat → Nat) :
    Eventually (fun time => (reorderInput c (constantService data) time).sync = true) := by
  refine ⟨(laneCount c - 1) + c.logLanes, ?_⟩
  intro time ready
  let event := time - ((laneCount c - 1) + c.logLanes)
  have clock : time = event + (laneCount c - 1) + c.logLanes := by
    dsimp [event]
    omega
  change (transposerAt c (constantService data) time).sync = true
  rw [clock]
  exact SquareTransposer.runAt_sync_continuous c.logLanes c.async (fun _ => true) 0
    (packedInput c (constantService data)) event

theorem reorder_q_settles (r : ReorderFamily.Resolved) (trace : Nat → ReorderFamily.Input)
    (initial : Nat → ReorderFamily.LaneData) (nonidentity : r.mode ≠ .identity)
    (reset : Eventually (fun time => (ReorderFamily.executionWires r trace initial).addressSync time = true)) :
    Eventually (fun time => (ReorderFamily.executionWires r trace initial).q time = 0) := by
  obtain ⟨cutoff, after⟩ := reset
  have contract := ReorderFamily.circuit_refines_source r trace initial
  refine ⟨cutoff + 1, ?_⟩
  intro time bound
  cases time with
  | zero => omega
  | succ time =>
    rw [contract.q_succ]
    simp [ReorderFamily.mode_beq_eq_decide, nonidentity, after time (by omega)]

theorem reorder_low_settles (r : ReorderFamily.Resolved) (trace : Nat → ReorderFamily.Input)
    (initial : Nat → ReorderFamily.LaneData) (nonidentity : r.mode ≠ .identity)
    (reset : Eventually (fun time => (ReorderFamily.executionWires r trace initial).addressSync time = true)) :
    Eventually (fun time => (ReorderFamily.executionWires r trace initial).low time = 0) := by
  obtain ⟨cutoff, after⟩ := reorder_q_settles r trace initial nonidentity reset
  have contract := ReorderFamily.circuit_refines_source r trace initial
  refine ⟨cutoff, ?_⟩
  intro time bound
  rw [contract.low_eq, after time bound]
  simp

theorem reorder_phase_settles (r : ReorderFamily.Resolved) (trace : Nat → ReorderFamily.Input)
    (initial : Nat → ReorderFamily.LaneData) (nonidentity : r.mode ≠ .identity)
    (reset : Eventually (fun time => (ReorderFamily.executionWires r trace initial).addressSync time = true)) :
    Eventually (fun time => (ReorderFamily.executionWires r trace initial).phase time = false) := by
  obtain ⟨cutoff, after⟩ := reorder_q_settles r trace initial nonidentity reset
  have contract := ReorderFamily.circuit_refines_source r trace initial
  refine ⟨cutoff, ?_⟩
  intro time bound
  rw [contract.phase_eq, after time bound]
  simp

theorem reorder_orderTwoWord_settles (r : ReorderFamily.Resolved) (trace : Nat → ReorderFamily.Input)
    (initial : Nat → ReorderFamily.LaneData) (nonidentity : r.mode ≠ .identity)
    (reset : Eventually (fun time => (ReorderFamily.executionWires r trace initial).addressSync time = true)) :
    Eventually (fun time => (ReorderFamily.executionWires r trace initial).orderTwoWord time = 0) := by
  obtain ⟨cutoff, after⟩ := eventually_and
    (reorder_low_settles r trace initial nonidentity reset)
    (reorder_phase_settles r trace initial nonidentity reset)
  have contract := ReorderFamily.circuit_refines_source r trace initial
  refine ⟨cutoff, ?_⟩
  intro time bound
  rw [contract.orderTwo_eq, (after time bound).2]
  exact (after time bound).1

theorem reorder_mapSrc_settles (r : ReorderFamily.Resolved) (trace : Nat → ReorderFamily.Input)
    (initial : Nat → ReorderFamily.LaneData) (general : r.mode = .inplaceGeneral)
    (reset : Eventually (fun time => (ReorderFamily.executionWires r trace initial).addressSync time = true)) :
    Eventually (fun time => (ReorderFamily.executionWires r trace initial).mapSrc time = false) := by
  obtain ⟨cutoff, after⟩ := eventually_clockDelay false true 1 (ReorderFamily.executionWires r trace initial).addressSync reset
  have contract := ReorderFamily.circuit_refines_source r trace initial
  refine ⟨cutoff + 1, ?_⟩
  intro time bound
  cases time with
  | zero => omega
  | succ time =>
    rw [contract.mapSrc_succ]
    simp [ReorderFamily.mode_beq_eq_decide, general, after time (by omega)]

theorem reorder_generalSelected_settles (r : ReorderFamily.Resolved) (trace : Nat → ReorderFamily.Input)
    (initial : Nat → ReorderFamily.LaneData) (general : r.mode = .inplaceGeneral)
    (reset : Eventually (fun time => (ReorderFamily.executionWires r trace initial).addressSync time = true)) :
    Eventually (fun time => (ReorderFamily.executionWires r trace initial).generalSelected time = 0) := by
  have nonidentity : r.mode ≠ .identity := by simp [general]
  have delayedSelect := eventually_clockDelay false false r.mapLatency
    (ReorderFamily.executionWires r trace initial).mapSrc
    (reorder_mapSrc_settles r trace initial general reset)
  have delayedLow := eventually_clockDelay 0 0 (r.mapLatency + 1)
    (ReorderFamily.executionWires r trace initial).low
    (reorder_low_settles r trace initial nonidentity reset)
  obtain ⟨cutoff, after⟩ := eventually_and delayedSelect delayedLow
  have contract := ReorderFamily.circuit_refines_source r trace initial
  refine ⟨cutoff, ?_⟩
  intro time bound
  rw [contract.selected_eq, (after time bound).1]
  exact (after time bound).2

theorem reorder_core_settles (r : ReorderFamily.Resolved) (trace : Nat → ReorderFamily.Input)
    (initial : Nat → ReorderFamily.LaneData) (nonidentity : r.mode ≠ .identity)
    (singleBuffer : r.mode ≠ .doubleBuffer)
    (reset : Eventually (fun time => (ReorderFamily.executionWires r trace initial).addressSync time = true)) :
    Eventually (fun time => (ReorderFamily.executionWires r trace initial).coreAddress time = 0) := by
  have contract := ReorderFamily.circuit_refines_source r trace initial
  cases mode : r.mode with
  | identity => exact False.elim (nonidentity mode)
  | doubleBuffer => exact False.elim (singleBuffer mode)
  | inplaceTwo =>
    obtain ⟨cutoff, after⟩ := eventually_clockDelay 0 0 (r.mapLatency + 1)
      (ReorderFamily.executionWires r trace initial).orderTwoWord
      (reorder_orderTwoWord_settles r trace initial nonidentity reset)
    refine ⟨cutoff, ?_⟩
    intro time bound
    rw [contract.core_eq]
    simpa [ReorderFamily.sourceCoreAddress, mode] using after time bound
  | inplaceGeneral =>
    obtain ⟨cutoff, after⟩ := eventually_clockDelay 0 0 1
      (ReorderFamily.executionWires r trace initial).generalSelected
      (reorder_generalSelected_settles r trace initial mode reset)
    refine ⟨cutoff, ?_⟩
    intro time bound
    rw [contract.core_eq]
    simpa [ReorderFamily.sourceCoreAddress, mode] using after time bound

theorem reorder_request_read_settles (r : ReorderFamily.Resolved) (trace : Nat → ReorderFamily.Input)
    (initial : Nat → ReorderFamily.LaneData) (nonidentity : r.mode ≠ .identity)
    (singleBuffer : r.mode ≠ .doubleBuffer)
    (reset : Eventually (fun time => (ReorderFamily.executionWires r trace initial).addressSync time = true)) :
    Eventually (fun time => ((ReorderFamily.executionWires r trace initial).request time).readAddress = 0) := by
  obtain ⟨cutoff, after⟩ := eventually_clockDelay 0 0 r.repLatency
    (ReorderFamily.executionWires r trace initial).coreAddress
    (reorder_core_settles r trace initial nonidentity singleBuffer reset)
  have contract := ReorderFamily.circuit_refines_source r trace initial
  refine ⟨cutoff, ?_⟩
  intro time bound
  rw [contract.requestedRead_eq]
  cases mode : r.mode with
  | identity => exact False.elim (nonidentity mode)
  | doubleBuffer => exact False.elim (singleBuffer mode)
  | inplaceTwo => simpa [ReorderFamily.sourceReadAddress, mode] using after time bound
  | inplaceGeneral => simpa [ReorderFamily.sourceReadAddress, mode] using after time bound

theorem reorder_physical_read_write_settle (r : ReorderFamily.Resolved) (trace : Nat → ReorderFamily.Input)
    (initial : Nat → ReorderFamily.LaneData) (nonidentity : r.mode ≠ .identity)
    (singleBuffer : r.mode ≠ .doubleBuffer)
    (reset : Eventually (fun time => (ReorderFamily.executionWires r trace initial).addressSync time = true)) :
    Eventually (fun time =>
      ((ReorderFamily.executionWires r trace initial).physical time).readAddress = 0 ∧
      ((ReorderFamily.executionWires r trace initial).physical time).writeAddress = 0) := by
  obtain ⟨cutoff, after⟩ := reorder_request_read_settles r trace initial nonidentity singleBuffer reset
  have contract := ReorderFamily.circuit_refines_source r trace initial
  refine ⟨cutoff + r.writeFanLatency, ?_⟩
  intro time bound
  rw [contract.physical_eq]
  simp [ReorderFamily.mode_beq_eq_decide, singleBuffer]
  rw [ReorderFamily.clockDelay, ite_eq_right (fun h => False.elim (by omega))]
  refine ⟨after (time - r.writeFanLatency) (by omega), ?_⟩
  rw [contract.requestedWrite_eq]
  simpa [ReorderFamily.mode_beq_eq_decide, singleBuffer] using
    after (time - r.writeFanLatency) (by omega)

theorem reorder_physical_enable_settles (r : ReorderFamily.Resolved) (trace : Nat → ReorderFamily.Input)
    (initial : Nat → ReorderFamily.LaneData)
    (enabled : Eventually (fun time => (trace time).en = true)) :
    Eventually (fun time =>
      (ReorderFamily.actualSample r trace initial time).physical.enabled = true) := by
  obtain ⟨cutoff, after⟩ := eventually_clockDelay false true (ReorderFamily.dataWriteDelay r)
    (fun time => (trace time).en) enabled
  refine ⟨cutoff, ?_⟩
  intro time bound
  rw [ReorderFamily.physical_enable_exact]
  exact after time bound

/-- Reset is not a RAM clear: once addresses settle, each read observes the
immediately preceding enabled write, independent of the old memory contents. -/
theorem reorder_nonidentity_raw_origin (r : ReorderFamily.Resolved) (trace : Nat → ReorderFamily.Input)
    (initial : Nat → ReorderFamily.LaneData) (nonidentity : r.mode ≠ .identity)
    (singleBuffer : r.mode ≠ .doubleBuffer)
    (reset : Eventually (fun time => (ReorderFamily.executionWires r trace initial).addressSync time = true))
    (enabled : Eventually (fun time => (trace time).en = true)) :
    Eventually (fun time => (ReorderFamily.actualSample r trace initial time).rawData.origin =
      some (time - 1 - ReorderFamily.dataWriteDelay r)) := by
  obtain ⟨cutoff, after⟩ := eventually_and
    (reorder_physical_read_write_settle r trace initial nonidentity singleBuffer reset)
    (reorder_physical_enable_settles r trace initial enabled)
  refine ⟨cutoff + 1, ?_⟩
  intro time bound
  cases time with
  | zero => omega
  | succ time =>
    have now := after (time + 1) (by omega)
    have previous := after time (by omega)
    have writeZero : (ReorderFamily.actualSample r trace initial time).physical.writeAddress = 0 :=
      previous.1.2
    have readZero : (ReorderFamily.actualSample r trace initial (time + 1)).physical.readAddress = 0 :=
      now.1.1
    have write : (ReorderFamily.actualSample r trace initial time).dataWrite =
        some (⟨(false, 0), (ReorderFamily.actualSample r trace initial time).physical.data,
          time - ReorderFamily.dataWriteDelay r⟩ :
          ReorderFamily.Write ReorderFamily.Address ReorderFamily.LaneData) := by
      change ReorderFamily.dataWriteAt r time
        (ReorderFamily.actualSample r trace initial time).physical = _
      simp [ReorderFamily.dataWriteAt, previous.2, ReorderFamily.physicalWriteAddress,
        ReorderFamily.mode_beq_eq_decide, singleBuffer, writeZero]
    have readAddress : ReorderFamily.physicalReadAddress r
        (ReorderFamily.actualSample r trace initial (time + 1)).physical = (false, 0) := by
      simp [ReorderFamily.physicalReadAddress, ReorderFamily.mode_beq_eq_decide,
        singleBuffer, readZero]
    have cell : (ReorderFamily.actualSample r trace initial (time + 1)).rawData =
        (⟨(ReorderFamily.actualSample r trace initial time).physical.data,
          some (time - ReorderFamily.dataWriteDelay r)⟩ :
          ReorderFamily.Cell ReorderFamily.LaneData) := by
      change (ReorderFamily.stateAt r trace initial (time + 1)).dataMemory
        (ReorderFamily.physicalReadAddress r
          (ReorderFamily.actualSample r trace initial (time + 1)).physical) = _
      rw [readAddress, ReorderFamily.stateAt_dataMemory_succ]
      change ReorderFamily.memoryTick (ReorderFamily.stateAt r trace initial time).dataMemory
        (ReorderFamily.actualSample r trace initial time).dataWrite (false, 0) = _
      rw [write]
      simp [ReorderFamily.memoryTick, ReorderFamily.memoryStep, ReorderFamily.writtenCell]
    rw [cell]
    simp

theorem reorder_nonidentity_eventually_produces (r : ReorderFamily.Resolved)
    (trace : Nat → ReorderFamily.Input) (initial : Nat → ReorderFamily.LaneData)
    (nonidentity : r.mode ≠ .identity) (singleBuffer : r.mode ≠ .doubleBuffer)
    (reset : Eventually (fun time => (ReorderFamily.executionWires r trace initial).addressSync time = true))
    (enabled : Eventually (fun time => (trace time).en = true)) :
    Eventually (fun time =>
      (ReorderFamily.circuitAt r trace initial time).origin =
        some (time - r.readLatency - 1 - ReorderFamily.dataWriteDelay r) ∧
      (ReorderFamily.circuitAt r trace initial time).valid = true) := by
  obtain ⟨rawCutoff, rawAfter⟩ :=
    reorder_nonidentity_raw_origin r trace initial nonidentity singleBuffer reset enabled
  obtain ⟨validCutoff, validAfter⟩ := eventually_clockDelay false true (ReorderFamily.outputDelay r)
    (fun time => (trace time).en) enabled
  have contract := ReorderFamily.circuit_refines_source r trace initial
  refine ⟨rawCutoff + r.readLatency + validCutoff, ?_⟩
  intro time bound
  refine ⟨?_, ?_⟩
  · change ((ReorderFamily.executionWires r trace initial).output time).origin = _
    rw [contract.outputOrigin_eq]
    simp [ReorderFamily.sourceOutputCell, ReorderFamily.mode_beq_eq_decide, singleBuffer]
    rw [ReorderFamily.clockDelay, ite_eq_right (fun h => False.elim (by omega))]
    exact rawAfter (time - r.readLatency) (by omega)
  · rw [ReorderFamily.public_valid_exact]
    exact validAfter time (by omega)

theorem epoch_constant_reset (time : Nat) :
    SquareTransposer.epochCount (fun _ => true) (fun _ => true) time = 0 := by
  cases time with
  | zero => simp [SquareTransposer.epochCount, SquareTransposer.epochClocks]
  | succ time => simp [SquareTransposer.epochCount_succ]

def resetLaneDelay (c : CircuitConfig) (lane : Nat) : Nat :=
  c.logLanes + (laneCount c - 1 - lane) + SquareTransposer.negResidue (laneCount c) lane

/-- Exact source clock under continuous simultaneous sync and enable. Every
lane becomes productive after its finite front/barrel/back delay. -/
theorem constant_service_lane_origin (c : CircuitConfig) (data : Nat → Nat → Nat → Nat)
    (time : Nat) (lane : Fin (laneCount c)) (ready : resetLaneDelay c lane.val ≤ time) :
    laneOrigin c (constantService data) time lane.val =
      some (time - resetLaneDelay c lane.val, SquareTransposer.negResidue (laneCount c) lane.val) := by
  have always : inputService c (constantService data) = fun _ => true := by
    cases async : c.async <;> simp [inputService, constantService, async]
  have normalized : (laneIndex c lane.val).val = lane.val := Nat.mod_eq_of_lt lane.isLt
  have started : c.logLanes ≤ time := by
    unfold resetLaneDelay at ready
    omega
  have clock : time = (time - c.logLanes) + c.logLanes := by omega
  unfold laneOrigin
  rw [always, normalized, clock]
  change SquareTransposer.sourceOrigin c.logLanes c.async (fun _ => true) (fun _ => true)
    ((time - c.logLanes) + c.logLanes) lane.val = _
  rw [SquareTransposer.sourceOrigin_continuous_total]
  have back : laneCount c - 1 - lane.val ≤ time - c.logLanes := by
    unfold resetLaneDelay at ready
    omega
  change SquareTransposer.laneCount c.logLanes - 1 - lane.val ≤ time - c.logLanes at back
  simp only [back, ↓reduceIte, epoch_constant_reset, SquareTransposer.negResidue_zero,
    SquareTransposer.routeLane, Nat.add_zero]
  have front : SquareTransposer.negResidue (laneCount c) lane.val ≤
      time - c.logLanes - (laneCount c - 1 - lane.val) := by
    unfold resetLaneDelay at ready
    omega
  change SquareTransposer.negResidue (SquareTransposer.laneCount c.logLanes) lane.val ≤
    time - c.logLanes - (SquareTransposer.laneCount c.logLanes - 1 - lane.val) at front
  simp only [front, ↓reduceIte]
  congr 2
  dsimp only [resetLaneDelay, laneCount]
  omega

theorem resetLaneDelay_bound (c : CircuitConfig) (lane : Fin (laneCount c)) :
    resetLaneDelay c lane.val ≤ c.logLanes + 2 * (laneCount c - 1) := by
  have positive := SquareTransposer.laneCount_pos c.logLanes
  have residue := SquareTransposer.negResidue_lt positive (k := lane.val)
  change 0 < laneCount c at positive
  change SquareTransposer.negResidue (laneCount c) lane.val < laneCount c at residue
  unfold resetLaneDelay
  omega

/-- With both inputs held high, a suppressed last-slot reset advances
to slot zero. From there every enabled sync moves the boundary. -/
theorem repeated_reset_settles (r : ReorderFamily.Resolved) (trace : Nat → ReorderFamily.Input)
    (initial : Nat → ReorderFamily.LaneData) (nonidentity : r.mode ≠ .identity)
    (size : 2 ≤ ReorderFamily.frameLength r)
    (reset : Eventually (fun time => (trace time).sync = true))
    (enabled : Eventually (fun time => (trace time).en = true)) :
    Eventually (fun time => (ReorderFamily.executionWires r trace initial).addressSync time = true) := by
  obtain ⟨cut, after⟩ := eventually_and reset enabled
  have h := ReorderFamily.circuit_refines_source r trace initial
  let w := ReorderFamily.executionWires r trace initial
  let N := ReorderFamily.frameLength r
  refine ⟨cut + 1, ?_⟩
  rintro (_ | t) ht
  · omega
  have prev := after t (by omega)
  have now := after (t + 1) (by omega)
  have hlow : w.low (t + 1) = 0 := by
    rw [h.low_eq, h.q_succ, ite_eq_right (by simp [ReorderFamily.mode_beq_eq_decide, nonidentity])]
    by_cases hr : w.addressSync t = true
    · rw [ite_eq_left hr, Nat.zero_mod]
    have last : w.q t % N = N - 1 := by
      apply Classical.byContradiction
      intro ne
      apply hr
      rw [h.addressSync_eq, h.low_eq]
      unfold N w at ne
      simp [prev.1, prev.2, ne]
    rw [ite_eq_right hr, ite_eq_left prev.2, Nat.mod_mod_of_dvd _ (by split; exact Nat.dvd_refl _; exact Nat.dvd_mul_left _ _)]
    rw [← Nat.mod_add_mod, last, Nat.sub_add_cancel (by omega), Nat.mod_self]
  rw [h.addressSync_eq, hlow]
  simp [now.1, now.2, show 0 ≠ ReorderFamily.frameLength r - 1 by omega]

/-- Parameterized useful operation in both async and synchronous in-place
drawings: after finite startup, every physical clock and every public lane has
an exact original input-event identity and its bit-exact stream payload.
There is no output-correctness, internal schedule, or memory-contract premise. -/
theorem nonidentity_constant_service_productive (c : CircuitConfig)
    (data : Nat → Nat → Nat → Nat) (initial : Nat → ReorderFamily.LaneData)
    (compatible : ConfigCompatible c) (size : 2 ≤ ReorderFamily.frameLength c.reorder)
    (nonidentity : c.reorder.mode ≠ .identity) (singleBuffer : c.reorder.mode ≠ .doubleBuffer)
    (constant : c.async = false → c.synchronousEnable = true) :
    ∃ cutoff, ∀ time, cutoff ≤ time → ∀ stream, stream < c.streams →
      ∀ lane : Fin (laneCount c),
      let sourceClock := time - c.reorder.readLatency - 1 - ReorderFamily.dataWriteDelay c.reorder -
        resetLaneDelay c lane.val
      let sourceLane := SquareTransposer.negResidue (laneCount c) lane.val
      originalEvent c (constantService data) initial time stream lane.val =
        some ⟨sourceClock, stream, sourceLane⟩ ∧
      publicLane c (constantService data) initial time stream lane.val =
        (⟨data sourceClock stream sourceLane % radix (complexWidth c),
          complexWidth c, false, 0⟩ : ReorderFamily.Word) ∧
      (reorderAt c (constantService data) initial time).valid = true := by
  obtain ⟨cutoff, after⟩ := reorder_nonidentity_eventually_produces c.reorder
    (reorderInput c (constantService data)) initial nonidentity singleBuffer
    (repeated_reset_settles _ _ initial nonidentity size (constant_service_sync c data)
      (constant_service_enable c data constant)) (constant_service_enable c data constant)
  let warmup := c.logLanes + 2 * (laneCount c - 1)
  refine ⟨cutoff + c.reorder.readLatency + 1 + ReorderFamily.dataWriteDelay c.reorder + warmup, ?_⟩
  intro time bound stream streamBound lane
  dsimp only
  let event := time - c.reorder.readLatency - 1 - ReorderFamily.dataWriteDelay c.reorder
  have produced : (reorderAt c (constantService data) initial time).origin = some event :=
    (after time (by omega)).1
  have ready : resetLaneDelay c lane.val ≤ event := by
    have laneBound := resetLaneDelay_bound c lane
    dsimp only [event, warmup] at *
    omega
  have source := constant_service_lane_origin c data event lane ready
  refine ⟨?_, ?_, (after time (by omega)).2⟩
  · unfold originalEvent
    rw [produced, Option.bind_some, source]
    rfl
  · exact public_word_from_original_event c (constantService data) initial time event stream lane.val
      (event - resetLaneDelay c lane.val) (SquareTransposer.negResidue (laneCount c) lane.val)
      compatible streamBound (by rw [compatible.lanes]; exact lane.isLt) produced source

def StartsEnabled (start : Nat) (trace : Nat → ReorderFamily.Input) : Prop :=
  ∀ time, (trace time).en = if time < start then false else true

theorem started_enable_delay (start delay : Nat) (trace : Nat → ReorderFamily.Input)
    (enabled : StartsEnabled start trace) (time : Nat) :
    ReorderFamily.clockDelay false delay (fun k => (trace k).en) time =
      if time < delay + start then false else true := by
  by_cases early : time < delay
  · have before : time < delay + start := by omega
    simp [ReorderFamily.clockDelay, early, before]
  · rw [ReorderFamily.clockDelay, ite_eq_right (fun h => False.elim (early h)), enabled]
    by_cases before : time - delay < start
    · have total : time < delay + start := by omega
      simp [before, total]
    · have total : ¬time < delay + start := by omega
      simp [before, total]

theorem identity_counter_started (r : ReorderFamily.Resolved) (trace : Nat → ReorderFamily.Input)
    (initial : Nat → ReorderFamily.LaneData) (mode : r.mode = .identity)
    (start : Nat) (enabled : StartsEnabled start trace) (time : Nat) :
    (ReorderFamily.stateAt r trace initial time).identityCounter =
      (time - (ReorderFamily.inputDelay r + start)) % ReorderFamily.frameLength r := by
  have contract := ReorderFamily.circuit_refines_source r trace initial
  induction time with
  | zero => simp [ReorderFamily.stateAt, ReorderFamily.initialState]
  | succ time ih =>
    change (ReorderFamily.executionWires r trace initial).identityCounter (time + 1) = _
    rw [contract.identity_succ, contract.requestedEnable_eq, mode]
    change (if ReorderFamily.clockDelay false (ReorderFamily.inputDelay r)
        (fun k => (trace k).en) time then
      ((ReorderFamily.stateAt r trace initial time).identityCounter + 1) % ReorderFamily.frameLength r
      else (ReorderFamily.stateAt r trace initial time).identityCounter) = _
    rw [ih, started_enable_delay start (ReorderFamily.inputDelay r) trace enabled time]
    by_cases early : time < ReorderFamily.inputDelay r + start
    · have old : time - (ReorderFamily.inputDelay r + start) = 0 := by omega
      have next : time + 1 - (ReorderFamily.inputDelay r + start) = 0 := by omega
      simp [early, old, next]
    · have next : time + 1 - (ReorderFamily.inputDelay r + start) =
          (time - (ReorderFamily.inputDelay r + start)) + 1 := by omega
      simp [early, next]

theorem identity_write_started (r : ReorderFamily.Resolved) (trace : Nat → ReorderFamily.Input)
    (initial : Nat → ReorderFamily.LaneData) (mode : r.mode = .identity)
    (fan : r.writeFanLatency = 0) (start : Nat) (enabled : StartsEnabled start trace) (event : Nat) :
    (ReorderFamily.actualSample r trace initial (ReorderFamily.inputDelay r + start + event)).dataWrite =
      some (⟨(false, event % ReorderFamily.frameLength r), (trace (start + event)).data,
        start + event⟩ : ReorderFamily.Write ReorderFamily.Address ReorderFamily.LaneData) := by
  have ready : ¬ReorderFamily.inputDelay r + start + event < ReorderFamily.inputDelay r := by omega
  have physicalEnable :
      (ReorderFamily.actualSample r trace initial
        (ReorderFamily.inputDelay r + start + event)).physical.enabled = true := by
    rw [ReorderFamily.physical_enable_exact, ReorderFamily.identity_write_delay r mode fan,
      started_enable_delay start (ReorderFamily.inputDelay r) trace enabled]
    simp [show ¬ReorderFamily.inputDelay r + start + event < ReorderFamily.inputDelay r + start by omega]
  have physicalData :
      (ReorderFamily.actualSample r trace initial
        (ReorderFamily.inputDelay r + start + event)).physical.data = (trace (start + event)).data := by
    rw [ReorderFamily.physical_data_exact, ReorderFamily.identity_write_delay r mode fan]
    have index : ReorderFamily.inputDelay r + start + event - ReorderFamily.inputDelay r = start + event := by omega
    simp [ReorderFamily.clockDelay, ready, index, ReorderFamily.identity_encode_lanes r _ mode]
  have physicalAddress : ReorderFamily.physicalWriteAddress r
      (ReorderFamily.actualSample r trace initial
        (ReorderFamily.inputDelay r + start + event)).physical =
        (false, event % ReorderFamily.frameLength r) := by
    change ReorderFamily.physicalWriteAddress r
      (ReorderFamily.sampleAt r (ReorderFamily.zeroData r (trace 0))
        (ReorderFamily.inputDelay r + start + event) (trace (ReorderFamily.inputDelay r + start + event))
        (ReorderFamily.stateAt r trace initial (ReorderFamily.inputDelay r + start + event))).physical = _
    rw [ReorderFamily.identity_sample_write_address r _ _ _ _ mode fan,
      identity_counter_started r trace initial mode start enabled]
    simp
  change ReorderFamily.dataWriteAt r (ReorderFamily.inputDelay r + start + event)
    (ReorderFamily.actualSample r trace initial
      (ReorderFamily.inputDelay r + start + event)).physical = _
  have index : ReorderFamily.inputDelay r + start + event - ReorderFamily.inputDelay r = start + event := by omega
  simp [ReorderFamily.dataWriteAt, physicalEnable, physicalData, physicalAddress,
    ReorderFamily.identity_write_delay r mode fan, index]

theorem identity_read_started (r : ReorderFamily.Resolved) (trace : Nat → ReorderFamily.Input)
    (initial : Nat → ReorderFamily.LaneData) (mode : r.mode = .identity)
    (fan : r.writeFanLatency = 0) (start : Nat) (enabled : StartsEnabled start trace) (event : Nat) :
    (ReorderFamily.actualSample r trace initial
      (ReorderFamily.inputDelay r + start + event)).rawData =
      (ReorderFamily.stateAt r trace initial (ReorderFamily.inputDelay r + start + event)).dataMemory
        (false, event % ReorderFamily.frameLength r) := by
  change (ReorderFamily.stateAt r trace initial (ReorderFamily.inputDelay r + start + event)).dataMemory
    (ReorderFamily.physicalReadAddress r (ReorderFamily.actualSample r trace initial
      (ReorderFamily.inputDelay r + start + event)).physical) = _
  have address : ReorderFamily.physicalReadAddress r
      (ReorderFamily.actualSample r trace initial
        (ReorderFamily.inputDelay r + start + event)).physical =
        (false, event % ReorderFamily.frameLength r) := by
    change ReorderFamily.physicalReadAddress r
      (ReorderFamily.sampleAt r (ReorderFamily.zeroData r (trace 0))
        (ReorderFamily.inputDelay r + start + event) (trace (ReorderFamily.inputDelay r + start + event))
        (ReorderFamily.stateAt r trace initial (ReorderFamily.inputDelay r + start + event))).physical = _
    rw [ReorderFamily.identity_sample_read_address r _ _ _ _ mode fan,
      identity_counter_started r trace initial mode start enabled]
    simp
  rw [address]

theorem identity_frame_memory_started (r : ReorderFamily.Resolved) (trace : Nat → ReorderFamily.Input)
    (initial : Nat → ReorderFamily.LaneData) (mode : r.mode = .identity)
    (fan : r.writeFanLatency = 0) (start : Nat) (enabled : StartsEnabled start trace)
    (frame count : Nat) (bound : count ≤ ReorderFamily.frameLength r) :
    (ReorderFamily.stateAt r trace initial
      (ReorderFamily.inputDelay r + start + frame * ReorderFamily.frameLength r + count)).dataMemory =
      ReorderFamily.memoryRun (ReorderFamily.stateAt r trace initial
        (ReorderFamily.inputDelay r + start + frame * ReorderFamily.frameLength r)).dataMemory
        (ReorderFamily.bankWrites false count (start + frame * ReorderFamily.frameLength r)
          (fun slot => (trace (start + frame * ReorderFamily.frameLength r + slot)).data)) := by
  revert bound
  induction count with
  | zero =>
    intro bound
    simp [ReorderFamily.bankWrites, ReorderFamily.memoryRun]
  | succ count ih =>
    intro bound
    have countBound : count < ReorderFamily.frameLength r := by omega
    have previous := ih (by omega)
    have clock : ReorderFamily.inputDelay r + start + frame * ReorderFamily.frameLength r + (count + 1) =
        (ReorderFamily.inputDelay r + start + frame * ReorderFamily.frameLength r + count) + 1 := by omega
    rw [clock, ReorderFamily.stateAt_dataMemory_succ]
    have written : (ReorderFamily.sampleAt r (ReorderFamily.zeroData r (trace 0))
        (ReorderFamily.inputDelay r + start + frame * ReorderFamily.frameLength r + count)
        (trace (ReorderFamily.inputDelay r + start + frame * ReorderFamily.frameLength r + count))
        (ReorderFamily.stateAt r trace initial
          (ReorderFamily.inputDelay r + start + frame * ReorderFamily.frameLength r + count))).dataWrite =
        some (⟨(false, count), (trace (start + frame * ReorderFamily.frameLength r + count)).data,
          start + frame * ReorderFamily.frameLength r + count⟩ :
          ReorderFamily.Write ReorderFamily.Address ReorderFamily.LaneData) := by
      have actual := identity_write_started r trace initial mode fan start enabled
        (frame * ReorderFamily.frameLength r + count)
      rw [ReorderFamily.frame_slot_mod frame (ReorderFamily.frameLength r) count countBound] at actual
      simpa only [ReorderFamily.actualSample, Nat.add_assoc] using actual
    rw [written]
    change ReorderFamily.memoryStep
      (ReorderFamily.stateAt r trace initial
        (ReorderFamily.inputDelay r + start + frame * ReorderFamily.frameLength r + count)).dataMemory
      ⟨(false, count), (trace (start + frame * ReorderFamily.frameLength r + count)).data,
        start + frame * ReorderFamily.frameLength r + count⟩ = _
    rw [previous, ReorderFamily.bankWrites_succ, ReorderFamily.memory_run_snoc]

theorem identity_raw_previous_frame_started (r : ReorderFamily.Resolved)
    (trace : Nat → ReorderFamily.Input) (initial : Nat → ReorderFamily.LaneData)
    (mode : r.mode = .identity) (fan : r.writeFanLatency = 0)
    (start : Nat) (enabled : StartsEnabled start trace)
    (frame slot : Nat) (bound : slot < ReorderFamily.frameLength r) :
    (ReorderFamily.actualSample r trace initial
      (ReorderFamily.inputDelay r + start + (frame + 1) * ReorderFamily.frameLength r + slot)).rawData =
      (⟨(trace (start + frame * ReorderFamily.frameLength r + slot)).data,
        some (start + frame * ReorderFamily.frameLength r + slot)⟩ :
        ReorderFamily.Cell ReorderFamily.LaneData) := by
  have clock : ReorderFamily.inputDelay r + start + (frame + 1) * ReorderFamily.frameLength r + slot =
      ReorderFamily.inputDelay r + start + ((frame + 1) * ReorderFamily.frameLength r + slot) := by omega
  rw [clock, identity_read_started r trace initial mode fan start enabled,
    ReorderFamily.frame_slot_mod (frame + 1) (ReorderFamily.frameLength r) slot bound, ← clock]
  rw [identity_frame_memory_started r trace initial mode fan start enabled (frame + 1) slot (by omega)]
  rw [ReorderFamily.bank_prefix_preserves_later _ false slot _ _ slot (Nat.le_refl slot)]
  have boundary : ReorderFamily.inputDelay r + start + (frame + 1) * ReorderFamily.frameLength r =
      ReorderFamily.inputDelay r + start + frame * ReorderFamily.frameLength r + ReorderFamily.frameLength r := by
    simp [Nat.add_mul, Nat.add_assoc]
  rw [boundary, identity_frame_memory_started r trace initial mode fan start enabled frame
    (ReorderFamily.frameLength r) (Nat.le_refl _)]
  exact ReorderFamily.bank_fill_lookup _ false (ReorderFamily.frameLength r)
    (start + frame * ReorderFamily.frameLength r)
    (fun index => (trace (start + frame * ReorderFamily.frameLength r + index)).data) slot bound

theorem identity_frame_delivery_started (r : ReorderFamily.Resolved)
    (trace : Nat → ReorderFamily.Input) (initial : Nat → ReorderFamily.LaneData)
    (mode : r.mode = .identity) (fan : r.writeFanLatency = 0)
    (start : Nat) (enabled : StartsEnabled start trace)
    (frame slot : Nat) (bound : slot < ReorderFamily.frameLength r) :
    let time := ReorderFamily.inputDelay r + start + (frame + 1) * ReorderFamily.frameLength r + slot + r.readLatency
    (ReorderFamily.circuitAt r trace initial time).origin =
      some (start + frame * ReorderFamily.frameLength r + slot) ∧
    (ReorderFamily.circuitAt r trace initial time).valid = true := by
  dsimp only
  have contract := ReorderFamily.circuit_refines_source r trace initial
  have cell : ReorderFamily.sourceOutputCell r trace (ReorderFamily.executionWires r trace initial)
      (ReorderFamily.inputDelay r + start + (frame + 1) * ReorderFamily.frameLength r + slot + r.readLatency) =
      (⟨(trace (start + frame * ReorderFamily.frameLength r + slot)).data,
        some (start + frame * ReorderFamily.frameLength r + slot)⟩ :
        ReorderFamily.Cell ReorderFamily.LaneData) := by
    unfold ReorderFamily.sourceOutputCell
    rw [mode]
    change ReorderFamily.clockDelay
      (⟨ReorderFamily.zeroData r (trace 0), none⟩ : ReorderFamily.Cell ReorderFamily.LaneData)
      r.readLatency (fun k => (ReorderFamily.actualSample r trace initial k).rawData)
      (ReorderFamily.inputDelay r + start + (frame + 1) * ReorderFamily.frameLength r + slot + r.readLatency) = _
    rw [ReorderFamily.clockDelay, ite_eq_right (fun h => False.elim (by omega)), Nat.add_sub_cancel]
    exact identity_raw_previous_frame_started r trace initial mode fan start enabled frame slot bound
  refine ⟨?_, ?_⟩
  · have originEq := contract.outputOrigin_eq
      (ReorderFamily.inputDelay r + start + (frame + 1) * ReorderFamily.frameLength r + slot + r.readLatency)
    rw [cell] at originEq
    exact originEq
  · rw [ReorderFamily.public_valid_exact]
    have delays : ReorderFamily.outputDelay r = ReorderFamily.inputDelay r + r.readLatency := by
      simp [ReorderFamily.outputDelay, ReorderFamily.postDelay, ReorderFamily.doubleExtra,
        ReorderFamily.mode_beq_eq_decide, mode, fan]
    rw [delays, started_enable_delay start _ trace enabled]
    simp [show ¬ReorderFamily.inputDelay r + start + (frame + 1) * ReorderFamily.frameLength r + slot + r.readLatency <
      ReorderFamily.inputDelay r + r.readLatency + start by omega]

/-- Arbitrarily long finite idle startup does not invalidate identity-buffer
delivery. This is proved from its counter, writes, and bank contents. -/
theorem identity_delivery_started (r : ReorderFamily.Resolved)
    (trace : Nat → ReorderFamily.Input) (initial : Nat → ReorderFamily.LaneData)
    (mode : r.mode = .identity) (fan : r.writeFanLatency = 0)
    (positive : 0 < ReorderFamily.frameLength r)
    (start : Nat) (enabled : StartsEnabled start trace) (event : Nat) :
    let time := ReorderFamily.inputDelay r + ReorderFamily.frameLength r + start + event + r.readLatency
    (ReorderFamily.circuitAt r trace initial time).origin = some (start + event) ∧
      (ReorderFamily.circuitAt r trace initial time).valid = true := by
  have partition : event / ReorderFamily.frameLength r * ReorderFamily.frameLength r +
      event % ReorderFamily.frameLength r = event := by
    simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div event (ReorderFamily.frameLength r)
  have delivered := identity_frame_delivery_started r trace initial mode fan start enabled
    (event / ReorderFamily.frameLength r) (event % ReorderFamily.frameLength r) (Nat.mod_lt _ positive)
  dsimp only at delivered ⊢
  have clock : ReorderFamily.inputDelay r + start + (event / ReorderFamily.frameLength r + 1) *
      ReorderFamily.frameLength r + event % ReorderFamily.frameLength r + r.readLatency =
      ReorderFamily.inputDelay r + ReorderFamily.frameLength r + start + event + r.readLatency := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [clock] at delivered
  have source : start + event / ReorderFamily.frameLength r * ReorderFamily.frameLength r +
      event % ReorderFamily.frameLength r = start + event := by omega
  rw [source] at delivered
  exact delivered

def serviceStart (c : CircuitConfig) : Nat := if c.async then c.logLanes else 0

theorem full_rate_reorder_start (c : CircuitConfig) (input : Input)
    (enabled : ∀ time, input.enable time = true)
    (constant : c.async = false → c.synchronousEnable = true) :
    StartsEnabled (serviceStart c) (reorderInput c input) := by
  intro time
  rw [intermediate_enable_exact]
  cases async : c.async with
  | false => simp [serviceStart, intermediateEnable, async, constant async]
  | true => simp [serviceStart, intermediateEnable, inputService,
      SquareTransposer.outputService, async, enabled]

/-- The positive identity-map class delivers every original input event in
both modes, including the async transposer's initial idle prefix. Sync history
is unrestricted. The proof discharges the child counter and memory schedule. -/
theorem identity_full_rate_every_input (c : CircuitConfig) (raw : ReorderFamily.RawConfig)
    (input : Input) (initial : Nat → ReorderFamily.LaneData)
    (compatible : ConfigCompatible c)
    (resolved : ReorderFamily.resolve raw = .ready c.reorder)
    (identity : c.reorder.mode = .identity)
    (enabled : ∀ time, input.enable time = true)
    (constant : c.async = false → c.synchronousEnable = true)
    (event stream : Nat) (lane : Fin (laneCount c)) (streamBound : stream < c.streams) :
    ∃ time outputLane, outputLane < laneCount c ∧
      originalEvent c input initial time stream outputLane = some ⟨event, stream, lane.val⟩ ∧
      publicLane c input initial time stream outputLane =
        (⟨input.data event stream lane.val % radix (complexWidth c), complexWidth c, false, 0⟩ :
          ReorderFamily.Word) ∧ (reorderAt c input initial time).valid = true := by
  let transTime := SquareTransposer.deliveryClock c.logLanes (fun _ => true) input.sync
    (fun j => j) event lane
  let transLane := SquareTransposer.deliveryLane c.logLanes (fun _ => true) input.sync
    (fun j => j) event lane
  have always : inputService c input = fun _ => true := by
    funext time
    cases async : c.async <;> simp [inputService, enabled, async]
  have transOrigin : laneOrigin c input transTime transLane.val = some (event, lane.val) := by
    unfold laneOrigin
    rw [always, show (laneIndex c transLane.val).val = transLane.val from Nat.mod_eq_of_lt transLane.isLt]
    exact SquareTransposer.sourceOrigin_delivery_continuous c.logLanes c.async input.sync event lane
  have started : serviceStart c ≤ transTime := by
    dsimp [transTime, SquareTransposer.deliveryClock, serviceStart]
    cases async : c.async <;> simp <;> omega
  have supplied := identity_delivery_started c.reorder (reorderInput c input) initial identity
    (ReorderFamily.resolved_identity_fan_zero raw c.reorder resolved identity)
    (ReorderFamily.resolve_wellFormed raw c.reorder resolved).1.1
    (serviceStart c) (full_rate_reorder_start c input enabled constant)
    (transTime - serviceStart c)
  let time := ReorderFamily.inputDelay c.reorder + ReorderFamily.frameLength c.reorder +
    serviceStart c + (transTime - serviceStart c) + c.reorder.readLatency
  have produced : (reorderAt c input initial time).origin = some transTime := by
    have source : serviceStart c + (transTime - serviceStart c) = transTime := by omega
    simpa only [time, reorderAt, source] using supplied.1
  refine ⟨time, transLane.val, transLane.isLt, ?_, ?_, supplied.2⟩
  · unfold originalEvent
    rw [produced, Option.bind_some, transOrigin]
    rfl
  · exact public_word_from_original_event c input initial time transTime stream transLane.val
      event lane.val compatible streamBound (by rw [compatible.lanes]; exact transLane.isLt)
      produced transOrigin

theorem reorder_disabled_has_no_write (r : ReorderFamily.Resolved)
    (trace : Nat → ReorderFamily.Input) (initial : Nat → ReorderFamily.LaneData)
    (disabled : ∀ time, (trace time).en = false) (time : Nat) :
    (ReorderFamily.actualSample r trace initial time).dataWrite = none := by
  have noEnable : (ReorderFamily.actualSample r trace initial time).physical.enabled = false := by
    rw [ReorderFamily.physical_enable_exact]
    unfold ReorderFamily.clockDelay
    split <;> simp [disabled]
  change ReorderFamily.dataWriteAt r time (ReorderFamily.actualSample r trace initial time).physical = none
  simp [ReorderFamily.dataWriteAt, noEnable]

theorem reorder_disabled_memory (r : ReorderFamily.Resolved)
    (trace : Nat → ReorderFamily.Input) (initial : Nat → ReorderFamily.LaneData)
    (disabled : ∀ time, (trace time).en = false) (time : Nat) :
    (ReorderFamily.stateAt r trace initial time).dataMemory =
      ReorderFamily.initialDataMemory r (trace 0) initial := by
  induction time with
  | zero => rfl
  | succ time ih =>
    rw [ReorderFamily.stateAt_dataMemory_succ]
    change ReorderFamily.memoryTick (ReorderFamily.stateAt r trace initial time).dataMemory
      (ReorderFamily.actualSample r trace initial time).dataWrite = _
    rw [reorder_disabled_has_no_write r trace initial disabled time]
    exact ih

theorem reorder_disabled_has_no_origin (r : ReorderFamily.Resolved)
    (trace : Nat → ReorderFamily.Input) (initial : Nat → ReorderFamily.LaneData)
    (disabled : ∀ time, (trace time).en = false) (time : Nat) :
    (ReorderFamily.circuitAt r trace initial time).origin = none := by
  have contract := ReorderFamily.circuit_refines_source r trace initial
  have rawNone : ∀ k, (ReorderFamily.actualSample r trace initial k).rawData.origin = none := by
    intro k
    change ((ReorderFamily.stateAt r trace initial k).dataMemory
      (ReorderFamily.physicalReadAddress r (ReorderFamily.actualSample r trace initial k).physical)).origin = none
    rw [reorder_disabled_memory r trace initial disabled k]
    rfl
  change ((ReorderFamily.executionWires r trace initial).output time).origin = _
  rw [contract.outputOrigin_eq]
  unfold ReorderFamily.sourceOutputCell
  by_cases early : time < r.readLatency + if r.mode == .doubleBuffer then 1 else 0
  · simp [ReorderFamily.clockDelay, early]
  · rw [ReorderFamily.clockDelay, ite_eq_right (fun h => False.elim (early h))]
    exact rawNone _

/-- The unresolved synchronous Constant value is not silently fixed to one.
Resolving it to zero prevents all input-event delivery, for every input history. -/
theorem synchronous_false_constant_no_events (c : CircuitConfig) (input : Input)
    (initial : Nat → ReorderFamily.LaneData) (async : c.async = false)
    (constant : c.synchronousEnable = false) (time stream lane : Nat) :
    originalEvent c input initial time stream lane = none := by
  have disabled : ∀ k, (reorderInput c input k).en = false := by
    intro k
    simp [reorderInput, async, constant]
  have noOrigin := reorder_disabled_has_no_origin c.reorder (reorderInput c input) initial disabled time
  unfold originalEvent
  rw [reorderAt, noOrigin]
  rfl

theorem option_map_false_getD (value : Option Nat) (f : Nat → Bool)
    (allFalse : ∀ clock, f clock = false) : (value.map f).getD false = false := by
  cases value with
  | none => rfl
  | some clock => exact allFalse clock

/-- A parent sync input held low never reaches the reorder reset, in either drawing. -/
theorem quiet_reorder_sync (c : CircuitConfig) (input : Input)
    (quiet : ∀ time, input.sync time = false) (time : Nat) :
    (reorderInput c input time).sync = false := by
  show (SquareTransposer.runAt c.logLanes c.async 0 (transposerInput c input) time).sync = false
  rw [SquareTransposer.runAt_sync_history]
  simp only [SquareTransposer.contractSync, transposerInput, quiet, Bool.false_and, ite_self,
    option_map_false_getD _ _ (fun _ => rfl), Bool.and_false]

/-- The synchronous drawing with resolved Constant true enables the reorder at every clock. -/
theorem synchronous_reorder_enabled (c : CircuitConfig) (input : Input)
    (async : c.async = false) (constant : c.synchronousEnable = true) (time : Nat) :
    (reorderInput c input time).en = true := by
  simp [reorderInput, async, constant]

/-- Synchronous order-two drawing, Constant true, parent sync held low: every
reorder input clock's packed lane vector is delivered by the accepted child's
actual permuted gather, with its exact encoded data and true delivery gate. -/
theorem synchronous_quiet_order_two_every_event (c : CircuitConfig)
    (raw : ReorderFamily.RawConfig) (ready : ReorderFamily.resolve raw = .ready c.reorder)
    (mode : c.reorder.mode = .inplaceTwo) (async : c.async = false)
    (constant : c.synchronousEnable = true) (input : Input)
    (quiet : ∀ time, input.sync time = false)
    (initial : Nat → ReorderFamily.LaneData) (event : Nat) :
    ∃ time, (reorderAt c input initial time).origin = some event ∧
      (reorderAt c input initial time).data =
        (List.range c.reorder.lanes).map
          (ReorderFamily.encodeLanes c.reorder (reorderInput c input event).data) ∧
      (reorderAt c input initial time).valid = true :=
  ReorderFamily.resolved_two_continuous_every_event raw c.reorder ready mode
    (reorderInput c input) initial (synchronous_reorder_enabled c input async constant)
    (quiet_reorder_sync c input quiet) event

/-- Synchronous general drawing, Constant true, parent sync held low: after the
first frame fill, every clock outputs a real enabled reorder input event with
exact encoded data. This is production, not delivery of every input. -/
theorem synchronous_quiet_general_production (c : CircuitConfig)
    (raw : ReorderFamily.RawConfig) (ready : ReorderFamily.resolve raw = .ready c.reorder)
    (mode : c.reorder.mode = .inplaceGeneral) (async : c.async = false)
    (constant : c.synchronousEnable = true) (input : Input)
    (quiet : ∀ time, input.sync time = false)
    (initial : Nat → ReorderFamily.LaneData) (later : Nat) :
    let time := ReorderFamily.frameLength c.reorder + ReorderFamily.outputDelay c.reorder + later
    ∃ event, (reorderInput c input event).en = true ∧
      (reorderAt c input initial time).origin = some event ∧
      (reorderAt c input initial time).data =
        (List.range c.reorder.lanes).map
          (ReorderFamily.encodeLanes c.reorder (reorderInput c input event).data) ∧
      (reorderAt c input initial time).valid = true :=
  ReorderFamily.resolved_general_continuous_production raw c.reorder ready mode
    (reorderInput c input) initial (synchronous_reorder_enabled c input async constant)
    (quiet_reorder_sync c input quiet) later

end Casper.FftUnscrambler
