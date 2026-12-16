import CasperLean.Blocks.ReorderFamilyDelivery

/-!
Valid-event uniqueness for every single-buffer control history.

The physical single-buffer read and write addresses agree. A valid read commits
a fresh input event at that address and therefore removes the old event it has
just returned. Input-event clocks are unique and cannot subsequently be written
again. This proof permits arbitrary enable stalls and synchronization histories.
It deliberately excludes invalid output clocks, whose bus contents may repeat.
The claim is about `circuitAt` and its aligned core valid signal. It does not
apply to `fractionalAt`, whose half-valued source branch shifts that sideband.
-/

namespace Casper.ReorderFamily

def UniqueOrigins (memory : Memory Address LaneData) : Prop :=
  ∀ first second eventId, (memory first).origin = some eventId →
    (memory second).origin = some eventId → first = second

def OriginAbsent (memory : Memory Address LaneData) (eventId : Nat) : Prop :=
  ∀ address, (memory address).origin ≠ some eventId

theorem memory_origin_before_clock (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (time : Nat) (address : Address) (eventId : Nat)
    (origin : ((stateAt c trace vendorInitial time).dataMemory address).origin = some eventId) :
    eventId + dataWriteDelay c < time := by
  let writes := fun k => (actualSample c trace vendorInitial k).dataWrite
  rw [dataMemory_history_contract] at origin
  change (historyCell (initialDataMemory c (trace 0) vendorInitial)
    writes time address).origin = some eventId at origin
  unfold historyCell at origin
  cases found : latestWrite (writesBefore writes time) address with
  | none => simp [found, initialDataMemory] at origin
  | some event =>
      have identityEq : event.eventId = eventId := by
        have same : some event.eventId = some eventId := by simpa [found] using origin
        exact Option.some.inj same
      have member := (latestWrite_some_mem (writesBefore writes time) address event found).1
      rcases writesBefore_member writes time event member with ⟨writeTime, earlier, emitted⟩
      have written := written_input_identity c trace vendorInitial writeTime event emitted
      omega

theorem fresh_write_preserves_unique (memory : Memory Address LaneData)
    (unique : UniqueOrigins memory) (event : Write Address LaneData)
    (fresh : OriginAbsent memory event.eventId) : UniqueOrigins (memoryStep memory event) := by
  intro first second eventId firstOrigin secondOrigin
  by_cases firstWritten : first = event.address
  · have identityEq : event.eventId = eventId := by
      have same : some event.eventId = some eventId := by
        simpa [memoryStep, firstWritten, writtenCell] using firstOrigin
      exact Option.some.inj same
    subst eventId
    by_cases secondWritten : second = event.address
    · exact firstWritten.trans secondWritten.symm
    · have oldOrigin : (memory second).origin = some event.eventId := by
        simpa [memoryStep, secondWritten] using secondOrigin
      exact False.elim (fresh second oldOrigin)
  · by_cases secondWritten : second = event.address
    · have identityEq : event.eventId = eventId := by
        have same : some event.eventId = some eventId := by
          simpa [memoryStep, secondWritten, writtenCell] using secondOrigin
        exact Option.some.inj same
      subst eventId
      have oldOrigin : (memory first).origin = some event.eventId := by
        simpa [memoryStep, firstWritten] using firstOrigin
      exact False.elim (fresh first oldOrigin)
    · apply unique first second eventId
      · simpa [memoryStep, firstWritten] using firstOrigin
      · simpa [memoryStep, secondWritten] using secondOrigin

theorem state_memory_origins_unique (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (time : Nat) :
    UniqueOrigins (stateAt c trace vendorInitial time).dataMemory := by
  induction time with
  | zero =>
      intro first second eventId origin
      simp [stateAt, initialState, initialDataMemory] at origin
  | succ time ih =>
      change UniqueOrigins (memoryTick (stateAt c trace vendorInitial time).dataMemory
        (actualSample c trace vendorInitial time).dataWrite)
      cases emitted : (actualSample c trace vendorInitial time).dataWrite with
      | none => simpa [emitted, memoryTick] using ih
      | some event =>
          apply fresh_write_preserves_unique _ ih event
          intro address oldOrigin
          have earlier := memory_origin_before_clock c trace vendorInitial time address
            event.eventId oldOrigin
          have written := written_input_identity c trace vendorInitial time event emitted
          omega

theorem replacement_removes_origin (memory : Memory Address LaneData)
    (unique : UniqueOrigins memory) (event : Write Address LaneData) (eventId : Nat)
    (oldOrigin : (memory event.address).origin = some eventId)
    (different : event.eventId ≠ eventId) : OriginAbsent (memoryStep memory event) eventId := by
  intro address origin
  by_cases written : address = event.address
  · have same : some event.eventId = some eventId := by
      simpa [memoryStep, written, writtenCell] using origin
    exact different (Option.some.inj same)
  · have oldAddress : (memory address).origin = some eventId := by
      simpa [memoryStep, written] using origin
    exact written (unique address event.address eventId oldAddress oldOrigin)

theorem different_write_preserves_absence (memory : Memory Address LaneData)
    (eventId : Nat) (absent : OriginAbsent memory eventId) (event : Write Address LaneData)
    (different : event.eventId ≠ eventId) : OriginAbsent (memoryStep memory event) eventId := by
  intro address origin
  by_cases written : address = event.address
  · have same : some event.eventId = some eventId := by
      simpa [memoryStep, written, writtenCell] using origin
    exact different (Option.some.inj same)
  · apply absent address
    simpa [memoryStep, written] using origin

theorem origin_absent_forever (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (start eventId : Nat)
    (old : eventId + dataWriteDelay c < start)
    (absent : OriginAbsent (stateAt c trace vendorInitial (start + 1)).dataMemory eventId)
    (later : Nat) :
    OriginAbsent (stateAt c trace vendorInitial (start + 1 + later)).dataMemory eventId := by
  induction later with
  | zero => exact absent
  | succ later ih =>
      have clockEq : start + 1 + (later + 1) = (start + 1 + later) + 1 := by omega
      rw [clockEq]
      change OriginAbsent
        (memoryTick (stateAt c trace vendorInitial (start + 1 + later)).dataMemory
          (actualSample c trace vendorInitial (start + 1 + later)).dataWrite) eventId
      cases emitted : (actualSample c trace vendorInitial (start + 1 + later)).dataWrite with
      | none => simpa [emitted, memoryTick] using ih
      | some event =>
          apply different_write_preserves_absence _ eventId ih event
          have written := written_input_identity c trace vendorInitial
            (start + 1 + later) event emitted
          intro same
          omega

theorem nondouble_physical_addresses_same (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (mode : c.mode ≠ .doubleBuffer) (time : Nat) :
    physicalReadAddress c (actualSample c trace vendorInitial time).physical =
      physicalWriteAddress c (actualSample c trace vendorInitial time).physical := by
  have contract := circuit_refines_source c trace vendorInitial
  have requested : ∀ clock,
      ((executionWires c trace vendorInitial).request clock).readAddress =
        ((executionWires c trace vendorInitial).request clock).writeAddress := by
    intro clock
    simpa [mode_beq_eq_decide, mode] using (contract.requestedWrite_eq clock).symm
  change physicalReadAddress c ((executionWires c trace vendorInitial).physical time) =
    physicalWriteAddress c ((executionWires c trace vendorInitial).physical time)
  rw [contract.physical_eq]
  have notDouble : (c.mode == .doubleBuffer) = false := by
    simp [mode_beq_eq_decide, mode]
  simp only [notDouble, Bool.false_eq_true, ite_false, Nat.add_zero]
  unfold clockDelay
  split
  · simp [physicalReadAddress, physicalWriteAddress, emptyRequest, notDouble]
  · simp only [physicalReadAddress, physicalWriteAddress, notDouble,
      Bool.false_eq_true, ite_false]
    rw [requested]

theorem nondouble_output_delay (c : Resolved) (mode : c.mode ≠ .doubleBuffer) :
    outputDelay c = dataWriteDelay c + c.readLatency := by
  simp [outputDelay, postDelay, dataWriteDelay, memoryInputStage, doubleInputStage,
    doubleExtra, mode_beq_eq_decide, mode, Nat.add_assoc]

/-- A valid single-buffer output reads a cell that is overwritten at that same
physical clock. All alignment facts follow from the exact input-enable delays. -/
theorem nondouble_valid_read_write (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (mode : c.mode ≠ .doubleBuffer) (time eventId : Nat)
    (valid : (circuitAt c trace vendorInitial time).valid = true)
    (origin : (circuitAt c trace vendorInitial time).origin = some eventId) :
    ∃ readClock event,
      readClock + c.readLatency = time ∧
      (actualSample c trace vendorInitial readClock).dataWrite = some event ∧
      ((stateAt c trace vendorInitial readClock).dataMemory event.address).origin = some eventId := by
  have contract := circuit_refines_source c trace vendorInitial
  have inputValid : clockDelay false (dataWriteDelay c + c.readLatency)
      (fun k => (trace k).en) time = true := by
    have exactValid := (public_valid_exact c trace vendorInitial time).symm.trans valid
    simpa only [nondouble_output_delay c mode] using exactValid
  have afterFill : ¬time < dataWriteDelay c + c.readLatency := by
    intro early
    simp [clockDelay, early] at inputValid
  let readClock := time - c.readLatency
  have readClockEq : readClock + c.readLatency = time := by
    dsimp only [readClock]
    omega
  have writeAvailable : ¬readClock < dataWriteDelay c := by
    dsimp only [readClock]
    omega
  have afterRead : ¬time < c.readLatency := by omega
  have inputClock : readClock - dataWriteDelay c =
      time - (dataWriteDelay c + c.readLatency) := by
    dsimp only [readClock]
    omega
  have inputEnabled : (trace (readClock - dataWriteDelay c)).en = true := by
    simp only [clockDelay, afterFill, ite_false] at inputValid
    simpa only [inputClock] using inputValid
  have physicalEnabled : (actualSample c trace vendorInitial readClock).physical.enabled = true := by
    rw [physical_enable_exact]
    simp [clockDelay, writeAvailable, inputEnabled]
  have delayedOrigin :
      (clockDelay (⟨zeroData c (trace 0), none⟩ : Cell LaneData) c.readLatency
        (fun k => (actualSample c trace vendorInitial k).rawData) time).origin = some eventId := by
    have exactOrigin := (contract.outputOrigin_eq time).symm.trans origin
    simpa [sourceOutputCell, executionWires, mode_beq_eq_decide, mode] using exactOrigin
  have rawOrigin : (actualSample c trace vendorInitial readClock).rawData.origin = some eventId := by
    simpa [clockDelay, afterRead, readClock] using delayedOrigin
  let event : Write Address LaneData :=
    ⟨physicalWriteAddress c (actualSample c trace vendorInitial readClock).physical,
      (actualSample c trace vendorInitial readClock).physical.data,
      readClock - dataWriteDelay c⟩
  refine ⟨readClock, event, readClockEq, ?_, ?_⟩
  · change dataWriteAt c readClock (actualSample c trace vendorInitial readClock).physical = _
    simp [dataWriteAt, physicalEnabled, event]
  · change ((stateAt c trace vendorInitial readClock).dataMemory
      (physicalWriteAddress c (actualSample c trace vendorInitial readClock).physical)).origin = _
    rw [← nondouble_physical_addresses_same c trace vendorInitial mode readClock]
    exact rawOrigin

theorem nondouble_later_valid_cannot_repeat (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (mode : c.mode ≠ .doubleBuffer)
    (first second eventId : Nat) (ordered : first < second)
    (firstValid : (circuitAt c trace vendorInitial first).valid = true)
    (secondValid : (circuitAt c trace vendorInitial second).valid = true)
    (firstOrigin : (circuitAt c trace vendorInitial first).origin = some eventId)
    (secondOrigin : (circuitAt c trace vendorInitial second).origin = some eventId) : False := by
  rcases nondouble_valid_read_write c trace vendorInitial mode first eventId firstValid firstOrigin with
    ⟨firstRead, firstWrite, firstClock, firstEmitted, firstCell⟩
  rcases nondouble_valid_read_write c trace vendorInitial mode second eventId secondValid secondOrigin with
    ⟨secondRead, secondWrite, secondClock, secondEmitted, secondCell⟩
  have readsOrdered : firstRead < secondRead := by omega
  have old := memory_origin_before_clock c trace vendorInitial firstRead firstWrite.address
    eventId firstCell
  have written := written_input_identity c trace vendorInitial firstRead firstWrite firstEmitted
  have different : firstWrite.eventId ≠ eventId := by omega
  have removed : OriginAbsent (stateAt c trace vendorInitial (firstRead + 1)).dataMemory eventId := by
    change OriginAbsent (memoryTick (stateAt c trace vendorInitial firstRead).dataMemory
      (actualSample c trace vendorInitial firstRead).dataWrite) eventId
    rw [firstEmitted]
    exact replacement_removes_origin _ (state_memory_origins_unique c trace vendorInitial firstRead)
      firstWrite eventId firstCell different
  have stillAbsent := origin_absent_forever c trace vendorInitial firstRead eventId old removed
    (secondRead - (firstRead + 1))
  have laterClock : firstRead + 1 + (secondRead - (firstRead + 1)) = secondRead := by omega
  rw [laterClock] at stillAbsent
  exact stillAbsent secondWrite.address secondCell

/-- No two valid single-buffer core outputs can name the same input event, for
arbitrary enable, stall and resynchronization histories. The separately shifted
fractional public interface is outside this theorem's `circuitAt` claim. -/
theorem nondouble_valid_origins_unique (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (mode : c.mode ≠ .doubleBuffer)
    (first second eventId : Nat)
    (firstValid : (circuitAt c trace vendorInitial first).valid = true)
    (secondValid : (circuitAt c trace vendorInitial second).valid = true)
    (firstOrigin : (circuitAt c trace vendorInitial first).origin = some eventId)
    (secondOrigin : (circuitAt c trace vendorInitial second).origin = some eventId) : first = second := by
  by_cases same : first = second
  · exact same
  · apply False.elim
    have order : first < second ∨ second < first := by omega
    rcases order with forward | backward
    · exact nondouble_later_valid_cannot_repeat c trace vendorInitial mode first second eventId
        forward firstValid secondValid firstOrigin secondOrigin
    · exact nondouble_later_valid_cannot_repeat c trace vendorInitial mode second first eventId
        backward secondValid firstValid secondOrigin firstOrigin

end Casper.ReorderFamily
