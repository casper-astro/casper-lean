import CasperLean.Blocks.ReorderFamilyContract
import CasperLean.Blocks.ReorderFamilyFrames

/-!
Actual double-buffer service under continuous enable and no synchronization.

These parameterized theorems cover every positive frame length, in-range map,
input delay and RAM read latency for the source's double-buffer drawing. The
fixed input and output registers remain, so public output latency is
inputDelay+readLatency+2 clocks. Completed frames are delivered while the next
frame is written. The write schedule is derived from the actual counter and
pipeline equations, rather than assumed as a premise.
-/

namespace Casper.ReorderFamily

structure DoubleServiceStages (c : Resolved) : Prop where
  mode : c.mode = .doubleBuffer
  fan : c.writeFanLatency = 0

def doubleServiceTrace (payload : Nat → LaneData) (time : Nat) : Input :=
  ⟨false, true, payload time⟩

def doubleServiceAddress (c : Resolved) (time : Nat) : Address :=
  let counter := time % (2 * frameLength c)
  ((counter / frameLength c) % 2 == 1, counter % frameLength c)

def doubleServiceReadAddress (c : Resolved) (time : Nat) : Address :=
  (!(doubleServiceAddress c time).1,
    mapAt c (doubleServiceAddress c time).2 % frameLength c)

def doubleServiceRequest (c : Resolved) (counter : Nat) (payload : LaneData) : Request :=
  { readAddress := mapAt c (counter % frameLength c),
    writeAddress := counter % frameLength c,
    writeBank := (counter / frameLength c) % 2 == 1,
    enabled := true, data := encodeLanes c payload }

def doubleServiceEvent (c : Resolved) (payload : Nat → LaneData)
    (time : Nat) : Write Address LaneData :=
  ⟨doubleServiceAddress c time, encodeLanes c (payload time), time⟩

def doubleServiceEvents (c : Resolved) (payload : Nat → LaneData)
    (count : Nat) : List (Write Address LaneData) :=
  (List.range count).map (doubleServiceEvent c payload)

theorem double_service_counter (c : Resolved) (stages : DoubleServiceStages c)
    (payload : Nat → LaneData) (vendorInitial : Nat → LaneData) (time : Nat) :
    (stateAt c (doubleServiceTrace payload) vendorInitial time).q =
      time % (2 * frameLength c) := by
  induction time with
  | zero => simp [stateAt, initialState]
  | succ time ih =>
      change nextCounter c (doubleServiceTrace payload time)
        (stateAt c (doubleServiceTrace payload) vendorInitial time) = _
      simp [nextCounter, addressSync, counterModulus, doubleServiceTrace, stages.mode, mode_beq_eq_decide, ih,
        Nat.mod_add_mod]

theorem request_fields_equal (left right : Request)
    (readAddress : left.readAddress = right.readAddress)
    (writeAddress : left.writeAddress = right.writeAddress)
    (writeBank : left.writeBank = right.writeBank)
    (enabled : left.enabled = right.enabled) (data : left.data = right.data) : left = right := by
  cases left
  cases right
  cases readAddress
  cases writeAddress
  cases writeBank
  cases enabled
  cases data
  rfl

theorem double_service_request (c : Resolved) (stages : DoubleServiceStages c)
    (payload : Nat → LaneData) (vendorInitial : Nat → LaneData) (time : Nat) :
    (actualSample c (doubleServiceTrace payload) vendorInitial (inputDelay c + time)).request =
      doubleServiceRequest c
        (stateAt c (doubleServiceTrace payload) vendorInitial time).q (payload time) := by
  have contract := circuit_refines_source c (doubleServiceTrace payload) vendorInitial
  have afterFill : ¬inputDelay c + time < inputDelay c := by omega
  have sourceTime : inputDelay c + time - inputDelay c = time := by omega
  apply request_fields_equal
  · have field := contract.requestedRead_eq (inputDelay c + time)
    simp only [sourceReadAddress, stages.mode] at field
    simp only [clockDelay, afterFill, ite_false, sourceTime] at field
    exact field
  · have field := contract.requestedWrite_eq (inputDelay c + time)
    simp [stages.mode, mode_beq_eq_decide] at field
    simp only [clockDelay, afterFill, ite_false, sourceTime] at field
    exact field
  · have field := contract.requestedBank_eq (inputDelay c + time)
    simp [stages.mode, mode_beq_eq_decide] at field
    simp only [clockDelay, afterFill, ite_false, sourceTime] at field
    exact field
  · have field := contract.requestedEnable_eq (inputDelay c + time)
    simp only [clockDelay, afterFill, ite_false, sourceTime] at field
    exact field
  · have field := contract.requestedData_eq (inputDelay c + time)
    simp only [clockDelay, afterFill, ite_false, sourceTime] at field
    exact field

theorem double_service_physical_zero (c : Resolved) (stages : DoubleServiceStages c)
    (payload : Nat → LaneData) (vendorInitial : Nat → LaneData) :
    (actualSample c (doubleServiceTrace payload) vendorInitial 0).physical =
      emptyRequest (zeroData c (doubleServiceTrace payload 0)) := by
  have contract := circuit_refines_source c (doubleServiceTrace payload) vendorInitial
  simpa [executionWires, stages.mode, mode_beq_eq_decide, stages.fan, clockDelay]
    using contract.physical_eq 0

theorem double_service_physical_succ (c : Resolved) (stages : DoubleServiceStages c)
    (payload : Nat → LaneData) (vendorInitial : Nat → LaneData) (time : Nat) :
    (actualSample c (doubleServiceTrace payload) vendorInitial (inputDelay c + time + 1)).physical =
      doubleServiceRequest c (time % (2 * frameLength c)) (payload time) := by
  have contract := circuit_refines_source c (doubleServiceTrace payload) vendorInitial
  have physical :
      (actualSample c (doubleServiceTrace payload) vendorInitial (inputDelay c + time + 1)).physical =
      clockDelay (emptyRequest (zeroData c (doubleServiceTrace payload 0))) 1
        (fun k => (actualSample c (doubleServiceTrace payload) vendorInitial k).request)
        (inputDelay c + time + 1) := by
    simpa [executionWires, stages.mode, mode_beq_eq_decide, stages.fan]
      using contract.physical_eq (inputDelay c + time + 1)
  have afterFill : ¬inputDelay c + time + 1 < 1 := by omega
  have previous : inputDelay c + time + 1 - 1 = inputDelay c + time := by omega
  simp only [clockDelay, afterFill, ite_false, previous] at physical
  rw [double_service_request c stages, double_service_counter c stages] at physical
  exact physical

theorem double_service_write_zero (c : Resolved) (stages : DoubleServiceStages c)
    (payload : Nat → LaneData) (vendorInitial : Nat → LaneData) :
    (actualSample c (doubleServiceTrace payload) vendorInitial 0).dataWrite = none := by
  change dataWriteAt c 0
    (actualSample c (doubleServiceTrace payload) vendorInitial 0).physical = _
  rw [double_service_physical_zero c stages]
  rfl

theorem double_service_write_succ (c : Resolved) (stages : DoubleServiceStages c)
    (payload : Nat → LaneData) (vendorInitial : Nat → LaneData) (time : Nat) :
    (actualSample c (doubleServiceTrace payload) vendorInitial (inputDelay c + time + 1)).dataWrite =
      some (doubleServiceEvent c payload time) := by
  change dataWriteAt c (inputDelay c + time + 1)
    (actualSample c (doubleServiceTrace payload) vendorInitial (inputDelay c + time + 1)).physical = _
  rw [double_service_physical_succ c stages]
  have sourceTime : inputDelay c + time + 1 - (inputDelay c + 1) = time := by omega
  simp [dataWriteAt, physicalWriteAddress, doubleServiceRequest, doubleServiceEvent,
    doubleServiceAddress, dataWriteDelay, memoryInputStage, doubleInputStage,
    stages.mode, mode_beq_eq_decide, stages.fan, sourceTime]

theorem double_service_read_succ (c : Resolved) (stages : DoubleServiceStages c)
    (payload : Nat → LaneData) (vendorInitial : Nat → LaneData) (time : Nat) :
    (actualSample c (doubleServiceTrace payload) vendorInitial (inputDelay c + time + 1)).rawData =
      (stateAt c (doubleServiceTrace payload) vendorInitial (inputDelay c + time + 1)).dataMemory
        (doubleServiceReadAddress c time) := by
  change (stateAt c (doubleServiceTrace payload) vendorInitial (inputDelay c + time + 1)).dataMemory
    (physicalReadAddress c
      (actualSample c (doubleServiceTrace payload) vendorInitial (inputDelay c + time + 1)).physical) = _
  rw [double_service_physical_succ c stages]
  simp [physicalReadAddress, doubleServiceRequest, doubleServiceReadAddress,
    doubleServiceAddress, stages.mode, mode_beq_eq_decide]

theorem double_service_events_succ (c : Resolved) (payload : Nat → LaneData)
    (count : Nat) :
    doubleServiceEvents c payload (count + 1) =
      doubleServiceEvents c payload count ++ [doubleServiceEvent c payload count] := by
  simp [doubleServiceEvents, List.range_succ]

theorem double_service_write_delay (c : Resolved) (stages : DoubleServiceStages c) :
    dataWriteDelay c = inputDelay c + 1 := by
  simp [dataWriteDelay, memoryInputStage, doubleInputStage, stages.mode,
    mode_beq_eq_decide, stages.fan]

theorem double_service_initial_memory (c : Resolved) (stages : DoubleServiceStages c)
    (payload : Nat → LaneData) (vendorInitial : Nat → LaneData)
    (time : Nat) (bound : time ≤ inputDelay c + 1) :
    (stateAt c (doubleServiceTrace payload) vendorInitial time).dataMemory =
      initialDataMemory c (doubleServiceTrace payload 0) vendorInitial := by
  induction time with
  | zero => rfl
  | succ time ih =>
      change memoryTick (stateAt c (doubleServiceTrace payload) vendorInitial time).dataMemory
        (actualSample c (doubleServiceTrace payload) vendorInitial time).dataWrite = _
      have early : time < dataWriteDelay c := by
        rw [double_service_write_delay c stages]
        omega
      rw [no_startup_write c (doubleServiceTrace payload) vendorInitial time early]
      exact ih (by omega)

/-- The chronological event list is proved from the actual physical writes. -/
theorem double_service_memory (c : Resolved) (stages : DoubleServiceStages c)
    (payload : Nat → LaneData) (vendorInitial : Nat → LaneData) (count : Nat) :
    (stateAt c (doubleServiceTrace payload) vendorInitial (inputDelay c + count + 1)).dataMemory =
      memoryRun (initialDataMemory c (doubleServiceTrace payload 0) vendorInitial)
        (doubleServiceEvents c payload count) := by
  induction count with
  | zero =>
      exact double_service_initial_memory c stages payload vendorInitial
        (inputDelay c + 1) (Nat.le_refl _)
  | succ count ih =>
      change memoryTick
        (stateAt c (doubleServiceTrace payload) vendorInitial (inputDelay c + count + 1)).dataMemory
        (actualSample c (doubleServiceTrace payload) vendorInitial (inputDelay c + count + 1)).dataWrite = _
      rw [double_service_write_succ c stages, ih, double_service_events_succ,
        memory_run_append]
      rfl

theorem double_service_address_first (c : Resolved) (time : Nat)
    (bound : time < frameLength c) : doubleServiceAddress c time = (false, time) := by
  have counterBound : time < 2 * frameLength c := by omega
  simp [doubleServiceAddress, Nat.mod_eq_of_lt counterBound,
    Nat.mod_eq_of_lt bound, Nat.div_eq_of_lt bound]

theorem double_service_address_second (c : Resolved) (index : Nat)
    (bound : index < frameLength c) :
    doubleServiceAddress c (frameLength c + index) = (true, index) := by
  have counterBound : frameLength c + index < 2 * frameLength c := by omega
  have remainder : (frameLength c + index) % frameLength c = index := by
    rw [Nat.add_mod, Nat.mod_self, Nat.mod_eq_of_lt bound]
    simp [Nat.mod_eq_of_lt bound]
  have quotient : (frameLength c + index) / frameLength c = 1 := by
    apply Nat.div_eq_of_lt_le <;> omega
  simp [doubleServiceAddress, Nat.mod_eq_of_lt counterBound, remainder, quotient]

theorem double_service_read_second (c : Resolved) (index : Nat)
    (bound : index < frameLength c) (mapped : mapAt c index < frameLength c) :
    doubleServiceReadAddress c (frameLength c + index) = (false, mapAt c index) := by
  rw [doubleServiceReadAddress, double_service_address_second c index bound]
  simp [Nat.mod_eq_of_lt mapped]

theorem double_service_events_first (c : Resolved) (payload : Nat → LaneData)
    (count : Nat) (bound : count ≤ frameLength c) :
    doubleServiceEvents c payload count =
      bankWrites false count 0 (fun index => encodeLanes c (payload index)) := by
  induction count with
  | zero => rfl
  | succ count ih =>
      have earlier : count ≤ frameLength c := by omega
      have present : count < frameLength c := by omega
      rw [double_service_events_succ, bankWrites_succ, ih earlier]
      simp [doubleServiceEvent, double_service_address_first c count present]

theorem double_service_events_second (c : Resolved) (payload : Nat → LaneData)
    (count : Nat) (bound : count ≤ frameLength c) :
    doubleServiceEvents c payload (frameLength c + count) =
      doubleServiceEvents c payload (frameLength c) ++
        bankWrites true count (frameLength c)
          (fun index => encodeLanes c (payload (frameLength c + index))) := by
  induction count with
  | zero => simp [bankWrites]
  | succ count ih =>
      have earlier : count ≤ frameLength c := by omega
      have present : count < frameLength c := by omega
      have next : frameLength c + (count + 1) = (frameLength c + count) + 1 := by omega
      rw [next, double_service_events_succ, ih earlier, bankWrites_succ, List.append_assoc]
      simp [doubleServiceEvent, double_service_address_second c count present]

theorem double_service_previous_bank (c : Resolved) (stages : DoubleServiceStages c)
    (payload : Nat → LaneData) (vendorInitial : Nat → LaneData)
    (slot : Nat) (slotBound : slot < frameLength c)
    (address : Nat) (addressBound : address < frameLength c) :
    (stateAt c (doubleServiceTrace payload) vendorInitial
      (inputDelay c + (frameLength c + slot) + 1)).dataMemory (false, address) =
        (⟨encodeLanes c (payload address), some address⟩ : Cell LaneData) := by
  rw [double_service_memory c stages,
    double_service_events_second c payload slot (by omega),
    double_service_events_first c payload (frameLength c) (Nat.le_refl _),
    memory_run_append]
  rw [bank_fill_other _ true false (by decide)]
  simpa using bank_fill_lookup
    (initialDataMemory c (doubleServiceTrace payload 0) vendorInitial)
    false (frameLength c) 0 (fun index => encodeLanes c (payload index)) address addressBound

/-- Exact first completed-frame gather in the actual circuit. -/
theorem double_service_first_cell (c : Resolved) (stages : DoubleServiceStages c)
    (payload : Nat → LaneData) (vendorInitial : Nat → LaneData)
    (slot : Nat) (slotBound : slot < frameLength c)
    (mapped : mapAt c slot < frameLength c) :
    sourceOutputCell c (doubleServiceTrace payload)
      (executionWires c (doubleServiceTrace payload) vendorInitial)
      (inputDelay c + (frameLength c + slot) + c.readLatency + 2) =
        (⟨encodeLanes c (payload (mapAt c slot)), some (mapAt c slot)⟩ : Cell LaneData) := by
  have delay : c.readLatency + (if c.mode == .doubleBuffer then 1 else 0) =
      c.readLatency + 1 := by
    simp [stages.mode, mode_beq_eq_decide]
  unfold sourceOutputCell
  rw [delay]
  have afterFill : ¬inputDelay c + (frameLength c + slot) + c.readLatency + 2 < c.readLatency + 1 := by omega
  have readTime : inputDelay c + (frameLength c + slot) + c.readLatency + 2 - (c.readLatency + 1) =
      inputDelay c + (frameLength c + slot) + 1 := by omega
  simp only [clockDelay, afterFill, ite_false, readTime]
  change (actualSample c (doubleServiceTrace payload) vendorInitial
    (inputDelay c + (frameLength c + slot) + 1)).rawData = _
  rw [double_service_read_succ c stages,
    double_service_read_second c slot slotBound mapped]
  exact double_service_previous_bank c stages payload vendorInitial slot slotBound
    (mapAt c slot) mapped

theorem double_service_output_delay (c : Resolved) (stages : DoubleServiceStages c) :
    outputDelay c = inputDelay c + c.readLatency + 2 := by
  simp [outputDelay, postDelay, doubleExtra, stages.fan,
    stages.mode, mode_beq_eq_decide, Nat.add_assoc]

/-- The public output is derived from input service, for arbitrary frame size,
map slot, payload and initial RAM. No internal-history premise appears. -/
theorem double_service_first_frame (c : Resolved) (stages : DoubleServiceStages c)
    (payload : Nat → LaneData) (vendorInitial : Nat → LaneData)
    (slot : Nat) (slotBound : slot < frameLength c)
    (mapped : mapAt c slot < frameLength c) :
    (circuitAt c (doubleServiceTrace payload) vendorInitial
      (inputDelay c + (frameLength c + slot) + c.readLatency + 2)).origin = some (mapAt c slot) ∧
    (circuitAt c (doubleServiceTrace payload) vendorInitial
      (inputDelay c + (frameLength c + slot) + c.readLatency + 2)).data =
        (List.range c.lanes).map (encodeLanes c (payload (mapAt c slot))) ∧
    (circuitAt c (doubleServiceTrace payload) vendorInitial
      (inputDelay c + (frameLength c + slot) + c.readLatency + 2)).valid = true := by
  have contract := circuit_refines_source c (doubleServiceTrace payload) vendorInitial
  have cell := double_service_first_cell c stages payload vendorInitial slot slotBound mapped
  refine ⟨?_, ?_, ?_⟩
  · have originEq := contract.outputOrigin_eq (inputDelay c + (frameLength c + slot) + c.readLatency + 2)
    change (circuitAt c (doubleServiceTrace payload) vendorInitial
      (inputDelay c + (frameLength c + slot) + c.readLatency + 2)).origin = _ at originEq
    rw [cell] at originEq
    exact originEq
  · have dataEq := contract.outputData_eq (inputDelay c + (frameLength c + slot) + c.readLatency + 2)
    change (circuitAt c (doubleServiceTrace payload) vendorInitial
      (inputDelay c + (frameLength c + slot) + c.readLatency + 2)).data = _ at dataEq
    rw [cell] at dataEq
    exact dataEq
  · rw [public_valid_exact, double_service_output_delay c stages]
    have afterFill : ¬inputDelay c + (frameLength c + slot) + c.readLatency + 2 <
        inputDelay c + c.readLatency + 2 := by omega
    simp [clockDelay, afterFill, doubleServiceTrace]

theorem double_service_no_duplicate (c : Resolved) (stages : DoubleServiceStages c)
    (payload : Nat → LaneData) (vendorInitial : Nat → LaneData)
    (inRange : ∀ index, index < frameLength c → mapAt c index < frameLength c)
    (injective : ∀ first second, first < frameLength c → second < frameLength c →
      mapAt c first = mapAt c second → first = second)
    (first second : Nat) (firstBound : first < frameLength c)
    (secondBound : second < frameLength c)
    (same :
      (circuitAt c (doubleServiceTrace payload) vendorInitial
        (inputDelay c + (frameLength c + first) + c.readLatency + 2)).origin =
      (circuitAt c (doubleServiceTrace payload) vendorInitial
        (inputDelay c + (frameLength c + second) + c.readLatency + 2)).origin) : first = second := by
  rw [(double_service_first_frame c stages payload vendorInitial first firstBound
      (inRange first firstBound)).1,
    (double_service_first_frame c stages payload vendorInitial second secondBound
      (inRange second secondBound)).1] at same
  exact injective first second firstBound secondBound (Option.some.inj same)

theorem double_service_no_event_loss (c : Resolved) (stages : DoubleServiceStages c)
    (payload : Nat → LaneData) (vendorInitial : Nat → LaneData)
    (surjective : ∀ address, address < frameLength c →
      ∃ slot, slot < frameLength c ∧ mapAt c slot = address)
    (address : Nat) (addressBound : address < frameLength c) :
    ∃ outputTime,
      (circuitAt c (doubleServiceTrace payload) vendorInitial outputTime).origin = some address ∧
      (circuitAt c (doubleServiceTrace payload) vendorInitial outputTime).data =
        (List.range c.lanes).map (encodeLanes c (payload address)) := by
  rcases surjective address addressBound with ⟨slot, slotBound, mapped⟩
  have inRange : mapAt c slot < frameLength c := by simpa [mapped] using addressBound
  have delivered := double_service_first_frame c stages payload vendorInitial slot slotBound inRange
  refine ⟨inputDelay c + (frameLength c + slot) + c.readLatency + 2, ?_, ?_⟩
  · simpa [mapped] using delivered.1
  · simpa [mapped] using delivered.2.1

def doubleServiceBank (frame : Nat) : Bool := frame % 2 == 1

theorem double_service_bank_succ (frame : Nat) :
    doubleServiceBank (frame + 1) = !doubleServiceBank frame := by
  have bound : frame % 2 < 2 := Nat.mod_lt frame (by decide)
  have parity : frame % 2 = 0 ∨ frame % 2 = 1 := by omega
  rcases parity with even | odd
  · simp [doubleServiceBank, Nat.add_mod, even]
  · simp [doubleServiceBank, Nat.add_mod, odd]

theorem double_service_address_frame (c : Resolved) (frame index : Nat)
    (bound : index < frameLength c) :
    doubleServiceAddress c (frame * frameLength c + index) =
      (doubleServiceBank frame, index) := by
  have remainder :
      (frame * frameLength c + index) % (2 * frameLength c) =
        ((frame % 2) * frameLength c + index) % (2 * frameLength c) := by
    calc
      (frame * frameLength c + index) % (2 * frameLength c) =
          ((frame * frameLength c) % (2 * frameLength c) + index) %
            (2 * frameLength c) :=
        (Nat.mod_add_mod (frame * frameLength c) (2 * frameLength c) index).symm
      _ = ((frame % 2) * frameLength c + index) % (2 * frameLength c) := by
        rw [Nat.mul_mod_mul_right]
  have reduced : doubleServiceAddress c (frame * frameLength c + index) =
      doubleServiceAddress c ((frame % 2) * frameLength c + index) := by
    unfold doubleServiceAddress
    rw [remainder]
  rw [reduced]
  have parityBound : frame % 2 < 2 := Nat.mod_lt frame (by decide)
  have parity : frame % 2 = 0 ∨ frame % 2 = 1 := by omega
  rcases parity with even | odd
  · simpa [doubleServiceBank, even] using double_service_address_first c index bound
  · simpa [doubleServiceBank, odd] using double_service_address_second c index bound

/-- Every complete or partial frame in the actual write history occupies its
counter-selected bank. Earlier memory contents remain arbitrary. -/
theorem double_service_events_frame (c : Resolved) (payload : Nat → LaneData)
    (frame count : Nat) (bound : count ≤ frameLength c) :
    doubleServiceEvents c payload (frame * frameLength c + count) =
      doubleServiceEvents c payload (frame * frameLength c) ++
        bankWrites (doubleServiceBank frame) count (frame * frameLength c)
          (fun index => encodeLanes c (payload (frame * frameLength c + index))) := by
  induction count with
  | zero => simp [bankWrites]
  | succ count ih =>
      have earlier : count ≤ frameLength c := by omega
      have present : count < frameLength c := by omega
      have next : frame * frameLength c + (count + 1) =
          (frame * frameLength c + count) + 1 := by omega
      rw [next, double_service_events_succ, ih earlier, bankWrites_succ, List.append_assoc]
      simp [doubleServiceEvent, double_service_address_frame c frame count present]

theorem double_service_read_frame (c : Resolved) (frame slot : Nat)
    (bound : slot < frameLength c) (mapped : mapAt c slot < frameLength c) :
    doubleServiceReadAddress c ((frame + 1) * frameLength c + slot) =
      (doubleServiceBank frame, mapAt c slot) := by
  rw [doubleServiceReadAddress, double_service_address_frame c (frame + 1) slot bound,
    double_service_bank_succ]
  simp [Nat.mod_eq_of_lt mapped]

theorem double_service_completed_bank (c : Resolved) (stages : DoubleServiceStages c)
    (payload : Nat → LaneData) (vendorInitial : Nat → LaneData)
    (frame slot : Nat) (slotBound : slot < frameLength c)
    (address : Nat) (addressBound : address < frameLength c) :
    (stateAt c (doubleServiceTrace payload) vendorInitial
      (inputDelay c + ((frame + 1) * frameLength c + slot) + 1)).dataMemory
        (doubleServiceBank frame, address) =
      (⟨encodeLanes c (payload (frame * frameLength c + address)),
        some (frame * frameLength c + address)⟩ : Cell LaneData) := by
  rw [double_service_memory c stages,
    double_service_events_frame c payload (frame + 1) slot (by omega), memory_run_append]
  have different : doubleServiceBank frame ≠ doubleServiceBank (frame + 1) := by
    rw [double_service_bank_succ]
    cases doubleServiceBank frame <;> decide
  rw [bank_fill_other _ (doubleServiceBank (frame + 1)) (doubleServiceBank frame) different]
  have nextFrame : (frame + 1) * frameLength c = frame * frameLength c + frameLength c := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [nextFrame, double_service_events_frame c payload frame (frameLength c) (Nat.le_refl _),
    memory_run_append]
  exact bank_fill_lookup _ (doubleServiceBank frame) (frameLength c)
    (frame * frameLength c)
    (fun index => encodeLanes c (payload (frame * frameLength c + index))) address addressBound

/-- Exact all-frame gather, with arbitrary RAM read latency. -/
theorem double_service_frame_cell (c : Resolved) (stages : DoubleServiceStages c)
    (payload : Nat → LaneData) (vendorInitial : Nat → LaneData)
    (frame slot : Nat) (slotBound : slot < frameLength c)
    (mapped : mapAt c slot < frameLength c) :
    sourceOutputCell c (doubleServiceTrace payload)
      (executionWires c (doubleServiceTrace payload) vendorInitial)
      (inputDelay c + ((frame + 1) * frameLength c + slot) + c.readLatency + 2) =
      (⟨encodeLanes c (payload (frame * frameLength c + mapAt c slot)),
        some (frame * frameLength c + mapAt c slot)⟩ : Cell LaneData) := by
  have delay : c.readLatency + (if c.mode == .doubleBuffer then 1 else 0) =
      c.readLatency + 1 := by simp [stages.mode, mode_beq_eq_decide]
  unfold sourceOutputCell
  rw [delay]
  have afterFill : ¬inputDelay c + ((frame + 1) * frameLength c + slot) + c.readLatency + 2 <
      c.readLatency + 1 := by omega
  have readTime : inputDelay c + ((frame + 1) * frameLength c + slot) + c.readLatency + 2 -
      (c.readLatency + 1) = inputDelay c + ((frame + 1) * frameLength c + slot) + 1 := by omega
  simp only [clockDelay, afterFill, ite_false, readTime]
  change (actualSample c (doubleServiceTrace payload) vendorInitial
    (inputDelay c + ((frame + 1) * frameLength c + slot) + 1)).rawData = _
  rw [double_service_read_succ c stages, double_service_read_frame c frame slot slotBound mapped]
  exact double_service_completed_bank c stages payload vendorInitial frame slot slotBound
    (mapAt c slot) mapped

theorem double_service_every_frame (c : Resolved) (stages : DoubleServiceStages c)
    (payload : Nat → LaneData) (vendorInitial : Nat → LaneData)
    (frame slot : Nat) (slotBound : slot < frameLength c)
    (mapped : mapAt c slot < frameLength c) :
    (circuitAt c (doubleServiceTrace payload) vendorInitial
      (inputDelay c + ((frame + 1) * frameLength c + slot) + c.readLatency + 2)).origin =
        some (frame * frameLength c + mapAt c slot) ∧
    (circuitAt c (doubleServiceTrace payload) vendorInitial
      (inputDelay c + ((frame + 1) * frameLength c + slot) + c.readLatency + 2)).data =
        (List.range c.lanes).map
          (encodeLanes c (payload (frame * frameLength c + mapAt c slot))) ∧
    (circuitAt c (doubleServiceTrace payload) vendorInitial
      (inputDelay c + ((frame + 1) * frameLength c + slot) + c.readLatency + 2)).valid = true := by
  have contract := circuit_refines_source c (doubleServiceTrace payload) vendorInitial
  have cell := double_service_frame_cell c stages payload vendorInitial frame slot slotBound mapped
  refine ⟨?_, ?_, ?_⟩
  · have originEq := contract.outputOrigin_eq
      (inputDelay c + ((frame + 1) * frameLength c + slot) + c.readLatency + 2)
    change (circuitAt c (doubleServiceTrace payload) vendorInitial
      (inputDelay c + ((frame + 1) * frameLength c + slot) + c.readLatency + 2)).origin = _ at originEq
    rw [cell] at originEq
    exact originEq
  · have dataEq := contract.outputData_eq
      (inputDelay c + ((frame + 1) * frameLength c + slot) + c.readLatency + 2)
    change (circuitAt c (doubleServiceTrace payload) vendorInitial
      (inputDelay c + ((frame + 1) * frameLength c + slot) + c.readLatency + 2)).data = _ at dataEq
    rw [cell] at dataEq
    exact dataEq
  · rw [public_valid_exact, double_service_output_delay c stages]
    have afterFill : ¬inputDelay c + ((frame + 1) * frameLength c + slot) + c.readLatency + 2 <
        inputDelay c + c.readLatency + 2 := by omega
    simp [clockDelay, afterFill, doubleServiceTrace]

theorem bounded_list_getD (values : List Nat) (bound : Nat) (positive : 0 < bound)
    (inRange : ∀ value ∈ values, value < bound) (index : Nat) :
    values.getD index 0 < bound := by
  induction values generalizing index with
  | nil => exact positive
  | cons head rest ih =>
      cases index with
      | zero => exact inRange head (by simp)
      | succ index =>
          apply ih
          intro value member
          exact inRange value (List.mem_cons_of_mem head member)

theorem mapAt_bounded_of_resolved (raw : RawConfig) (c : Resolved)
    (resolved : resolve raw = .ready c) (index : Nat) :
    mapAt c index < frameLength c := by
  rcases (resolve_wellFormed raw c resolved).1 with
    ⟨positive, _, _, _, words, rawRange, _⟩
  have lengthEq : frameLength c = c.raw.map.length := by
    simp [frameLength, words]
  have allWords : ∀ value ∈ c.mapWords, value < frameLength c := by
    intro value member
    rw [words] at member
    rcases List.mem_map.mp member with ⟨original, memberRaw, rfl⟩
    have originalRange := (List.all_eq_true.mp rawRange) original memberRaw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at originalRange
    change 0 ≤ original ∧ original < (c.raw.map.length : Int) at originalRange
    rw [lengthEq]
    omega
  exact bounded_list_getD c.mapWords (frameLength c) positive allWords _

/-- The topology premise follows from successful source configuration. -/
theorem double_service_stages_of_resolved (raw : RawConfig) (c : Resolved)
    (resolved : resolve raw = .ready c) (mode : c.mode = .doubleBuffer) :
    DoubleServiceStages c :=
  ⟨mode, resolved_double_fan_zero raw c resolved mode⟩

/-- Every successfully resolved double-buffer configuration has this service
contract. No separate map-range, fanout, lane-count or latency premise remains. -/
theorem resolved_double_service_every_frame (raw : RawConfig) (c : Resolved)
    (resolved : resolve raw = .ready c) (mode : c.mode = .doubleBuffer)
    (payload : Nat → LaneData) (vendorInitial : Nat → LaneData)
    (frame slot : Nat) (slotBound : slot < frameLength c) :
    (circuitAt c (doubleServiceTrace payload) vendorInitial
      (inputDelay c + ((frame + 1) * frameLength c + slot) + c.readLatency + 2)).origin =
        some (frame * frameLength c + mapAt c slot) ∧
    (circuitAt c (doubleServiceTrace payload) vendorInitial
      (inputDelay c + ((frame + 1) * frameLength c + slot) + c.readLatency + 2)).data =
        (List.range c.lanes).map
          (encodeLanes c (payload (frame * frameLength c + mapAt c slot))) ∧
    (circuitAt c (doubleServiceTrace payload) vendorInitial
      (inputDelay c + ((frame + 1) * frameLength c + slot) + c.readLatency + 2)).valid = true :=
  double_service_every_frame c (double_service_stages_of_resolved raw c resolved mode)
    payload vendorInitial frame slot slotBound
    (mapAt_bounded_of_resolved raw c resolved slot)

theorem double_service_every_frame_no_loss (c : Resolved) (stages : DoubleServiceStages c)
    (payload : Nat → LaneData) (vendorInitial : Nat → LaneData)
    (surjective : ∀ address, address < frameLength c →
      ∃ slot, slot < frameLength c ∧ mapAt c slot = address)
    (frame address : Nat) (addressBound : address < frameLength c) :
    ∃ outputTime,
      (circuitAt c (doubleServiceTrace payload) vendorInitial outputTime).origin =
        some (frame * frameLength c + address) ∧
      (circuitAt c (doubleServiceTrace payload) vendorInitial outputTime).data =
        (List.range c.lanes).map
          (encodeLanes c (payload (frame * frameLength c + address))) := by
  rcases surjective address addressBound with ⟨slot, slotBound, mapped⟩
  have inRange : mapAt c slot < frameLength c := by simpa [mapped] using addressBound
  have delivered := double_service_every_frame c stages payload vendorInitial
    frame slot slotBound inRange
  refine ⟨inputDelay c + ((frame + 1) * frameLength c + slot) + c.readLatency + 2, ?_, ?_⟩
  · simpa [mapped] using delivered.1
  · simpa [mapped] using delivered.2.1

theorem double_service_every_frame_no_duplicate (c : Resolved) (stages : DoubleServiceStages c)
    (payload : Nat → LaneData) (vendorInitial : Nat → LaneData)
    (inRange : ∀ index, index < frameLength c → mapAt c index < frameLength c)
    (injective : ∀ first second, first < frameLength c → second < frameLength c →
      mapAt c first = mapAt c second → first = second)
    (frame first second : Nat) (firstBound : first < frameLength c)
    (secondBound : second < frameLength c)
    (same :
      (circuitAt c (doubleServiceTrace payload) vendorInitial
        (inputDelay c + ((frame + 1) * frameLength c + first) + c.readLatency + 2)).origin =
      (circuitAt c (doubleServiceTrace payload) vendorInitial
        (inputDelay c + ((frame + 1) * frameLength c + second) + c.readLatency + 2)).origin) : first = second := by
  rw [(double_service_every_frame c stages payload vendorInitial frame first firstBound
      (inRange first firstBound)).1,
    (double_service_every_frame c stages payload vendorInitial frame second secondBound
      (inRange second secondBound)).1] at same
  exact injective first second firstBound secondBound (Nat.add_left_cancel (Option.some.inj same))

/-- Every continuously enabled input clock is delivered, even when payloads at
different clocks are equal. The map's surjectivity is a configuration property. -/
theorem double_service_every_input_delivered (c : Resolved) (stages : DoubleServiceStages c)
    (payload : Nat → LaneData) (vendorInitial : Nat → LaneData)
    (positive : 0 < frameLength c)
    (surjective : ∀ address, address < frameLength c →
      ∃ slot, slot < frameLength c ∧ mapAt c slot = address)
    (inputTime : Nat) :
    ∃ outputTime,
      (circuitAt c (doubleServiceTrace payload) vendorInitial outputTime).origin = some inputTime ∧
      (circuitAt c (doubleServiceTrace payload) vendorInitial outputTime).data =
        (List.range c.lanes).map (encodeLanes c (payload inputTime)) := by
  have delivered := double_service_every_frame_no_loss c stages payload vendorInitial surjective
    (inputTime / frameLength c) (inputTime % frameLength c) (Nat.mod_lt inputTime positive)
  have eventIdentity : inputTime / frameLength c * frameLength c + inputTime % frameLength c =
      inputTime := Nat.div_add_mod' inputTime (frameLength c)
  simpa only [eventIdentity] using delivered

/-- Equal output origins force both the same input frame and the same slot.
Thus injective maps cannot duplicate an event across different output frames. -/
theorem double_service_global_no_duplicate (c : Resolved) (stages : DoubleServiceStages c)
    (payload : Nat → LaneData) (vendorInitial : Nat → LaneData)
    (inRange : ∀ index, index < frameLength c → mapAt c index < frameLength c)
    (injective : ∀ first second, first < frameLength c → second < frameLength c →
      mapAt c first = mapAt c second → first = second)
    (firstFrame secondFrame firstSlot secondSlot : Nat)
    (firstBound : firstSlot < frameLength c) (secondBound : secondSlot < frameLength c)
    (same :
      (circuitAt c (doubleServiceTrace payload) vendorInitial
        (inputDelay c + ((firstFrame + 1) * frameLength c + firstSlot) + c.readLatency + 2)).origin =
      (circuitAt c (doubleServiceTrace payload) vendorInitial
        (inputDelay c + ((secondFrame + 1) * frameLength c + secondSlot) + c.readLatency + 2)).origin) :
    firstFrame = secondFrame ∧ firstSlot = secondSlot := by
  rw [(double_service_every_frame c stages payload vendorInitial firstFrame firstSlot firstBound
      (inRange firstSlot firstBound)).1,
    (double_service_every_frame c stages payload vendorInitial secondFrame secondSlot secondBound
      (inRange secondSlot secondBound)).1] at same
  have eventIdentity := Option.some.inj same
  have firstFrameIdentity :
      (firstFrame * frameLength c + mapAt c firstSlot) / frameLength c = firstFrame := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.add_mul, Nat.one_mul]
      have mapped := inRange firstSlot firstBound
      omega
  have secondFrameIdentity :
      (secondFrame * frameLength c + mapAt c secondSlot) / frameLength c = secondFrame := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.add_mul, Nat.one_mul]
      have mapped := inRange secondSlot secondBound
      omega
  have frameIdentity := congrArg (fun eventId => eventId / frameLength c) eventIdentity
  rw [firstFrameIdentity, secondFrameIdentity] at frameIdentity
  refine ⟨frameIdentity, ?_⟩
  rw [frameIdentity] at eventIdentity
  exact injective firstSlot secondSlot firstBound secondBound (Nat.add_left_cancel eventIdentity)

def doubleServiceWitness : RawConfig :=
  { map := [1, 0], nInputs := 2, doubleBuffer := 1 }

def doubleServiceWitnessConfig : Resolved := resolveEmission (makeRawPlan doubleServiceWitness 2)

theorem double_service_witness_resolves :
    resolve doubleServiceWitness = .ready doubleServiceWitnessConfig := by decide

theorem double_service_witness_stages : DoubleServiceStages doubleServiceWitnessConfig := by
  constructor <;> decide

theorem double_service_witness_positive : 0 < frameLength doubleServiceWitnessConfig := by decide

theorem double_service_witness_nonzero_stages :
    inputDelay doubleServiceWitnessConfig = 2 ∧
    doubleServiceWitnessConfig.readLatency = 1 ∧
    doubleServiceWitnessConfig.lanes = 2 := by decide

/-- The first sync is at clock zero. Clock one carries the first sample
of frame zero, and the last sample of each frame carries the next sync. -/
def perFrameTrace (c : Resolved) (payload : Nat → LaneData) (t : Nat) : Input :=
  ⟨decide (t % frameLength c = 0), true, payload t⟩

theorem per_frame_counter (c : Resolved) (payload initial : Nat → LaneData)
    (active : c.mode ≠ .identity) (pos : 0 < frameLength c) (t : Nat) :
    let w := executionWires c (perFrameTrace c payload) initial
    w.q (t + 1) = t % counterModulus c ∧ w.addressSync (t + 1) = false := by
  let w := executionWires c (perFrameTrace c payload) initial
  have h := circuit_refines_source c (perFrameTrace c payload) initial
  have seen (s : Nat) : w.seenSync (s + 1) = true := by
    induction s with
    | zero => simp [w, h.seen_succ, perFrameTrace]
    | succ s ih => rw [h.seen_succ, ih, Bool.true_or]
  have clear (s : Nat) (count : w.q (s + 1) = s % counterModulus c) :
      w.addressSync (s + 1) = false := by
    rw [h.addressSync_eq, seen, h.low_eq, count, Nat.mod_mod_of_dvd _ (by
      unfold counterModulus
      split; exact Nat.dvd_refl _; exact Nat.dvd_mul_left _ _)]
    have lt := Nat.mod_lt s pos
    by_cases mark : (s + 1) % frameLength c = 0
    · have last : s % frameLength c = frameLength c - 1 := by
        rw [← Nat.mod_add_mod] at mark
        by_cases smaller : s % frameLength c + 1 < frameLength c
        · rw [Nat.mod_eq_of_lt smaller] at mark
          omega
        omega
      simp [perFrameTrace, last]
    · simp [perFrameTrace, mark]
  induction t with
  | zero =>
    have count : w.q (0 + 1) = 0 % counterModulus c := by
      rw [h.q_succ, h.addressSync_eq, h.seen_zero]
      simp [perFrameTrace, mode_beq_eq_decide, active]
    exact ⟨count, clear 0 count⟩
  | succ t ih =>
    have count : w.q (t + 1 + 1) = (t + 1) % counterModulus c := by
      rw [h.q_succ, ih.2, ih.1]
      simp [mode_beq_eq_decide, active, perFrameTrace, counterModulus, Nat.mod_add_mod]
    exact ⟨count, clear _ count⟩

/-- Every frame uses the opposite write bank, with every low address intact. -/
theorem per_frame_bank_alternation (c : Resolved) (payload initial : Nat → LaneData)
    (mode : c.mode = .doubleBuffer) (frame slot : Nat) (bound : slot < frameLength c) :
    let w := executionWires c (perFrameTrace c payload) initial
    let t := frame * frameLength c + slot + 1
    (w.phase t, w.low t) = (doubleServiceBank frame, slot) ∧
      w.phase ((frame + 1) * frameLength c + slot + 1) = !w.phase t := by
  have addr (f : Nat) :
      let w := executionWires c (perFrameTrace c payload) initial
      let t := f * frameLength c + slot + 1
      (w.phase t, w.low t) = (doubleServiceBank f, slot) := by
    have h := circuit_refines_source c (perFrameTrace c payload) initial
    dsimp only
    rw [h.phase_eq, h.low_eq, (per_frame_counter c payload initial (by simp [mode]) (by omega) _).1]
    simpa [doubleServiceAddress, counterModulus, mode_beq_eq_decide, mode] using
      double_service_address_frame c f slot bound
  refine ⟨addr frame, ?_⟩
  exact (congrArg Prod.fst (addr (frame + 1))).trans
    ((double_service_bank_succ frame).trans (congrArg Bool.not (congrArg Prod.fst (addr frame))).symm)

/-- Each order-two frame alternates identity and mapped addressing. -/
theorem per_frame_order_two (c : Resolved) (payload initial : Nat → LaneData)
    (mode : c.mode = .inplaceTwo) (frame slot : Nat) (bound : slot < frameLength c) :
    (executionWires c (perFrameTrace c payload) initial).orderTwoWord
      (frame * frameLength c + slot + 1) =
        if doubleServiceBank frame then mapAt c slot else slot := by
  have h := circuit_refines_source c (perFrameTrace c payload) initial
  rw [h.orderTwo_eq, h.phase_eq, h.low_eq,
    (per_frame_counter c payload initial (by simp [mode]) (by omega) _).1]
  have addr := double_service_address_frame c frame slot bound
  unfold doubleServiceAddress at addr
  simp only [counterModulus, mode, mode_beq_eq_decide, reduceCtorEq, decide_false,
    Bool.false_eq_true, ↓reduceIte]
  obtain ⟨phase, low⟩ := Prod.mk.inj addr
  rw [phase, low]

/-- The higher-order map selector sees no more delayed resets after startup. -/
theorem per_frame_general_keeps_map (c : Resolved) (payload initial : Nat → LaneData)
    (mode : c.mode = .inplaceGeneral) (pos : 0 < frameLength c) (t : Nat) :
    let w := executionWires c (perFrameTrace c payload) initial
    w.mapSrc (t + 2) = true → w.mapSrc (t + 3) = true := by
  let w := executionWires c (perFrameTrace c payload) initial
  have h := circuit_refines_source c (perFrameTrace c payload) initial
  have clear : clockDelay false 1 w.addressSync (t + 2) = false := by
    rw [clockDelay, ite_eq_right (by omega)]
    exact (per_frame_counter c payload initial (by simp [mode]) pos t).2
  dsimp only
  intro selected
  rw [h.mapSrc_succ (t + 2), clear, selected]
  simp

/-- The first rollover selects the evolving permutation table. Repeated
frame markers leave it selected for every later frame. -/
theorem per_frame_general_uses_map (c : Resolved) (payload initial : Nat → LaneData)
    (mode : c.mode = .inplaceGeneral) (size : 2 ≤ frameLength c) (later : Nat) :
    (executionWires c (perFrameTrace c payload) initial).mapSrc (frameLength c + 2 + later) = true := by
  let N := frameLength c
  let w := executionWires c (perFrameTrace c payload) initial
  have h := circuit_refines_source c (perFrameTrace c payload) initial
  have pos : 0 < N := by omega
  have low (t : Nat) : w.low (t+1) = t % N := by
    rw [h.low_eq, (per_frame_counter c payload initial (by simp [mode]) pos _).1]
    simp [counterModulus, mode, N, mode_beq_eq_decide]
  induction later with
  | zero =>
    have last : w.low N = N - 1 := by
      have e := low (N - 1)
      rw [Nat.sub_add_cancel pos, Nat.mod_eq_of_lt (by omega)] at e
      exact e
    have start : w.low (N+1) = 0 := by rw [low, Nat.mod_self]
    have clear : clockDelay false 1 w.addressSync (N + 1) = false := by
      rw [clockDelay, ite_eq_right (by omega), Nat.add_sub_cancel]
      have e := (per_frame_counter c payload initial (by simp [mode]) pos (N-1)).2
      rw [Nat.sub_add_cancel pos] at e
      exact e
    change w.mapSrc (N + 1 + 1) = true
    rw [h.mapSrc_succ, clear, h.prevMsb_succ, h.msb_eq, h.msb_eq, last, start]
    simp [mode, mode_beq_eq_decide, show frameLength c / 2 ≤ N - 1 by omega, show ¬frameLength c / 2 ≤ 0 by omega]
  | succ later ih =>
    rw [show frameLength c + 2 + (later + 1) = frameLength c + later + 3 by omega]
    apply per_frame_general_keeps_map c payload initial mode pos
    rwa [show frameLength c + later + 2 = frameLength c + 2 + later by omega]

/-- Reference schedule with one initial framing pulse and identical payloads. -/
def singleSyncTrace (payload : Nat → LaneData) (t : Nat) : Input :=
  ⟨decide (t = 0), true, payload t⟩

-- Forget only the outgoing marker path. In particular, the delayed address
-- reset, all map forwarding taps, data memories and event IDs are retained.
private def dataSnapshot (x : Snapshot) : Snapshot :=
  { x with input := { x.input with sync := false }, markerPulse := false }

private def dataState (s : State) : State :=
  { s with seenSync := false, marker := 0, history := s.history.map dataSnapshot }

private theorem data_addresses (c : Resolved) (t : Nat) (x : Input) (s : State) :
    addressesAt c t { x with sync := false } (dataState s) = addressesAt c t x s := by
  simp only [addressesAt, generalSelected, forwardedMapValue, currentMapRead, mapWriteAt,
    coreAddress, orderTwoWord, counterMsb, bankPhase, lowAddress, lag, dataState,
    List.getElem?_map, Option.map_map, Function.comp_def, dataSnapshot]
  rfl

private theorem data_sample (c : Resolved) (fill : LaneData) (t : Nat) (x : Input) (s : State)
    (clear : addressSync c x s = false) :
    dataSnapshot (sampleAt c fill t { x with sync := false } (dataState s)) =
      dataSnapshot (sampleAt c fill t x s) := by
  have quiet : addressSync c { x with sync := false } (dataState s) = false := rfl
  simp only [sampleAt, data_addresses, clear, quiet]
  simp only [physicalRequest, requestAt,
    requestedWriteAddress, requestedReadAddress, mapWriteAt, dataState, lag,
    List.getElem?_map, Option.map_map, Function.comp_def, dataSnapshot] <;> rfl

private theorem data_tick (c : Resolved) (fill : LaneData) (t : Nat) (x : Input) (s : State)
    (clear : addressSync c x s = false) :
    dataState (tick c fill t x s) =
      dataState (tick c fill t { x with sync := false } (dataState s)) := by
  have sample := data_sample c fill t x s clear
  have quiet : addressSync c { x with sync := false } (dataState s) = false := rfl
  have sel : nextMapSrc c { x with sync := false } (dataState s) = nextMapSrc c x s := by
    simp only [nextMapSrc, quiet, clear]
    simp only [counterMsb, lowAddress, dataState, lag,
      List.getElem?_map, Option.map_map, Function.comp_def, dataSnapshot]
    rfl
  have count : nextCounter c { x with sync := false } (dataState s) = nextCounter c x s := by
    simp only [nextCounter, clear, quiet]
    rfl
  have hist : (dataState s).history.map dataSnapshot = s.history.map dataSnapshot := by
    simp only [dataState, List.map_map]
    rfl
  unfold tick
  rw [sel, count]
  simp only [dataState, List.map_cons, List.map_map, Function.comp_def] at hist ⊢
  simp only [dataState] at sample
  rw [hist, sample]
  have req := congrArg Snapshot.request sample
  have addr := congrArg Snapshot.addresses sample
  have mw := congrArg Snapshot.mapWrite sample
  have dw := congrArg Snapshot.dataWrite sample
  simp only [dataSnapshot] at req addr mw dw
  simp only [nextIdentityCounter, req, addr, mw, dw]

/-- For every nonidentity drawing, map, latency and clock, repeated frame
syncs preserve the exact output permutation of a single initial sync.
This compares original sample IDs as well as lane contents, including startup. -/
theorem per_frame_preserves_permutation (c : Resolved) (payload initial : Nat → LaneData)
    (active : c.mode ≠ .identity) (pos : 0 < frameLength c) (t : Nat) :
    let a := circuitAt c (perFrameTrace c payload) initial t
    let b := circuitAt c (singleSyncTrace payload) initial t
    a.origin = b.origin ∧ a.data = b.data ∧ a.valid = b.valid := by
  let a := perFrameTrace c payload
  let b := singleSyncTrace payload
  let fill := zeroData c (a 0)
  have eq (k : Nat) :
      dataState (stateAt c a initial k) = dataState (stateAt c b initial k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      cases k with
      | zero => rfl
      | succ k =>
        rw [stateAt_succ c a, stateAt_succ c b, data_tick _ _ _ _ _ (per_frame_counter c payload initial active pos k).2,
          data_tick c _ _ (b (k + 1)) _ (by simp [addressSync, b, singleSyncTrace]), ih]
        rfl
  have next := eq (t + 1)
  have hist : dataSnapshot (actualSample c a initial t) = dataSnapshot (actualSample c b initial t) :=
    List.cons.inj (congrArg State.history next) |>.1
  have raw : (actualSample c a initial t).rawData = (actualSample c b initial t).rawData :=
    by simpa only [dataSnapshot] using congrArg Snapshot.rawData hist
  have past := congrArg State.history (eq t)
  have delayed {α : Type} (f : α) (d : Nat) (v : α) (get : Snapshot → α)
      (stable : ∀ x, get (dataSnapshot x) = get x) :
      lag f d v (stateAt c a initial t).history get =
      lag f d v (stateAt c b initial t).history get := by
    have h := congrArg (fun xs => lag f d v xs get) past
    simpa only [dataState, lag, List.getElem?_map, Option.map_map, Function.comp_def, stable] using h
  have cell : outputCell c fill (stateAt c a initial t) (actualSample c a initial t) =
      outputCell c fill (stateAt c b initial t) (actualSample c b initial t) := by
    unfold outputCell
    rw [raw]
    exact delayed _ _ _ _ (fun _ => rfl)
  exact ⟨congrArg Cell.origin cell, congrArg (fun z : Cell LaneData => (List.range c.lanes).map z.value) cell,
    delayed false (outputDelay c) true (fun z => z.input.en) (fun _ => rfl)⟩

end Casper.ReorderFamily
