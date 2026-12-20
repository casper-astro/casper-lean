import CasperLean.Blocks.ReorderFamilyService
import CasperLean.Blocks.ReorderFamilyDelivery
import CasperLean.Blocks.ReorderFamilyOrder

/-!
Actual production for the higher-order current-map drawing. The first complete
input frame fills every data-memory address before the map-selected second
frame starts. Every later output therefore contains a real enabled input event.
This is an unbounded production result. The forwarding network is covered separately.
-/

namespace Casper.ReorderFamily

structure GeneralServiceStages (c : Resolved) : Prop where
  mode : c.mode = .inplaceGeneral
  pre : c.preDelay = c.mapLatency + 2

theorem general_clockDelay_add {α : Type} (fill : α) (delay : Nat)
    (signal : Nat → α) (time : Nat) :
    clockDelay fill delay signal (delay + time) = signal time := by
  have ready : ¬delay + time < delay := by omega
  simp [clockDelay, ready]

theorem general_service_counter (c : Resolved) (stages : GeneralServiceStages c)
    (trace : Nat → Input) (vendorInitial : Nat → LaneData)
    (enabled : ∀ time, (trace time).en = true)
    (quiet : ∀ time, (trace time).sync = false) (time : Nat) :
    (stateAt c trace vendorInitial time).q = time % frameLength c := by
  induction time with
  | zero => simp [stateAt, initialState]
  | succ time ih =>
    change nextCounter c (trace time) (stateAt c trace vendorInitial time) = _
    simp [nextCounter, addressSync, counterModulus, mode_beq_eq_decide, stages.mode,
      enabled, quiet, ih, Nat.mod_add_mod]

theorem general_first_msb (c : Resolved) (stages : GeneralServiceStages c)
    (trace : Nat → Input) (vendorInitial : Nat → LaneData)
    (enabled : ∀ time, (trace time).en = true)
    (quiet : ∀ time, (trace time).sync = false) (time : Nat)
    (bound : time < frameLength c) :
    (executionWires c trace vendorInitial).msb time = decide (frameLength c / 2 ≤ time) := by
  change counterMsb c (stateAt c trace vendorInitial time) = _
  unfold counterMsb lowAddress
  rw [general_service_counter c stages trace vendorInitial enabled quiet]
  simp [Nat.mod_eq_of_lt bound]

theorem general_first_no_fall (c : Resolved) (stages : GeneralServiceStages c)
    (trace : Nat → Input) (vendorInitial : Nat → LaneData)
    (enabled : ∀ time, (trace time).en = true)
    (quiet : ∀ time, (trace time).sync = false) (time : Nat)
    (bound : time < frameLength c) :
    ((executionWires c trace vendorInitial).prevMsb time &&
      !((executionWires c trace vendorInitial).msb time)) = false := by
  have contract := circuit_refines_source c trace vendorInitial
  cases time with
  | zero => rfl
  | succ time =>
    rw [contract.prevMsb_succ,
      general_first_msb c stages trace vendorInitial enabled quiet time (by omega),
      general_first_msb c stages trace vendorInitial enabled quiet (time + 1) bound]
    by_cases high : frameLength c / 2 ≤ time
    · have stillHigh : frameLength c / 2 ≤ time + 1 := by omega
      simp [high, stillHigh]
    · simp [high]

theorem general_first_map_src (c : Resolved) (stages : GeneralServiceStages c)
    (trace : Nat → Input) (vendorInitial : Nat → LaneData)
    (enabled : ∀ time, (trace time).en = true)
    (quiet : ∀ time, (trace time).sync = false) (time : Nat)
    (bound : time ≤ frameLength c) :
    (executionWires c trace vendorInitial).mapSrc time = false := by
  have contract := circuit_refines_source c trace vendorInitial
  revert bound
  induction time with
  | zero =>
    intro bound
    exact contract.mapSrc_zero
  | succ time ih =>
    intro bound
    have previous := ih (by omega)
    have noFall := general_first_no_fall c stages trace vendorInitial enabled quiet time (by omega)
    have syncFalse : clockDelay false 1 (executionWires c trace vendorInitial).addressSync time = false := by
      by_cases before : time < 1 <;> simp [clockDelay, before, contract.addressSync_eq, quiet]
    rw [contract.mapSrc_succ]
    simp [mode_beq_eq_decide, stages.mode, syncFalse, noFall, previous]

theorem general_service_input_delay (c : Resolved) (stages : GeneralServiceStages c) :
    inputDelay c = c.mapLatency + 2 + c.repLatency := by
  simp [inputDelay, stages.pre]

theorem general_service_write_delay (c : Resolved) (stages : GeneralServiceStages c) :
    dataWriteDelay c = inputDelay c + c.writeFanLatency := by
  simp [dataWriteDelay, memoryInputStage, doubleInputStage,
    mode_beq_eq_decide, stages.mode]

theorem general_first_request_read (c : Resolved) (stages : GeneralServiceStages c)
    (trace : Nat → Input) (vendorInitial : Nat → LaneData)
    (enabled : ∀ time, (trace time).en = true)
    (quiet : ∀ time, (trace time).sync = false)
    (event : Nat) (bound : event < frameLength c) :
    (actualSample c trace vendorInitial (inputDelay c + event)).request.readAddress = event := by
  have contract := circuit_refines_source c trace vendorInitial
  change ((executionWires c trace vendorInitial).request _).readAddress = _
  rw [contract.requestedRead_eq]
  simp only [sourceReadAddress, stages.mode]
  have inputClock : inputDelay c + event = c.repLatency + (c.mapLatency + 2 + event) := by
    rw [general_service_input_delay c stages]
    omega
  rw [inputClock, general_clockDelay_add, contract.core_eq]
  simp only [sourceCoreAddress, stages.mode]
  have muxClock : c.mapLatency + 2 + event = 1 + (c.mapLatency + 1 + event) := by omega
  rw [muxClock, general_clockDelay_add, contract.selected_eq]
  have selectFalse : clockDelay false c.mapLatency
      (executionWires c trace vendorInitial).mapSrc (c.mapLatency + 1 + event) = false := by
    have selectClock : c.mapLatency + 1 + event = c.mapLatency + (event + 1) := by omega
    rw [selectClock, general_clockDelay_add]
    exact general_first_map_src c stages trace vendorInitial enabled quiet (event + 1) (by omega)
  rw [selectFalse]
  simp only [Bool.false_eq_true, ite_false]
  rw [general_clockDelay_add, contract.low_eq]
  change (stateAt c trace vendorInitial event).q % frameLength c = event
  rw [general_service_counter c stages trace vendorInitial enabled quiet]
  simp [Nat.mod_eq_of_lt bound]

theorem general_first_physical_write (c : Resolved) (stages : GeneralServiceStages c)
    (trace : Nat → Input) (vendorInitial : Nat → LaneData)
    (enabled : ∀ time, (trace time).en = true)
    (quiet : ∀ time, (trace time).sync = false)
    (event : Nat) (bound : event < frameLength c) :
    (actualSample c trace vendorInitial (dataWriteDelay c + event)).physical.writeAddress = event := by
  have contract := circuit_refines_source c trace vendorInitial
  change ((executionWires c trace vendorInitial).physical _).writeAddress = _
  rw [contract.physical_eq, clockDelay_map (fun request : Request => request.writeAddress)]
  simp only [mode_beq_eq_decide, stages.mode, reduceCtorEq, decide_false, ite_false,
    Nat.add_zero]
  have clockEq : dataWriteDelay c + event = c.writeFanLatency + (inputDelay c + event) := by
    rw [general_service_write_delay c stages]
    omega
  rw [clockEq, general_clockDelay_add, contract.requestedWrite_eq]
  simp only [mode_beq_eq_decide, stages.mode, reduceCtorEq, decide_false, ite_false]
  exact general_first_request_read c stages trace vendorInitial enabled quiet event bound

theorem general_first_write (c : Resolved) (stages : GeneralServiceStages c)
    (trace : Nat → Input) (vendorInitial : Nat → LaneData)
    (enabled : ∀ time, (trace time).en = true)
    (quiet : ∀ time, (trace time).sync = false)
    (event : Nat) (bound : event < frameLength c) :
    (actualSample c trace vendorInitial (dataWriteDelay c + event)).dataWrite =
      some (⟨(false, event), encodeLanes c (trace event).data, event⟩ : Write Address LaneData) := by
  have physicalEnable :
      (actualSample c trace vendorInitial (dataWriteDelay c + event)).physical.enabled = true := by
    rw [physical_enable_exact, general_clockDelay_add]
    exact enabled event
  have physicalData :
      (actualSample c trace vendorInitial (dataWriteDelay c + event)).physical.data =
        encodeLanes c (trace event).data := by
    rw [physical_data_exact, general_clockDelay_add]
  have physicalAddress : physicalWriteAddress c
      (actualSample c trace vendorInitial (dataWriteDelay c + event)).physical = (false, event) := by
    unfold physicalWriteAddress
    rw [general_first_physical_write c stages trace vendorInitial enabled quiet event bound]
    simp [mode_beq_eq_decide, stages.mode, Nat.mod_eq_of_lt bound]
  change dataWriteAt c _ (actualSample c trace vendorInitial _).physical = _
  simp [dataWriteAt, physicalEnable, physicalData, physicalAddress]

/-- The first physical frame fills all addresses, derived from input service. -/
theorem general_first_frame_memory (c : Resolved) (stages : GeneralServiceStages c)
    (trace : Nat → Input) (vendorInitial : Nat → LaneData)
    (enabled : ∀ time, (trace time).en = true)
    (quiet : ∀ time, (trace time).sync = false)
    (count : Nat) (bound : count ≤ frameLength c) :
    (stateAt c trace vendorInitial (dataWriteDelay c + count)).dataMemory =
      memoryRun (stateAt c trace vendorInitial (dataWriteDelay c)).dataMemory
        (bankWrites false count 0 (fun slot => encodeLanes c (trace slot).data)) := by
  revert bound
  induction count with
  | zero =>
    intro bound
    simp [bankWrites, memoryRun]
  | succ count ih =>
    intro bound
    have countBound : count < frameLength c := by omega
    have previous := ih (by omega)
    have clockEq : dataWriteDelay c + (count + 1) = (dataWriteDelay c + count) + 1 := by omega
    rw [clockEq, stateAt_dataMemory_succ]
    have written :
        (sampleAt c (zeroData c (trace 0)) (dataWriteDelay c + count)
          (trace (dataWriteDelay c + count))
          (stateAt c trace vendorInitial (dataWriteDelay c + count))).dataWrite =
        some (⟨(false, count), encodeLanes c (trace count).data, count⟩ : Write Address LaneData) :=
      general_first_write c stages trace vendorInitial enabled quiet count countBound
    rw [written]
    change memoryStep (stateAt c trace vendorInitial (dataWriteDelay c + count)).dataMemory
      ⟨(false, count), encodeLanes c (trace count).data, count⟩ = _
    rw [previous, bankWrites_succ, memory_run_snoc]
    simp only [Nat.zero_add]

theorem general_output_of_raw (c : Resolved) (stages : GeneralServiceStages c)
    (trace : Nat → Input) (vendorInitial : Nat → LaneData)
    (time : Nat) (cell : Cell LaneData)
    (raw : (actualSample c trace vendorInitial time).rawData = cell) :
    (circuitAt c trace vendorInitial (time + c.readLatency)).origin = cell.origin ∧
    (circuitAt c trace vendorInitial (time + c.readLatency)).data =
      (List.range c.lanes).map cell.value := by
  have source : sourceOutputCell c trace (executionWires c trace vendorInitial)
      (time + c.readLatency) = cell := by
    unfold sourceOutputCell
    simp only [mode_beq_eq_decide, stages.mode, reduceCtorEq, decide_false,
      ite_false, Nat.add_zero]
    rw [Nat.add_comm time c.readLatency, general_clockDelay_add]
    exact raw
  have contract := circuit_refines_source c trace vendorInitial
  constructor
  · have output := contract.outputOrigin_eq (time + c.readLatency)
    rw [source] at output
    exact output
  · have output := contract.outputData_eq (time + c.readLatency)
    rw [source] at output
    exact output

theorem general_service_output_delay (c : Resolved) (stages : GeneralServiceStages c) :
    outputDelay c = dataWriteDelay c + c.readLatency := by
  simp [outputDelay, postDelay, doubleExtra, dataWriteDelay, memoryInputStage,
    doubleInputStage, mode_beq_eq_decide, stages.mode, Nat.add_assoc]

theorem general_service_valid (c : Resolved) (stages : GeneralServiceStages c)
    (trace : Nat → Input) (vendorInitial : Nat → LaneData)
    (enabled : ∀ time, (trace time).en = true) (event : Nat) :
    (circuitAt c trace vendorInitial (dataWriteDelay c + event + c.readLatency)).valid = true := by
  rw [public_valid_exact]
  have clockEq : dataWriteDelay c + event + c.readLatency = outputDelay c + event := by
    rw [general_service_output_delay c stages]
    omega
  rw [clockEq, general_clockDelay_add]
  exact enabled event

/-- Every positive general drawing produces a real first-frame event at this
clock, even if the current-map feedback later loses some other input events. -/
theorem general_first_frame_productive (c : Resolved) (stages : GeneralServiceStages c)
    (trace : Nat → Input) (vendorInitial : Nat → LaneData)
    (positive : 0 < frameLength c)
    (enabled : ∀ time, (trace time).en = true)
    (quiet : ∀ time, (trace time).sync = false) :
    ∃ event, event < frameLength c ∧
      (circuitAt c trace vendorInitial (frameLength c + outputDelay c)).origin = some event ∧
      (circuitAt c trace vendorInitial (frameLength c + outputDelay c)).data =
        (List.range c.lanes).map (encodeLanes c (trace event).data) ∧
      (circuitAt c trace vendorInitial (frameLength c + outputDelay c)).valid = true := by
  let event := (actualSample c trace vendorInitial
    (dataWriteDelay c + frameLength c)).physical.readAddress % frameLength c
  have bound : event < frameLength c := Nat.mod_lt _ positive
  have raw : (actualSample c trace vendorInitial
      (dataWriteDelay c + frameLength c)).rawData =
      (⟨encodeLanes c (trace event).data, some event⟩ : Cell LaneData) := by
    change (stateAt c trace vendorInitial _).dataMemory
      (physicalReadAddress c (actualSample c trace vendorInitial _).physical) = _
    simp only [physicalReadAddress, mode_beq_eq_decide, stages.mode,
      reduceCtorEq, decide_false, ite_false]
    change (stateAt c trace vendorInitial (dataWriteDelay c + frameLength c)).dataMemory
      (false, event) = _
    rw [general_first_frame_memory c stages trace vendorInitial enabled quiet
      (frameLength c) (Nat.le_refl _)]
    simpa only [Nat.zero_add] using bank_fill_lookup _ false (frameLength c) 0
      (fun slot => encodeLanes c (trace slot).data) event bound
  have delivered := general_output_of_raw c stages trace vendorInitial _ _ raw
  have clockEq : frameLength c + outputDelay c =
      dataWriteDelay c + frameLength c + c.readLatency := by
    rw [general_service_output_delay c stages]
    omega
  rw [clockEq]
  exact ⟨event, bound, delivered.1, delivered.2,
    general_service_valid c stages trace vendorInitial enabled (frameLength c)⟩

def bankPopulated {α : Type} (memory : Memory Address α) (length : Nat) : Prop :=
  ∀ index, index < length → (memory (false, index)).origin.isSome = true

theorem memoryTick_preserves_populated {α : Type} (memory : Memory Address α)
    (length : Nat) (populated : bankPopulated memory length)
    (event : Option (Write Address α)) : bankPopulated (memoryTick memory event) length := by
  cases event with
  | none => exact populated
  | some event =>
    intro index bound
    by_cases same : (false, index) = event.address
    · simp [memoryTick, memoryStep, same, writtenCell]
    · simpa [memoryTick, memoryStep, same] using populated index bound

theorem general_memory_populated_forever (c : Resolved) (stages : GeneralServiceStages c)
    (trace : Nat → Input) (vendorInitial : Nat → LaneData)
    (enabled : ∀ time, (trace time).en = true)
    (quiet : ∀ time, (trace time).sync = false) (later : Nat) :
    bankPopulated (stateAt c trace vendorInitial
      (dataWriteDelay c + frameLength c + later)).dataMemory (frameLength c) := by
  induction later with
  | zero =>
    intro index bound
    simp only [Nat.add_zero]
    rw [general_first_frame_memory c stages trace vendorInitial enabled quiet
      (frameLength c) (Nat.le_refl _), bank_fill_lookup _ false (frameLength c) 0 _ index bound]
    rfl
  | succ later ih =>
    have clockEq : dataWriteDelay c + frameLength c + (later + 1) =
        (dataWriteDelay c + frameLength c + later) + 1 := by omega
    rw [clockEq, stateAt_dataMemory_succ]
    exact memoryTick_preserves_populated _ _ ih _

/-- After the first complete fill, every clock produces an actual enabled input
event with exact encoded data. This does not imply delivery of every input. -/
theorem general_continuous_production (c : Resolved) (stages : GeneralServiceStages c)
    (trace : Nat → Input) (vendorInitial : Nat → LaneData)
    (positive : 0 < frameLength c)
    (enabled : ∀ time, (trace time).en = true)
    (quiet : ∀ time, (trace time).sync = false) (later : Nat) :
    let time := frameLength c + outputDelay c + later
    ∃ event, (trace event).en = true ∧
      (circuitAt c trace vendorInitial time).origin = some event ∧
      (circuitAt c trace vendorInitial time).data =
        (List.range c.lanes).map (encodeLanes c (trace event).data) ∧
      (circuitAt c trace vendorInitial time).valid = true := by
  dsimp only
  let readTime := dataWriteDelay c + frameLength c + later
  have populated := general_memory_populated_forever c stages trace vendorInitial enabled quiet later
  have rawSome : (actualSample c trace vendorInitial readTime).rawData.origin.isSome = true := by
    change ((stateAt c trace vendorInitial readTime).dataMemory
      (physicalReadAddress c (actualSample c trace vendorInitial readTime).physical)).origin.isSome = true
    simp only [physicalReadAddress, mode_beq_eq_decide, stages.mode,
      reduceCtorEq, decide_false, ite_false]
    apply populated
    exact Nat.mod_lt _ positive
  have rawEvent : ∃ event, (actualSample c trace vendorInitial readTime).rawData.origin = some event := by
    cases origin : (actualSample c trace vendorInitial readTime).rawData.origin with
    | none => simp [origin] at rawSome
    | some event => exact ⟨event, rfl⟩
  rcases rawEvent with ⟨event, origin⟩
  have delivered := (general_output_of_raw c stages trace vendorInitial readTime
    (actualSample c trace vendorInitial readTime).rawData rfl).1
  rw [origin] at delivered
  have clockEq : frameLength c + outputDelay c + later = readTime + c.readLatency := by
    rw [general_service_output_delay c stages]
    dsimp only [readTime]
    omega
  rw [clockEq]
  have realInput := output_has_input_event c trace vendorInitial _ event delivered
  refine ⟨event, realInput.1, delivered, realInput.2, ?_⟩
  simpa only [readTime, Nat.add_assoc] using
    general_service_valid c stages trace vendorInitial enabled (frameLength c + later)

theorem general_service_stages_of_resolved (raw : RawConfig) (c : Resolved)
    (resolved : resolve raw = .ready c) (mode : c.mode = .inplaceGeneral) : GeneralServiceStages c :=
  ⟨mode, resolved_general_pre_delay raw c resolved mode⟩

/-- Every successfully resolved general configuration produces real enabled
inputs forever under this service, with no hidden static or internal premise. -/
theorem resolved_general_continuous_production (raw : RawConfig) (c : Resolved)
    (resolved : resolve raw = .ready c) (mode : c.mode = .inplaceGeneral)
    (trace : Nat → Input) (vendorInitial : Nat → LaneData)
    (enabled : ∀ time, (trace time).en = true)
    (quiet : ∀ time, (trace time).sync = false) (later : Nat) :
    let time := frameLength c + outputDelay c + later
    ∃ event, (trace event).en = true ∧
      (circuitAt c trace vendorInitial time).origin = some event ∧
      (circuitAt c trace vendorInitial time).data =
        (List.range c.lanes).map (encodeLanes c (trace event).data) ∧
      (circuitAt c trace vendorInitial time).valid = true :=
  general_continuous_production c (general_service_stages_of_resolved raw c resolved mode)
    trace vendorInitial (resolve_wellFormed raw c resolved).1.1 enabled quiet later

end Casper.ReorderFamily
