import CasperLean.Blocks.ReorderFamilyService
import CasperLean.Blocks.ReorderFamilyOrder

/-!
Input-only service for the source order-two in-place drawing. Continuous enable
and absent synchronization derive the counter and every physical write. A ranged
involution derives each alternating frame's gather order. Width conversion,
lanes, input pipeline, replication, fanout and output latency remain parameters.
-/

namespace Casper.ReorderFamily

structure TwoServiceStages (c : Resolved) : Prop where
  mode : c.mode = .inplaceTwo
  pre : c.preDelay = c.mapLatency + 1

theorem clockDelay_add_time {α : Type} (fill : α) (delay : Nat)
    (signal : Nat → α) (time : Nat) :
    clockDelay fill delay signal (delay + time) = signal time := by
  have ready : ¬delay + time < delay := by omega
  simp [clockDelay, ready]

theorem two_service_counter (c : Resolved) (stages : TwoServiceStages c)
    (trace : Nat → Input) (vendorInitial : Nat → LaneData)
    (enabled : ∀ time, (trace time).en = true)
    (quiet : ∀ time, (trace time).sync = false) (time : Nat) :
    (stateAt c trace vendorInitial time).q = time % (2 * frameLength c) := by
  induction time with
  | zero => simp [stateAt, initialState]
  | succ time ih =>
    change nextCounter c (trace time) (stateAt c trace vendorInitial time) = _
    simp [nextCounter, addressSync, counterModulus, mode_beq_eq_decide, stages.mode,
      enabled, quiet, ih, Nat.mod_add_mod]

theorem two_service_input_delay (c : Resolved) (stages : TwoServiceStages c) :
    inputDelay c = c.mapLatency + 1 + c.repLatency := by
  simp [inputDelay, stages.pre]

theorem two_service_write_delay (c : Resolved) (stages : TwoServiceStages c) :
    dataWriteDelay c = inputDelay c + c.writeFanLatency := by
  simp [dataWriteDelay, memoryInputStage, doubleInputStage,
    mode_beq_eq_decide, stages.mode]

theorem two_service_request_read (c : Resolved) (stages : TwoServiceStages c)
    (trace : Nat → Input) (vendorInitial : Nat → LaneData) (event : Nat) :
    (actualSample c trace vendorInitial (inputDelay c + event)).request.readAddress =
      (actualSample c trace vendorInitial event).addresses.orderTwoWord := by
  have contract := circuit_refines_source c trace vendorInitial
  change ((executionWires c trace vendorInitial).request _).readAddress = _
  rw [contract.requestedRead_eq]
  simp only [sourceReadAddress, stages.mode]
  have clockEq : inputDelay c + event = c.repLatency + (c.mapLatency + 1 + event) := by
    rw [two_service_input_delay c stages]
    omega
  rw [clockEq, clockDelay_add_time, contract.core_eq]
  simp only [sourceCoreAddress, stages.mode]
  rw [clockDelay_add_time]
  rfl

theorem two_service_physical_read (c : Resolved) (stages : TwoServiceStages c)
    (trace : Nat → Input) (vendorInitial : Nat → LaneData) (event : Nat) :
    (actualSample c trace vendorInitial (dataWriteDelay c + event)).physical.readAddress =
      (actualSample c trace vendorInitial event).addresses.orderTwoWord := by
  have contract := circuit_refines_source c trace vendorInitial
  change ((executionWires c trace vendorInitial).physical _).readAddress = _
  rw [contract.physical_eq, clockDelay_map (fun request : Request => request.readAddress)]
  simp only [mode_beq_eq_decide, stages.mode, reduceCtorEq, decide_false, ite_false,
    Nat.add_zero]
  have clockEq : dataWriteDelay c + event = c.writeFanLatency + (inputDelay c + event) := by
    rw [two_service_write_delay c stages]
    omega
  rw [clockEq, clockDelay_add_time]
  exact two_service_request_read c stages trace vendorInitial event

theorem two_service_physical_write (c : Resolved) (stages : TwoServiceStages c)
    (trace : Nat → Input) (vendorInitial : Nat → LaneData) (event : Nat) :
    (actualSample c trace vendorInitial (dataWriteDelay c + event)).physical.writeAddress =
      (actualSample c trace vendorInitial event).addresses.orderTwoWord := by
  have contract := circuit_refines_source c trace vendorInitial
  change ((executionWires c trace vendorInitial).physical _).writeAddress = _
  rw [contract.physical_eq, clockDelay_map (fun request : Request => request.writeAddress)]
  simp only [mode_beq_eq_decide, stages.mode, reduceCtorEq, decide_false, ite_false,
    Nat.add_zero]
  have clockEq : dataWriteDelay c + event = c.writeFanLatency + (inputDelay c + event) := by
    rw [two_service_write_delay c stages]
    omega
  rw [clockEq, clockDelay_add_time, contract.requestedWrite_eq]
  simp only [mode_beq_eq_decide, stages.mode, reduceCtorEq, decide_false, ite_false]
  exact two_service_request_read c stages trace vendorInitial event

def twoPhaseBase (c : Resolved) (pair : Nat) (phase : Bool) : Nat :=
  pair * (2 * frameLength c) + if phase then frameLength c else 0

def twoPhaseAddress (c : Resolved) (phase : Bool) (slot : Nat) : Nat :=
  if phase then mapAt c slot else slot

theorem two_service_order_word (c : Resolved) (stages : TwoServiceStages c)
    (trace : Nat → Input) (vendorInitial : Nat → LaneData)
    (enabled : ∀ time, (trace time).en = true)
    (quiet : ∀ time, (trace time).sync = false)
    (pair : Nat) (phase : Bool) (slot : Nat) (bound : slot < frameLength c) :
    (actualSample c trace vendorInitial (twoPhaseBase c pair phase + slot)).addresses.orderTwoWord =
      twoPhaseAddress c phase slot := by
  change orderTwoWord c (stateAt c trace vendorInitial _) = _
  have positive : 0 < frameLength c := by omega
  have twice : slot < 2 * frameLength c := by omega
  have shifted : frameLength c + slot < 2 * frameLength c := by omega
  unfold orderTwoWord bankPhase lowAddress
  rw [two_service_counter c stages trace vendorInitial enabled quiet]
  cases phase with
  | false =>
    simp [twoPhaseBase, twoPhaseAddress, Nat.add_mod,
      Nat.mod_eq_of_lt twice, Nat.mod_eq_of_lt bound, Nat.div_eq_of_lt bound]
  | true =>
    have counter : (twoPhaseBase c pair true + slot) % (2 * frameLength c) =
        frameLength c + slot := by
      simp [twoPhaseBase, Nat.add_assoc, Nat.add_mod,
        Nat.mod_eq_of_lt shifted]
    rw [counter]
    simp [twoPhaseAddress, Nat.add_div_left slot positive, Nat.div_eq_of_lt bound,
      Nat.mod_eq_of_lt bound]

theorem two_phase_range (c : Resolved) (phase : Bool) (slot : Nat)
    (bound : slot < frameLength c)
    (ranged : ∀ index, index < frameLength c → mapAt c index < frameLength c) :
    twoPhaseAddress c phase slot < frameLength c := by
  cases phase <;> simp [twoPhaseAddress, bound, ranged slot bound]

theorem two_service_actual_write (c : Resolved) (stages : TwoServiceStages c)
    (trace : Nat → Input) (vendorInitial : Nat → LaneData)
    (enabled : ∀ time, (trace time).en = true)
    (quiet : ∀ time, (trace time).sync = false)
    (ranged : ∀ index, index < frameLength c → mapAt c index < frameLength c)
    (pair : Nat) (phase : Bool) (slot : Nat) (bound : slot < frameLength c) :
    (actualSample c trace vendorInitial
      (dataWriteDelay c + (twoPhaseBase c pair phase + slot))).dataWrite =
        some (⟨(false, twoPhaseAddress c phase slot),
          encodeLanes c (trace (twoPhaseBase c pair phase + slot)).data,
          twoPhaseBase c pair phase + slot⟩ : Write Address LaneData) := by
  have physicalEnable :
      (actualSample c trace vendorInitial
        (dataWriteDelay c + (twoPhaseBase c pair phase + slot))).physical.enabled = true := by
    rw [physical_enable_exact, clockDelay_add_time]
    exact enabled _
  have physicalData :
      (actualSample c trace vendorInitial
        (dataWriteDelay c + (twoPhaseBase c pair phase + slot))).physical.data =
        encodeLanes c (trace (twoPhaseBase c pair phase + slot)).data := by
    rw [physical_data_exact, clockDelay_add_time]
  have physicalAddress :
      physicalWriteAddress c (actualSample c trace vendorInitial
        (dataWriteDelay c + (twoPhaseBase c pair phase + slot))).physical =
          (false, twoPhaseAddress c phase slot) := by
    unfold physicalWriteAddress
    rw [two_service_physical_write c stages trace vendorInitial,
      two_service_order_word c stages trace vendorInitial
      enabled quiet pair phase slot bound]
    simp [mode_beq_eq_decide, stages.mode,
      Nat.mod_eq_of_lt (two_phase_range c phase slot bound ranged)]
  change dataWriteAt c _ (actualSample c trace vendorInitial _).physical = _
  simp [dataWriteAt, physicalEnable, physicalData, physicalAddress]

theorem two_service_actual_read (c : Resolved) (stages : TwoServiceStages c)
    (trace : Nat → Input) (vendorInitial : Nat → LaneData)
    (enabled : ∀ time, (trace time).en = true)
    (quiet : ∀ time, (trace time).sync = false)
    (ranged : ∀ index, index < frameLength c → mapAt c index < frameLength c)
    (pair : Nat) (phase : Bool) (slot : Nat) (bound : slot < frameLength c) :
    (actualSample c trace vendorInitial
      (dataWriteDelay c + (twoPhaseBase c pair phase + slot))).rawData =
        (stateAt c trace vendorInitial
          (dataWriteDelay c + (twoPhaseBase c pair phase + slot))).dataMemory
            (false, twoPhaseAddress c phase slot) := by
  change (stateAt c trace vendorInitial _).dataMemory
    (physicalReadAddress c (actualSample c trace vendorInitial _).physical) = _
  congr 1
  unfold physicalReadAddress
  rw [two_service_physical_read c stages trace vendorInitial,
    two_service_order_word c stages trace vendorInitial
    enabled quiet pair phase slot bound]
  simp [mode_beq_eq_decide, stages.mode,
    Nat.mod_eq_of_lt (two_phase_range c phase slot bound ranged)]

def scatterWrites {α : Type} (count firstId : Nat) (address : Nat → Nat)
    (payload : Nat → α) : List (Write (Bool × Nat) α) :=
  (List.range count).map fun slot => ⟨(false, address slot), payload slot, firstId + slot⟩

theorem scatterWrites_succ {α : Type} (count firstId : Nat) (address : Nat → Nat)
    (payload : Nat → α) :
    scatterWrites (count + 1) firstId address payload =
      scatterWrites count firstId address payload ++
        [⟨(false, address count), payload count, firstId + count⟩] := by
  simp [scatterWrites, List.range_succ]

theorem scatter_no_write {α : Type} (initial : Memory (Bool × Nat) α)
    (count firstId : Nat) (address : Nat → Nat) (payload : Nat → α) (target : Nat)
    (different : ∀ slot, slot < count → address slot ≠ target) :
    memoryRun initial (scatterWrites count firstId address payload) (false, target) =
      initial (false, target) := by
  apply memory_run_no_write
  intro event member
  change event ∈ (List.range count).map
    (fun slot => (⟨(false, address slot), payload slot, firstId + slot⟩ :
      Write (Bool × Nat) α)) at member
  rcases List.mem_map.mp member with ⟨slot, memberSlot, same⟩
  subst event
  intro sameAddress
  apply different slot (List.mem_range.mp memberSlot)
  exact (congrArg Prod.snd sameAddress).symm

theorem scatter_fill_lookup {α : Type} (initial : Memory (Bool × Nat) α)
    (count firstId : Nat) (address : Nat → Nat) (payload : Nat → α)
    (injective : ∀ first second, first < count → second < count →
      address first = address second → first = second)
    (slot : Nat) (bound : slot < count) :
    memoryRun initial (scatterWrites count firstId address payload) (false, address slot) =
      (⟨payload slot, some (firstId + slot)⟩ : Cell α) := by
  revert injective bound
  induction count with
  | zero =>
    intro injective bound
    omega
  | succ count ih =>
    intro injective bound
    rw [scatterWrites_succ, memory_run_snoc]
    by_cases finalSlot : slot = count
    · subst slot
      exact memory_step_same _ _
    · have earlier : slot < count := by omega
      have different : (false, address slot) ≠ (false, address count) := by
        intro same
        exact finalSlot (injective slot count bound (by omega) (congrArg Prod.snd same))
      rw [memory_step_other _ _ _ different]
      exact ih (fun first second hfirst hsecond same =>
        injective first second (by omega) (by omega) same) earlier

theorem two_phase_injective (c : Resolved) (phase : Bool)
    (involution : ∀ slot, slot < frameLength c → mapAt c (mapAt c slot) = slot)
    (first second : Nat) (firstBound : first < frameLength c)
    (secondBound : second < frameLength c)
    (same : twoPhaseAddress c phase first = twoPhaseAddress c phase second) :
    first = second := by
  cases phase with
  | false => exact same
  | true =>
    have applied := congrArg (mapAt c) same
    simpa only [twoPhaseAddress, ite_true, involution first firstBound,
      involution second secondBound] using applied

theorem two_service_frame_memory (c : Resolved) (stages : TwoServiceStages c)
    (trace : Nat → Input) (vendorInitial : Nat → LaneData)
    (enabled : ∀ time, (trace time).en = true)
    (quiet : ∀ time, (trace time).sync = false)
    (ranged : ∀ index, index < frameLength c → mapAt c index < frameLength c)
    (pair : Nat) (phase : Bool) (count : Nat) (bound : count ≤ frameLength c) :
    (stateAt c trace vendorInitial
      (dataWriteDelay c + twoPhaseBase c pair phase + count)).dataMemory =
        memoryRun (stateAt c trace vendorInitial
          (dataWriteDelay c + twoPhaseBase c pair phase)).dataMemory
          (scatterWrites count (twoPhaseBase c pair phase) (twoPhaseAddress c phase)
            (fun slot => encodeLanes c (trace (twoPhaseBase c pair phase + slot)).data)) := by
  revert bound
  induction count with
  | zero =>
    intro bound
    simp [scatterWrites, memoryRun]
  | succ count ih =>
    intro bound
    have countBound : count < frameLength c := by omega
    have previous := ih (by omega)
    have timeEq : dataWriteDelay c + twoPhaseBase c pair phase + (count + 1) =
        (dataWriteDelay c + twoPhaseBase c pair phase + count) + 1 := by omega
    rw [timeEq, stateAt_dataMemory_succ]
    have written :
        (sampleAt c (zeroData c (trace 0))
          (dataWriteDelay c + twoPhaseBase c pair phase + count)
          (trace (dataWriteDelay c + twoPhaseBase c pair phase + count))
          (stateAt c trace vendorInitial
            (dataWriteDelay c + twoPhaseBase c pair phase + count))).dataWrite =
          some (⟨(false, twoPhaseAddress c phase count),
            encodeLanes c (trace (twoPhaseBase c pair phase + count)).data,
            twoPhaseBase c pair phase + count⟩ : Write Address LaneData) := by
      simpa only [actualSample, Nat.add_assoc] using
        two_service_actual_write c stages trace vendorInitial enabled quiet ranged
          pair phase count countBound
    rw [written]
    change memoryStep
      (stateAt c trace vendorInitial
        (dataWriteDelay c + twoPhaseBase c pair phase + count)).dataMemory
      ⟨(false, twoPhaseAddress c phase count),
        encodeLanes c (trace (twoPhaseBase c pair phase + count)).data,
        twoPhaseBase c pair phase + count⟩ = _
    rw [previous, scatterWrites_succ, memory_run_snoc]

theorem two_even_raw_gather (c : Resolved) (stages : TwoServiceStages c)
    (trace : Nat → Input) (vendorInitial : Nat → LaneData)
    (enabled : ∀ time, (trace time).en = true)
    (quiet : ∀ time, (trace time).sync = false)
    (ranged : ∀ index, index < frameLength c → mapAt c index < frameLength c)
    (involution : ∀ slot, slot < frameLength c → mapAt c (mapAt c slot) = slot)
    (pair slot : Nat) (bound : slot < frameLength c) :
    (actualSample c trace vendorInitial
      (dataWriteDelay c + twoPhaseBase c pair true + slot)).rawData =
        (⟨encodeLanes c (trace (twoPhaseBase c pair false + mapAt c slot)).data,
          some (twoPhaseBase c pair false + mapAt c slot)⟩ : Cell LaneData) := by
  have timeEq : dataWriteDelay c + twoPhaseBase c pair true + slot =
      dataWriteDelay c + (twoPhaseBase c pair true + slot) := by omega
  rw [timeEq, two_service_actual_read c stages trace vendorInitial enabled quiet ranged
    pair true slot bound, ← timeEq]
  rw [two_service_frame_memory c stages trace vendorInitial enabled quiet ranged
    pair true slot (by omega)]
  rw [scatter_no_write]
  · have boundary : dataWriteDelay c + twoPhaseBase c pair true =
        dataWriteDelay c + twoPhaseBase c pair false + frameLength c := by
      simp [twoPhaseBase, Nat.add_assoc]
    rw [boundary, two_service_frame_memory c stages trace vendorInitial enabled quiet ranged
      pair false (frameLength c) (Nat.le_refl _)]
    exact scatter_fill_lookup _ (frameLength c) (twoPhaseBase c pair false)
      (twoPhaseAddress c false)
      (fun index => encodeLanes c (trace (twoPhaseBase c pair false + index)).data)
      (two_phase_injective c false involution) (mapAt c slot) (ranged slot bound)
  · intro earlier earlierBound same
    have equal := two_phase_injective c true involution earlier slot
      (by omega) bound same
    omega

theorem two_odd_raw_gather (c : Resolved) (stages : TwoServiceStages c)
    (trace : Nat → Input) (vendorInitial : Nat → LaneData)
    (enabled : ∀ time, (trace time).en = true)
    (quiet : ∀ time, (trace time).sync = false)
    (ranged : ∀ index, index < frameLength c → mapAt c index < frameLength c)
    (involution : ∀ slot, slot < frameLength c → mapAt c (mapAt c slot) = slot)
    (pair slot : Nat) (bound : slot < frameLength c) :
    (actualSample c trace vendorInitial
      (dataWriteDelay c + twoPhaseBase c (pair + 1) false + slot)).rawData =
        (⟨encodeLanes c (trace (twoPhaseBase c pair true + mapAt c slot)).data,
          some (twoPhaseBase c pair true + mapAt c slot)⟩ : Cell LaneData) := by
  have timeEq : dataWriteDelay c + twoPhaseBase c (pair + 1) false + slot =
      dataWriteDelay c + (twoPhaseBase c (pair + 1) false + slot) := by omega
  rw [timeEq, two_service_actual_read c stages trace vendorInitial enabled quiet ranged
    (pair + 1) false slot bound, ← timeEq]
  rw [two_service_frame_memory c stages trace vendorInitial enabled quiet ranged
    (pair + 1) false slot (by omega)]
  rw [scatter_no_write]
  · have boundary : dataWriteDelay c + twoPhaseBase c (pair + 1) false =
        dataWriteDelay c + twoPhaseBase c pair true + frameLength c := by
      simp [twoPhaseBase, Nat.add_mul]
      omega
    rw [boundary, two_service_frame_memory c stages trace vendorInitial enabled quiet ranged
      pair true (frameLength c) (Nat.le_refl _)]
    have filled := scatter_fill_lookup
      (stateAt c trace vendorInitial (dataWriteDelay c + twoPhaseBase c pair true)).dataMemory
      (frameLength c) (twoPhaseBase c pair true) (twoPhaseAddress c true)
      (fun index => encodeLanes c (trace (twoPhaseBase c pair true + index)).data)
      (two_phase_injective c true involution) (mapAt c slot) (ranged slot bound)
    simpa [twoPhaseAddress, involution slot bound] using filled
  · intro earlier earlierBound same
    change earlier = slot at same
    omega

theorem two_output_of_raw (c : Resolved) (stages : TwoServiceStages c)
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
    rw [Nat.add_comm time c.readLatency, clockDelay_add_time]
    exact raw
  have contract := circuit_refines_source c trace vendorInitial
  constructor
  · have output := contract.outputOrigin_eq (time + c.readLatency)
    rw [source] at output
    exact output
  · have output := contract.outputData_eq (time + c.readLatency)
    rw [source] at output
    exact output

theorem two_service_valid (c : Resolved) (stages : TwoServiceStages c)
    (trace : Nat → Input) (vendorInitial : Nat → LaneData)
    (enabled : ∀ time, (trace time).en = true) (event : Nat) :
    (circuitAt c trace vendorInitial (dataWriteDelay c + event + c.readLatency)).valid = true := by
  rw [public_valid_exact]
  have delayEq : outputDelay c = dataWriteDelay c + c.readLatency := by
    simp [outputDelay, postDelay, doubleExtra, dataWriteDelay, memoryInputStage,
      doubleInputStage, mode_beq_eq_decide, stages.mode, Nat.add_assoc]
  have clockEq : dataWriteDelay c + event + c.readLatency = outputDelay c + event := by
    rw [delayEq]
    omega
  rw [clockEq, clockDelay_add_time]
  exact enabled event

/-- Every even input frame is delivered in gather order during its following odd frame. -/
theorem two_even_frame_delivery (c : Resolved) (stages : TwoServiceStages c)
    (trace : Nat → Input) (vendorInitial : Nat → LaneData)
    (enabled : ∀ time, (trace time).en = true)
    (quiet : ∀ time, (trace time).sync = false)
    (ranged : ∀ index, index < frameLength c → mapAt c index < frameLength c)
    (involution : ∀ slot, slot < frameLength c → mapAt c (mapAt c slot) = slot)
    (pair slot : Nat) (bound : slot < frameLength c) :
    let time := dataWriteDelay c + twoPhaseBase c pair true + slot + c.readLatency
    let event := twoPhaseBase c pair false + mapAt c slot
    (circuitAt c trace vendorInitial time).origin = some event ∧
    (circuitAt c trace vendorInitial time).data =
      (List.range c.lanes).map (encodeLanes c (trace event).data) ∧
    (circuitAt c trace vendorInitial time).valid = true := by
  dsimp only
  have delivered := two_output_of_raw c stages trace vendorInitial _ _
    (two_even_raw_gather c stages trace vendorInitial enabled quiet ranged involution
      pair slot bound)
  refine ⟨delivered.1, delivered.2, ?_⟩
  simpa only [Nat.add_assoc] using
    two_service_valid c stages trace vendorInitial enabled (twoPhaseBase c pair true + slot)

/-- Every odd input frame is delivered in gather order during the following even frame. -/
theorem two_odd_frame_delivery (c : Resolved) (stages : TwoServiceStages c)
    (trace : Nat → Input) (vendorInitial : Nat → LaneData)
    (enabled : ∀ time, (trace time).en = true)
    (quiet : ∀ time, (trace time).sync = false)
    (ranged : ∀ index, index < frameLength c → mapAt c index < frameLength c)
    (involution : ∀ slot, slot < frameLength c → mapAt c (mapAt c slot) = slot)
    (pair slot : Nat) (bound : slot < frameLength c) :
    let time := dataWriteDelay c + twoPhaseBase c (pair + 1) false + slot + c.readLatency
    let event := twoPhaseBase c pair true + mapAt c slot
    (circuitAt c trace vendorInitial time).origin = some event ∧
    (circuitAt c trace vendorInitial time).data =
      (List.range c.lanes).map (encodeLanes c (trace event).data) ∧
    (circuitAt c trace vendorInitial time).valid = true := by
  dsimp only
  have delivered := two_output_of_raw c stages trace vendorInitial _ _
    (two_odd_raw_gather c stages trace vendorInitial enabled quiet ranged involution
      pair slot bound)
  refine ⟨delivered.1, delivered.2, ?_⟩
  simpa only [Nat.add_assoc] using
    two_service_valid c stages trace vendorInitial enabled (twoPhaseBase c (pair + 1) false + slot)

/-- Input-only unbounded progress: every enabled original event is delivered with
its exact encoded lane vector and original event ID, including equal payloads. -/
theorem two_continuous_every_event (c : Resolved) (stages : TwoServiceStages c)
    (trace : Nat → Input) (vendorInitial : Nat → LaneData)
    (positive : 0 < frameLength c)
    (enabled : ∀ time, (trace time).en = true)
    (quiet : ∀ time, (trace time).sync = false)
    (ranged : ∀ index, index < frameLength c → mapAt c index < frameLength c)
    (involution : ∀ slot, slot < frameLength c → mapAt c (mapAt c slot) = slot)
    (event : Nat) :
    ∃ time, (circuitAt c trace vendorInitial time).origin = some event ∧
      (circuitAt c trace vendorInitial time).data =
        (List.range c.lanes).map (encodeLanes c (trace event).data) ∧
      (circuitAt c trace vendorInitial time).valid = true := by
  let pair := event / (2 * frameLength c)
  let remainder := event % (2 * frameLength c)
  have partition : pair * (2 * frameLength c) + remainder = event := by
    simpa [pair, remainder, Nat.mul_comm, Nat.add_comm] using
      Nat.mod_add_div event (2 * frameLength c)
  have range : remainder < 2 * frameLength c := Nat.mod_lt _ (by omega)
  by_cases first : remainder < frameLength c
  · have gathered := two_even_frame_delivery c stages trace vendorInitial enabled quiet
      ranged involution pair (mapAt c remainder) (ranged remainder first)
    dsimp only at gathered
    rw [involution remainder first] at gathered
    have eventEq : twoPhaseBase c pair false + remainder = event := by
      simpa [twoPhaseBase] using partition
    rw [eventEq] at gathered
    exact ⟨_, gathered⟩
  · have second : remainder - frameLength c < frameLength c := by omega
    have gathered := two_odd_frame_delivery c stages trace vendorInitial enabled quiet
      ranged involution pair (mapAt c (remainder - frameLength c))
        (ranged _ second)
    dsimp only at gathered
    rw [involution _ second] at gathered
    have eventEq : twoPhaseBase c pair true + (remainder - frameLength c) = event := by
      simp only [twoPhaseBase, ite_true]
      omega
    rw [eventEq] at gathered
    exact ⟨_, gathered⟩

theorem two_service_stages_of_resolved (raw : RawConfig) (c : Resolved)
    (resolved : resolve raw = .ready c) (mode : c.mode = .inplaceTwo) : TwoServiceStages c :=
  ⟨mode, resolved_two_pre_delay raw c resolved mode⟩

/-- All static map and stage premises are discharged by successful source resolution. -/
theorem resolved_two_continuous_every_event (raw : RawConfig) (c : Resolved)
    (resolved : resolve raw = .ready c) (mode : c.mode = .inplaceTwo)
    (trace : Nat → Input) (vendorInitial : Nat → LaneData)
    (enabled : ∀ time, (trace time).en = true)
    (quiet : ∀ time, (trace time).sync = false) (event : Nat) :
    ∃ time, (circuitAt c trace vendorInitial time).origin = some event ∧
      (circuitAt c trace vendorInitial time).data =
        (List.range c.lanes).map (encodeLanes c (trace event).data) ∧
      (circuitAt c trace vendorInitial time).valid = true :=
  two_continuous_every_event c (two_service_stages_of_resolved raw c resolved mode)
    trace vendorInitial (resolve_wellFormed raw c resolved).1.1 enabled quiet
    (fun index bound => (resolved_two_map_involution raw c resolved mode index bound).1)
    (fun index bound => (resolved_two_map_involution raw c resolved mode index bound).2) event

theorem resolved_two_even_frame_delivery (raw : RawConfig) (c : Resolved)
    (resolved : resolve raw = .ready c) (mode : c.mode = .inplaceTwo)
    (trace : Nat → Input) (vendorInitial : Nat → LaneData)
    (enabled : ∀ time, (trace time).en = true)
    (quiet : ∀ time, (trace time).sync = false)
    (pair slot : Nat) (bound : slot < frameLength c) :
    let time := dataWriteDelay c + twoPhaseBase c pair true + slot + c.readLatency
    let event := twoPhaseBase c pair false + mapAt c slot
    (circuitAt c trace vendorInitial time).origin = some event ∧
    (circuitAt c trace vendorInitial time).data =
      (List.range c.lanes).map (encodeLanes c (trace event).data) ∧
    (circuitAt c trace vendorInitial time).valid = true :=
  two_even_frame_delivery c (two_service_stages_of_resolved raw c resolved mode)
    trace vendorInitial enabled quiet
    (fun index h => (resolved_two_map_involution raw c resolved mode index h).1)
    (fun index h => (resolved_two_map_involution raw c resolved mode index h).2) pair slot bound

theorem resolved_two_odd_frame_delivery (raw : RawConfig) (c : Resolved)
    (resolved : resolve raw = .ready c) (mode : c.mode = .inplaceTwo)
    (trace : Nat → Input) (vendorInitial : Nat → LaneData)
    (enabled : ∀ time, (trace time).en = true)
    (quiet : ∀ time, (trace time).sync = false)
    (pair slot : Nat) (bound : slot < frameLength c) :
    let time := dataWriteDelay c + twoPhaseBase c (pair + 1) false + slot + c.readLatency
    let event := twoPhaseBase c pair true + mapAt c slot
    (circuitAt c trace vendorInitial time).origin = some event ∧
    (circuitAt c trace vendorInitial time).data =
      (List.range c.lanes).map (encodeLanes c (trace event).data) ∧
    (circuitAt c trace vendorInitial time).valid = true :=
  two_odd_frame_delivery c (two_service_stages_of_resolved raw c resolved mode)
    trace vendorInitial enabled quiet
    (fun index h => (resolved_two_map_involution raw c resolved mode index h).1)
    (fun index h => (resolved_two_map_involution raw c resolved mode index h).2) pair slot bound

theorem resolved_two_even_no_duplicate (raw : RawConfig) (c : Resolved)
    (resolved : resolve raw = .ready c) (mode : c.mode = .inplaceTwo)
    (trace : Nat → Input) (vendorInitial : Nat → LaneData)
    (enabled : ∀ time, (trace time).en = true)
    (quiet : ∀ time, (trace time).sync = false)
    (pair first second : Nat) (firstBound : first < frameLength c)
    (secondBound : second < frameLength c)
    (same :
      (circuitAt c trace vendorInitial
        (dataWriteDelay c + twoPhaseBase c pair true + first + c.readLatency)).origin =
      (circuitAt c trace vendorInitial
        (dataWriteDelay c + twoPhaseBase c pair true + second + c.readLatency)).origin) :
    first = second := by
  rw [(resolved_two_even_frame_delivery raw c resolved mode trace vendorInitial enabled quiet
      pair first firstBound).1,
    (resolved_two_even_frame_delivery raw c resolved mode trace vendorInitial enabled quiet
      pair second secondBound).1] at same
  have mapped := Nat.add_left_cancel (Option.some.inj same)
  have applied := congrArg (mapAt c) mapped
  simpa only [(resolved_two_map_involution raw c resolved mode first firstBound).2,
    (resolved_two_map_involution raw c resolved mode second secondBound).2] using applied

theorem resolved_two_odd_no_duplicate (raw : RawConfig) (c : Resolved)
    (resolved : resolve raw = .ready c) (mode : c.mode = .inplaceTwo)
    (trace : Nat → Input) (vendorInitial : Nat → LaneData)
    (enabled : ∀ time, (trace time).en = true)
    (quiet : ∀ time, (trace time).sync = false)
    (pair first second : Nat) (firstBound : first < frameLength c)
    (secondBound : second < frameLength c)
    (same :
      (circuitAt c trace vendorInitial
        (dataWriteDelay c + twoPhaseBase c (pair + 1) false + first + c.readLatency)).origin =
      (circuitAt c trace vendorInitial
        (dataWriteDelay c + twoPhaseBase c (pair + 1) false + second + c.readLatency)).origin) :
    first = second := by
  rw [(resolved_two_odd_frame_delivery raw c resolved mode trace vendorInitial enabled quiet
      pair first firstBound).1,
    (resolved_two_odd_frame_delivery raw c resolved mode trace vendorInitial enabled quiet
      pair second secondBound).1] at same
  have mapped := Nat.add_left_cancel (Option.some.inj same)
  have applied := congrArg (mapAt c) mapped
  simpa only [(resolved_two_map_involution raw c resolved mode first firstBound).2,
    (resolved_two_map_involution raw c resolved mode second secondBound).2] using applied

end Casper.ReorderFamily
