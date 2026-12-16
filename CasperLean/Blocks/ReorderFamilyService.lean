import CasperLean.Blocks.ReorderFamilyContract
import CasperLean.Blocks.ReorderFamilyFrames

/-!
Input-side service bridge for every positive-size identity drawing.

Continuous input enable is the only service condition. Synchronization and
payloads remain arbitrary. The proof derives the physical counter and write
schedule, bridges actual circuit memory to finite bank fills, and obtains
unbounded exact event delivery. No internal memory schedule is a hypothesis.
-/

namespace Casper.ReorderFamily

theorem identity_encode_lanes (c : Resolved) (data : LaneData) (mode : c.mode = .identity) :
    encodeLanes c data = data := by
  funext lane
  simp [encodeLanes, encodeData, isWide, mode_beq_eq_decide, mode]

theorem identity_memory_stage (c : Resolved) (mode : c.mode = .identity)
    (fan : c.writeFanLatency = 0) : memoryInputStage c = 0 := by
  simp [memoryInputStage, doubleInputStage, mode_beq_eq_decide, mode, fan]

theorem identity_write_delay (c : Resolved) (mode : c.mode = .identity)
    (fan : c.writeFanLatency = 0) : dataWriteDelay c = inputDelay c := by
  simp [dataWriteDelay, identity_memory_stage c mode fan]

theorem mod_increment (value modulus : Nat) :
    (value % modulus + 1) % modulus = (value + 1) % modulus := by
  rw [Nat.add_mod (value % modulus) 1 modulus, Nat.mod_mod,
    ← Nat.add_mod value 1 modulus]

theorem identity_counter_continuous (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (mode : c.mode = .identity)
    (enabled : ∀ time, (trace time).en = true) (time : Nat) :
    (stateAt c trace vendorInitial time).identityCounter =
      (time - inputDelay c) % frameLength c := by
  have contract := circuit_refines_source c trace vendorInitial
  induction time with
  | zero => simp [stateAt, initialState]
  | succ time ih =>
    change (executionWires c trace vendorInitial).identityCounter (time + 1) = _
    rw [contract.identity_succ, contract.requestedEnable_eq, mode]
    change (if clockDelay false (inputDelay c) (fun k => (trace k).en) time then
        ((stateAt c trace vendorInitial time).identityCounter + 1) % frameLength c
      else (stateAt c trace vendorInitial time).identityCounter) = _
    rw [ih]
    by_cases early : time < inputDelay c
    · have old : time - inputDelay c = 0 := by omega
      have next : time + 1 - inputDelay c = 0 := by omega
      simp [clockDelay, early, old, next]
    · have next : time + 1 - inputDelay c = (time - inputDelay c) + 1 := by omega
      simp [clockDelay, early, enabled, next]

theorem identity_sample_read_address (c : Resolved) (fill : LaneData)
    (time : Nat) (input : Input) (s : State) (mode : c.mode = .identity)
    (fan : c.writeFanLatency = 0) :
    physicalReadAddress c (sampleAt c fill time input s).physical =
      (false, s.identityCounter % frameLength c) := by
  simp [sampleAt, physicalReadAddress, physicalRequest, requestAt, requestedReadAddress,
    lag, memoryInputStage, doubleInputStage, mode_beq_eq_decide, mode, fan]

theorem identity_sample_write_address (c : Resolved) (fill : LaneData)
    (time : Nat) (input : Input) (s : State) (mode : c.mode = .identity)
    (fan : c.writeFanLatency = 0) :
    physicalWriteAddress c (sampleAt c fill time input s).physical =
      (false, s.identityCounter % frameLength c) := by
  simp [sampleAt, physicalWriteAddress, physicalRequest, requestAt, requestedWriteAddress,
    requestedReadAddress, lag, memoryInputStage, doubleInputStage, mode_beq_eq_decide, mode, fan]

/-- The physical event schedule follows from input service and the counter recurrence. -/
theorem identity_actual_write (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (mode : c.mode = .identity)
    (fan : c.writeFanLatency = 0) (enabled : ∀ time, (trace time).en = true)
    (event : Nat) :
    (actualSample c trace vendorInitial (inputDelay c + event)).dataWrite =
      some (⟨(false, event % frameLength c), (trace event).data, event⟩ :
        Write Address LaneData) := by
  have ready : ¬inputDelay c + event < inputDelay c := by omega
  have physicalEnable :
      (actualSample c trace vendorInitial (inputDelay c + event)).physical.enabled = true := by
    rw [physical_enable_exact, identity_write_delay c mode fan]
    simp [clockDelay, ready, enabled]
  have physicalData :
      (actualSample c trace vendorInitial (inputDelay c + event)).physical.data =
        (trace event).data := by
    rw [physical_data_exact, identity_write_delay c mode fan]
    simp [clockDelay, ready, identity_encode_lanes c _ mode]
  have physicalAddress :
      physicalWriteAddress c (actualSample c trace vendorInitial (inputDelay c + event)).physical =
        (false, event % frameLength c) := by
    change physicalWriteAddress c
      (sampleAt c (zeroData c (trace 0)) (inputDelay c + event) (trace (inputDelay c + event))
        (stateAt c trace vendorInitial (inputDelay c + event))).physical = _
    rw [identity_sample_write_address c _ _ _ _ mode fan,
      identity_counter_continuous c trace vendorInitial mode enabled]
    simp
  change dataWriteAt c (inputDelay c + event)
    (actualSample c trace vendorInitial (inputDelay c + event)).physical = _
  simp [dataWriteAt, physicalEnable, physicalData, physicalAddress,
    identity_write_delay c mode fan]

theorem identity_actual_read (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (mode : c.mode = .identity)
    (fan : c.writeFanLatency = 0) (enabled : ∀ time, (trace time).en = true)
    (event : Nat) :
    (actualSample c trace vendorInitial (inputDelay c + event)).rawData =
      (stateAt c trace vendorInitial (inputDelay c + event)).dataMemory
        (false, event % frameLength c) := by
  change (stateAt c trace vendorInitial (inputDelay c + event)).dataMemory
    (physicalReadAddress c (actualSample c trace vendorInitial (inputDelay c + event)).physical) = _
  have physicalAddress :
      physicalReadAddress c (actualSample c trace vendorInitial (inputDelay c + event)).physical =
        (false, event % frameLength c) := by
    change physicalReadAddress c
      (sampleAt c (zeroData c (trace 0)) (inputDelay c + event) (trace (inputDelay c + event))
        (stateAt c trace vendorInitial (inputDelay c + event))).physical = _
    rw [identity_sample_read_address c _ _ _ _ mode fan,
      identity_counter_continuous c trace vendorInitial mode enabled]
    simp
  rw [physicalAddress]

theorem frame_slot_mod (frame length slot : Nat) (bound : slot < length) :
    (frame * length + slot) % length = slot := by
  simp [Nat.add_mod, Nat.mod_eq_of_lt bound]

/-- A circuit frame prefix is proved to be the chronological bank-fill executor. -/
theorem identity_frame_memory (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (mode : c.mode = .identity)
    (fan : c.writeFanLatency = 0) (enabled : ∀ time, (trace time).en = true)
    (frame count : Nat) (bound : count ≤ frameLength c) :
    (stateAt c trace vendorInitial (inputDelay c + frame * frameLength c + count)).dataMemory =
      memoryRun (stateAt c trace vendorInitial (inputDelay c + frame * frameLength c)).dataMemory
        (bankWrites false count (frame * frameLength c)
          (fun slot => (trace (frame * frameLength c + slot)).data)) := by
  revert bound
  induction count with
  | zero =>
    intro bound
    simp [bankWrites, memoryRun]
  | succ count ih =>
    intro bound
    have countBound : count < frameLength c := by omega
    have previous := ih (by omega)
    have timeEq : inputDelay c + frame * frameLength c + (count + 1) =
        (inputDelay c + frame * frameLength c + count) + 1 := by omega
    rw [timeEq, stateAt_dataMemory_succ]
    have written :
        (sampleAt c (zeroData c (trace 0)) (inputDelay c + frame * frameLength c + count)
          (trace (inputDelay c + frame * frameLength c + count))
          (stateAt c trace vendorInitial (inputDelay c + frame * frameLength c + count))).dataWrite =
        some (⟨(false, count), (trace (frame * frameLength c + count)).data,
          frame * frameLength c + count⟩ : Write Address LaneData) := by
      have actual := identity_actual_write c trace vendorInitial mode fan enabled
        (frame * frameLength c + count)
      rw [frame_slot_mod frame (frameLength c) count countBound] at actual
      simpa only [actualSample, Nat.add_assoc] using actual
    rw [written]
    change memoryStep
      (stateAt c trace vendorInitial (inputDelay c + frame * frameLength c + count)).dataMemory
      ⟨(false, count), (trace (frame * frameLength c + count)).data,
        frame * frameLength c + count⟩ = _
    rw [previous, bankWrites_succ, memory_run_snoc]

theorem bank_prefix_preserves_later {α : Type} (initial : Memory (Bool × Nat) α)
    (bank : Bool) (count firstId : Nat) (payload : Nat → α) (slot : Nat)
    (bound : count ≤ slot) :
    memoryRun initial (bankWrites bank count firstId payload) (bank, slot) = initial (bank, slot) := by
  apply memory_run_no_write
  intro event member
  change event ∈ (List.range count).map
    (fun index => (⟨(bank, index), payload index, firstId + index⟩ : Write (Bool × Nat) α)) at member
  rcases List.mem_map.mp member with ⟨index, memberIndex, sameEvent⟩
  subst event
  intro sameAddress
  have sameSlot := congrArg Prod.snd sameAddress
  change slot = index at sameSlot
  have earlier := List.mem_range.mp memberIndex
  omega

theorem identity_raw_previous_frame (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (mode : c.mode = .identity)
    (fan : c.writeFanLatency = 0) (enabled : ∀ time, (trace time).en = true)
    (frame slot : Nat) (bound : slot < frameLength c) :
    (actualSample c trace vendorInitial
      (inputDelay c + (frame + 1) * frameLength c + slot)).rawData =
        (⟨(trace (frame * frameLength c + slot)).data,
          some (frame * frameLength c + slot)⟩ : Cell LaneData) := by
  have timeEq : inputDelay c + (frame + 1) * frameLength c + slot =
      inputDelay c + ((frame + 1) * frameLength c + slot) := by omega
  rw [timeEq, identity_actual_read c trace vendorInitial mode fan enabled,
    frame_slot_mod (frame + 1) (frameLength c) slot bound, ← timeEq]
  rw [identity_frame_memory c trace vendorInitial mode fan enabled (frame + 1) slot (by omega)]
  rw [bank_prefix_preserves_later _ false slot _ _ slot (Nat.le_refl slot)]
  have boundary : inputDelay c + (frame + 1) * frameLength c =
      inputDelay c + frame * frameLength c + frameLength c := by
    simp [Nat.add_mul, Nat.add_assoc]
  rw [boundary, identity_frame_memory c trace vendorInitial mode fan enabled frame
    (frameLength c) (Nat.le_refl _)]
  exact bank_fill_lookup _ false (frameLength c) (frame * frameLength c)
    (fun index => (trace (frame * frameLength c + index)).data) slot bound

theorem identity_source_output_cell (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (mode : c.mode = .identity)
    (fan : c.writeFanLatency = 0) (enabled : ∀ time, (trace time).en = true)
    (frame slot : Nat) (bound : slot < frameLength c) :
    sourceOutputCell c trace (executionWires c trace vendorInitial)
      (inputDelay c + (frame + 1) * frameLength c + slot + c.readLatency) =
        (⟨(trace (frame * frameLength c + slot)).data,
          some (frame * frameLength c + slot)⟩ : Cell LaneData) := by
  unfold sourceOutputCell
  rw [mode]
  change clockDelay (⟨zeroData c (trace 0), none⟩ : Cell LaneData) c.readLatency
    (fun k => (actualSample c trace vendorInitial k).rawData)
    (inputDelay c + (frame + 1) * frameLength c + slot + c.readLatency) = _
  have afterFill : ¬inputDelay c + (frame + 1) * frameLength c + slot + c.readLatency <
      c.readLatency := by omega
  simp only [clockDelay, afterFill, ite_false, Nat.add_sub_cancel]
  exact identity_raw_previous_frame c trace vendorInitial mode fan enabled frame slot bound

/-- Every slot of every frame is delivered, with exact source event and payload,
under continuous input enable. Sync is completely unconstrained. -/
theorem identity_frame_delivery (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (mode : c.mode = .identity)
    (fan : c.writeFanLatency = 0) (enabled : ∀ time, (trace time).en = true)
    (frame slot : Nat) (bound : slot < frameLength c) :
    let time := inputDelay c + (frame + 1) * frameLength c + slot + c.readLatency
    (circuitAt c trace vendorInitial time).origin = some (frame * frameLength c + slot) ∧
    (circuitAt c trace vendorInitial time).data =
      (List.range c.lanes).map (trace (frame * frameLength c + slot)).data ∧
    (circuitAt c trace vendorInitial time).valid = true := by
  dsimp only
  have contract := circuit_refines_source c trace vendorInitial
  have cell := identity_source_output_cell c trace vendorInitial mode fan enabled frame slot bound
  refine ⟨?_, ?_, ?_⟩
  · have originEq := contract.outputOrigin_eq
      (inputDelay c + (frame + 1) * frameLength c + slot + c.readLatency)
    change (circuitAt c trace vendorInitial _).origin = (sourceOutputCell c trace
      (executionWires c trace vendorInitial) _).origin at originEq
    rw [cell] at originEq
    exact originEq
  · have dataEq := contract.outputData_eq
      (inputDelay c + (frame + 1) * frameLength c + slot + c.readLatency)
    change (circuitAt c trace vendorInitial _).data = (List.range c.lanes).map
      (sourceOutputCell c trace (executionWires c trace vendorInitial) _).value at dataEq
    rw [cell] at dataEq
    exact dataEq
  · rw [public_valid_exact]
    have delays : outputDelay c = inputDelay c + c.readLatency := by
      simp [outputDelay, postDelay, doubleExtra, mode_beq_eq_decide, mode, fan]
    rw [delays]
    have afterFill : ¬inputDelay c + (frame + 1) * frameLength c + slot + c.readLatency <
        inputDelay c + c.readLatency := by omega
    simp [clockDelay, afterFill, enabled]

/-- Input-only progress for arbitrary positive identity frame sizes and arbitrary
resolved input/output latency choices; every event has this exact delivery clock. -/
theorem identity_continuous_delivery (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (mode : c.mode = .identity)
    (fan : c.writeFanLatency = 0) (positive : 0 < frameLength c)
    (enabled : ∀ time, (trace time).en = true) (event : Nat) :
    let time := inputDelay c + frameLength c + event + c.readLatency
    (circuitAt c trace vendorInitial time).origin = some event ∧
    (circuitAt c trace vendorInitial time).data = (List.range c.lanes).map (trace event).data ∧
    (circuitAt c trace vendorInitial time).valid = true := by
  have partition : event / frameLength c * frameLength c + event % frameLength c = event := by
    simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div event (frameLength c)
  have delivered := identity_frame_delivery c trace vendorInitial mode fan enabled
    (event / frameLength c) (event % frameLength c) (Nat.mod_lt _ positive)
  dsimp only at delivered ⊢
  have clockEq :
      inputDelay c + (event / frameLength c + 1) * frameLength c +
        event % frameLength c + c.readLatency =
      inputDelay c + frameLength c + event + c.readLatency := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [clockEq, partition] at delivered
  exact delivered

theorem identity_delivery_unique (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (mode : c.mode = .identity)
    (fan : c.writeFanLatency = 0) (positive : 0 < frameLength c)
    (enabled : ∀ time, (trace time).en = true) (first second : Nat)
    (same :
      (circuitAt c trace vendorInitial
        (inputDelay c + frameLength c + first + c.readLatency)).origin =
      (circuitAt c trace vendorInitial
        (inputDelay c + frameLength c + second + c.readLatency)).origin) :
    first = second := by
  rw [(identity_continuous_delivery c trace vendorInitial mode fan positive enabled first).1,
    (identity_continuous_delivery c trace vendorInitial mode fan positive enabled second).1] at same
  exact Option.some.inj same

/-- The public ready-configuration result has no extra static stage premise. -/
theorem resolved_identity_continuous_delivery (raw : RawConfig) (c : Resolved)
    (resolved : resolve raw = .ready c) (mode : c.mode = .identity)
    (trace : Nat → Input) (vendorInitial : Nat → LaneData)
    (enabled : ∀ time, (trace time).en = true) (event : Nat) :
    let time := inputDelay c + frameLength c + event + c.readLatency
    (circuitAt c trace vendorInitial time).origin = some event ∧
    (circuitAt c trace vendorInitial time).data = (List.range c.lanes).map (trace event).data ∧
    (circuitAt c trace vendorInitial time).valid = true :=
  identity_continuous_delivery c trace vendorInitial mode
    (resolved_identity_fan_zero raw c resolved mode) (resolve_wellFormed raw c resolved).1.1
    enabled event

end Casper.ReorderFamily
