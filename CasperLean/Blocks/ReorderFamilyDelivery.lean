import CasperLean.Blocks.ReorderFamilyContract

/-!
Circuit-level event provenance and productive operation.

The general delivery theorem identifies an actual enabled input clock for every
reported output origin, with exactly that event's encoded payload. The productive
specialization uses a source-resolved singleton identity configuration and proves
delivery at every clock after fill, for arbitrary payloads and sync history under
continuous enable. It assumes neither desired outputs nor a memory-write schedule.
-/

namespace Casper.ReorderFamily

theorem writesBefore_member {κ α : Type} (writes : Nat → Option (Write κ α))
    (time : Nat) (event : Write κ α) (member : event ∈ writesBefore writes time) :
    ∃ writeTime, writeTime < time ∧ writes writeTime = some event := by
  rcases List.mem_filterMap.mp member with ⟨writeTime, memberTime, emitted⟩
  exact ⟨writeTime, List.mem_range.mp memberTime, emitted⟩

def deliveredCell (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (time : Nat) : Cell LaneData :=
  sourceOutputCell c trace (executionWires c trace vendorInitial) time

/-- An output with provenance comes from an enabled input event, including its
exact payload. Equal payloads never erase the distinction between input clocks. -/
theorem delivered_cell_has_input (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (time eventId : Nat)
    (produced : (deliveredCell c trace vendorInitial time).origin = some eventId) :
    (trace eventId).en = true ∧
    (deliveredCell c trace vendorInitial time).value = encodeLanes c (trace eventId).data := by
  let delay := c.readLatency + if c.mode == .doubleBuffer then 1 else 0
  by_cases early : time < delay
  · simp [deliveredCell, sourceOutputCell, clockDelay, delay, early] at produced
  · let readTime := time - delay
    let address := physicalReadAddress c (actualSample c trace vendorInitial readTime).physical
    let writes := fun k => (actualSample c trace vendorInitial k).dataWrite
    have cellEq : deliveredCell c trace vendorInitial time =
        (stateAt c trace vendorInitial readTime).dataMemory address := by
      change clockDelay (⟨zeroData c (trace 0), none⟩ : Cell LaneData) delay
        (fun k => (actualSample c trace vendorInitial k).rawData) time = _
      rw [clockDelay, ite_eq_right]
      · rfl
      · intro h; exact False.elim (early h)
    have historyEq : deliveredCell c trace vendorInitial time =
        historyCell (initialDataMemory c (trace 0) vendorInitial) writes readTime address := by
      rw [cellEq]
      exact dataMemory_history_contract c trace vendorInitial readTime address
    cases found : latestWrite (writesBefore writes readTime) address with
    | none =>
        rw [historyEq] at produced
        simp [historyCell, found, initialDataMemory] at produced
    | some event =>
        have eventEq : deliveredCell c trace vendorInitial time =
            (⟨event.value, some event.eventId⟩ : Cell LaneData) := by
          simpa [historyCell, found] using historyEq
        have identityEq : event.eventId = eventId := by
          rw [eventEq] at produced
          exact Option.some.inj produced
        have member := (latestWrite_some_mem (writesBefore writes readTime) address event found).1
        rcases writesBefore_member writes readTime event member with
          ⟨writeTime, _, emitted⟩
        have written := written_input_identity c trace vendorInitial writeTime event emitted
        have sourceClock : writeTime - dataWriteDelay c = eventId :=
          written.2.2.1.symm.trans identityEq
        constructor
        · simpa only [sourceClock] using written.2.1
        · rw [eventEq]
          simpa only [sourceClock] using written.2.2.2

/-- General public-output provenance, for every configuration, control trace,
initial memory and clock. No validity or ideal permutation premise is used. -/
theorem output_has_input_event (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (time eventId : Nat)
    (produced : (circuitAt c trace vendorInitial time).origin = some eventId) :
    (trace eventId).en = true ∧
    (circuitAt c trace vendorInitial time).data =
      (List.range c.lanes).map (encodeLanes c (trace eventId).data) := by
  have contract := circuit_refines_source c trace vendorInitial
  have sourceOrigin : (deliveredCell c trace vendorInitial time).origin = some eventId := by
    have originEq := contract.outputOrigin_eq time
    change (circuitAt c trace vendorInitial time).origin =
      (deliveredCell c trace vendorInitial time).origin at originEq
    exact originEq.symm.trans produced
  have delivered := delivered_cell_has_input c trace vendorInitial time eventId sourceOrigin
  refine ⟨delivered.1, ?_⟩
  have dataEq := contract.outputData_eq time
  change (circuitAt c trace vendorInitial time).data =
    (List.range c.lanes).map (deliveredCell c trace vendorInitial time).value at dataEq
  rw [delivered.2] at dataEq
  exact dataEq

def deliveryIdentityConfig : Resolved := resolveEmission (makeRawPlan identityWitness 1)

def continuousInput (synchronization : Nat → Bool) (payload : Nat → LaneData)
    (time : Nat) : Input :=
  ⟨synchronization time, true, payload time⟩

theorem delivery_identity_is_resolved :
    resolve identityWitness = .ready deliveryIdentityConfig :=
  identity_zero_buffer_resolves

theorem delivery_identity_positive_size :
    0 < frameLength deliveryIdentityConfig ∧ 0 < deliveryIdentityConfig.lanes := by decide

theorem singleton_sample_write (synchronization : Nat → Bool)
    (payload : Nat → LaneData) (vendorInitial : Nat → LaneData) (time : Nat) :
    (actualSample deliveryIdentityConfig (continuousInput synchronization payload)
      vendorInitial (time + 2)).dataWrite =
      some (⟨(false, 0), payload time, time⟩ : Write Address LaneData) := by
  have contract := circuit_refines_source deliveryIdentityConfig
    (continuousInput synchronization payload) vendorInitial
  have hEn : (actualSample deliveryIdentityConfig (continuousInput synchronization payload)
      vendorInitial (time + 2)).physical.enabled = true := by
    rw [physical_enable_exact]
    change clockDelay false 2 (fun _ => true) (time + 2) = true
    have hge : ¬ time + 2 < 2 := by omega
    simp [clockDelay, hge]
  have hData : (actualSample deliveryIdentityConfig (continuousInput synchronization payload)
      vendorInitial (time + 2)).physical.data = payload time := by
    rw [physical_data_exact]
    change clockDelay (zeroData deliveryIdentityConfig (continuousInput synchronization payload 0)) 2
      (fun k => encodeLanes deliveryIdentityConfig (payload k)) (time + 2) = payload time
    have hge : ¬ time + 2 < 2 := by omega
    simp only [clockDelay, hge, ite_false, Nat.add_sub_cancel]
    funext lane
    rfl
  change dataWriteAt deliveryIdentityConfig (time + 2)
    (actualSample deliveryIdentityConfig (continuousInput synchronization payload)
      vendorInitial (time + 2)).physical = _
  unfold dataWriteAt
  rw [hEn]
  simp only [ite_true, hData]
  have hAddr : physicalWriteAddress deliveryIdentityConfig
      (actualSample deliveryIdentityConfig (continuousInput synchronization payload)
        vendorInitial (time + 2)).physical = (false, 0) := by
    change (false, (actualSample deliveryIdentityConfig (continuousInput synchronization payload)
      vendorInitial (time + 2)).physical.writeAddress % 1) = (false, 0)
    rw [Nat.mod_one]
  have hSub : time + 2 - dataWriteDelay deliveryIdentityConfig = time := by
    change time + 2 - 2 = time; omega
  rw [hAddr, hSub]

theorem singleton_sample_read (fill : LaneData) (s : State)
    (time : Nat) (input : Input) :
    (sampleAt deliveryIdentityConfig fill time input s).rawData =
      s.dataMemory (false, 0) := by
  change s.dataMemory (false, (sampleAt deliveryIdentityConfig fill time input s).physical.readAddress % 1) = _
  rw [Nat.mod_one]

theorem singleton_memory_after_clock (synchronization : Nat → Bool)
    (payload : Nat → LaneData) (vendorInitial : Nat → LaneData) (time : Nat) :
    (stateAt deliveryIdentityConfig (continuousInput synchronization payload)
      vendorInitial (time + 3)).dataMemory (false, 0) =
        (⟨payload time, some time⟩ : Cell LaneData) := by
  have hsucc : time + 3 = (time + 2) + 1 := by omega
  rw [hsucc, stateAt_dataMemory_succ]
  have actualWrite := singleton_sample_write synchronization payload vendorInitial time
  change memoryTick (stateAt deliveryIdentityConfig (continuousInput synchronization payload)
    vendorInitial (time + 2)).dataMemory
    (actualSample deliveryIdentityConfig (continuousInput synchronization payload)
      vendorInitial (time + 2)).dataWrite (false, 0) = _
  rw [actualWrite]
  change memoryStep (stateAt deliveryIdentityConfig (continuousInput synchronization payload)
    vendorInitial (time + 2)).dataMemory ⟨(false, 0), payload time, time⟩ (false, 0) = _
  exact memory_step_same _ _

theorem singleton_delivered_cell (synchronization : Nat → Bool)
    (payload : Nat → LaneData) (vendorInitial : Nat → LaneData) (time : Nat) :
    deliveredCell deliveryIdentityConfig (continuousInput synchronization payload)
      vendorInitial (time + 3) = (⟨payload time, some time⟩ : Cell LaneData) := by
  change clockDelay
    (⟨zeroData deliveryIdentityConfig (continuousInput synchronization payload 0), none⟩ :
      Cell LaneData) 0
    (fun k => (actualSample deliveryIdentityConfig (continuousInput synchronization payload)
      vendorInitial k).rawData) (time + 3) = _
  simp only [clockDelay, Nat.not_lt_zero, ite_false, Nat.sub_zero]
  change (sampleAt deliveryIdentityConfig
    (zeroData deliveryIdentityConfig (continuousInput synchronization payload 0)) (time + 3)
    (continuousInput synchronization payload (time + 3))
    (stateAt deliveryIdentityConfig (continuousInput synchronization payload)
      vendorInitial (time + 3))).rawData = _
  rw [singleton_sample_read]
  exact singleton_memory_after_clock synchronization payload vendorInitial time

/-- Useful operation for all payloads and all clocks, on a positive-size,
source-resolved configuration. Arbitrary sync pulses do not flush identity data. -/
theorem singleton_identity_every_clock (synchronization : Nat → Bool)
    (payload : Nat → LaneData) (vendorInitial : Nat → LaneData) (time : Nat) :
    (circuitAt deliveryIdentityConfig (continuousInput synchronization payload)
      vendorInitial (time + 3)).origin = some time ∧
    (circuitAt deliveryIdentityConfig (continuousInput synchronization payload)
      vendorInitial (time + 3)).data = [payload time 0] ∧
    (circuitAt deliveryIdentityConfig (continuousInput synchronization payload)
      vendorInitial (time + 3)).valid = true := by
  have contract := circuit_refines_source deliveryIdentityConfig
    (continuousInput synchronization payload) vendorInitial
  have cell := singleton_delivered_cell synchronization payload vendorInitial time
  refine ⟨?_, ?_, ?_⟩
  · have originEq := contract.outputOrigin_eq (time + 3)
    change (circuitAt deliveryIdentityConfig (continuousInput synchronization payload)
      vendorInitial (time + 3)).origin =
        (deliveredCell deliveryIdentityConfig (continuousInput synchronization payload)
          vendorInitial (time + 3)).origin at originEq
    rw [cell] at originEq
    exact originEq
  · have dataEq := contract.outputData_eq (time + 3)
    change (circuitAt deliveryIdentityConfig (continuousInput synchronization payload)
      vendorInitial (time + 3)).data =
        [(deliveredCell deliveryIdentityConfig (continuousInput synchronization payload)
          vendorInitial (time + 3)).value 0] at dataEq
    rw [cell] at dataEq
    exact dataEq
  · rw [public_valid_exact]
    change clockDelay false 2 (fun _ => true) (time + 3) = true
    have afterFill : ¬time + 3 < 2 := by omega
    simp [clockDelay, afterFill]

theorem singleton_no_event_loss (synchronization : Nat → Bool)
    (payload : Nat → LaneData) (vendorInitial : Nat → LaneData) (eventId : Nat) :
    ∃ outputTime,
      (circuitAt deliveryIdentityConfig (continuousInput synchronization payload)
        vendorInitial outputTime).origin = some eventId := by
  exact ⟨eventId + 3,
    (singleton_identity_every_clock synchronization payload vendorInitial eventId).1⟩

theorem singleton_no_duplicate_event (synchronization : Nat → Bool)
    (payload : Nat → LaneData) (vendorInitial : Nat → LaneData) (first second : Nat)
    (same :
      (circuitAt deliveryIdentityConfig (continuousInput synchronization payload)
        vendorInitial (first + 3)).origin =
      (circuitAt deliveryIdentityConfig (continuousInput synchronization payload)
        vendorInitial (second + 3)).origin) : first = second := by
  rw [(singleton_identity_every_clock synchronization payload vendorInitial first).1,
    (singleton_identity_every_clock synchronization payload vendorInitial second).1] at same
  exact Option.some.inj same

end Casper.ReorderFamily
