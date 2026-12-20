import CasperLean.Core.Ports
import CasperLean.Blocks.ReorderFamilyCircuit

/-!
Independent clock-indexed wire equations and history specifications for reorder.
The specification uses clock subtraction and a backwards latest-write search.
It never executes the state transition or reads the executable pipeline list.
-/

namespace Casper.ReorderFamily

def clockDelay {α : Type} (fill : α) (delay : Nat) (signal : Nat → α) (time : Nat) : α :=
  if time < delay then fill else signal (time - delay)

def historyBefore (signal : Nat → Snapshot) : Nat → List Snapshot
  | 0 => []
  | time + 1 => signal time :: historyBefore signal time

theorem historyBefore_length (signal : Nat → Snapshot) (time : Nat) :
    (historyBefore signal time).length = time := by
  induction time with
  | zero => rfl
  | succ time ih => simp [historyBefore, ih]

theorem historyBefore_getElem (signal : Nat → Snapshot) (time index : Nat) :
    (historyBefore signal time)[index]? =
      if index < time then some (signal (time - 1 - index)) else none := by
  induction time generalizing index with
  | zero => simp [historyBefore]
  | succ time ih =>
    cases index with
    | zero => simp [historyBefore]
    | succ index =>
      have arithmetic : time - (index + 1) = time - 1 - index := by omega
      simp [historyBefore, ih, arithmetic]

theorem lag_historyBefore {α : Type} (fill : α) (delay : Nat)
    (signal : Nat → Snapshot) (extract : Snapshot → α) (time : Nat) :
    lag fill delay (extract (signal time)) (historyBefore signal time) extract =
      clockDelay fill delay (fun k => extract (signal k)) time := by
  cases delay with
  | zero => simp [lag, clockDelay]
  | succ delay =>
    by_cases present : delay < time
    · have ready : ¬time < delay + 1 := by omega
      have arithmetic : time - 1 - delay = time - (delay + 1) := by omega
      simp [lag, historyBefore_getElem, clockDelay, present, ready, arithmetic]
    · have startup : time < delay + 1 := by omega
      simp [lag, historyBefore_getElem, clockDelay, present, startup]

def actualSample (c : Resolved) (trace : Nat → Input) (vendorInitial : Nat → LaneData)
    (time : Nat) : Snapshot :=
  sampleAt c (zeroData c (trace 0)) time (trace time) (stateAt c trace vendorInitial time)

theorem state_history (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (time : Nat) :
    (stateAt c trace vendorInitial time).history =
      historyBefore (actualSample c trace vendorInitial) time := by
  induction time with
  | zero => rfl
  | succ time ih =>
    rw [stateAt_history_succ, ih]
    rfl

theorem state_history_length (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (time : Nat) :
    (stateAt c trace vendorInitial time).history.length = time := by
  rw [state_history, historyBefore_length]

theorem lag_actual {α : Type} (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (fill : α) (delay : Nat)
    (extract : Snapshot → α) (time : Nat) :
    lag fill delay (extract (actualSample c trace vendorInitial time))
      (stateAt c trace vendorInitial time).history extract =
      clockDelay fill delay (fun k => extract (actualSample c trace vendorInitial k)) time := by
  rw [state_history]
  exact lag_historyBefore fill delay (actualSample c trace vendorInitial) extract time

theorem lag_actual_current {α : Type} (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (fill : α) (delay : Nat) (current : α)
    (extract : Snapshot → α) (time : Nat)
    (same : current = extract (actualSample c trace vendorInitial time)) :
    lag fill delay current (stateAt c trace vendorInitial time).history extract =
      clockDelay fill delay (fun k => extract (actualSample c trace vendorInitial k)) time := by
  rw [same]
  exact lag_actual c trace vendorInitial fill delay extract time

def writesBefore {κ α : Type} (signal : Nat → Option (Write κ α)) (time : Nat) :
    List (Write κ α) :=
  (List.range time).filterMap signal

theorem writesBefore_succ {κ α : Type} (signal : Nat → Option (Write κ α)) (time : Nat) :
    writesBefore signal (time + 1) = writesBefore signal time ++ (signal time).toList := by
  cases atTime : signal time <;> simp [writesBefore, List.range_succ, atTime]

theorem memory_run_optional {κ α : Type} [DecidableEq κ] (initial : Memory κ α)
    (history : List (Write κ α)) (event : Option (Write κ α)) :
    memoryRun initial (history ++ event.toList) = memoryTick (memoryRun initial history) event := by
  rw [memory_run_append]
  cases event <;> rfl

theorem state_dataMemory (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (time : Nat) :
    (stateAt c trace vendorInitial time).dataMemory =
      memoryRun (initialDataMemory c (trace 0) vendorInitial)
        (writesBefore (fun k => (actualSample c trace vendorInitial k).dataWrite) time) := by
  induction time with
  | zero => rfl
  | succ time ih =>
    change memoryTick (stateAt c trace vendorInitial time).dataMemory
      (actualSample c trace vendorInitial time).dataWrite = _
    rw [ih, writesBefore_succ, memory_run_optional]

theorem state_currentMap (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (time : Nat) :
    (stateAt c trace vendorInitial time).currentMap =
      memoryRun (initialMapMemory c)
        (writesBefore (fun k => (actualSample c trace vendorInitial k).mapWrite) time) := by
  induction time with
  | zero => rfl
  | succ time ih =>
    change memoryTick (stateAt c trace vendorInitial time).currentMap
      (actualSample c trace vendorInitial time).mapWrite = _
    rw [ih, writesBefore_succ, memory_run_optional]

/-- This specification performs only a backwards history search, never a memory update. -/
def historyCell {κ α : Type} [DecidableEq κ] (initial : Memory κ α)
    (writes : Nat → Option (Write κ α)) (time : Nat) (address : κ) : Cell α :=
  match latestWrite (writesBefore writes time) address with
  | none => initial address
  | some event => ⟨event.value, some event.eventId⟩

theorem dataMemory_history_contract (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (time : Nat) (address : Address) :
    (stateAt c trace vendorInitial time).dataMemory address =
      historyCell (initialDataMemory c (trace 0) vendorInitial)
        (fun k => (actualSample c trace vendorInitial k).dataWrite) time address := by
  rw [state_dataMemory, memory_run_latest]
  unfold historyCell
  split <;> simp [*, writtenCell]

theorem currentMap_history_contract (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (time address : Nat) :
    (stateAt c trace vendorInitial time).currentMap address =
      historyCell (initialMapMemory c)
        (fun k => (actualSample c trace vendorInitial k).mapWrite) time address := by
  rw [state_currentMap, memory_run_latest]
  unfold historyCell
  split <;> simp [*, writtenCell]

structure WireTrace where
  seenSync : Nat → Bool
  addressSync : Nat → Bool
  q : Nat → Nat
  identityCounter : Nat → Nat
  mapSrc : Nat → Bool
  prevMsb : Nat → Bool
  marker : Nat → Nat
  low : Nat → Nat
  phase : Nat → Bool
  msb : Nat → Bool
  mapLow : Nat → Nat
  orderTwoWord : Nat → Nat
  mapRead : Nat → Cell Nat
  generalSelected : Nat → Nat
  coreAddress : Nat → Nat
  coreMapWord : Nat → Nat
  request : Nat → Request
  physical : Nat → Request
  mapWrite : Nat → Option (Write Nat Nat)
  dataWrite : Nat → Option (Write Address LaneData)
  mapState : Nat → Memory Nat Nat
  dataState : Nat → Memory Address LaneData
  rawData : Nat → Cell LaneData
  markerPulse : Nat → Bool
  output : Nat → Output

/-- Explicit source equations for the core address, including the map mux register. -/
def sourceCoreAddress (c : Resolved) (w : WireTrace) (time : Nat) : Nat :=
  match c.mode with
  | .identity => w.identityCounter time
  | .inplaceTwo => clockDelay 0 (c.mapLatency + 1) w.orderTwoWord time
  | .inplaceGeneral => clockDelay 0 1 w.generalSelected time
  | .doubleBuffer => clockDelay 0 c.mapLatency w.mapLow time

def sourceReadAddress (c : Resolved) (w : WireTrace) (time : Nat) : Nat :=
  match c.mode with
  | .identity => w.identityCounter time
  | .inplaceTwo | .inplaceGeneral => clockDelay 0 c.repLatency w.coreAddress time
  | .doubleBuffer => clockDelay 0 (inputDelay c) w.mapLow time

def sourceMapWrite (c : Resolved) (trace : Nat → Input) (w : WireTrace) (time : Nat) :
    Option (Write Nat Nat) :=
  if c.mode == .inplaceGeneral &&
      clockDelay false (mapWriteDelay c) (fun k => (trace k).en) time then
    some
      ⟨clockDelay 0 (mapWriteDelay c) w.low time % frameLength c,
        clockDelay 0 (updateLat c + 1) w.coreMapWord time, time⟩
  else none

def sourceForwardedMap (c : Resolved) (w : WireTrace) (time : Nat) : Nat :=
  let addr := clockDelay 0 (c.mapLatency + 1) w.low time % frameLength c
  let base := clockDelay 0 c.mapLatency (fun k => (w.mapRead k).value) time
  let taps := ((List.range (c.mapLatency + 1)).reverse).map fun age =>
    clockDelay none age w.mapWrite time
  forwardWrites base addr taps

def sourceDataWrite (c : Resolved) (w : WireTrace) (time : Nat) :
    Option (Write Address LaneData) :=
  if (w.physical time).enabled then
    some
      ⟨(if c.mode == .doubleBuffer then (w.physical time).writeBank else false,
          (w.physical time).writeAddress % frameLength c),
        (w.physical time).data,
        time - (inputDelay c + c.writeFanLatency +
          if c.mode == .doubleBuffer then 1 else 0)⟩
  else none

def sourceRawData (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (w : WireTrace) (time : Nat) : Cell LaneData :=
  historyCell
    (fun address =>
      ⟨if (c.mode == .inplaceTwo || c.mode == .inplaceGeneral) && c.raw.nBits == 0 then
        vendorInitial address.2 else zeroData c (trace 0), none⟩)
    w.dataWrite time
    (if c.mode == .doubleBuffer then !(w.physical time).writeBank else false,
      (w.physical time).readAddress % frameLength c)

def sourceOutputCell (c : Resolved) (trace : Nat → Input) (w : WireTrace)
    (time : Nat) : Cell LaneData :=
  clockDelay ⟨zeroData c (trace 0), none⟩
    (c.readLatency + if c.mode == .doubleBuffer then 1 else 0) w.rawData time

/-- The independent public contract is an exhaustive system of source wire
equations. It assumes no child correctness, implementation equality, service
schedule, or output behavior. Initial cells and all later reads are described
by the backwards latest-write search. A separate refinement theorem discharges
every field for the executable circuit. -/
structure TraceContract (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (w : WireTrace) : Prop where
  seen_zero : w.seenSync 0 = false
  seen_succ : ∀ time, w.seenSync (time + 1) = (w.seenSync time || (trace time).sync)
  addressSync_eq : ∀ time, w.addressSync time =
    ((trace time).sync && (!w.seenSync time ||
      (if (trace time).en then w.low time != frameLength c - 1
       else w.low time != 0 && w.low time != frameLength c - 1)))
  q_zero : w.q 0 = 0
  q_succ : ∀ time, w.q (time + 1) =
    if c.mode == .identity then w.q time
    else if w.addressSync time then 0
    else if (trace time).en then
      (w.q time + 1) % (if c.mode == .inplaceGeneral then frameLength c else 2 * frameLength c)
    else w.q time
  identity_zero : w.identityCounter 0 = 0
  identity_succ : ∀ time, w.identityCounter (time + 1) =
    if c.mode == .identity && (w.request time).enabled then
      (w.identityCounter time + 1) % frameLength c else w.identityCounter time
  mapSrc_zero : w.mapSrc 0 = false
  mapSrc_succ : ∀ time, w.mapSrc (time + 1) =
    if c.mode == .inplaceGeneral then
      if clockDelay false 1 w.addressSync time then false
      else if w.prevMsb time && !(w.msb time) then true else w.mapSrc time
    else w.mapSrc time
  prevMsb_zero : w.prevMsb 0 = false
  prevMsb_succ : ∀ time, w.prevMsb (time + 1) = w.msb time
  marker_zero : w.marker 0 = 0
  marker_succ : ∀ time, w.marker (time + 1) =
    if clockDelay false (inputDelay c) (fun k => (trace k).sync) time then frameLength c
    else if clockDelay false (inputDelay c) (fun k => (trace k).en) time &&
        w.marker time != 0 then w.marker time - 1
    else w.marker time
  low_eq : ∀ time, w.low time = w.q time % frameLength c
  phase_eq : ∀ time, w.phase time = ((w.q time / frameLength c) % 2 == 1)
  msb_eq : ∀ time, w.msb time = decide (frameLength c / 2 ≤ w.low time)
  mapLow_eq : ∀ time, w.mapLow time = mapAt c (w.low time)
  orderTwo_eq : ∀ time,
    w.orderTwoWord time = if w.phase time then mapAt c (w.low time) else w.low time
  mapRead_eq : ∀ time, w.mapRead time =
    historyCell (initialMapMemory c)
      w.mapWrite time (clockDelay 0 1 w.low time % frameLength c)
  selected_eq : ∀ time, w.generalSelected time =
    if clockDelay false c.mapLatency w.mapSrc time then
      sourceForwardedMap c w time
    else clockDelay 0 (c.mapLatency + 1) w.low time
  core_eq : ∀ time, w.coreAddress time = sourceCoreAddress c w time
  coreMap_eq : ∀ time, w.coreMapWord time = mapAt c (w.coreAddress time)
  requestedRead_eq : ∀ time, (w.request time).readAddress = sourceReadAddress c w time
  requestedWrite_eq : ∀ time, (w.request time).writeAddress =
    if c.mode == .doubleBuffer then clockDelay 0 (inputDelay c) w.low time
    else (w.request time).readAddress
  requestedBank_eq : ∀ time, (w.request time).writeBank =
    if c.mode == .doubleBuffer then clockDelay false (inputDelay c) w.phase time else false
  requestedEnable_eq : ∀ time, (w.request time).enabled =
    clockDelay false (inputDelay c) (fun k => (trace k).en) time
  requestedData_eq : ∀ time, (w.request time).data =
    clockDelay (zeroData c (trace 0)) (inputDelay c)
      (fun k => encodeLanes c (trace k).data) time
  physical_eq : ∀ time, w.physical time =
    clockDelay (emptyRequest (zeroData c (trace 0)))
      (c.writeFanLatency + if c.mode == .doubleBuffer then 1 else 0) w.request time
  mapWrite_eq : ∀ time, w.mapWrite time = sourceMapWrite c trace w time
  dataWrite_eq : ∀ time, w.dataWrite time = sourceDataWrite c w time
  mapState_eq : ∀ time address, w.mapState time address =
    historyCell (initialMapMemory c) w.mapWrite time address
  dataState_eq : ∀ time address, w.dataState time address =
    historyCell
      (fun a =>
        ⟨if (c.mode == .inplaceTwo || c.mode == .inplaceGeneral) && c.raw.nBits == 0 then
          vendorInitial a.2 else zeroData c (trace 0), none⟩)
      w.dataWrite time address
  rawData_eq : ∀ time, w.rawData time = sourceRawData c trace vendorInitial w time
  markerPulse_eq : ∀ time, w.markerPulse time = (w.marker time == 1)
  outputSync_eq : ∀ time, (w.output time).syncOut =
    clockDelay false (postDelay c) w.markerPulse time
  outputValid_eq : ∀ time, (w.output time).valid =
    clockDelay false (outputDelay c) (fun k => (trace k).en) time
  outputData_eq : ∀ time, (w.output time).data =
    (List.range c.lanes).map (sourceOutputCell c trace w time).value
  outputOrigin_eq : ∀ time, (w.output time).origin = (sourceOutputCell c trace w time).origin

/-- This is the implementation witness supplied to the independent contract. -/
def executionWires (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) : WireTrace :=
  { seenSync := fun time => (stateAt c trace vendorInitial time).seenSync,
    addressSync := fun time => (actualSample c trace vendorInitial time).addressReset,
    q := fun time => (stateAt c trace vendorInitial time).q,
    identityCounter := fun time => (stateAt c trace vendorInitial time).identityCounter,
    mapSrc := fun time => (stateAt c trace vendorInitial time).mapSrc,
    prevMsb := fun time => (stateAt c trace vendorInitial time).prevMsb,
    marker := fun time => (stateAt c trace vendorInitial time).marker,
    low := fun time => (actualSample c trace vendorInitial time).addresses.low,
    phase := fun time => (actualSample c trace vendorInitial time).addresses.phase,
    msb := fun time => (actualSample c trace vendorInitial time).addresses.msb,
    mapLow := fun time => (actualSample c trace vendorInitial time).addresses.mapLow,
    orderTwoWord := fun time => (actualSample c trace vendorInitial time).addresses.orderTwoWord,
    mapRead := fun time => (actualSample c trace vendorInitial time).addresses.mapRead,
    generalSelected := fun time => (actualSample c trace vendorInitial time).addresses.generalSelected,
    coreAddress := fun time => (actualSample c trace vendorInitial time).addresses.coreAddress,
    coreMapWord := fun time => (actualSample c trace vendorInitial time).addresses.coreMapWord,
    request := fun time => (actualSample c trace vendorInitial time).request,
    physical := fun time => (actualSample c trace vendorInitial time).physical,
    mapWrite := fun time => (actualSample c trace vendorInitial time).mapWrite,
    dataWrite := fun time => (actualSample c trace vendorInitial time).dataWrite,
    mapState := fun time => (stateAt c trace vendorInitial time).currentMap,
    dataState := fun time => (stateAt c trace vendorInitial time).dataMemory,
    rawData := fun time => (actualSample c trace vendorInitial time).rawData,
    markerPulse := fun time => (actualSample c trace vendorInitial time).markerPulse,
    output := circuitAt c trace vendorInitial }

/-- Every wire, state component and public output of the clock interpreter obeys
the independent source equations for every clock and arbitrary control history. -/
theorem circuit_refines_source (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) :
    TraceContract c trace vendorInitial (executionWires c trace vendorInitial) := by
  refine {
    seen_zero := rfl
    seen_succ := fun _ => rfl
    addressSync_eq := fun _ => rfl
    q_zero := rfl
    q_succ := ?_
    identity_zero := rfl
    identity_succ := ?_
    mapSrc_zero := rfl
    mapSrc_succ := ?_
    prevMsb_zero := rfl
    prevMsb_succ := ?_
    marker_zero := rfl
    marker_succ := ?_
    low_eq := ?_
    phase_eq := ?_
    msb_eq := ?_
    mapLow_eq := ?_
    orderTwo_eq := ?_
    mapRead_eq := ?_
    selected_eq := ?_
    core_eq := ?_
    coreMap_eq := ?_
    requestedRead_eq := ?_
    requestedWrite_eq := ?_
    requestedBank_eq := ?_
    requestedEnable_eq := ?_
    requestedData_eq := ?_
    physical_eq := ?_
    mapWrite_eq := ?_
    dataWrite_eq := ?_
    mapState_eq := ?_
    dataState_eq := ?_
    rawData_eq := ?_
    markerPulse_eq := ?_
    outputSync_eq := ?_
    outputValid_eq := ?_
    outputData_eq := ?_
    outputOrigin_eq := ?_
  }
  · intro time
    rfl
  · intro time
    rfl
  · intro time
    change nextMapSrc c (trace time) (stateAt c trace vendorInitial time) = _
    unfold nextMapSrc
    rw [lag_actual_current c trace vendorInitial false 1 (addressSync c (trace time) (stateAt c trace vendorInitial time))
      (fun item => item.addressReset) time rfl]
    rfl
  · intro time
    rfl
  · intro time
    change nextMarker c (trace time) (stateAt c trace vendorInitial time) = _
    unfold nextMarker
    rw [lag_actual_current c trace vendorInitial false (inputDelay c) (trace time).sync
        (fun item => item.input.sync) time rfl,
      lag_actual_current c trace vendorInitial false (inputDelay c) (trace time).en
        (fun item => item.input.en) time rfl]
    rfl
  · intro time
    rfl
  · intro time
    rfl
  · intro time
    rfl
  · intro time
    rfl
  · intro time
    rfl
  · intro time
    change currentMapRead c (stateAt c trace vendorInitial time) = _
    unfold currentMapRead
    rw [lag_actual_current c trace vendorInitial 0 1 (lowAddress c (stateAt c trace vendorInitial time))
        (fun item => item.addresses.low) time rfl,
      currentMap_history_contract]
    rfl
  · intro time
    change generalSelected c (stateAt c trace vendorInitial time)
      (actualSample c trace vendorInitial time).mapWrite = _
    unfold generalSelected forwardedMapValue sourceForwardedMap
    rw [lag_actual_current c trace vendorInitial false c.mapLatency
        (stateAt c trace vendorInitial time).mapSrc (fun item => item.mapSrc) time rfl,
      lag_actual_current c trace vendorInitial 0 c.mapLatency
        (currentMapRead c (stateAt c trace vendorInitial time)).value
        (fun item => item.addresses.mapRead.value) time rfl,
      lag_actual_current c trace vendorInitial 0 (c.mapLatency + 1)
        (lowAddress c (stateAt c trace vendorInitial time)) (fun item => item.addresses.low) time rfl]
    have tapsEq :
        (((List.range (c.mapLatency + 1)).reverse).map fun age =>
          lag none age (actualSample c trace vendorInitial time).mapWrite
            (stateAt c trace vendorInitial time).history (fun item => item.mapWrite)) =
        (((List.range (c.mapLatency + 1)).reverse).map fun age =>
          clockDelay none age (executionWires c trace vendorInitial).mapWrite time) := by
      apply List.map_congr_left
      intro age _
      exact lag_actual c trace vendorInitial none age (fun item => item.mapWrite) time
    rw [tapsEq]
    rfl
  · intro time
    change coreAddress c (stateAt c trace vendorInitial time) =
      sourceCoreAddress c (executionWires c trace vendorInitial) time
    cases mode : c.mode with
    | identity => simp only [coreAddress, sourceCoreAddress, mode, executionWires]
    | inplaceTwo =>
      simp only [coreAddress, sourceCoreAddress, mode]
      exact lag_actual c trace vendorInitial 0 (c.mapLatency + 1)
        (fun item => item.addresses.orderTwoWord) time
    | inplaceGeneral =>
      simp only [coreAddress, sourceCoreAddress, mode]
      exact lag_actual c trace vendorInitial 0 1 (fun item => item.addresses.generalSelected) time
    | doubleBuffer =>
      simp only [coreAddress, sourceCoreAddress, mode]
      exact lag_actual c trace vendorInitial 0 c.mapLatency (fun item => item.addresses.mapLow) time
  · intro time
    rfl
  · intro time
    change requestedReadAddress c (stateAt c trace vendorInitial time)
      (addressesAt c time (trace time) (stateAt c trace vendorInitial time)) =
      sourceReadAddress c (executionWires c trace vendorInitial) time
    cases mode : c.mode with
    | identity => simp only [requestedReadAddress, sourceReadAddress, mode, executionWires]
    | inplaceTwo =>
      simp only [requestedReadAddress, sourceReadAddress, mode]
      exact lag_actual c trace vendorInitial 0 c.repLatency
        (fun item => item.addresses.coreAddress) time
    | inplaceGeneral =>
      simp only [requestedReadAddress, sourceReadAddress, mode]
      exact lag_actual c trace vendorInitial 0 c.repLatency
        (fun item => item.addresses.coreAddress) time
    | doubleBuffer =>
      simp only [requestedReadAddress, sourceReadAddress, mode]
      exact lag_actual c trace vendorInitial 0 (inputDelay c)
        (fun item => item.addresses.mapLow) time
  · intro time
    change requestedWriteAddress c (stateAt c trace vendorInitial time)
      (addressesAt c time (trace time) (stateAt c trace vendorInitial time)) = _
    unfold requestedWriteAddress
    rw [lag_actual_current c trace vendorInitial 0 (inputDelay c)
      (addressesAt c time (trace time) (stateAt c trace vendorInitial time)).low
      (fun item => item.addresses.low) time rfl]
    rfl
  · intro time
    change (if c.mode == .doubleBuffer then
      lag false (inputDelay c) (bankPhase c (stateAt c trace vendorInitial time))
        (stateAt c trace vendorInitial time).history (fun item => item.addresses.phase)
      else false) = _
    rw [lag_actual_current c trace vendorInitial false (inputDelay c)
      (bankPhase c (stateAt c trace vendorInitial time)) (fun item => item.addresses.phase) time rfl]
    rfl
  · intro time
    exact lag_actual c trace vendorInitial false (inputDelay c) (fun item => item.input.en) time
  · intro time
    exact lag_actual c trace vendorInitial (zeroData c (trace 0)) (inputDelay c)
      (fun item => item.encodedData) time
  · intro time
    exact lag_actual c trace vendorInitial (emptyRequest (zeroData c (trace 0)))
      (memoryInputStage c) (fun item => item.request) time
  · intro time
    change mapWriteAt c time (trace time) (stateAt c trace vendorInitial time)
      (addressesAt c time (trace time) (stateAt c trace vendorInitial time)).low
      (addressesAt c time (trace time) (stateAt c trace vendorInitial time)).coreMapWord =
      sourceMapWrite c trace (executionWires c trace vendorInitial) time
    unfold mapWriteAt sourceMapWrite
    rw [lag_actual_current c trace vendorInitial false (mapWriteDelay c) (trace time).en
        (fun item => item.input.en) time rfl,
      lag_actual_current c trace vendorInitial 0 (mapWriteDelay c)
        (addressesAt c time (trace time) (stateAt c trace vendorInitial time)).low
        (fun item => item.addresses.low) time rfl,
      lag_actual_current c trace vendorInitial 0 (updateLat c + 1)
        (addressesAt c time (trace time) (stateAt c trace vendorInitial time)).coreMapWord
        (fun item => item.addresses.coreMapWord) time rfl]
    rfl
  · intro time
    change dataWriteAt c time (actualSample c trace vendorInitial time).physical =
      sourceDataWrite c (executionWires c trace vendorInitial) time
    simp only [dataWriteAt, sourceDataWrite, executionWires, physicalWriteAddress,
      dataWriteDelay, memoryInputStage, doubleInputStage, Nat.add_assoc]
  · intro time address
    exact currentMap_history_contract c trace vendorInitial time address
  · intro time address
    exact dataMemory_history_contract c trace vendorInitial time address
  · intro time
    change (stateAt c trace vendorInitial time).dataMemory
      (physicalReadAddress c (actualSample c trace vendorInitial time).physical) =
      sourceRawData c trace vendorInitial (executionWires c trace vendorInitial) time
    rw [dataMemory_history_contract]
    rfl
  · intro time
    rfl
  · intro time
    exact lag_actual c trace vendorInitial false (postDelay c) (fun item => item.markerPulse) time
  · intro time
    exact lag_actual c trace vendorInitial false (outputDelay c) (fun item => item.input.en) time
  · intro time
    change (List.range c.lanes).map
      (lag (⟨zeroData c (trace 0), none⟩ : Cell LaneData) (dataReadDelay c)
        (actualSample c trace vendorInitial time).rawData (stateAt c trace vendorInitial time).history
        (fun item => item.rawData)).value = _
    rw [lag_actual c trace vendorInitial (⟨zeroData c (trace 0), none⟩ : Cell LaneData)
      (dataReadDelay c) (fun item => item.rawData) time]
    rfl
  · intro time
    change (lag (⟨zeroData c (trace 0), none⟩ : Cell LaneData) (dataReadDelay c)
      (actualSample c trace vendorInitial time).rawData (stateAt c trace vendorInitial time).history
      (fun item => item.rawData)).origin = _
    rw [lag_actual c trace vendorInitial (⟨zeroData c (trace 0), none⟩ : Cell LaneData)
      (dataReadDelay c) (fun item => item.rawData) time]
    rfl

theorem clockDelay_map {α β : Type} (f : α → β) (fill : α) (delay : Nat)
    (signal : Nat → α) (time : Nat) :
    f (clockDelay fill delay signal time) =
      clockDelay (f fill) delay (fun k => f (signal k)) time := by
  by_cases early : time < delay <;> simp [clockDelay, early]

theorem clockDelay_nested {α : Type} (fill : α) (outer inner : Nat)
    (signal : Nat → α) (time : Nat) :
    clockDelay fill outer (fun k => clockDelay fill inner signal k) time =
      clockDelay fill (outer + inner) signal time := by
  by_cases beforeOuter : time < outer
  · have beforeBoth : time < outer + inner := by omega
    simp [clockDelay, beforeOuter, beforeBoth]
  · by_cases beforeInner : time - outer < inner
    · have beforeBoth : time < outer + inner := by omega
      simp [clockDelay, beforeOuter, beforeInner, beforeBoth]
    · have afterBoth : ¬time < outer + inner := by omega
      simp [clockDelay, beforeOuter, beforeInner, afterBoth, Nat.sub_sub]

theorem physical_enable_exact (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (time : Nat) :
    (actualSample c trace vendorInitial time).physical.enabled =
      clockDelay false (dataWriteDelay c) (fun k => (trace k).en) time := by
  have contract := circuit_refines_source c trace vendorInitial
  change ((executionWires c trace vendorInitial).physical time).enabled = _
  rw [contract.physical_eq, clockDelay_map (fun request : Request => request.enabled)]
  change clockDelay false (memoryInputStage c)
    (fun k => ((executionWires c trace vendorInitial).request k).enabled) time = _
  have requestSignal :
      (fun k => ((executionWires c trace vendorInitial).request k).enabled) =
        fun k => clockDelay false (inputDelay c) (fun j => (trace j).en) k := by
    funext k
    exact contract.requestedEnable_eq k
  rw [requestSignal, clockDelay_nested]
  simp only [dataWriteDelay, Nat.add_comm]

theorem physical_data_exact (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (time : Nat) :
    (actualSample c trace vendorInitial time).physical.data =
      clockDelay (zeroData c (trace 0)) (dataWriteDelay c)
        (fun k => encodeLanes c (trace k).data) time := by
  have contract := circuit_refines_source c trace vendorInitial
  change ((executionWires c trace vendorInitial).physical time).data = _
  rw [contract.physical_eq, clockDelay_map (fun request : Request => request.data)]
  change clockDelay (zeroData c (trace 0)) (memoryInputStage c)
    (fun k => ((executionWires c trace vendorInitial).request k).data) time = _
  have requestSignal :
      (fun k => ((executionWires c trace vendorInitial).request k).data) =
        fun k => clockDelay (zeroData c (trace 0)) (inputDelay c)
          (fun j => encodeLanes c (trace j).data) k := by
    funext k
    exact contract.requestedData_eq k
  rw [requestSignal, clockDelay_nested]
  simp only [dataWriteDelay, Nat.add_comm]

/-- Provenance is an actual enabled input clock, never a fabricated startup tag. -/
theorem written_input_identity (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (time : Nat) (event : Write Address LaneData)
    (emitted : (actualSample c trace vendorInitial time).dataWrite = some event) :
    dataWriteDelay c ≤ time ∧
    (trace (time - dataWriteDelay c)).en = true ∧
    event.eventId = time - dataWriteDelay c ∧
    event.value = encodeLanes c (trace (time - dataWriteDelay c)).data := by
  change dataWriteAt c time (actualSample c trace vendorInitial time).physical = some event at emitted
  cases enabled : (actualSample c trace vendorInitial time).physical.enabled with
  | false => simp [dataWriteAt, enabled] at emitted
  | true =>
    have eventEq :
        (⟨physicalWriteAddress c (actualSample c trace vendorInitial time).physical,
          (actualSample c trace vendorInitial time).physical.data,
          time - dataWriteDelay c⟩ : Write Address LaneData) = event := by
      simpa [dataWriteAt, enabled] using emitted
    subst event
    have fromInput : clockDelay false (dataWriteDelay c) (fun k => (trace k).en) time = true :=
      (physical_enable_exact c trace vendorInitial time).symm.trans enabled
    have available : ¬time < dataWriteDelay c := by
      intro early
      simp [clockDelay, early] at fromInput
    refine ⟨by omega, ?_, rfl, ?_⟩
    · simpa [clockDelay, available] using fromInput
    · simpa [clockDelay, available] using physical_data_exact c trace vendorInitial time

theorem no_startup_write (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (time : Nat) (early : time < dataWriteDelay c) :
    (actualSample c trace vendorInitial time).dataWrite = none := by
  cases emitted : (actualSample c trace vendorInitial time).dataWrite with
  | none => rfl
  | some event =>
    have available := (written_input_identity c trace vendorInitial time event emitted).1
    omega

theorem public_valid_exact (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (time : Nat) :
    (circuitAt c trace vendorInitial time).valid =
      clockDelay false (outputDelay c) (fun k => (trace k).en) time :=
  (circuit_refines_source c trace vendorInitial).outputValid_eq time

/-- A finite state depends only on prior inputs and the explicit prototype used
to resolve initial word metadata; arbitrary later continuations cannot change it. -/
theorem state_prefix_consistency (c : Resolved) (traceA traceB : Nat → Input)
    (vendorInitial : Nat → LaneData) (time : Nat)
    (prototype : traceA 0 = traceB 0)
    (inputs : ∀ k, k < time → traceA k = traceB k) :
    stateAt c traceA vendorInitial time = stateAt c traceB vendorInitial time := by
  revert inputs
  induction time with
  | zero =>
    intro inputs
    simp only [stateAt, prototype]
  | succ time ih =>
    intro inputs
    have previous := ih (fun k before => inputs k (by omega))
    change tick c (zeroData c (traceA 0)) time (traceA time)
        (stateAt c traceA vendorInitial time) =
      tick c (zeroData c (traceB 0)) time (traceB time)
        (stateAt c traceB vendorInitial time)
    rw [prototype, inputs time (by omega), previous]

/-- Every arbitrary finite input prefix has the same outputs under all of its
unbounded continuations, including during stalls, resynchronization and fill. -/
theorem circuit_prefix_consistency (c : Resolved) (traceA traceB : Nat → Input)
    (vendorInitial : Nat → LaneData) (time : Nat)
    (inputs : ∀ k, k ≤ time → traceA k = traceB k) :
    circuitAt c traceA vendorInitial time = circuitAt c traceB vendorInitial time := by
  have prototype := inputs 0 (by omega)
  have states := state_prefix_consistency c traceA traceB vendorInitial time prototype
    (fun k before => inputs k (by omega))
  unfold circuitAt
  rw [prototype, inputs time (by omega), states]

end Casper.ReorderFamily

namespace Casper.ReorderFamily
namespace Simulink
open Casper.Simulink

open Casper.HW

variable (c : Resolved) (ty : Ty)

def inputs : Ports := join (bus (Fin c.lanes) ty) (single flagTy)

def outputs : Ports :=
  join (bus (Fin c.lanes) (if isWide c then unsignedTy c.raw.nBits.toNat else ty)) (single flagTy)

def encode (x : Stream (inputs c ty)) (t : Nat) : Input :=
  { sync := (x t).sync
    en := ((x t).data (.inr ())).getLsbD 0
    data := fun i => ⟨if h : i < c.lanes then ((x t).data (.inl ⟨i, h⟩)).toNat else 0,
      ty.w, ty.arith == .signed, ty.bp⟩ }

def decode (y : Output) : PortFrame (outputs c ty) :=
  ⟨Casper.Simulink.sumCase (fun i => BitVec.ofNat _ (((y.data[i.val]?).map Word.bits).getD 0))
    (fun _ => BitVec.ofBool y.valid), y.syncOut⟩

variable (initial : Nat → LaneData)

def block : SimulinkBlock (inputs c ty) (outputs c ty) :=
  ⟨fun x t => decode c ty (circuitAt c (encode c ty x) initial t)⟩

/-- Sync follows the internal frame marker. Only valid follows delayed enable. -/
theorem spec : Spec (block c ty initial) (fun x t =>
    let u := encode c ty x
    let w := executionWires c u initial
    let cell := sourceOutputCell c u w t
    decode c ty ⟨clockDelay false (postDelay c) w.markerPulse t,
      clockDelay false (outputDelay c) (fun k => (u k).en) t,
      (List.range c.lanes).map cell.value, cell.origin⟩) := by
  intro x
  funext t
  have h := circuit_refines_source c (encode c ty x) initial
  apply congrArg (decode c ty)
  rw [← h.outputSync_eq t, ← h.outputValid_eq t, ← h.outputData_eq t, ← h.outputOrigin_eq t]
  rfl

end Simulink
end Casper.ReorderFamily
