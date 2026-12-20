import CasperLean.Blocks.ReorderFamilyConfig
import CasperLean.Blocks.ReorderFamilyMemory

/-!
Clock-indexed, source-resolved interpreter for the four reorder drawings.

All reads use pre-edge state. Clock delays run during stalls. The histories below
are an executable representation of register pipelines, not an ideal frame
permutation. They retain current-map feedback hazards, interrupted frames, and
initial contents. Counter/reset and RAM collision choices are the explicitly
resolved primitive semantics; they are not a claim about unspecified vendor
defaults. Provenance is a ghost source-clock annotation, not a physical port.
-/

namespace Casper.ReorderFamily

structure Word where
  bits : Nat
  width : Nat
  signed : Bool
  binaryPoint : Int
  deriving DecidableEq, BEq, Repr

abbrev LaneData := Nat → Word
abbrev Address := Bool × Nat

structure Input where
  sync : Bool
  en : Bool
  data : LaneData

def zeroWord (word : Word) : Word := { word with bits := 0 }

/-- The positive-width child takes the high packed bits, then bus_create returns
unsigned binary-point-zero words. Other storage drawings preserve metadata. -/
def encodeData (c : Resolved) (word : Word) : Word :=
  if isWide c then
    { bits := (word.bits / 2 ^ (word.width - c.raw.nBits.toNat)) %
        2 ^ c.raw.nBits.toNat,
      width := c.raw.nBits.toNat, signed := false, binaryPoint := 0 }
  else word

def encodeLanes (c : Resolved) (data : LaneData) : LaneData :=
  fun lane => encodeData c (data lane)

def zeroData (c : Resolved) (prototype : Input) : LaneData :=
  fun lane => zeroWord (encodeData c (prototype.data lane))

def genericMemory (c : Resolved) : Bool :=
  (c.mode == .inplaceTwo || c.mode == .inplaceGeneral) && c.raw.nBits == 0

def initialDataMemory (c : Resolved) (prototype : Input)
    (vendorInitial : Nat → LaneData) : Memory Address LaneData :=
  fun address =>
    ⟨if genericMemory c then vendorInitial address.2 else zeroData c prototype, none⟩

/-- Signed two's-complement initializer `[0:half-1, -half:-1]'` packed by
doubles2unsigned produces the exact unsigned identity map for every slot. -/
def initialMapMemory (c : Resolved) : Memory Nat Nat :=
  fun address =>
    ⟨signedPackBits c.mapBits (signedInitialMapEntry (frameLength c) (address % frameLength c)),
      none⟩

def updateLat (c : Resolved) : Nat := updateLatency (frameLength c) c.mapLatency

def writePipe (c : Resolved) : Nat := writePipeline (frameLength c) c.mapLatency

def mapWriteDelay (c : Resolved) : Nat := c.mapLatency + writePipe c + 1

def forwardWrites (base addr : Nat) : List (Option (Write Nat Nat)) → Nat
  | [] => base
  | none :: rest => forwardWrites base addr rest
  | some w :: rest => forwardWrites (if w.address == addr then w.value else base) addr rest

structure AddressSignals where
  low : Nat
  phase : Bool
  msb : Bool
  mapLow : Nat
  orderTwoWord : Nat
  mapRead : Cell Nat
  generalSelected : Nat
  coreAddress : Nat
  coreMapWord : Nat

structure Request where
  readAddress : Nat
  writeAddress : Nat
  writeBank : Bool
  enabled : Bool
  data : LaneData

def emptyRequest (fill : LaneData) : Request :=
  ⟨0, 0, false, false, fill⟩

structure Snapshot where
  input : Input
  addressReset : Bool
  encodedData : LaneData
  mapSrc : Bool
  addresses : AddressSignals
  request : Request
  physical : Request
  rawData : Cell LaneData
  mapWrite : Option (Write Nat Nat)
  dataWrite : Option (Write Address LaneData)
  markerPulse : Bool

structure State where
  q : Nat
  seenSync : Bool
  identityCounter : Nat
  mapSrc : Bool
  prevMsb : Bool
  marker : Nat
  currentMap : Memory Nat Nat
  dataMemory : Memory Address LaneData
  history : List Snapshot

/-- A literal clock delay. Histories are newest first; delay zero sees this clock. -/
def lag {α : Type} (fill : α) (delay : Nat) (current : α)
    (history : List Snapshot) (extract : Snapshot → α) : α :=
  if delay = 0 then current
  else ((history[delay - 1]?).map extract).getD fill

def initialState (c : Resolved) (prototype : Input)
    (vendorInitial : Nat → LaneData) : State :=
  { q := 0, seenSync := false, identityCounter := 0, mapSrc := false, prevMsb := false, marker := 0,
    currentMap := initialMapMemory c,
    dataMemory := initialDataMemory c prototype vendorInitial, history := [] }

def lowAddress (c : Resolved) (s : State) : Nat := s.q % frameLength c

/-- Only the low address participates in the reset decision. A held boundary
may span either end of a gap. The output marker still sees the raw sync. -/
def addressSync (c : Resolved) (input : Input) (s : State) : Bool :=
  let last := frameLength c - 1
  let low := lowAddress c s
  input.sync && (!s.seenSync || (if input.en then low != last else low != 0 && low != last))

def bankPhase (c : Resolved) (s : State) : Bool :=
  (s.q / frameLength c) % 2 == 1

def counterMsb (c : Resolved) (s : State) : Bool :=
  decide (frameLength c / 2 ≤ lowAddress c s)

def orderTwoWord (c : Resolved) (s : State) : Nat :=
  if bankPhase c s then mapAt c (lowAddress c s) else lowAddress c s

def currentMapRead (c : Resolved) (s : State) : Cell Nat :=
  s.currentMap (lag 0 1 (lowAddress c s) s.history (fun item => item.addresses.low) %
    frameLength c)

def coreAddress (c : Resolved) (s : State) : Nat :=
  match c.mode with
  | .identity => s.identityCounter
  | .inplaceTwo =>
    lag 0 (c.mapLatency + 1) (orderTwoWord c s) s.history
      (fun item => item.addresses.orderTwoWord)
  | .inplaceGeneral =>
    ((s.history[0]?).map (fun item => item.addresses.generalSelected)).getD 0
  | .doubleBuffer =>
    lag 0 c.mapLatency (mapAt c (lowAddress c s)) s.history
      (fun item => item.addresses.mapLow)

def mapWriteAt (c : Resolved) (time : Nat) (input : Input)
    (s : State) (low coreMapWord : Nat) : Option (Write Nat Nat) :=
  if c.mode == .inplaceGeneral &&
      lag false (mapWriteDelay c) input.en s.history (fun item => item.input.en) then
    some
      ⟨lag 0 (mapWriteDelay c) low s.history (fun item => item.addresses.low) %
          frameLength c,
        lag 0 (updateLat c + 1) coreMapWord s.history
          (fun item => item.addresses.coreMapWord), time⟩
  else none

def forwardedMapValue (c : Resolved) (s : State) (currentWrite : Option (Write Nat Nat)) : Nat :=
  let addr := lag 0 (c.mapLatency + 1) (lowAddress c s) s.history
    (fun item => item.addresses.low) % frameLength c
  let base := lag 0 c.mapLatency (currentMapRead c s).value s.history
    (fun item => item.addresses.mapRead.value)
  let taps := ((List.range (c.mapLatency + 1)).reverse).map fun age =>
    lag none age currentWrite s.history (fun item => item.mapWrite)
  forwardWrites base addr taps

def generalSelected (c : Resolved) (s : State) (currentWrite : Option (Write Nat Nat)) : Nat :=
  if lag false c.mapLatency s.mapSrc s.history (fun item => item.mapSrc) then
    forwardedMapValue c s currentWrite
  else
    lag 0 (c.mapLatency + 1) (lowAddress c s) s.history
      (fun item => item.addresses.low)

def addressesAt (c : Resolved) (time : Nat) (input : Input) (s : State) : AddressSignals :=
  let low := lowAddress c s
  let core := coreAddress c s
  let coreWord := mapAt c core
  let currentWrite := mapWriteAt c time input s low coreWord
  { low := low, phase := bankPhase c s, msb := counterMsb c s,
    mapLow := mapAt c low, orderTwoWord := orderTwoWord c s,
    mapRead := currentMapRead c s, generalSelected := generalSelected c s currentWrite,
    coreAddress := core, coreMapWord := coreWord }

def requestedReadAddress (c : Resolved) (s : State) (signals : AddressSignals) : Nat :=
  match c.mode with
  | .identity => s.identityCounter
  | .inplaceTwo | .inplaceGeneral =>
    lag 0 c.repLatency signals.coreAddress s.history (fun item => item.addresses.coreAddress)
  | .doubleBuffer =>
    lag 0 (inputDelay c) signals.mapLow s.history (fun item => item.addresses.mapLow)

def requestedWriteAddress (c : Resolved) (s : State) (signals : AddressSignals) : Nat :=
  if c.mode == .doubleBuffer then
    lag 0 (inputDelay c) signals.low s.history (fun item => item.addresses.low)
  else requestedReadAddress c s signals

def requestAt (c : Resolved) (fill : LaneData) (input : Input)
    (s : State) (signals : AddressSignals) : Request :=
  { readAddress := requestedReadAddress c s signals,
    writeAddress := requestedWriteAddress c s signals,
    writeBank := if c.mode == .doubleBuffer then
      lag false (inputDelay c) signals.phase s.history (fun item => item.addresses.phase)
      else false,
    enabled := lag false (inputDelay c) input.en s.history (fun item => item.input.en),
    data := lag fill (inputDelay c) (encodeLanes c input.data) s.history
      (fun item => item.encodedData) }

def doubleInputStage (c : Resolved) : Nat := if c.mode == .doubleBuffer then 1 else 0

def memoryInputStage (c : Resolved) : Nat := c.writeFanLatency + doubleInputStage c

def dataWriteDelay (c : Resolved) : Nat := inputDelay c + memoryInputStage c

def dataReadDelay (c : Resolved) : Nat := c.readLatency + doubleInputStage c

def physicalRequest (c : Resolved) (fill : LaneData) (s : State)
    (request : Request) : Request :=
  lag (emptyRequest fill) (memoryInputStage c) request s.history (fun item => item.request)

def physicalReadAddress (c : Resolved) (request : Request) : Address :=
  (if c.mode == .doubleBuffer then !request.writeBank else false,
    request.readAddress % frameLength c)

def physicalWriteAddress (c : Resolved) (request : Request) : Address :=
  (if c.mode == .doubleBuffer then request.writeBank else false,
    request.writeAddress % frameLength c)

def dataWriteAt (c : Resolved) (time : Nat) (request : Request) :
    Option (Write Address LaneData) :=
  if request.enabled then
    some ⟨physicalWriteAddress c request, request.data, time - dataWriteDelay c⟩
  else none

/-- Stages are factored so equation-lemma generation does not unfold a long let chain. -/
def sampleAt (c : Resolved) (fill : LaneData) (time : Nat) (input : Input)
    (s : State) : Snapshot :=
  let signals := addressesAt c time input s
  let request := requestAt c fill input s signals
  let physical := physicalRequest c fill s request
  { input := input, addressReset := addressSync c input s, encodedData := encodeLanes c input.data, mapSrc := s.mapSrc,
    addresses := signals, request := request, physical := physical,
    rawData := s.dataMemory (physicalReadAddress c physical),
    mapWrite := mapWriteAt c time input s signals.low signals.coreMapWord,
    dataWrite := dataWriteAt c time physical, markerPulse := s.marker == 1 }

def counterModulus (c : Resolved) : Nat :=
  if c.mode == .inplaceGeneral then frameLength c else 2 * frameLength c

def nextCounter (c : Resolved) (input : Input) (s : State) : Nat :=
  if c.mode == .identity then s.q
  else if addressSync c input s then 0
  else if input.en then (s.q + 1) % counterModulus c
  else s.q

def nextIdentityCounter (c : Resolved) (s : State) (sample : Snapshot) : Nat :=
  if c.mode == .identity && sample.request.enabled then
    (s.identityCounter + 1) % frameLength c
  else s.identityCounter

def nextMapSrc (c : Resolved) (input : Input) (s : State) : Bool :=
  if c.mode == .inplaceGeneral then
    if lag false 1 (addressSync c input s) s.history (fun item => item.addressReset) then false
    else if s.prevMsb && !(counterMsb c s) then true
    else s.mapSrc
  else s.mapSrc

def nextMarker (c : Resolved) (input : Input) (s : State) : Nat :=
  if lag false (inputDelay c) input.sync s.history (fun item => item.input.sync) then
    frameLength c
  else if lag false (inputDelay c) input.en s.history (fun item => item.input.en) &&
      s.marker != 0 then s.marker - 1
  else s.marker

def tick (c : Resolved) (fill : LaneData) (time : Nat) (input : Input) (s : State) : State :=
  let sample := sampleAt c fill time input s
  { q := nextCounter c input s, seenSync := s.seenSync || input.sync,
    identityCounter := nextIdentityCounter c s sample,
    mapSrc := nextMapSrc c input s, prevMsb := sample.addresses.msb,
    marker := nextMarker c input s,
    currentMap := memoryTick s.currentMap sample.mapWrite,
    dataMemory := memoryTick s.dataMemory sample.dataWrite,
    history := sample :: s.history }

def stateAt (c : Resolved) (trace : Nat → Input) (vendorInitial : Nat → LaneData) :
    Nat → State
  | 0 => initialState c (trace 0) vendorInitial
  | time + 1 => tick c (zeroData c (trace 0)) time (trace time)
      (stateAt c trace vendorInitial time)

structure Output where
  syncOut : Bool
  valid : Bool
  data : List Word
  origin : Option Nat
  deriving DecidableEq, Repr

def outputCell (c : Resolved) (fill : LaneData) (s : State) (sample : Snapshot) : Cell LaneData :=
  lag ⟨fill, none⟩ (dataReadDelay c) sample.rawData s.history (fun item => item.rawData)

def observe (c : Resolved) (fill : LaneData) (time : Nat) (input : Input) (s : State) : Output :=
  let sample := sampleAt c fill time input s
  let cell := outputCell c fill s sample
  { syncOut := lag false (postDelay c) sample.markerPulse s.history (fun item => item.markerPulse),
    valid := lag false (outputDelay c) input.en s.history (fun item => item.input.en),
    data := (List.range c.lanes).map cell.value, origin := cell.origin }

def circuitAt (c : Resolved) (trace : Nat → Input) (vendorInitial : Nat → LaneData)
    (time : Nat) : Output :=
  observe c (zeroData c (trace 0)) time (trace time) (stateAt c trace vendorInitial time)

theorem stateAt_zero (c : Resolved) (trace : Nat → Input) (vendorInitial : Nat → LaneData) :
    stateAt c trace vendorInitial 0 = initialState c (trace 0) vendorInitial := rfl

theorem stateAt_succ (c : Resolved) (trace : Nat → Input) (vendorInitial : Nat → LaneData)
    (time : Nat) :
    stateAt c trace vendorInitial (time + 1) =
      tick c (zeroData c (trace 0)) time (trace time) (stateAt c trace vendorInitial time) := rfl

theorem stateAt_history_succ (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (time : Nat) :
    (stateAt c trace vendorInitial (time + 1)).history =
      sampleAt c (zeroData c (trace 0)) time (trace time) (stateAt c trace vendorInitial time) ::
        (stateAt c trace vendorInitial time).history := rfl

theorem stateAt_dataMemory_succ (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (time : Nat) :
    (stateAt c trace vendorInitial (time + 1)).dataMemory =
      memoryTick (stateAt c trace vendorInitial time).dataMemory
        (sampleAt c (zeroData c (trace 0)) time (trace time)
          (stateAt c trace vendorInitial time)).dataWrite := rfl

theorem stateAt_currentMap_succ (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (time : Nat) :
    (stateAt c trace vendorInitial (time + 1)).currentMap =
      memoryTick (stateAt c trace vendorInitial time).currentMap
        (sampleAt c (zeroData c (trace 0)) time (trace time)
          (stateAt c trace vendorInitial time)).mapWrite := rfl

theorem observe_lane_count (c : Resolved) (fill : LaneData) (time : Nat)
    (input : Input) (s : State) :
    (observe c fill time input s).data.length = c.lanes := by
  simp [observe]

theorem circuit_lane_count (c : Resolved) (trace : Nat → Input)
    (vendorInitial : Nat → LaneData) (time : Nat) :
    (circuitAt c trace vendorInitial time).data.length = c.lanes := by
  exact observe_lane_count c _ time _ _

theorem initial_data_origin_none (c : Resolved) (prototype : Input)
    (vendorInitial : Nat → LaneData) (address : Address) :
    (initialDataMemory c prototype vendorInitial address).origin = none := rfl

theorem initial_map_origin_none (c : Resolved) (address : Nat) :
    (initialMapMemory c address).origin = none := rfl

theorem initial_map_twos_complement (c : Resolved) (address : Nat) :
    (initialMapMemory c address).value =
      signedPackBits c.mapBits (signedInitialMapEntry (frameLength c) (address % frameLength c)) := rfl

theorem initial_map_identity (c : Resolved) (pos : 0 < c.mapBits)
    (powEq : 2 ^ c.mapBits = frameLength c) (address : Nat) (lt : address < frameLength c) :
    (initialMapMemory c address).value = address := by
  unfold initialMapMemory
  dsimp only
  rw [Nat.mod_eq_of_lt lt, ← powEq]
  exact signed_initial_map_exact c.mapBits address pos (powEq ▸ lt)

end Casper.ReorderFamily
