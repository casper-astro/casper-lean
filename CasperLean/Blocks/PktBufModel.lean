import Std

/-!
Source-directed cycle semantics of the m2025a pkt_buf drawing (SID 87).
This is a separate, explicit register/RAM interpreter, not Netlist.run or eval.
Counter, register-priority, RAM, and unset-startup conventions are declared here;
the source certificate distinguishes these conventions from vendor execution.
-/

namespace Casper.PktBuf

structure RawConfig where
  dataDepthBits : Int
  headerDepthBits : Int
  payloadWidth : Int
  headerWidth : Int
  deriving DecidableEq, Repr

structure Config where
  dataDepthBits : Nat
  headerDepthBits : Nat
  payloadWidth : Nat
  headerWidth : Nat
  deriving DecidableEq, Repr

inductive ResolutionError where
  | dataDepth | headerDepth | payloadSlice | headerType
  deriving DecidableEq, Repr

/-- A resolved-type classifier, not a claimed MATLAB mask validation routine. -/
def resolve (r : RawConfig) : Except ResolutionError Config :=
  if r.dataDepthBits < 1 then .error .dataDepth
  else if r.headerDepthBits < 1 then .error .headerDepth
  else if r.payloadWidth < 64 then .error .payloadSlice
  else if r.headerWidth < 1 then .error .headerType
  else .ok ⟨r.dataDepthBits.toNat, r.headerDepthBits.toNat,
    r.payloadWidth.toNat, r.headerWidth.toNat⟩

def Supported (c : Config) : Prop :=
  0 < c.dataDepthBits ∧ 0 < c.headerDepthBits ∧
  64 ≤ c.payloadWidth ∧ 0 < c.headerWidth

/-- Stored depth defaults, specialized to chosen 64-bit data and 32-bit IP types.
The inherited data/IP widths are not mask parameters or saved mask defaults. -/
def resolvedDefaultConfig : Config := ⟨10, 5, 64, 32⟩

def pow2 (bits : Nat) : Nat := 2 ^ bits

def dataCapacity (c : Config) : Nat := pow2 c.dataDepthBits

def headerCapacity (c : Config) : Nat := pow2 c.headerDepthBits

def wrap (capacity value : Nat) : Nat := value % (2 * capacity)

def lowAddress (capacity pointer : Nat) : Nat := pointer % capacity

/-- Source lower-address comparison plus wrap-bit XOR. -/
def fullNode (capacity write read : Nat) : Bool :=
  (write % capacity == read % capacity) &&
    ((write / capacity % 2 == 1) != (read / capacity % 2 == 1))

structure Input where
  payload : Nat := 0
  valid : Bool := false
  ip : Nat := 0
  eof : Bool := false
  discard : Bool := false
  ack : Bool := false
  deriving DecidableEq, Repr

/-- Origin is proof instrumentation. It never controls a circuit gate. -/
structure Cell where
  word : Nat := 0
  origin : Option Nat := none
  deriving DecidableEq, Repr

abbrev Memory := Nat → Cell

def zeroMemory : Memory := fun _ => ⟨0, none⟩

def writeMemory (memory : Memory) (address : Nat) (cell : Cell) : Memory :=
  fun a => if a = address then cell else memory a

structure Rollback where
  write : Nat := 0
  committed : Nat := 0
  pendingCommit : Bool := false
  deriving DecidableEq, Repr

/-- SID291/345: delayed commit, enabled load, and commit inhibition of undo. -/
def rollbackStep (capacity : Nat) (s : Rollback) (commit discard en : Bool) : Rollback :=
  { write := if en then
      if discard && !s.pendingCommit then s.committed
      else wrap capacity (s.write + 1)
    else s.write
    committed := if s.pendingCommit then s.write else s.committed
    pendingCommit := commit && en && !discard }

/-- Values not explicitly initialized in the drawing are environment choices.
`zeroStartup` is a named resolved convention, not a source-proved vendor default. -/
structure Startup where
  dataPendingCommit : Bool
  headerPendingCommit : Bool
  emptyDelay : Bool
  bubbleDelay : Bool
  previousAck : Bool
  almostFullDelay : Bool
  deriving DecidableEq, Repr

def zeroStartup : Startup := ⟨false, false, false, false, false, false⟩

structure State where
  dataWrite : Rollback
  headerWrite : Rollback
  dataRead : Nat
  headerRead : Nat
  dataMemory : Memory
  headerMemory : Memory
  dataOutput : Cell
  headerOutput : Cell
  emptyDelay : Bool
  bubbleDelay : Bool
  previousAck : Bool
  rewindRemember : Bool
  rewindBlock : Bool
  almostFullDelay : Bool
  writeCount : Nat
  ackCount : Nat
  overflowCount : Nat

def initial (startup : Startup) : State :=
  { dataWrite := ⟨0, 0, startup.dataPendingCommit⟩
    headerWrite := ⟨0, 0, startup.headerPendingCommit⟩
    dataRead := 0, headerRead := 0
    dataMemory := zeroMemory, headerMemory := zeroMemory
    dataOutput := ⟨0, none⟩, headerOutput := ⟨0, none⟩
    emptyDelay := startup.emptyDelay, bubbleDelay := startup.bubbleDelay
    previousAck := startup.previousAck, rewindRemember := false
    rewindBlock := false, almostFullDelay := startup.almostFullDelay
    writeCount := 0, ackCount := 0, overflowCount := 0 }

structure DataSignals where
  full : Bool
  empty : Bool
  writeAck : Bool
  falling : Bool
  rewind : Bool
  advance : Bool
  valid : Bool
  deriving DecidableEq, Repr

def dataFull (c : Config) (s : State) : Bool :=
  fullNode (dataCapacity c) s.dataWrite.write s.dataRead

def dataEmpty (c : Config) (s : State) : Bool :=
  (s.dataWrite.committed == s.dataRead) && !(dataFull c s)

def fallingAck (s : State) (i : Input) : Bool := s.previousAck && !i.ack

def dataSignals (c : Config) (s : State) (i : Input) : DataSignals :=
  { full := dataFull c s
    empty := dataEmpty c s
    writeAck := i.valid && !(dataFull c s)
    falling := fallingAck s i
    rewind := fallingAck s i && !s.emptyDelay && !(s.rewindBlock && !s.rewindRemember)
    advance := i.ack && !(dataEmpty c s)
    valid := !s.bubbleDelay && !s.emptyDelay && !s.rewindBlock }

structure HeaderSignals where
  full : Bool
  empty : Bool
  commit : Bool
  writeAck : Bool
  fetch : Bool
  advance : Bool
  deriving DecidableEq, Repr

def eofBit (word : Nat) : Bool := word / pow2 64 % 2 == 1

def headerFull (c : Config) (s : State) : Bool :=
  fullNode (headerCapacity c) s.headerWrite.write s.headerRead

def headerEmpty (c : Config) (s : State) : Bool :=
  (s.headerWrite.committed == s.headerRead) && !(headerFull c s)

def headerCommit (c : Config) (s : State) (i : Input) : Bool :=
  (i.valid && i.eof) && !(dataFull c s)

def headerSignals (c : Config) (s : State) (i : Input) : HeaderSignals :=
  { full := headerFull c s
    empty := headerEmpty c s
    commit := headerCommit c s i
    writeAck := !(headerFull c s) && headerCommit c s i
    fetch := eofBit s.dataOutput.word
    advance := eofBit s.dataOutput.word && !(headerEmpty c s) }

def packedInput (c : Config) (i : Input) : Nat :=
  (if i.valid && i.eof then pow2 c.payloadWidth else 0) +
    i.payload % pow2 c.payloadWidth

def boolNat (b : Bool) : Nat := if b then 1 else 0

structure Output where
  data : Nat
  valid : Bool
  ip : Nat
  eof : Bool
  discard : Bool
  bufferOverflow : Bool
  bufferEmpty : Bool
  ackIn : Bool
  status : Nat
  dataOrigin : Option Nat
  headerOrigin : Option Nat
  deriving DecidableEq, Repr

/-- Nine actual public outputs, plus two nonphysical event-identity observations. -/
def observe (c : Config) (s : State) (i : Input) : Output :=
  { data := s.dataOutput.word % pow2 64
    valid := (dataSignals c s i).valid
    ip := s.headerOutput.word
    eof := eofBit s.dataOutput.word
    discard := false
    bufferOverflow := headerFull c s || dataFull c s
    bufferEmpty := headerEmpty c s && s.emptyDelay
    ackIn := (dataSignals c s i).writeAck
    status := 8 * boolNat (headerFull c s) + 4 * boolNat (dataFull c s) +
      2 * boolNat (headerEmpty c s) + boolNat s.emptyDelay
    dataOrigin := s.dataOutput.origin
    headerOrigin := s.headerOutput.origin }

def nextDataRead (c : Config) (s : State) (g : DataSignals) : Nat :=
  if g.rewind then wrap (dataCapacity c) (s.dataRead + 2 * dataCapacity c - 1)
  else if g.advance then wrap (dataCapacity c) (s.dataRead + 1)
  else s.dataRead

def nextDataMemory (c : Config) (tick : Nat) (s : State) (i : Input)
    (g : DataSignals) : Memory :=
  if g.writeAck then writeMemory s.dataMemory
    (lowAddress (dataCapacity c) s.dataWrite.write) ⟨packedInput c i, some tick⟩
  else s.dataMemory

def nextHeaderMemory (c : Config) (tick : Nat) (s : State) (i : Input)
    (g : HeaderSignals) : Memory :=
  if g.writeAck then writeMemory s.headerMemory
    (lowAddress (headerCapacity c) s.headerWrite.write)
    ⟨i.ip % pow2 c.headerWidth, some tick⟩
  else s.headerMemory

def nextRewindRemember (s : State) (i : Input) (g : DataSignals) : Bool :=
  if i.ack then false else if g.falling then g.falling else s.rewindRemember

def nextRewindBlock (s : State) (i : Input) (g : DataSignals) : Bool :=
  if g.falling then false else if i.ack then s.rewindRemember else s.rewindBlock

/-- One synchronous edge. RAM readback uses pre-edge memory (read before write). -/
def step (c : Config) (tick : Nat) (s : State) (i : Input) : State :=
  let d := dataSignals c s i
  let h := headerSignals c s i
  { dataWrite := rollbackStep (dataCapacity c) s.dataWrite (i.valid && i.eof) i.discard d.writeAck
    headerWrite := rollbackStep (headerCapacity c) s.headerWrite h.commit false h.writeAck
    dataRead := nextDataRead c s d
    headerRead := if h.advance then wrap (headerCapacity c) (s.headerRead + 1) else s.headerRead
    dataMemory := nextDataMemory c tick s i d
    headerMemory := nextHeaderMemory c tick s i h
    dataOutput := s.dataMemory (lowAddress (dataCapacity c) s.dataRead)
    headerOutput := s.headerMemory (lowAddress (headerCapacity c) s.headerRead)
    emptyDelay := d.empty
    bubbleDelay := d.falling && !s.emptyDelay
    previousAck := i.ack
    rewindRemember := nextRewindRemember s i d
    rewindBlock := nextRewindBlock s i d
    almostFullDelay := decide ((s.dataWrite.write % dataCapacity c + dataCapacity c -
      s.dataRead % dataCapacity c) % dataCapacity c >
      dataCapacity c - pow2 (c.dataDepthBits - 1) - 1)
    writeCount := if d.writeAck then wrap (dataCapacity c) (s.writeCount + 1) else s.writeCount
    ackCount := if i.ack then wrap (dataCapacity c) (s.ackCount + 1) else s.ackCount
    overflowCount := if h.full || d.full then (s.overflowCount + 1) % pow2 32 else s.overflowCount }

def stateAt (c : Config) (startup : Startup) (input : Nat → Input) : Nat → State
  | 0 => initial startup
  | n + 1 => step c n (stateAt c startup input n) (input n)

def outputAt (c : Config) (startup : Startup) (input : Nat → Input) (n : Nat) : Output :=
  observe c (stateAt c startup input n) (input n)

def execute (c : Config) (tick : Nat) (s : State) : List Input → State × List Output
  | [] => (s, [])
  | i :: rest =>
    let tail := execute c (tick + 1) (step c tick s i) rest
    (tail.1, observe c s i :: tail.2)

end Casper.PktBuf
