import CasperLean.Blocks.XengDescramble4AntNumeric
import CasperLean.Blocks.XengDescramble4AntRead

/-! Executable resolved circuit. The datapath carries every lane on every clock;
valid_out is a separate output. Ghost writer/subword identities distinguish equal
payloads. None records an out-of-range or mixed-port collision result in this
model, not a physical voltage or a missing valid pulse. The chosen RAM convention
uses LSB-first subwords, invalid mixed-port collisions, and saturated port-A
initialization words. Raw vendor execution remains outside the Lean bridge. -/
namespace Casper.Blocks.XengDescramble4Ant

structure Input (c : Config) where
  acc : Payload c.laneBits
  valid : Bool
  sync : Bool
  winValid : Bool

def Input.controls {c : Config} (i : Input c) : WriteInput :=
  ⟨i.valid, i.sync, i.winValid⟩

def familyWriteConfig (c : Config) : WriteConfig :=
  { pulseLength := c.pulseLength, windowModulus := 2 ^ c.pulseBits }

structure Writer where
  inputClock : Nat
  conjugated : Bool
  deriving DecidableEq, Repr

structure Cell (c : Config) where
  word : Payload c.paddedBits
  writer : Option Writer

structure Sample (c : Config) where
  lanes : Fin c.groupLanes → BitVec c.paddedBits
  writer : Option Writer
  subword : Nat

structure Output (c : Config) where
  accOut : Option (Sample c)
  validOut : Bool
  syncOut : Bool

abbrev Memory (c : Config) := Nat → Cell c
abbrev InitialMemory (c : Config) := Nat → Payload c.paddedBits

def zeroPayload (q : Nat) : Payload q := fun _ => 0
def zeroSample (c : Config) : Sample c := ⟨fun _ => 0, none, 0⟩

/-- Literal [1:288] interpreted as saturated unsigned narrow port-A words.
Only 11*d (at most 88) entries are addressed. This constructor states the chosen
resolved primitive convention; it is not a proof of a vendor simulator. -/
def sourceInitialNarrow (c : Config) (a : Nat) : Nat :=
  min (a + 1) (2 ^ c.readBits - 1)

def sourceInitialMemory (c : Config) : InitialMemory c := fun a k =>
  BitVec.ofNat c.paddedBits
    (sourceInitialNarrow c (a * c.demux.factor +
      (c.demux.factor - 1 - k.val / c.groupLanes)) /
      2 ^ ((c.groupLanes - 1 - k.val % c.groupLanes) * c.paddedBits))

def initialMemory (c : Config) (image : InitialMemory c) : Memory c :=
  fun a => ⟨image a, none⟩

structure MachineState (c : Config) where
  write : WriteState
  read : ReadState
  syncLatch : Bool
  data1 : Payload c.laneBits
  data2 : Payload c.laneBits
  origin1 : Option Nat
  origin2 : Option Nat
  memory : Memory c
  sample1 : Option (Sample c)
  sample2 : Option (Sample c)
  valid1 : Bool
  valid2 : Bool
  sync1 : Bool
  sync2 : Bool
  readArmed : Bool

def initialState (c : Config) (image : InitialMemory c) : MachineState c :=
  { write := {}, read := {}, syncLatch := false
    data1 := zeroPayload c.laneBits, data2 := zeroPayload c.laneBits
    origin1 := none, origin2 := none, memory := initialMemory c image
    sample1 := some (zeroSample c), sample2 := some (zeroSample c)
    valid1 := false, valid2 := false, sync1 := false, sync2 := false, readArmed := false }

def pendingCell (c : Config) (s : MachineState c) : Cell c :=
  { word := numericTransform c (lastTriangle s.write) s.data2
    writer := s.origin2.map (fun t => ⟨t, lastTriangle s.write⟩) }

def nextMemory (c : Config) (s : MachineState c) : Memory c := fun a =>
  if writeEnable s.write && decide (writeAddress s.write = a)
  then pendingCell c s else s.memory a

def collides (c : Config) (s : MachineState c) : Bool :=
  writeEnable s.write && decide (s.read.address / c.demux.factor = writeAddress s.write)

def sampleCell (c : Config) (cell : Cell c) (j : Nat) : Sample c :=
  { lanes := readGroup c cell.word j, writer := cell.writer, subword := j % c.demux.factor }

def ramSample (c : Config) (s : MachineState c) : Option (Sample c) :=
  if decide (s.read.address < 11 * c.demux.factor) && !collides c s
  then some (sampleCell c (s.memory (s.read.address / c.demux.factor)) s.read.address)
  else none

def transition (c : Config) (t : Nat) (i : Input c) (s : MachineState c) : MachineState c :=
  { write := writeStep (familyWriteConfig c) i.controls s.write
    read := readStep (familyReadConfig c) (startRead s.write) s.read
    syncLatch := syncStep i.sync (startRead s.write) s.syncLatch
    data1 := i.acc, data2 := s.data1
    origin1 := some t, origin2 := s.origin1
    memory := nextMemory c s
    sample1 := ramSample c s, sample2 := s.sample1
    valid1 := readFire (familyReadConfig c) s.read, valid2 := s.valid1
    sync1 := startRead s.write && s.syncLatch, sync2 := s.sync1
    readArmed := s.readArmed || s.sync2 }

def state (c : Config) (image : InitialMemory c) (input : Nat → Input c) : Nat → MachineState c
  | 0 => initialState c image
  | t + 1 => transition c t (input t) (state c image input t)

def observe (c : Config) (s : MachineState c) : Output c :=
  ⟨s.sample2, s.valid2 && s.readArmed, s.sync2⟩

def executeWith (c : Config) (image : InitialMemory c) (input : Nat → Input c) (t : Nat) : Output c :=
  observe c (state c image input t)

def execute (c : Config) (input : Nat → Input c) (t : Nat) : Output c :=
  executeWith c (sourceInitialMemory c) input t

/-- Incremental circuit execution; this does not call the stream evaluator. -/
def runFrom (c : Config) (t : Nat) (s : MachineState c) : List (Input c) → List (Output c)
  | [] => []
  | i :: rest => observe c s :: runFrom c (t + 1) (transition c t i s) rest

def run (c : Config) (image : InitialMemory c) (input : List (Input c)) : List (Output c) :=
  runFrom c 0 (initialState c image) input

def writeTrace (c : Config) (input : Nat → Input c) (t : Nat) : WriteState :=
  writeState (familyWriteConfig c) (fun k => (input k).controls) t

def startTrace (c : Config) (input : Nat → Input c) (t : Nat) : Bool :=
  startRead (writeTrace c input t)

def readTrace (c : Config) (input : Nat → Input c) (t : Nat) : ReadState :=
  readState (familyReadConfig c) (startTrace c input) t

theorem control_projection (c : Config) (image : InitialMemory c) (input : Nat → Input c) (t : Nat) :
    (state c image input t).write = writeTrace c input t ∧
    (state c image input t).read = readTrace c input t := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    constructor
    · change writeStep (familyWriteConfig c) (input t).controls (state c image input t).write = _
      rw [ih.1]
      rfl
    · change readStep (familyReadConfig c) (startRead (state c image input t).write)
        (state c image input t).read = _
      rw [ih.1, ih.2]
      rfl

theorem data_pipeline_exact (c : Config) (image : InitialMemory c) (input : Nat → Input c) (t : Nat) :
    (state c image input (t + 2)).data2 = (input t).acc ∧
    (state c image input (t + 2)).origin2 = some t := by
  exact ⟨rfl, rfl⟩

open Casper.XengDescrambleGate

def readArmed (c : Config) (input : Nat → Input c) :=
  armed (startTrace c input) (fun k => (input k).sync)

theorem latch_projection (c : Config) (image : InitialMemory c) (input : Nat → Input c) (t : Nat) :
    (state c image input t).syncLatch = pending (startTrace c input) (fun k => (input k).sync) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change syncStep (input t).sync (startRead (state c image input t).write)
      (state c image input t).syncLatch = _
    rw [(control_projection c image input t).1, ih]
    rfl

theorem armed_projection (c : Config) (image : InitialMemory c) (input : Nat → Input c) (t : Nat) :
    (state c image input (t + 2)).readArmed = readArmed c input t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change ((state c image input (t + 2)).readArmed ||
      (startRead (state c image input t).write && (state c image input t).syncLatch)) = _
    rw [ih, (control_projection c image input t).1, latch_projection]
    rfl

theorem public_latency_exact (c : Config) (image : InitialMemory c) (input : Nat → Input c) (t : Nat) :
    (executeWith c image input (t + 2)).accOut = ramSample c (state c image input t) ∧
    (executeWith c image input (t + 2)).validOut =
      (readFire (familyReadConfig c) (readTrace c input t) && readArmed c input t) ∧
    (executeWith c image input (t + 2)).syncOut =
      (startTrace c input t && (state c image input t).syncLatch) := by
  constructor
  · rfl
  constructor
  · change (readFire (familyReadConfig c) (state c image input t).read &&
      (state c image input (t + 2)).readArmed) = _
    rw [(control_projection c image input t).2, armed_projection]
  · change (startRead (state c image input t).write && (state c image input t).syncLatch) = _
    rw [(control_projection c image input t).1]
    rfl

theorem pre_sync_invalid (c : Config) (image : InitialMemory c) (input : Nat → Input c) (t : Nat)
    (quiet : ∀ k < t, (input k).sync = false) :
    (executeWith c image input t).validOut = false := by
  match t with
  | 0 | 1 => rfl
  | t + 2 =>
    rw [(public_latency_exact c image input t).2.1, readArmed,
      (before_sync _ _ t (fun k hk => quiet k (by omega))).1, Bool.and_false]

theorem initial_public_outputs (c : Config) (image : InitialMemory c) (input : Nat → Input c) :
    executeWith c image input 0 = ⟨some (zeroSample c), false, false⟩ ∧
    executeWith c image input 1 = ⟨some (zeroSample c), false, false⟩ := by
  exact ⟨rfl, rfl⟩

theorem run_length (c : Config) (t : Nat) (s : MachineState c) (input : List (Input c)) :
    (runFrom c t s input).length = input.length := by
  induction input generalizing t s with
  | nil => rfl
  | cons i rest ih => simp only [runFrom, List.length_cons, ih]

end Casper.Blocks.XengDescramble4Ant
