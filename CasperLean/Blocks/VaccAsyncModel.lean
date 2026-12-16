import CasperLean.Blocks.VaccAsyncControl
import CasperLean.Blocks.VaccAsyncArithmetic

/-! The represented primitive circuit has fixed, clocked registers and a
read-before-write two-port RAM. All delay registers start at numeric zero or
false. These are declared primitive semantics, not a claim about undocumented
vendor startup or mixed-port collision behavior. The independent ledger below
contains event identities only; payload values are interpreted afterwards. -/

namespace Casper.VaccAsync

structure Input where
  sample : Sample
  valid : Bool
  newAcc : Bool
  deriving DecidableEq, Repr

def Input.control (i : Input) : ControlInput := ⟨i.valid, i.newAcc⟩

def zeroInput : Input := ⟨⟨0, 0⟩, false, false⟩

def inputAt (input : Nat → Input) : Option Nat → Input
  | none => zeroInput
  | some t => input t

structure Pipe3 (α : Type) where
  a : α
  b : α
  c : α
  deriving DecidableEq, Repr

structure Pipe4 (α : Type) where
  a : α
  b : α
  c : α
  d : α
  deriving DecidableEq, Repr

structure Pipe5 (α : Type) where
  a : α
  b : α
  c : α
  d : α
  e : α
  deriving DecidableEq, Repr

def Pipe3.fill {α : Type} (x : α) : Pipe3 α := ⟨x, x, x⟩
def Pipe4.fill {α : Type} (x : α) : Pipe4 α := ⟨x, x, x, x⟩
def Pipe5.fill {α : Type} (x : α) : Pipe5 α := ⟨x, x, x, x, x⟩

def Pipe3.push {α : Type} (p : Pipe3 α) (x : α) : Pipe3 α := ⟨x, p.a, p.b⟩
def Pipe4.push {α : Type} (p : Pipe4 α) (x : α) : Pipe4 α := ⟨x, p.a, p.b, p.c⟩
def Pipe5.push {α : Type} (p : Pipe5 α) (x : α) : Pipe5 α := ⟨x, p.a, p.b, p.c, p.d⟩

structure State (c : Config) where
  control : ControlPipeline
  memory : Nat → BitVec c.width
  ramRead : Pipe3 (BitVec c.width)
  dataDelay : Pipe4 Sample
  addressDelay : Pipe4 Nat
  writeEnable : Pipe5 Bool
  clearDelay : Pipe3 Bool
  adder : BitVec c.width

structure Output (c : Config) where
  word : BitVec c.width
  valid : Bool
  sync : Bool
  deriving DecidableEq, Repr

def initialState (c : Config) : State c := {
  control := controlPipelineInit
  memory := fun _ => 0
  ramRead := .fill 0
  dataDelay := .fill zeroInput.sample
  addressDelay := .fill 0
  writeEnable := .fill false
  clearDelay := .fill false
  adder := 0 }

def memoryWrite (c : Config) (memory : Nat → BitVec c.width)
    (enable : Bool) (address : Nat) (word : BitVec c.width) : Nat → BitVec c.width :=
  fun a => if enable then if address = a then word else memory a else memory a

def step (c : Config) (s : State c) (i : Input) : State c := {
  control := controlPipelineStep c s.control i.control
  memory := memoryWrite c s.memory s.writeEnable.e s.addressDelay.d s.adder
  ramRead := s.ramRead.push (s.memory s.control.logic.counter)
  dataDelay := s.dataDelay.push i.sample
  addressDelay := s.addressDelay.push s.control.logic.counter
  writeEnable := s.writeEnable.push i.valid
  clearDelay := s.clearDelay.push s.control.logic.flush
  adder := addWord c s.dataDelay.d (if s.clearDelay.c then 0 else s.ramRead.c) }

def run (c : Config) (input : Nat → Input) : Nat → State c
  | 0 => initialState c
  | t + 1 => step c (run c input t) (input t)

def output (c : Config) (s : State c) : Output c :=
  ⟨s.ramRead.c, s.control.validStage2, s.control.syncStage3⟩

def execute (c : Config) (input : Nat → Input) (t : Nat) : Output c :=
  output c (run c input t)

/-- Newest first. Distinct input times remain visible even for equal payloads. -/
abbrev EventHistory := List Nat

def wordOfEvent (c : Config) (input : Nat → Input) (e : Nat) : BitVec c.width :=
  BitVec.ofInt c.width (scaledInput c (input e).sample)

def eventsWord (c : Config) (input : Nat → Input) : EventHistory → BitVec c.width
  | [] => 0
  | e :: es => wordOfEvent c input e + eventsWord c input es

structure Snapshot where
  time : Option Nat
  address : Nat
  clear : Bool
  events : EventHistory
  deriving DecidableEq, Repr

def emptySnapshot : Snapshot := ⟨none, 0, false, []⟩

def historyAt (history : List Snapshot) (lag : Nat) : Snapshot :=
  history.getD lag emptySnapshot

abbrev WriteHistory := List (Nat × EventHistory)

def lookupEvents (writes : WriteHistory) (address : Nat) : EventHistory :=
  match writes with
  | [] => []
  | (a, es) :: rest => if a = address then es else lookupEvents rest address

structure Ledger where
  writes : WriteHistory
  history : List Snapshot
  deriving DecidableEq, Repr

def ledgerInit : Ledger := ⟨[], []⟩

def prependOrigin (origin : Option Nat) (prior : EventHistory) : EventHistory :=
  match origin with
  | none => prior
  | some e => e :: prior

def pendingEvents (history : List Snapshot) : EventHistory :=
  prependOrigin (historyAt history 4).time
    (if (historyAt history 3).clear then [] else (historyAt history 3).events)

def ledgerSnapshot (c : Config) (input : Nat → Input) (t : Nat)
    (writes : WriteHistory) : Snapshot := {
  time := some t
  address := (controlSpec c (fun k => (input k).control) t).counter
  clear := (controlSpec c (fun k => (input k).control) t).flush
  events := lookupEvents writes (controlSpec c (fun k => (input k).control) t).counter }

/-- A write due at clock t consumes the input identity at t-5 and the RAM
snapshot at t-4. The snapshot for t observes the old write ledger, so a
simultaneous write cannot affect that read. No payload or physical State is
used by this scheduling specification. -/
def ledgerWrites (input : Nat → Input) (l : Ledger) : WriteHistory :=
  if (inputAt input (historyAt l.history 4).time).valid then
    ((historyAt l.history 3).address, pendingEvents l.history) :: l.writes
  else l.writes

def ledgerStep (c : Config) (input : Nat → Input) (t : Nat) (l : Ledger) : Ledger :=
  ⟨ledgerWrites input l, ledgerSnapshot c input t l.writes :: l.history⟩

def ledgerRun (c : Config) (input : Nat → Input) : Nat → Ledger
  | 0 => ledgerInit
  | t + 1 => ledgerStep c input t (ledgerRun c input t)

def specification (c : Config) (input : Nat → Input) (t : Nat) : Output c := {
  word := eventsWord c input (historyAt (ledgerRun c input t).history 2).events
  valid := (historyAt (ledgerRun c input t).history 2).clear &&
    (inputAt input (historyAt (ledgerRun c input t).history 3).time).valid
  sync := start (inputAt input (historyAt (ledgerRun c input t).history 3).time).control }

/-- Physical RAM state interpreted from the independent last-write ledger. -/
def memorySpecification (c : Config) (input : Nat → Input) (t address : Nat) : BitVec c.width :=
  eventsWord c input (lookupEvents (ledgerRun c input t).writes address)

end Casper.VaccAsync
