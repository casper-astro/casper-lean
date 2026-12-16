import Std

/-!
# Resolved physical-clock model of `delay_bram_prog_dp`

This is a represented circuit interpreter, not `CasperLean.Core.Netlist.run`.
The source initializer sets a one-cycle address subtractor, a dual-port RAM,
and an optional counter enable. It does not set several vendor defaults. This
model explicitly resolves them to a zero-start modular up-counter, true port-A
write enable, unsigned wrapping address subtraction, old-memory mixed-port
reads, zero-filled memory, and the latency convention below. Those choices are
an external correspondence boundary, not facts proved about System Generator.

The runtime family has `0 < ramBits`. The successful empty source branch and
raw signed/unresolved configurations are classified in the separate source
structure module. Definitions here also have total values outside that runtime
domain, without asserting that the empty source block has runtime ports.

Every step is one physical clock. In particular, `en = false` in async mode
holds only the address counter. Memory writes, address registration, and RAM
output registration continue. `Cell.origin` and outer `Option` values are
logical instrumentation: no physical valid or event-tag port is claimed.
-/

namespace CasperLean.DelayBramProgDp

universe u

structure Config where
  ramBits : Nat
  latency : Nat
  async : Bool
  deriving DecidableEq, Repr

def Config.depth (c : Config) : Nat := 2 ^ c.ramBits

def RuntimeConfig (c : Config) : Prop := 0 < c.ramBits

structure Input (α : Type u) where
  data : α
  delay : Nat
  en : Bool
  deriving DecidableEq, Repr

/-- A logical provenance tag distinguishes an initial zero from a written zero. -/
structure Cell (α : Type u) where
  origin : Option Nat
  data : α
  deriving DecidableEq, Repr

def initialCell (zero : α) : Cell α := ⟨none, zero⟩

def eventCell (xs : Nat → Input α) (t : Nat) : Cell α :=
  ⟨some t, (xs t).data⟩

/-- The source's async control affects the counter only. -/
def advances (c : Config) (x : Input α) : Bool := !c.async || x.en

def tickIncrement (c : Config) (x : Input α) : Nat :=
  if advances c x then 1 else 0

/-- Exact unsigned wrapping address subtraction, after resolving input coercion. -/
def wrapSub (depth address delay : Nat) : Nat :=
  (address % depth + depth - delay % depth) % depth

/-- `latency` physical registers; register zero captures this clock's RAM read. -/
def shiftRegisters {α : Type u} {latency : Nat}
    (registers : Fin latency → Option α) (sample : α)
    (i : Fin latency) : Option α :=
  if h : i.val = 0 then some sample
  else registers ⟨i.val - 1, by omega⟩

structure State (c : Config) (α : Type u) where
  clock : Nat
  wrAddr : Nat
  rdAddr : Nat
  memory : Nat → Cell α
  registers : Fin c.latency → Option (Cell α)

def initialState (c : Config) (zero : α) : State c α where
  clock := 0
  wrAddr := 0
  rdAddr := 0
  memory := fun _ => initialCell zero
  registers := fun _ => none

/--
One simultaneous clock transition. The RAM read sees the old memory, then port
A writes unconditionally. Port B's write enable is the source's explicit zero.
The read-address register captures the current counter minus current delay.
-/
def step (c : Config) (s : State c α) (x : Input α) : State c α where
  clock := s.clock + 1
  wrAddr := (s.wrAddr + tickIncrement c x) % c.depth
  rdAddr := wrapSub c.depth s.wrAddr x.delay
  memory := fun address =>
    if address = s.wrAddr then ⟨some s.clock, x.data⟩
    else s.memory address
  registers := shiftRegisters s.registers (s.memory s.rdAddr)

/-- Public port B value before the current edge, with zero-latency read allowed. -/
def output (c : Config) (s : State c α) : Option (Cell α) :=
  if h : c.latency = 0 then some (s.memory s.rdAddr)
  else s.registers ⟨c.latency - 1, by omega⟩

/-- The executable interpreter over an arbitrary finite prefix of an infinite input. -/
def run (c : Config) (zero : α) (xs : Nat → Input α) : Nat → State c α
  | 0 => initialState c zero
  | t + 1 => step c (run c zero xs t) (xs t)

def observe (c : Config) (zero : α) (xs : Nat → Input α) (t : Nat) :
    Option (Cell α) := output c (run c zero xs t)

/-- The sole public data port, with logical provenance instrumentation erased. -/
def dout (c : Config) (zero : α) (xs : Nat → Input α) (t : Nat) : Option α :=
  (observe c zero xs t).map Cell.data

/-! ## Independent history specification

The contract below does not call `step`, `run`, `output`, or `observe`. It counts
input-side advance decisions and searches the immutable preceding input history
for the most recent writer of an address. It has neither mutable RAM nor a
register-shift implementation. Its maximal-writer relation is characterized in
the proofs so that equal payloads cannot conceal an incorrect selected event.
-/

def advanceCount (c : Config) (xs : Nat → Input α) : Nat → Nat
  | 0 => 0
  | t + 1 => advanceCount c xs t + tickIncrement c (xs t)

def writeAddress (c : Config) (xs : Nat → Input α) (t : Nat) : Nat :=
  advanceCount c xs t % c.depth

def readAddress (c : Config) (xs : Nat → Input α) : Nat → Nat
  | 0 => 0
  | t + 1 => wrapSub c.depth (writeAddress c xs t) (xs t).delay

/-- Search backwards through physical write events, independently of the RAM. -/
def latestWriter (c : Config) (xs : Nat → Input α) : Nat → Nat → Option Nat
  | 0, _ => none
  | t + 1, address =>
    if address = writeAddress c xs t then some t
    else latestWriter c xs t address

/-- An input-only maximality relation, with strict old-memory read priority. -/
def LatestAt (c : Config) (xs : Nat → Input α)
    (time address event : Nat) : Prop :=
  event < time ∧ address = writeAddress c xs event ∧
    ∀ later, event < later → later < time → address ≠ writeAddress c xs later

def historyCell (c : Config) (zero : α) (xs : Nat → Input α)
    (time address : Nat) : Cell α :=
  match latestWriter c xs time address with
  | none => initialCell zero
  | some event => eventCell xs event

def readSpec (c : Config) (zero : α) (xs : Nat → Input α) (time : Nat) : Cell α :=
  historyCell c zero xs time (readAddress c xs time)

def registerSpec (c : Config) (zero : α) (xs : Nat → Input α)
    (time : Nat) (i : Fin c.latency) : Option (Cell α) :=
  if i.val < time then some (readSpec c zero xs (time - (i.val + 1)))
  else none

/-- Startup is logically absent for exactly `latency` clocks. Thereafter a read
is present every clock, even if its cell still contains the initialized zero. -/
def contract (c : Config) (zero : α) (xs : Nat → Input α) (time : Nat) :
    Option (Cell α) :=
  if time < c.latency then none
  else some (readSpec c zero xs (time - c.latency))

def publicContract (c : Config) (zero : α) (xs : Nat → Input α) (time : Nat) :
    Option α := (contract c zero xs time).map Cell.data

end CasperLean.DelayBramProgDp
