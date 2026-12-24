import Std

/-!
# Resolved physical-clock model of `delay_bram_prog_dp`

This is a represented circuit interpreter, not `CasperLean.Core.Netlist.run`.
The delay input and physical ring both have `ramBits` bits (`depth = 2^ramBits`,
avoiding any silent 2x BRAM doubling). Its initial read address is zero and the
counter starts at `1 % depth`. The old-memory convention is immaterial for
collision-free commands (`delay <= 2^ramBits - 2`) because the read and write
addresses are proved distinct on every clock.

The runtime family has `0 < ramBits`. The successful empty source branch and
raw signed/unresolved configurations are classified in the separate source
structure module. Definitions here also have total values outside that runtime
domain, without asserting that the empty source block has runtime ports.

Every step is one physical clock. A stall freezes all hardware state.
Only the instrumentation clock advances. Cell.origin and Option are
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

def Config.maxDelay (c : Config) : Nat := 2 ^ c.ramBits - 2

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

/-- Common enable for the counter, subtractor, port A write and both RAM ports. -/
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
  wrAddr := 1 % c.depth
  rdAddr := 0
  memory := fun _ => initialCell zero
  registers := fun _ => none

/-- One simultaneous clock transition with a common clock enable. -/
def step (c : Config) (s : State c α) (x : Input α) : State c α where
  clock := s.clock + 1
  wrAddr := if advances c x then (s.wrAddr + 1) % c.depth else s.wrAddr
  rdAddr := if advances c x then wrapSub c.depth s.wrAddr x.delay else s.rdAddr
  memory := fun address =>
    if advances c x = true ∧ address = s.wrAddr then ⟨some s.clock, x.data⟩
    else s.memory address
  registers := if advances c x then shiftRegisters s.registers (s.memory s.rdAddr)
               else s.registers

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
  (1 + advanceCount c xs t) % c.depth

def readAddress (c : Config) (xs : Nat → Input α) : Nat → Nat
  | 0 => 0
  | t + 1 => if advances c (xs t) then wrapSub c.depth (writeAddress c xs t) (xs t).delay
             else readAddress c xs t

/-- Search backwards through physical write events, independently of the RAM. -/
def latestWriter (c : Config) (xs : Nat → Input α) : Nat → Nat → Option Nat
  | 0, _ => none
  | t + 1, address =>
    if advances c (xs t) = true ∧ address = writeAddress c xs t then some t
    else latestWriter c xs t address

/-- An input-only maximality relation, with strict old-memory read priority. -/
def LatestAt (c : Config) (xs : Nat → Input α)
    (time address event : Nat) : Prop :=
  event < time ∧ (advances c (xs event) = true ∧ address = writeAddress c xs event) ∧
    ∀ later, event < later → later < time → ¬(advances c (xs later) = true ∧ address = writeAddress c xs later)

def historyCell (c : Config) (zero : α) (xs : Nat → Input α)
    (time address : Nat) : Cell α :=
  match latestWriter c xs time address with
  | none => initialCell zero
  | some event => eventCell xs event

def readSpec (c : Config) (zero : α) (xs : Nat → Input α) (time : Nat) : Cell α :=
  historyCell c zero xs time (readAddress c xs time)

/-- Physical clock of the k-th preceding enabled edge, counting backwards. -/
def sampleClock (c : Config) (xs : Nat → Input α) : Nat → Nat → Option Nat
  | t, 0 => some t
  | 0, _ + 1 => none
  | t + 1, k + 1 => if advances c (xs t) then sampleClock c xs t k
                    else sampleClock c xs t (k + 1)

def registerSpec (c : Config) (zero : α) (xs : Nat → Input α)
    (time : Nat) (i : Fin c.latency) : Option (Cell α) :=
  (sampleClock c xs time (i.val + 1)).map (readSpec c zero xs)

def contract (c : Config) (zero : α) (xs : Nat → Input α) (time : Nat) :
    Option (Cell α) :=
  (sampleClock c xs time c.latency).map (readSpec c zero xs)

def publicContract (c : Config) (zero : α) (xs : Nat → Input α) (time : Nat) :
    Option α := (contract c zero xs time).map Cell.data

end CasperLean.DelayBramProgDp
