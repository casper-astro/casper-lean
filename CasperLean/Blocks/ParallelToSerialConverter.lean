import Std
import Lean.Elab.Tactic.Omega

/-!
# Executable represented parallel-to-serial register chain

This module interprets the chain drawn by `parallel_to_serial_converter_init.m`
at mlib_devel ae0a1f9e9c6024a59410d6ca41f0443e9f646898. It is a specialized
represented-circuit interpreter, **not** `Casper.HW.Netlist.run` or its recursive
`eval`. The source graph bridge is in `ParallelToSerialConverterStructure`.

State at clock `t` is observed before applying input `t`. The child has a
zero-latency load mux followed by an enabled register initialized to zero.
`ld || shift` enables every register; `ld` selects the pin slice, so load wins
when both controls are asserted. Stage zero receives zero filler; stage `i+1`
receives the old stage `i`; the final stage is the public output.
-/

namespace Casper.ParallelToSerial

inductive ChunkOrder where
  | msb | lsb
  deriving DecidableEq, Repr

/-- LSB-indexed lane loaded into physical stage i, numbered from the filler. -/
def stageLane (o : ChunkOrder) (n i : Nat) : Nat :=
  match o with
  | .msb => i
  | .lsb => n - 1 - i

/-- Independent wire protocol indexed by shift count from the load edge. -/
def serialLane (o : ChunkOrder) (n j : Nat) : Nat :=
  match o with
  | .msb => n - 1 - j
  | .lsb => j

theorem stageLane_lt (o : ChunkOrder) {n i : Nat} (hi : i < n) :
    stageLane o n i < n := by cases o <;> simp only [stageLane] <;> omega

theorem serialLane_lt (o : ChunkOrder) {n j : Nat} (hj : j < n) :
    serialLane o n j < n := by cases o <;> simp only [serialLane] <;> omega

theorem serialLane_inverse (o : ChunkOrder) {n j : Nat} (hj : j < n) :
    serialLane o n (serialLane o n j) = j := by
  cases o <;> simp only [serialLane] <;> omega

theorem order_routing (o : ChunkOrder) {n j : Nat} (hj : j < n) :
    stageLane o n (n - 1 - j) = serialLane o n j := by
  cases o <;> simp only [stageLane, serialLane] <;> omega

/-- Resolved, present input wires. The source has no validity, reset or ready port. -/
structure Input (n w : Nat) where
  pin : BitVec (n * w)
  ld : Bool
  shift : Bool
  deriving DecidableEq, Repr

/-- The source Slice uses lower-bit location relative to LSB, unsigned and bp=0. -/
def slice {n w : Nat} (pin : BitVec (n * w)) (lane : Nat) : BitVec w :=
  BitVec.ofNat w (pin.toNat / 2 ^ (lane * w))

/-- Explicit zero-latency Mux: data 0 is previous stage; data 1 is pin slice. -/
def mux {α : Type u} (select : Bool) (previous loaded : α) : α :=
  if select then loaded else previous

/-- Enabled register transition. There is no reset input. -/
def register {α : Type u} (enable : Bool) (old data : α) : α :=
  if enable then data else old

/-- Executable shifter child (source Mux followed by Register1). -/
def childStep {α : Type u} (ld shift : Bool) (old previous loaded : α) : α :=
  register (ld || shift) old (mux ld previous loaded)

abbrev Cells (n : Nat) (α : Type u) := Fin n → α
abbrev State (n w : Nat) := Cells n (BitVec w)

/-- The wiring into child port `prev`; stage zero is wired to zero filler. -/
def previous {n : Nat} {α : Type u} (zero : α) (state : Cells n α) (i : Fin n) : α :=
  if h : i.val = 0 then zero else state ⟨i.val - 1, by omega⟩

/-- Execute all children simultaneously from the old register bank. -/
def chainStep {n : Nat} {α : Type u} (zero : α) (loaded : Cells n α)
    (ld shift : Bool) (state : Cells n α) : Cells n α :=
  fun i => childStep ld shift (state i) (previous zero state i) (loaded i)

/-- Generic executable register-bank runner; no contract is assumed of a child. -/
def chainRun {n : Nat} {α : Type u} (zero : α) (loaded : Nat → Cells n α)
    (controls : Nat → Bool × Bool) : Nat → Cells n α
  | 0 => fun _ => zero
  | t + 1 => chainStep zero (loaded t) (controls t).1 (controls t).2
      (chainRun zero loaded controls t)

def step (o : ChunkOrder) {n w : Nat} (state : State n w) (input : Input n w) : State n w :=
  chainStep (0 : BitVec w) (fun i => slice input.pin (stageLane o n i.val)) input.ld input.shift state

/-- Physical word execution, with initialized zero registers. -/
def run (o : ChunkOrder) {n w : Nat} (inputs : Nat → Input n w) : Nat → State n w :=
  chainRun (0 : BitVec w) (fun t i => slice (inputs t).pin (stageLane o n i.val))
    (fun t => ((inputs t).ld, (inputs t).shift))

/-- Public output; `none` means no stage/output driver in the zero-stage extension.
It is not a hardware validity signal. Positive chains always return `some`. -/
def output (o : ChunkOrder) {n w : Nat} (inputs : Nat → Input n w) (t : Nat) : Option (BitVec w) :=
  if h : 0 < n then some (run o inputs t ⟨n - 1, by omega⟩) else none

/-- Event identity is independent of data equality. `clock` identifies a load edge,
`lane` the zero-based LSB slice of that loaded pin. -/
structure Origin where
  clock : Nat
  lane : Nat
  deriving DecidableEq, Repr

/-- Ghost instrumentation. Erasing `origin` recovers physical execution. -/
structure Tracked (w : Nat) where
  bits : BitVec w
  origin : Option Origin
  deriving DecidableEq, Repr

def trackedZero (w : Nat) : Tracked w := ⟨0, none⟩

def trackedRun (o : ChunkOrder) {n w : Nat} (inputs : Nat → Input n w) : Nat → Cells n (Tracked w) :=
  chainRun (trackedZero w)
    (fun t i => ⟨slice (inputs t).pin (stageLane o n i.val), some ⟨t, stageLane o n i.val⟩⟩)
    (fun t => ((inputs t).ld, (inputs t).shift))

def trackedOutput (o : ChunkOrder) {n w : Nat} (inputs : Nat → Input n w) (t : Nat) : Option (Tracked w) :=
  if h : 0 < n then some (trackedRun o inputs t ⟨n - 1, by omega⟩) else none

/-- Control events, recorded newest first. Idle clocks produce no event. -/
inductive Event where
  | load (clock : Nat)
  | shift
  deriving DecidableEq, Repr

def events (controls : Nat → Bool × Bool) : Nat → List Event
  | 0 => []
  | t + 1 =>
      if (controls t).1 then Event.load t :: events controls t
      else if (controls t).2 then Event.shift :: events controls t
      else events controls t

/-- Independent history description: the most recent load and the number of
shift-only enabled edges since it. The backwards scan stops at the first load.
It never calls any circuit transition, state or execution function. -/
structure Frame where
  clock : Nat
  shifts : Nat
  deriving DecidableEq, Repr

def latest : List Event → Option Frame
  | [] => none
  | .load clock :: _ => some ⟨clock, 0⟩
  | .shift :: rest => (latest rest).map (fun f => ⟨f.clock, f.shifts + 1⟩)

/-- Closed per-stage contract, indexed by event age, rather than register state.
Filler is selected after all contributing lanes have shifted out. -/
def stageSpec {n : Nat} {α : Type u} (zero : α) (loaded : Nat → Cells n α)
    (history : List Event) (i : Fin n) : α :=
  match latest history with
  | none => zero
  | some frame => if h : frame.shifts ≤ i.val then
      loaded frame.clock ⟨i.val - frame.shifts, by omega⟩
    else zero

def wordSpec (o : ChunkOrder) {n w : Nat} (inputs : Nat → Input n w) (t : Nat) (i : Fin n) : BitVec w :=
  stageSpec (0 : BitVec w) (fun k j => slice (inputs k).pin (stageLane o n j.val))
    (events (fun k => ((inputs k).ld, (inputs k).shift)) t) i

def trackedSpec (o : ChunkOrder) {n w : Nat} (inputs : Nat → Input n w) (t : Nat) (i : Fin n) : Tracked w :=
  stageSpec (trackedZero w)
    (fun k j => ⟨slice (inputs k).pin (stageLane o n j.val), some ⟨k, stageLane o n j.val⟩⟩)
    (events (fun k => ((inputs k).ld, (inputs k).shift)) t) i

/-- Number of asserted shift inputs in a finite clock interval. Under `NoLoad`
these are precisely the enabled shift-only service edges. This is a direct
count over input clocks, independent of circuit execution and output presence. -/
def shiftCount {n w : Nat} (inputs : Nat → Input n w) (start length : Nat) : Nat :=
  ((List.range length).filter (fun j => (inputs (start + j)).shift)).length

def NoLoad {n w : Nat} (inputs : Nat → Input n w) (start length : Nat) : Prop :=
  ∀ j, j < length → (inputs (start + j)).ld = false

/-- Input-side service schedule: after a load at `loadClock`, the listed
observation clocks include exactly `j` subsequent shift edges and no reload.
The schedule is environmental input data, not an assumed output contract. -/
structure ServiceSchedule {n w : Nat} (inputs : Nat → Input n w)
    (loadClock : Nat) where
  loaded : (inputs loadClock).ld = true
  elapsed : Nat → Nat
  noReload : ∀ j, j < n → NoLoad inputs (loadClock + 1) (elapsed j)
  serviced : ∀ j, j < n → shiftCount inputs (loadClock + 1) (elapsed j) = j

/-- A productive witness: load the supplied word at clock zero, then shift
every clock. This exists at every `n,w`, with useful nonempty behavior for n>0. -/
def burst {n w : Nat} (pin : BitVec (n * w)) (t : Nat) : Input n w :=
  ⟨pin, decide (t = 0), decide (0 < t)⟩

/-- Entire finite input prefix used by time-indexed execution. -/
def SamePrefix {n w : Nat} (a b : Nat → Input n w) (t : Nat) : Prop :=
  ∀ k, k < t → a k = b k

end Casper.ParallelToSerial
