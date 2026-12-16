import CasperLean.Blocks.VaccTvgNumeric

/-! Executable, cycle-indexed model of the pinned vacc_tvg register network.
Every state field is a register or delay in the static source. Event/origin
labels are ghost observations; the physical interface has sync/data/valid.
-/
namespace Casper.VaccTvg

def sourcePin : String := "a56efef5066d816749dc5829c07173ad4dae4bdf"
def catalogEntry : String := "casper_library_accumulators/vacc_tvg"
def maskDefaultLength : Int := 139264
def modulus : Nat := 2 ^ 32

structure Config where
  length : Nat
  positive : 0 < length
  bounded : length ≤ modulus
  format : DataFormat

inductive LengthBoundary where
  | nonpositive
  | exceedsWord
  deriving DecidableEq, Repr

/-- Classification at the resolved-model boundary, not a MATLAB error claim. -/
def resolveLength (f : DataFormat) (raw : Int) : Except LengthBoundary Config :=
  if h : 0 < raw then
    if k : raw.toNat ≤ modulus then
      .ok ⟨raw.toNat, by omega, k, f⟩
    else .error .exceedsWord
  else .error .nonpositive

structure Registers where
  writeData : Word := 0
  total : Word := 0
  perGroup : Word := 0
  period : Word := 0
  location : Word := 0
  vectorValue : Word := 0
  deriving DecidableEq, Repr

def simulationRegisters : Registers :=
  ⟨0, 512000, 16, 128, 2, 10000⟩

structure Input where
  control : Nat
  sync : Bool
  dataCode : Int
  valid : Bool
  registers : Registers
  deriving DecidableEq, Repr

def bit (i : Input) (n : Nat) : Bool := i.control.testBit n

def simulationInput (control : Nat) (sync : Bool) (dataCode : Int)
    (valid : Bool) : Input :=
  ⟨control, sync, dataCode, valid, simulationRegisters⟩

inductive Origin where
  | startup
  | external (clock : Nat)
  | processor (clock : Nat)
  | counter (clock : Nat) (position : Nat)
  | vector (clock : Nat)
  deriving DecidableEq, Repr

structure Payload where
  code : Int
  origin : Origin
  deriving DecidableEq, Repr

structure Packet where
  sync : Bool
  data : Payload
  valid : Bool
  event : Option Nat
  deriving DecidableEq, Repr

def emptyPayload : Payload := ⟨0, .startup⟩
def emptyPacket : Packet := ⟨false, emptyPayload, false, none⟩

structure Delay2 (α : Type) where
  early : α
  late : α

def Delay2.shift (d : Delay2 α) (a : α) : Delay2 α := ⟨a, d.early⟩
def Delay2.init (a : α) : Delay2 α := ⟨a, a⟩

structure Front where
  packet : Packet
  insertCounter : Bool

def emptyFront : Front := ⟨emptyPacket, false⟩

structure Limits where
  total : Word
  perGroup : Word
  period : Word

def zeroLimits : Limits := ⟨0, 0, 0⟩
def limits (r : Registers) : Limits := ⟨r.total, r.perGroup, r.period⟩

structure PulseState where
  group : Word
  pulse : Word
  total : Word
  previousRun : Bool
  previousParity : Bool

def PulseState.init : PulseState := ⟨1, 0, 1, false, false⟩

structure PulseWires where
  restart : Bool
  clearGroup : Bool
  advancePulse : Bool
  valid : Bool
  running : Bool

def pulseWires (q : PulseState) (run : Bool) (l : Limits) : PulseWires :=
  { restart := run && !q.previousRun
    clearGroup := (run && !q.previousRun) || (q.group.toNat == l.period.toNat)
    advancePulse := run && (q.pulse.toNat < l.perGroup.toNat) &&
      (q.total.toNat ≤ l.total.toNat)
    valid := (q.pulse.toNat.testBit 0 != q.previousParity) &&
      (q.total.toNat ≤ l.total.toNat)
    running := q.total.toNat ≤ l.total.toNat }

def increment (w : Word) : Word := BitVec.ofNat 32 (w.toNat + 1)

def pulseStep (q : PulseState) (run : Bool) (l : Limits) : PulseState :=
  let w := pulseWires q run l
  { group := if w.clearGroup then 1 else increment q.group
    pulse := if w.clearGroup then 0 else if w.advancePulse then increment q.pulse else q.pulse
    total := if w.restart then 1 else if w.valid then increment q.total else q.total
    previousRun := run
    previousParity := q.pulse.toNat.testBit 0 }

/-- Counter outputs are old state. Reset has priority at the following edge. -/
def counterStep (cfg : Config) (q : Word) (sync valid : Bool) : Word :=
  if sync then 0
  else if valid then
    if q.toNat == cfg.length - 1 then 0 else increment q
  else q

structure State where
  pulse : PulseState
  runDelay : Bool
  limitDelay : Delay2 Limits
  previousReset : Bool
  frontDelay : Delay2 Front
  counter : Word
  middleDelay : Delay2 Packet
  vectorCounter : Word
  compareDelay : Bool
  outputDelay : Delay2 Packet
  valueDelay : Delay2 Payload

def initial : State :=
  { pulse := .init
    runDelay := false
    limitDelay := .init zeroLimits
    previousReset := false
    frontDelay := .init emptyFront
    counter := 0
    middleDelay := .init emptyPacket
    vectorCounter := 0
    compareDelay := false
    outputDelay := .init emptyPacket
    valueDelay := .init emptyPayload }

def selectFront (cfg : Config) (t : Nat) (s : State) (i : Input) : Front :=
  { packet :=
      { sync := if bit i 2 then bit i 5 && !s.previousReset else i.sync
        data := if bit i 1 then ⟨embedWord cfg.format i.registers.writeData, .processor t⟩
          else ⟨embedInput cfg.format i.dataCode, .external t⟩
        valid := if bit i 2 then (pulseWires s.pulse s.runDelay s.limitDelay.late).valid
          else i.valid
        event := some t }
    insertCounter := bit i 4 }

def counterPacket (cfg : Config) (t : Nat) (s : State) : Packet :=
  { s.frontDelay.late.packet with
    data := if s.frontDelay.late.insertCounter then
      ⟨embedWord cfg.format s.counter, .counter t s.counter.toNat⟩
    else s.frontDelay.late.packet.data }

def vectorPayload (cfg : Config) (t : Nat) (i : Input) : Payload :=
  ⟨embedWord cfg.format i.registers.vectorValue, .vector t⟩

def observe (s : State) (i : Input) : Packet :=
  { s.outputDelay.late with
    data := if bit i 3 && s.compareDelay then s.valueDelay.late
      else s.outputDelay.late.data }

def step (cfg : Config) (t : Nat) (s : State) (i : Input) : State :=
  { pulse := pulseStep s.pulse s.runDelay s.limitDelay.late
    runDelay := bit i 0
    limitDelay := s.limitDelay.shift (limits i.registers)
    previousReset := bit i 5
    frontDelay := s.frontDelay.shift (selectFront cfg t s i)
    counter := counterStep cfg s.counter s.frontDelay.late.packet.sync
      s.frontDelay.late.packet.valid
    middleDelay := s.middleDelay.shift (counterPacket cfg t s)
    vectorCounter := counterStep cfg s.vectorCounter s.middleDelay.late.sync
      s.middleDelay.late.valid
    compareDelay := s.vectorCounter.toNat == i.registers.location.toNat
    outputDelay := s.outputDelay.shift s.middleDelay.late
    valueDelay := s.valueDelay.shift (vectorPayload cfg t i) }

def run (cfg : Config) (input : Nat → Input) : Nat → State
  | 0 => initial
  | t + 1 => step cfg t (run cfg input t) (input t)

def output (cfg : Config) (input : Nat → Input) (t : Nat) : Packet :=
  observe (run cfg input t) (input t)

end Casper.VaccTvg
