import Std

/-!
Executable resolved model of the pinned Red Pitaya DAC RTL wrapper.  The
wrapper accepts arbitrary FIFO observations; the bounded queue below is a
separately specified abstract realization, not a claim about asynchronous
vendor pointer synchronization.  ODDR outputs are exact primitive input pins,
not waveforms under an unstated DDR_CLK_EDGE default. The raw three-input
reset clears the FIFO immediately. Independently clocked, initialized two-stage
synchronizers hold the DSP capture/write side and ADC read/output side through
their own two release edges; all downstream logic samples the old stages.
-/

namespace CasperLean.RedPitayaDac.Hardware

inductive Width where
  | bits10 | bits14 | bits16
  deriving DecidableEq

def Width.bits : Width → Nat
  | .bits10 => 10
  | .bits14 => 14
  | .bits16 => 16

def Width.half : Width → Nat
  | .bits10 => 512
  | .bits14 => 8192
  | .bits16 => 32768

/-- The physical sign bit and all lower bits of one two's-complement word. -/
structure Sample (w : Width) where
  sign : Bool
  low : Fin w.half
  deriving DecidableEq

def rawValue (x : Sample w) : Nat :=
  (if x.sign then w.half else 0) + x.low.val

def signedValue (x : Sample w) : Int :=
  if x.sign then (x.low.val : Int) - w.half else x.low.val

/-- Numeric semantics of complementing the lower n-1 bits, retaining the MSB,
then zero-extending to the 16-bit input register. -/
def convert (x : Sample w) : BitVec 16 :=
  BitVec.ofNat 16 ((if x.sign then w.half else 0) + (w.half - 1 - x.low.val))

structure Packet where
  origin : Nat
  i : BitVec 16
  q : BitVec 16
  deriving DecidableEq

def encodePair (origin : Nat) (i q : Sample w) : Packet :=
  ⟨origin, convert i, convert q⟩

def pack (p : Packet) : BitVec 32 :=
  BitVec.ofNat 32 (p.q.toNat * 65536 + p.i.toNat)

def unpackI (data : BitVec 32) : BitVec 16 :=
  BitVec.ofNat 16 data.toNat

def unpackQ (data : BitVec 32) : BitVec 16 :=
  BitVec.ofNat 16 (data.toNat / 65536)

def zeroPacket : Packet := ⟨0, 0, 0⟩

structure Input (w : Width) where
  dspTick : Bool
  adcTick : Bool
  dacReset : Bool
  dacReset2 : Bool
  dspReset : Bool
  valid : Bool
  i : Sample w
  q : Sample w

def reset (e : Input w) : Bool := e.dacReset || e.dacReset2 || e.dspReset

/-- Exact `red_pitaya_reset_sync` register from the target infrastructure RTL. -/
structure ResetSync where
  hi : Bool := true
  lo : Bool := true
  deriving DecidableEq

def releasedSync : ResetSync := ⟨false, false⟩

def resetSyncStep (s : ResetSync) (raw edge : Bool) : ResetSync :=
  if raw then {} else if edge then ⟨s.lo, false⟩ else s

/-- The board infrastructure has independent DSP and ADC reset synchronizers. -/
structure InfrastructureResetSync where
  dsp : ResetSync := {}
  adc : ResetSync := {}
  deriving DecidableEq

def clocksUnlocked (adcLocked dspLocked : Bool) : Bool := !(adcLocked && dspLocked)

def infrastructureResetStep (s : InfrastructureResetSync)
    (adcLocked dspLocked dspEdge adcEdge : Bool) : InfrastructureResetSync :=
  ⟨resetSyncStep s.dsp (clocksUnlocked adcLocked dspLocked) dspEdge,
    resetSyncStep s.adc (clocksUnlocked adcLocked dspLocked) adcEdge⟩

def boardDspReset (s : InfrastructureResetSync) (adcLocked dspLocked : Bool) : Bool :=
  clocksUnlocked adcLocked dspLocked || s.dsp.hi

def boardAdcReset (s : InfrastructureResetSync) (adcLocked dspLocked : Bool) : Bool :=
  clocksUnlocked adcLocked dspLocked || s.adc.hi

/-- The source explicitly assigns dac_rst = adc_rst. -/
def boardDacReset (s : InfrastructureResetSync) (adcLocked dspLocked : Bool) : Bool :=
  boardAdcReset s adcLocked dspLocked

/-- Exact source instance, clock, asynchronous input and publicly driven output. -/
def publicDspResetBinding : String × String × String × String :=
  ("dsp_reset_sync", "dsp_clk", "clocks_unlocked", "dsp_rst")

def boardResetBindings : List (String × String) :=
  [("dsp_rst", "sys_rst"), ("adc_rst", "adc_rst"), ("dac_rst", "dac_rst")]

def boardResetOutput (s : InfrastructureResetSync) (adcLocked dspLocked : Bool)
    (name : String) : Option Bool :=
  if name = "dsp_rst" then some (boardDspReset s adcLocked dspLocked)
  else if name = "adc_rst" then some (boardAdcReset s adcLocked dspLocked)
  else if name = "dac_rst" then some (boardDacReset s adcLocked dspLocked)
  else none

/-- The two clock-source branches for which xsg assigns user_rst on this board. -/
inductive PlatformClock where
  | sys | adc
  deriving DecidableEq

def userResetSignal : PlatformClock → String
  | .sys => "sys_rst"
  | .adc => "adc_rst"

/-- Source wiring into the actual DAC input: dac_rst feeds DAC_RST_IN2, and
the selected sys_rst/adc_rst feeds DSP_RST_IN through user_rst. -/
def boardResetInput (s : InfrastructureResetSync) (adcLocked dspLocked : Bool)
    (clock : PlatformClock) (e : Input w) : Input w :=
  { e with dacReset2 := boardDacReset s adcLocked dspLocked
           dspReset := match clock with
             | .sys => boardDspReset s adcLocked dspLocked
             | .adc => boardAdcReset s adcLocked dspLocked }

structure Registers where
  data : Packet
  valid : Bool
  readEnable : Bool
  readEnableD1 : Bool
  dspSync : ResetSync := {}
  adcSync : ResetSync := {}
  deriving DecidableEq

def initialRegisters : Registers := ⟨zeroPacket, false, false, false, {}, {}⟩

/-- Pre-edge domain resets, including immediate asynchronous assertion. -/
def dspReset (s : Registers) (e : Input w) : Bool := reset e || s.dspSync.hi

def adcReset (s : Registers) (e : Input w) : Bool := reset e || s.adcSync.hi

structure FifoObservation where
  full : Bool
  empty : Bool
  data : BitVec 32
  deriving DecidableEq

def registerInput (t : Nat) (s : Registers) (e : Input w) : Registers :=
  if dspReset s e then { s with data := zeroPacket, valid := false }
  else if e.dspTick then { s with data := encodePair t e.i e.q, valid := e.valid } else s

def registerRead (s : Registers) (e : Input w) (o : FifoObservation) : Registers :=
  if adcReset s e then { s with readEnable := false, readEnableD1 := false }
  else if e.adcTick then { s with readEnable := !o.empty, readEnableD1 := s.readEnable } else s

def wrapperStep (t : Nat) (s : Registers) (e : Input w) (o : FifoObservation) : Registers :=
  let next := registerRead (registerInput t s e) e o
  { next with
    dspSync := resetSyncStep s.dspSync (reset e) e.dspTick
    adcSync := resetSyncStep s.adcSync (reset e) e.adcTick }

structure FifoPins where
  reset : Bool
  writeEnable : Bool
  readEnable : Bool
  data : BitVec 32
  deriving DecidableEq

def fifoPins (s : Registers) (e : Input w) (o : FifoObservation) : FifoPins :=
  ⟨reset e, s.valid && !(dspReset s e) && !o.full, s.readEnable, pack s.data⟩

inductive Clock where
  | adc | dac | dacPhase
  deriving DecidableEq

structure ODDRInputs (bits : Nat) where
  d1 : BitVec bits
  d2 : BitVec bits
  clock : Clock
  ce : Bool
  reset : Bool
  set : Bool
  deriving DecidableEq

structure PhysicalPins (w : Width) where
  iqClock : ODDRInputs 1
  iqWrite : ODDRInputs 1
  iqSelect : ODDRInputs 1
  iqReset : ODDRInputs 1
  data : ODDRInputs w.bits

def physicalPins (s : Registers) (e : Input w) (o : FifoObservation) : PhysicalPins w :=
  { iqClock := ⟨0, 1, .dacPhase, true, false, false⟩
    iqWrite := ⟨0, 1, .dac, true, false, false⟩
    iqSelect := ⟨0, 1, .adc, true, adcReset s e, false⟩
    iqReset := ⟨BitVec.ofNat 1 (adcReset s e).toNat, BitVec.ofNat 1 (adcReset s e).toNat,
      .adc, true, false, false⟩
    data := ⟨BitVec.ofNat w.bits o.data.toNat,
      BitVec.ofNat w.bits (o.data.toNat / 65536), .adc, true, adcReset s e, false⟩ }

def wrapperRun (events : Nat → Input w) (observations : Nat → FifoObservation) :
    Nat → Registers
  | 0 => initialRegisters
  | t + 1 => wrapperStep t (wrapperRun events observations t) (events t) (observations t)

/-- Standard-mode abstract FIFO with a held data output.  Empty/full are
pre-event observations.  Simultaneous reading never admits a write to an
initially full queue; simultaneous writing never bypasses an initially empty
queue.  These choices are explicit abstract semantics, not vendor CDC facts. -/
structure Queue where
  pending : List Packet
  output : Option Packet
  deriving DecidableEq

def initialQueue : Queue := ⟨[], none⟩

structure Request where
  reset : Bool
  write : Option Packet
  read : Bool
  deriving DecidableEq

structure QueueResult where
  state : Queue
  accepted : Option Packet
  delivered : Option Packet
  retired : List Packet
  deriving DecidableEq

def admissible (q : Queue) (r : Request) : Option Packet :=
  if q.pending.length < 512 then r.write else none

def readHead (q : Queue) (r : Request) : Option Packet :=
  if r.read then q.pending.head? else none

def remainder (q : Queue) (r : Request) : List Packet :=
  if r.read then q.pending.tail else q.pending

def holdOutput (old fresh : Option Packet) : Option Packet :=
  match fresh with
  | none => old
  | some p => some p

def fifoStep (q : Queue) (r : Request) : QueueResult :=
  if r.reset then ⟨initialQueue, none, none, q.pending⟩
  else
    { state := ⟨remainder q r ++ (admissible q r).toList, holdOutput q.output (readHead q r)⟩
      accepted := admissible q r
      delivered := readHead q r
      retired := (readHead q r).toList }

structure QueueTrace where
  state : Queue
  accepted : List Packet
  retired : List Packet
  deriving DecidableEq

def queueTraceStep (s : QueueTrace) (r : Request) : QueueTrace :=
  let v := fifoStep s.state r
  ⟨v.state, s.accepted ++ v.accepted.toList, s.retired ++ v.retired⟩

def fifoTrace (initial : Queue) (requests : Nat → Request) : Nat → QueueTrace
  | 0 => ⟨initial, [], []⟩
  | n + 1 => queueTraceStep (fifoTrace initial requests n) (requests n)

/-- Read one queue item on every service event, with arbitrary competing
writes.  This is an input-side service condition, not an output assumption. -/
def serve (initial : Queue) (writes : Nat → Option Packet) : Nat → Queue
  | 0 => initial
  | n + 1 => (fifoStep (serve initial writes n) ⟨false, writes n, true⟩).state

def observe (q : Queue) : FifoObservation :=
  ⟨decide (512 ≤ q.pending.length), q.pending.isEmpty,
    match q.output with | none => 0 | some p => pack p⟩

structure SystemState where
  registers : Registers
  queue : Queue
  deriving DecidableEq

def initialSystem : SystemState := ⟨initialRegisters, initialQueue⟩

def systemRequest (s : SystemState) (e : Input w) : Request :=
  { reset := reset e
    write := if e.dspTick && (fifoPins s.registers e (observe s.queue)).writeEnable
      then some s.registers.data else none
    read := e.adcTick && s.registers.readEnable }

def systemStep (t : Nat) (s : SystemState) (e : Input w) : SystemState :=
  ⟨wrapperStep t s.registers e (observe s.queue),
    (fifoStep s.queue (systemRequest s e)).state⟩

def systemRun (events : Nat → Input w) : Nat → SystemState
  | 0 => initialSystem
  | n + 1 => systemStep n (systemRun events n) (events n)

def contributed (events : Nat → Input w) (n : Nat) (p : Packet) : Prop :=
  ∃ k, k < n ∧ (events k).dspTick = true ∧ reset (events k) = false ∧
    dspReset (systemRun events k).registers (events k) = false ∧
    (events k).valid = true ∧ p = encodePair k (events k).i (events k).q

def zeroSample (w : Width) : Sample w :=
  ⟨false, ⟨0, by cases w <;> decide⟩⟩

def idleInput (w : Width) : Input w :=
  ⟨false, false, false, false, false, false, zeroSample w, zeroSample w⟩

theorem width_partition (w : Width) :
    w = .bits10 ∨ w = .bits14 ∨ w = .bits16 := by
  cases w <;> simp

end CasperLean.RedPitayaDac.Hardware
