import CasperLean.Blocks.SnapshotFamilyConfig

/-!
An executable clocked register circuit for the pinned snapshot controller.
The implementation evaluates a small expression language and clocks all registers
simultaneously.  SnapshotFamilyContract supplies independently written scalar
equations and a latest-write memory specification.  This is not Netlist.run.

Signal origins are ghost input-clock labels. They never influence values or
controls. An empty label list denotes an initial register value, not an absent
physical signal. The model uses explicit zero initialization for delay cells;
the source/vendor initialization boundary is documented in the contract.
-/
namespace Casper.Blocks.SnapshotFamily

structure Signal where
  bits : Nat := 0
  origins : List Nat := []
  deriving DecidableEq, Repr

def scalar (n : Nat) : Signal := ⟨n, []⟩
def flag (b : Bool) : Signal := scalar (if b then 1 else 0)
def truth (s : Signal) : Bool := s.bits != 0
def narrow (w : Nat) (s : Signal) : Signal := {s with bits := s.bits % 2^w}

inductive CompareMode where
  | equal | unequal | less | lessEqual | greater | greaterEqual
  deriving DecidableEq, Repr

def compareValue : CompareMode → Nat → Nat → Bool
  | .equal, a, b => a == b
  | .unequal, a, b => a != b
  | .less, a, b => a < b
  | .lessEqual, a, b => a ≤ b
  | .greater, a, b => a > b
  | .greaterEqual, a, b => a ≥ b

/-- The unspecified optional addr_compare relation is a resolved vendor binding. -/
structure CircuitConfig where
  raw : RawConfig
  comparator : CompareMode := .equal
  deriving DecidableEq, Repr

def dataBits (c : CircuitConfig) : Nat := (dimensions c.raw).dataWidth.toNat
def wordBits (c : CircuitConfig) : Nat := (dimensions c.raw).wordSize.toNat
def sampleBits (c : CircuitConfig) : Nat := (dimensions c.raw).nsamples.toNat
def byteBits (c : CircuitConfig) : Nat := (dimensions c.raw).byteBits.toNat
def addressBits (c : CircuitConfig) : Nat := (dimensions c.raw).addressBits.toNat
def counterBits (c : CircuitConfig) : Nat := (dimensions c.raw).counterBits.toNat
def byteStep (c : CircuitConfig) : Nat := (dimensions c.raw).wordBytes.toNat
def boundaryBit (c : CircuitConfig) : Nat := sampleBits c + byteBits c
def publicLatency (c : CircuitConfig) : Nat := 1 + (plan c.raw).delayToAddGen

/-- Source input values at a clock; processor words are gateway-level hardware inputs.
Data signedness/binary point are deliberately removed by source Reinterpret;
dataWidth still determines the input bit pattern before the width conversion. -/
structure Inputs where
  data : Nat := 0
  dataWidth : Nat := 32
  dataSigned : Bool := false
  dataBinaryPoint : Int := 0
  value : Nat := 0
  write : Bool := false
  trigger : Bool := false
  stop : Bool := false
  arm : Bool := false
  circular : Bool := false
  control : Nat := 0
  triggerOffset : Nat := 0
  dramReady : Bool := false
  deriving DecidableEq, Repr

inductive InputPort where
  | data | value | write | trigger | stop | arm | circular | control | offset | ready
  deriving DecidableEq, Repr

def inputSignal (t : Nat) (i : Inputs) : InputPort → Signal
  | .data => ⟨i.data % 2^i.dataWidth, [t]⟩
  | .value => ⟨i.value, [t]⟩
  | .write => flag i.write
  | .trigger => flag i.trigger
  | .stop => flag i.stop
  | .arm => flag i.arm
  | .circular => flag i.circular
  | .control => scalar (i.control % 2^32)
  | .offset => scalar (i.triggerOffset % 2^32)
  | .ready => flag i.dramReady

inductive Register where
  | armD1
  | armD2
  | triggerMode
  | validMode
  | armed
  | go
  | dramPhase
  | dramSelect
  | dramR0
  | dramR1
  | dramR2
  | dramR3
  | dramPair
  | dramPulse
  | dramPulseD1
  | dramWe
  | dramFirst
  | dramValue
  | offsetCount
  | offsetCountD1
  | offsetParamD1
  | offsetEnable
  | offsetCompare
  | offsetGo
  | stopModeD1
  | stopMode
  | stopSeen
  | stopCont
  | count
  | active
  | firstWrite
  | writeGate
  | initD1
  | initD2
  | contD1
  | countD1
  | countLowD1
  | activeD1
  | inactiveD1
  | wrapPrev
  | activePrev
  | valueD1
  | valueD2
  | valueEnable
  | capturedValue
  | addressData
  | storageAddress
  | storageData
  | storageWrite
  | outputCompare
  | cpuStatus
  | cpuCount
  | cpuValue
  | offsetData1
  | offsetData2
  | offsetData3
  | offsetData4
  | offsetData5
  | offsetValue1
  | offsetValue2
  | offsetValue3
  | offsetValue4
  | offsetValue5
  | offsetWe1
  | offsetWe2
  | offsetWe3
  | offsetWe4
  | offsetWe5
  | offsetStop1
  | offsetStop2
  | offsetStop3
  | offsetStop4
  | offsetStop5
  | offsetInit1
  | offsetInit2
  | offsetInit3
  | offsetInit4
  | offsetInit5
  | offsetCirc1
  | offsetCirc2
  | offsetCirc3
  | offsetCirc4
  | offsetCirc5
  | stopData1
  | stopData2
  | stopValue1
  | stopValue2
  | stopWe1
  | stopWe2
  | stopGo1
  | stopGo2
  | stopInit1
  | stopInit2
  | publicData1
  | publicData2
  | publicData3
  | publicData4
  | publicData5
  | publicData6
  | publicData7
  | publicData8
  | publicWe1
  | publicWe2
  | publicWe3
  | publicWe4
  | publicWe5
  | publicWe6
  | publicWe7
  | publicWe8
  deriving DecidableEq

abbrev Bank := Register → Signal

inductive Expr where
  | constant (n : Nat)
  | input (p : InputPort)
  | cell (r : Register)
  | select (condition yes no : Expr)
  | conjunction (a b : Expr)
  | disjunction (a b : Expr)
  | inversion (a : Expr)
  | compare (m : CompareMode) (a b : Expr)
  | plus (a b : Expr)
  | times (a b : Expr)
  | clip (width : Nat) (a : Expr)
  | slice (low width : Nat) (a : Expr)
  | concatenate (lowWidth : Nat) (hi lo : Expr)

def eval (bank : Bank) (input : InputPort → Signal) : Expr → Signal
  | .constant n => scalar n
  | .input p => input p
  | .cell r => bank r
  | .select q a b => if truth (eval bank input q) then eval bank input a else eval bank input b
  | .conjunction a b => flag (truth (eval bank input a) && truth (eval bank input b))
  | .disjunction a b => flag (truth (eval bank input a) || truth (eval bank input b))
  | .inversion a => flag (!truth (eval bank input a))
  | .compare m a b => flag (compareValue m (eval bank input a).bits (eval bank input b).bits)
  | .plus a b => scalar ((eval bank input a).bits + (eval bank input b).bits)
  | .times a b => scalar ((eval bank input a).bits * (eval bank input b).bits)
  | .clip w a => narrow w (eval bank input a)
  | .slice l w a => scalar (((eval bank input a).bits / 2^l) % 2^w)
  | .concatenate w a b => ⟨(eval bank input a).bits * 2^w + (eval bank input b).bits,
      (eval bank input a).origins ++ (eval bank input b).origins⟩

def registerRE (initial : Nat) (reset enable data old : Expr) : Expr :=
  .select reset (.constant initial) (.select enable data old)

def castInput (c : CircuitConfig) : Expr := .clip (dataBits c) (.input .data)
/-- The repaired latent DRAM path narrows each logical sample to 64 bits before packing. -/
def controllerDataBits (c : CircuitConfig) : Nat :=
  if isDram c.raw then 64 else dataBits c
def controllerInput (c : CircuitConfig) : Expr :=
  if isDram c.raw then .clip 64 (castInput c) else castInput c
def armSignal (c : CircuitConfig) : Expr :=
  .disjunction (.slice 0 1 (.input .control))
    (if c.raw.extArm then .input .arm else .constant 0)
def circularSignal (c : CircuitConfig) : Expr :=
  .disjunction (.slice 3 1 (.input .control))
    (if c.raw.extCirc then .input .circular else .constant 0)
def stopCircularInput (c : CircuitConfig) : Expr :=
  if c.raw.offset then .cell .offsetCirc5 else circularSignal c
def initSignal : Expr := .conjunction (.cell .armD1) (.inversion (.cell .armD2))
def selectedWrite : Expr := .select (.cell .validMode) (.constant 1) (.input .write)
def selectedTrigger : Expr := .select (.cell .triggerMode) (.constant 1) (.input .trigger)
def extraInput (c : CircuitConfig) : Expr := if c.raw.value then .input .value else .constant 0

structure FrameExpr where
  data : Expr
  value : Expr
  write : Expr
  go : Expr
  stop : Expr
  init : Expr

def basicFrame (c : CircuitConfig) : FrameExpr where
  data := if isDram c.raw then .clip 144 (.cell .dramPair) else castInput c
  value := if isDram c.raw then .cell .dramValue else extraInput c
  write := if isDram c.raw then .cell .dramWe else selectedWrite
  go := .cell .go
  stop := if effectiveCircular c.raw then .input .stop else .constant 0
  init := initSignal

def offsetFrame (c : CircuitConfig) : FrameExpr :=
  if c.raw.offset then
    ⟨.cell .offsetData5, .cell .offsetValue5, .cell .offsetWe5,
      .cell .offsetGo, .cell .offsetStop5, .cell .offsetInit5⟩
  else basicFrame c

def addressFrame (c : CircuitConfig) : FrameExpr :=
  if effectiveCircular c.raw then
    ⟨.cell .stopData2, .cell .stopValue2, .cell .stopWe2,
      .cell .stopGo2, .cell .stopCont, .cell .stopInit2⟩
  else offsetFrame c

def wrapEdge (c : CircuitConfig) : Expr :=
  .compare .unequal (.slice (boundaryBit c) 1 (.cell .count)) (.cell .wrapPrev)
def writeRequest (c : CircuitConfig) : Expr :=
  .conjunction (.cell .active)
    (.conjunction (.disjunction (.cell .contD1) (.inversion (wrapEdge c))) (.cell .writeGate))
def addressSignal (c : CircuitConfig) : Expr :=
  .slice (byteBits c + (dimensions c.raw).burstSize.toNat) (addressBits c) (.cell .count)
def statusSignal (c : CircuitConfig) : Expr :=
  .plus (.times (.cell .activeD1) (.constant (2^31)))
    (.plus (.times (.cell .inactiveD1) (.constant (2^boundaryBit c))) (.cell .countLowD1))
def dramBurst : Expr := .disjunction (.cell .dramPulse) (.cell .dramPulseD1)

/-- Each clause is one physical storage element or one stage of a source Delay.
Source: systems 1889,1908,1976,2015,1841, plus snapshot_init.m storage/public paths. -/
def nextExpr (c : CircuitConfig) (r : Register) : Expr :=
  @Register.casesOn (fun _ => Expr) r
    (armSignal c)  -- .armD1
    (.cell .armD1)  -- .armD2
    (.slice 1 1 (.input .control))  -- .triggerMode
    (.slice 2 1 (.input .control))  -- .validMode
    (registerRE 0 (.conjunction selectedTrigger (.inversion initSignal))  -- .armed
      initSignal (.constant 1) (.cell .armed))
    (registerRE 0 initSignal (.cell .armed) selectedTrigger (.cell .go))  -- .go
    (registerRE 0 initSignal selectedWrite  -- .dramPhase
      (.clip 2 (.plus (.cell .dramPhase) (.constant 1))) (.cell .dramPhase))
    (registerRE 0 initSignal dramBurst  -- .dramSelect
      (.clip 1 (.plus (.cell .dramSelect) (.constant 1))) (.cell .dramSelect))
    (.select (.compare .equal (.cell .dramPhase) (.constant 0)) (controllerInput c) (.cell .dramR0))  -- .dramR0
    (.select (.compare .equal (.cell .dramPhase) (.constant 1)) (controllerInput c) (.cell .dramR1))  -- .dramR1
    (.select (.compare .equal (.cell .dramPhase) (.constant 2)) (controllerInput c) (.cell .dramR2))  -- .dramR2
    (.select (.compare .equal (.cell .dramPhase) (.constant 3)) (controllerInput c) (.cell .dramR3))  -- .dramR3
    (.select (.cell .dramSelect)  -- .dramPair
      (.concatenate (controllerDataBits c + 8) (.cell .dramR2) (.cell .dramR3))
      (.concatenate (controllerDataBits c + 8) (.cell .dramR0) (.cell .dramR1)))
    (.conjunction (.compare .equal (.cell .dramPhase) (.constant 3)) selectedWrite)  -- .dramPulse
    (.cell .dramPulse)  -- .dramPulseD1
    (dramBurst)  -- .dramWe
    (registerRE 0 selectedWrite initSignal initSignal (.cell .dramFirst))  -- .dramFirst
    (.select (.conjunction (.cell .dramFirst) selectedWrite) (extraInput c) (.cell .dramValue))  -- .dramValue
    (registerRE 0 (.cell .offsetInit1) (.cell .offsetEnable)  -- .offsetCount
      (.clip 32 (.plus (.cell .offsetCount) (.constant (byteStep c)))) (.cell .offsetCount))
    (.cell .offsetCount)  -- .offsetCountD1
    (.input .offset)  -- .offsetParamD1
    (.conjunction (basicFrame c).go (basicFrame c).write)  -- .offsetEnable
    (.compare .greater (.cell .offsetCountD1) (.cell .offsetParamD1))  -- .offsetCompare
    (registerRE 0 (.cell .offsetInit4) (.cell .offsetCompare) (.constant 1) (.cell .offsetGo))  -- .offsetGo
    (stopCircularInput c)  -- .stopModeD1
    (.select (offsetFrame c).init (.cell .stopModeD1) (.cell .stopMode))  -- .stopMode
    (registerRE 0 (offsetFrame c).init  -- .stopSeen
      (.conjunction (offsetFrame c).go (offsetFrame c).stop) (.constant 1) (.cell .stopSeen))
    (.conjunction (.inversion (.cell .stopSeen)) (.cell .stopMode))  -- .stopCont
    (registerRE 0 (.cell .initD1) (writeRequest c)  -- .count
      (.clip (counterBits c) (.plus (.cell .count) (.constant (byteStep c)))) (.cell .count))
    (registerRE 1 (.cell .initD2) (wrapEdge c) (.cell .contD1) (.cell .active))  -- .active
    (registerRE 0 (writeRequest c) (.cell .initD1) (.cell .initD1) (.cell .firstWrite))  -- .firstWrite
    (.conjunction (addressFrame c).write (addressFrame c).go)  -- .writeGate
    ((addressFrame c).init)  -- .initD1
    (.cell .initD1)  -- .initD2
    ((addressFrame c).stop)  -- .contD1
    (.cell .count)  -- .countD1
    (.slice 0 (boundaryBit c) (.cell .count))  -- .countLowD1
    (.cell .active)  -- .activeD1
    (.inversion (.cell .active))  -- .inactiveD1
    (.slice (boundaryBit c) 1 (.cell .count))  -- .wrapPrev
    (.cell .active)  -- .activePrev
    ((addressFrame c).value)  -- .valueD1
    (.cell .valueD1)  -- .valueD2
    (.conjunction (writeRequest c) (.cell .firstWrite))  -- .valueEnable
    (.select (.cell .valueEnable) (.cell .valueD2) (.cell .capturedValue))  -- .capturedValue
    ((addressFrame c).data)  -- .addressData
    (addressSignal c)  -- .storageAddress
    (.cell .addressData)  -- .storageData
    (writeRequest c)  -- .storageWrite
    (.select (writeRequest c)  -- .outputCompare
      (.compare c.comparator (addressSignal c) (.constant (2^sampleBits c - 1))) (.cell .outputCompare))
    (.clip 32 (statusSignal c))  -- .cpuStatus
    (.clip 32 (.cell .countD1))  -- .cpuCount
    (.clip 32 (.cell .capturedValue))  -- .cpuValue
    ((basicFrame c).data)  -- .offsetData1
    (.cell .offsetData1)  -- .offsetData2
    (.cell .offsetData2)  -- .offsetData3
    (.cell .offsetData3)  -- .offsetData4
    (.cell .offsetData4)  -- .offsetData5
    ((basicFrame c).value)  -- .offsetValue1
    (.cell .offsetValue1)  -- .offsetValue2
    (.cell .offsetValue2)  -- .offsetValue3
    (.cell .offsetValue3)  -- .offsetValue4
    (.cell .offsetValue4)  -- .offsetValue5
    ((basicFrame c).write)  -- .offsetWe1
    (.cell .offsetWe1)  -- .offsetWe2
    (.cell .offsetWe2)  -- .offsetWe3
    (.cell .offsetWe3)  -- .offsetWe4
    (.cell .offsetWe4)  -- .offsetWe5
    ((basicFrame c).stop)  -- .offsetStop1
    (.cell .offsetStop1)  -- .offsetStop2
    (.cell .offsetStop2)  -- .offsetStop3
    (.cell .offsetStop3)  -- .offsetStop4
    (.cell .offsetStop4)  -- .offsetStop5
    ((basicFrame c).init)  -- .offsetInit1
    (.cell .offsetInit1)  -- .offsetInit2
    (.cell .offsetInit2)  -- .offsetInit3
    (.cell .offsetInit3)  -- .offsetInit4
    (.cell .offsetInit4)  -- .offsetInit5
    (circularSignal c)  -- .offsetCirc1
    (.cell .offsetCirc1)  -- .offsetCirc2
    (.cell .offsetCirc2)  -- .offsetCirc3
    (.cell .offsetCirc3)  -- .offsetCirc4
    (.cell .offsetCirc4)  -- .offsetCirc5
    ((offsetFrame c).data)  -- .stopData1
    (.cell .stopData1)  -- .stopData2
    ((offsetFrame c).value)  -- .stopValue1
    (.cell .stopValue1)  -- .stopValue2
    ((offsetFrame c).write)  -- .stopWe1
    (.cell .stopWe1)  -- .stopWe2
    ((offsetFrame c).go)  -- .stopGo1
    (.cell .stopGo1)  -- .stopGo2
    ((offsetFrame c).init)  -- .stopInit1
    (.cell .stopInit1)  -- .stopInit2
    (castInput c)  -- .publicData1
    (.cell .publicData1)  -- .publicData2
    (.cell .publicData2)  -- .publicData3
    (.cell .publicData3)  -- .publicData4
    (.cell .publicData4)  -- .publicData5
    (.cell .publicData5)  -- .publicData6
    (.cell .publicData6)  -- .publicData7
    (.cell .publicData7)  -- .publicData8
    (.input .write)  -- .publicWe1
    (.cell .publicWe1)  -- .publicWe2
    (.cell .publicWe2)  -- .publicWe3
    (.cell .publicWe3)  -- .publicWe4
    (.cell .publicWe4)  -- .publicWe5
    (.cell .publicWe5)  -- .publicWe6
    (.cell .publicWe6)  -- .publicWe7
    (.cell .publicWe7)  -- .publicWe8

def initialBank : Bank := fun r => if r = .active then scalar 1 else scalar 0

structure MachineState where
  bank : Bank
  memory : Nat → Signal

def initialState (c : CircuitConfig) : MachineState :=
  ⟨initialBank, fun a => scalar ((a % 2^sampleBits c) % 2^dataBits c)⟩

def store (m : Nat → Signal) (a : Nat) (d : Signal) : Nat → Signal :=
  fun q => if q = a then d else m q

def machineStep (c : CircuitConfig) (t : Nat) (i : Inputs) (s : MachineState) : MachineState where
  bank := fun r => eval s.bank (inputSignal t i) (nextExpr c r)
  memory := if !isDram c.raw && truth (s.bank .storageWrite) then
    store s.memory ((s.bank .storageAddress).bits % 2^sampleBits c)
      (narrow (dataBits c) (s.bank .storageData)) else s.memory

def machineRun (c : CircuitConfig) (u : Nat → Inputs) : Nat → MachineState
  | 0 => initialState c
  | n+1 => machineStep c n (u n) (machineRun c u n)

def publicDataRegister : Nat → Register
  | 1 => .publicData1
  | 2 => .publicData2
  | 3 => .publicData3
  | 4 => .publicData4
  | 5 => .publicData5
  | 6 => .publicData6
  | 7 => .publicData7
  | _ => .publicData8

def publicWriteRegister : Nat → Register
  | 1 => .publicWe1
  | 2 => .publicWe2
  | 3 => .publicWe3
  | 4 => .publicWe4
  | 5 => .publicWe5
  | 6 => .publicWe6
  | 7 => .publicWe7
  | _ => .publicWe8


structure Observation where
  arm : Bool
  ready : Option Bool
  status : Nat
  count : Option Nat
  value : Option Signal
  address : Nat
  data : Signal
  write : Bool
  writeBytes : Nat
  reset : Bool
  readNotWrite : Bool
  tag : Nat
  readAck : Bool
  outData : Option Signal
  outWrite : Option Bool
  outDone : Option Bool
  internalDone : Bool
  deriving DecidableEq, Repr

/-- Named ports and processor side effects; numeric port requests are separately in Plan. -/
def observe (c : CircuitConfig) (t : Nat) (i : Inputs) (s : MachineState) : Observation where
  arm := truth (eval s.bank (inputSignal t i) (armSignal c))
  ready := if isDram c.raw then some i.dramReady else none
  status := (s.bank .cpuStatus).bits
  count := if effectiveCircular c.raw then some (s.bank .cpuCount).bits else none
  value := if c.raw.value then some (s.bank .cpuValue) else none
  address := (s.bank .storageAddress).bits
  data := s.bank .storageData
  write := truth (s.bank .storageWrite)
  writeBytes := if isDram c.raw then 2^18-1 else 2^(byteStep c)-1
  reset := false
  readNotWrite := false
  tag := 0
  readAck := true
  outData := if c.raw.provideOutputs then some (s.bank (publicDataRegister (publicLatency c))) else none
  outWrite := if c.raw.provideOutputs then some (truth (s.bank (publicWriteRegister (publicLatency c)))) else none
  outDone := if c.raw.provideOutputs then some (truth (s.bank .outputCompare)) else none
  internalDone := compareValue .unequal (s.bank .active).bits (s.bank .activePrev).bits

def outputTrace (c : CircuitConfig) (u : Nat → Inputs) (t : Nat) : Observation :=
  observe c t (u t) (machineRun c u t)

end Casper.Blocks.SnapshotFamily
