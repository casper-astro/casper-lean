import CasperLean.Blocks.I2cInterfaceByte

namespace Casper.Blocks.I2cInterface

/-- Fixed software-side controls for a closed-loop digital bus witness. -/
structure ByteBusScript where
  prescale : BitVec 16
  start : Bool
  stop : Bool
  read : Bool
  write : Bool
  ackIn : Bool
  din : BitVec 8

/-- Both external participants release the bus. The pad levels resolve against
the controller's actual old open-drain releases. Core enable is asserted. -/
def byteClosedInput (script : ByteBusScript) (s : ByteState) : ByteInput :=
  { rst := false, nReset := true, ena := true, prescale := script.prescale,
    start := script.start, stop := script.stop, read := script.read,
    write := script.write, ackIn := script.ackIn, din := script.din,
    scl := s.bit.sclOen, sda := s.bit.sdaOen }

/-- Explicit settled initial filters; this is not an immediate-reset claim. -/
def byteClosedReady : ByteState :=
  { byteInitial true true with
    bit := { bitInitial true true with captureScl := 3, captureSda := 3 } }

def byteClosedRun (script : ByteBusScript) : Nat → ByteState → ByteState
  | 0, s => s
  | n + 1, s => byteClosedRun script n (byteStep s (byteClosedInput script s))

theorem byteClosedRun_add (script : ByteBusScript) (s : ByteState) (n m : Nat) :
    byteClosedRun script (n + m) s =
      byteClosedRun script m (byteClosedRun script n s) := by
  induction n generalizing s with
  | zero => simp [byteClosedRun]
  | succ n ih =>
      simpa [Nat.succ_add, byteClosedRun] using
        ih (byteStep s (byteClosedInput script s))

/-- Trace-only observations. Clock identifiers name the old-state edge t
which produces state t+1. They do not add or alter a hardware signal. -/
structure ByteBusObservation where
  state : ByteState
  tick : Nat
  captures : List Nat
  captureValues : List Bool
  shifts : List Nat
  shiftedOrigins : List (Option Nat)
  lastCapture : Option Nat
  writes : List Nat
  writeLevels : List Bool
  arbitration : List Nat

def byteObservationReady : ByteBusObservation :=
  { state := byteClosedReady, tick := 0, captures := [], captureValues := [],
    shifts := [], shiftedOrigins := [], lastCapture := none,
    writes := [], writeLevels := [], arbitration := [] }

def byteObserveStep (script : ByteBusScript) (o : ByteBusObservation) : ByteBusObservation :=
  let s := o.state
  let capture := s.bit.sampledScl && !s.bit.delayedScl
  let shifting := !s.ld && s.shift
  let writing := s.bit.clkEn && s.bit.phase == 32768
  { state := byteStep s (byteClosedInput script s), tick := o.tick + 1,
    captures := if capture then o.captures ++ [o.tick] else o.captures,
    captureValues := if capture then o.captureValues ++ [s.bit.sampledSda] else o.captureValues,
    shifts := if shifting then o.shifts ++ [o.tick] else o.shifts,
    shiftedOrigins := if shifting then o.shiftedOrigins ++ [o.lastCapture] else o.shiftedOrigins,
    lastCapture := if capture then some o.tick else o.lastCapture,
    writes := if writing then o.writes ++ [o.tick] else o.writes,
    writeLevels := if writing then o.writeLevels ++ [s.bit.sdaOen] else o.writeLevels,
    arbitration := if s.bit.al then o.arbitration ++ [o.tick] else o.arbitration }

def byteObserveRun (script : ByteBusScript) : Nat → ByteBusObservation → ByteBusObservation
  | 0, o => o
  | n + 1, o => byteObserveRun script n (byteObserveStep script o)

theorem byteObserveRun_add (script : ByteBusScript) (o : ByteBusObservation) (n m : Nat) :
    byteObserveRun script (n + m) o =
      byteObserveRun script m (byteObserveRun script n o) := by
  induction n generalizing o with
  | zero => simp [byteObserveRun]
  | succ n ih => simpa [Nat.succ_add, byteObserveRun] using ih (byteObserveStep script o)

/-- The observer is conservative: its physical state is exactly the internal
bit/byte execution, for every script, prefix length, and starting state. -/
theorem byteObserveRun_state (script : ByteBusScript) (o : ByteBusObservation) (n : Nat) :
    (byteObserveRun script n o).state = byteClosedRun script n o.state := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih =>
      simpa [byteObserveRun, byteClosedRun, byteObserveStep] using ih (byteObserveStep script o)

def byteReadScript : ByteBusScript :=
  { prescale := 7, start := false, stop := false, read := true,
    write := false, ackIn := true, din := 0 }

def byteWriteStopScript : ByteBusScript :=
  { prescale := 7, start := true, stop := true, read := false,
    write := true, ackIn := true, din := 165 }

def byteStopScript : ByteBusScript :=
  { prescale := 7, start := false, stop := true, read := false,
    write := false, ackIn := true, din := 0 }

theorem byteWitnesses_enabled_positive (s : ByteState) :
    (byteClosedInput byteReadScript s).ena = true ∧
    (byteClosedInput byteWriteStopScript s).ena = true ∧
    (byteClosedInput byteStopScript s).ena = true ∧
    byteReadScript.prescale.toNat = 7 ∧
    byteWriteStopScript.prescale.toNat = 7 ∧
    byteStopScript.prescale.toNat = 7 := by
  simp [byteClosedInput, byteReadScript, byteWriteStopScript, byteStopScript]

/- The following explicit states are untrusted candidate data until each short
segment equality is checked by the Lean kernel. No simulator result or hash
serves as a proof rule. Every source register and observation is checked. -/


def byteReadState8 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 7,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 0,
        filterCount := 0,
        phase := 512,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := true }
      sr := 0,
      count := 7,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 8,
    captures := [],
    captureValues := [],
    shifts := [],
    shiftedOrigins := [],
    lastCapture := none,
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment8 :
    byteObserveRun byteReadScript 8 byteObservationReady = byteReadState8 := by rfl

theorem byteReadPrefix8 :
    byteObserveRun byteReadScript 8 byteObservationReady = byteReadState8 := by

  exact byteReadSegment8


def byteReadState16 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 3,
        filterScl := 4,
        filterSda := 7,
        sampledScl := false,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 0,
        filterCount := 0,
        phase := 1024,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := true }
      sr := 0,
      count := 7,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 16,
    captures := [],
    captureValues := [],
    shifts := [],
    shiftedOrigins := [],
    lastCapture := none,
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment16 :
    byteObserveRun byteReadScript 8 byteReadState8 = byteReadState16 := by rfl

theorem byteReadPrefix16 :
    byteObserveRun byteReadScript 16 byteObservationReady = byteReadState16 := by

  calc
    byteObserveRun byteReadScript 16 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 8 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 8 8
    _ = byteReadState16 := by rw [byteReadPrefix8]; exact byteReadSegment16


def byteReadState24 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 3,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := false,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := true,
        count := 5,
        filterCount := 0,
        phase := 2048,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := true }
      sr := 0,
      count := 7,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 24,
    captures := [],
    captureValues := [],
    shifts := [],
    shiftedOrigins := [],
    lastCapture := none,
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment24 :
    byteObserveRun byteReadScript 8 byteReadState16 = byteReadState24 := by rfl

theorem byteReadPrefix24 :
    byteObserveRun byteReadScript 24 byteObservationReady = byteReadState24 := by

  calc
    byteObserveRun byteReadScript 24 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 16 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 16 8
    _ = byteReadState24 := by rw [byteReadPrefix16]; exact byteReadSegment24


def byteReadState32 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 7,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 6,
        filterCount := 0,
        phase := 4096,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := true }
      sr := 0,
      count := 7,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 32,
    captures := [24],
    captureValues := [true],
    shifts := [],
    shiftedOrigins := [],
    lastCapture := (some 24),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment32 :
    byteObserveRun byteReadScript 8 byteReadState24 = byteReadState32 := by rfl

theorem byteReadPrefix32 :
    byteObserveRun byteReadScript 32 byteObservationReady = byteReadState32 := by

  calc
    byteObserveRun byteReadScript 32 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 24 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 24 8
    _ = byteReadState32 := by rw [byteReadPrefix24]; exact byteReadSegment32


def byteReadState40 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 7,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 6,
        filterCount := 0,
        phase := 0,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := true,
        busy := false,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := true }
      sr := 0,
      count := 7,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 40,
    captures := [24],
    captureValues := [true],
    shifts := [],
    shiftedOrigins := [],
    lastCapture := (some 24),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment40 :
    byteObserveRun byteReadScript 8 byteReadState32 = byteReadState40 := by rfl

theorem byteReadPrefix40 :
    byteObserveRun byteReadScript 40 byteObservationReady = byteReadState40 := by

  calc
    byteObserveRun byteReadScript 40 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 32 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 32 8
    _ = byteReadState40 := by rw [byteReadPrefix32]; exact byteReadSegment40


def byteReadState48 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 3,
        filterScl := 0,
        filterSda := 7,
        sampledScl := false,
        sampledSda := true,
        delayedScl := false,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 6,
        filterCount := 0,
        phase := 512,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := true }
      sr := 1,
      count := 6,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 48,
    captures := [24],
    captureValues := [true],
    shifts := [41],
    shiftedOrigins := [(some 24)],
    lastCapture := (some 24),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment48 :
    byteObserveRun byteReadScript 8 byteReadState40 = byteReadState48 := by rfl

theorem byteReadPrefix48 :
    byteObserveRun byteReadScript 48 byteObservationReady = byteReadState48 := by

  calc
    byteObserveRun byteReadScript 48 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 40 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 40 8
    _ = byteReadState48 := by rw [byteReadPrefix40]; exact byteReadSegment48


def byteReadState56 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 3,
        filterScl := 0,
        filterSda := 7,
        sampledScl := false,
        sampledSda := true,
        delayedScl := false,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 6,
        filterCount := 0,
        phase := 1024,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := true }
      sr := 1,
      count := 6,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 56,
    captures := [24],
    captureValues := [true],
    shifts := [41],
    shiftedOrigins := [(some 24)],
    lastCapture := (some 24),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment56 :
    byteObserveRun byteReadScript 8 byteReadState48 = byteReadState56 := by rfl

theorem byteReadPrefix56 :
    byteObserveRun byteReadScript 56 byteObservationReady = byteReadState56 := by

  calc
    byteObserveRun byteReadScript 56 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 48 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 48 8
    _ = byteReadState56 := by rw [byteReadPrefix48]; exact byteReadSegment56


def byteReadState64 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 3,
        filterScl := 0,
        filterSda := 7,
        sampledScl := false,
        sampledSda := true,
        delayedScl := false,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 6,
        filterCount := 0,
        phase := 2048,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := true }
      sr := 1,
      count := 6,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 64,
    captures := [24],
    captureValues := [true],
    shifts := [41],
    shiftedOrigins := [(some 24)],
    lastCapture := (some 24),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment64 :
    byteObserveRun byteReadScript 8 byteReadState56 = byteReadState64 := by rfl

theorem byteReadPrefix64 :
    byteObserveRun byteReadScript 64 byteObservationReady = byteReadState64 := by

  calc
    byteObserveRun byteReadScript 64 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 56 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 56 8
    _ = byteReadState64 := by rw [byteReadPrefix56]; exact byteReadSegment64


def byteReadState72 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 7,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 4,
        filterCount := 0,
        phase := 2048,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := true }
      sr := 1,
      count := 6,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 72,
    captures := [24, 70],
    captureValues := [true, true],
    shifts := [41],
    shiftedOrigins := [(some 24)],
    lastCapture := (some 70),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment72 :
    byteObserveRun byteReadScript 8 byteReadState64 = byteReadState72 := by rfl

theorem byteReadPrefix72 :
    byteObserveRun byteReadScript 72 byteObservationReady = byteReadState72 := by

  calc
    byteObserveRun byteReadScript 72 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 64 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 64 8
    _ = byteReadState72 := by rw [byteReadPrefix64]; exact byteReadSegment72


def byteReadState80 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 7,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 4,
        filterCount := 0,
        phase := 4096,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := true }
      sr := 1,
      count := 6,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 80,
    captures := [24, 70],
    captureValues := [true, true],
    shifts := [41],
    shiftedOrigins := [(some 24)],
    lastCapture := (some 70),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment80 :
    byteObserveRun byteReadScript 8 byteReadState72 = byteReadState80 := by rfl

theorem byteReadPrefix80 :
    byteObserveRun byteReadScript 80 byteObservationReady = byteReadState80 := by

  calc
    byteObserveRun byteReadScript 80 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 72 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 72 8
    _ = byteReadState80 := by rw [byteReadPrefix72]; exact byteReadSegment80


def byteReadState88 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 3,
        filterScl := 7,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 4,
        filterCount := 0,
        phase := 0,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := true }
      sr := 3,
      count := 5,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 88,
    captures := [24, 70],
    captureValues := [true, true],
    shifts := [41, 87],
    shiftedOrigins := [(some 24), (some 70)],
    lastCapture := (some 70),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment88 :
    byteObserveRun byteReadScript 8 byteReadState80 = byteReadState88 := by rfl

theorem byteReadPrefix88 :
    byteObserveRun byteReadScript 88 byteObservationReady = byteReadState88 := by

  calc
    byteObserveRun byteReadScript 88 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 80 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 80 8
    _ = byteReadState88 := by rw [byteReadPrefix80]; exact byteReadSegment88


def byteReadState96 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 3,
        filterScl := 0,
        filterSda := 7,
        sampledScl := false,
        sampledSda := true,
        delayedScl := false,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 4,
        filterCount := 0,
        phase := 512,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := true }
      sr := 3,
      count := 5,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 96,
    captures := [24, 70],
    captureValues := [true, true],
    shifts := [41, 87],
    shiftedOrigins := [(some 24), (some 70)],
    lastCapture := (some 70),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment96 :
    byteObserveRun byteReadScript 8 byteReadState88 = byteReadState96 := by rfl

theorem byteReadPrefix96 :
    byteObserveRun byteReadScript 96 byteObservationReady = byteReadState96 := by

  calc
    byteObserveRun byteReadScript 96 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 88 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 88 8
    _ = byteReadState96 := by rw [byteReadPrefix88]; exact byteReadSegment96


def byteReadState104 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 3,
        filterScl := 0,
        filterSda := 7,
        sampledScl := false,
        sampledSda := true,
        delayedScl := false,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 4,
        filterCount := 0,
        phase := 1024,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := true }
      sr := 3,
      count := 5,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 104,
    captures := [24, 70],
    captureValues := [true, true],
    shifts := [41, 87],
    shiftedOrigins := [(some 24), (some 70)],
    lastCapture := (some 70),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment104 :
    byteObserveRun byteReadScript 8 byteReadState96 = byteReadState104 := by rfl

theorem byteReadPrefix104 :
    byteObserveRun byteReadScript 104 byteObservationReady = byteReadState104 := by

  calc
    byteObserveRun byteReadScript 104 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 96 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 96 8
    _ = byteReadState104 := by rw [byteReadPrefix96]; exact byteReadSegment104


def byteReadState112 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 0,
        filterSda := 7,
        sampledScl := false,
        sampledSda := true,
        delayedScl := false,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := true,
        count := 5,
        filterCount := 0,
        phase := 2048,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := true }
      sr := 3,
      count := 5,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 112,
    captures := [24, 70],
    captureValues := [true, true],
    shifts := [41, 87],
    shiftedOrigins := [(some 24), (some 70)],
    lastCapture := (some 70),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment112 :
    byteObserveRun byteReadScript 8 byteReadState104 = byteReadState112 := by rfl

theorem byteReadPrefix112 :
    byteObserveRun byteReadScript 112 byteObservationReady = byteReadState112 := by

  calc
    byteObserveRun byteReadScript 112 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 104 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 104 8
    _ = byteReadState112 := by rw [byteReadPrefix104]; exact byteReadSegment112


def byteReadState120 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 7,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 2,
        filterCount := 0,
        phase := 2048,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := true }
      sr := 3,
      count := 5,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 120,
    captures := [24, 70, 116],
    captureValues := [true, true, true],
    shifts := [41, 87],
    shiftedOrigins := [(some 24), (some 70)],
    lastCapture := (some 116),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment120 :
    byteObserveRun byteReadScript 8 byteReadState112 = byteReadState120 := by rfl

theorem byteReadPrefix120 :
    byteObserveRun byteReadScript 120 byteObservationReady = byteReadState120 := by

  calc
    byteObserveRun byteReadScript 120 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 112 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 112 8
    _ = byteReadState120 := by rw [byteReadPrefix112]; exact byteReadSegment120


def byteReadState128 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 7,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 2,
        filterCount := 0,
        phase := 4096,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := true }
      sr := 3,
      count := 5,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 128,
    captures := [24, 70, 116],
    captureValues := [true, true, true],
    shifts := [41, 87],
    shiftedOrigins := [(some 24), (some 70)],
    lastCapture := (some 116),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment128 :
    byteObserveRun byteReadScript 8 byteReadState120 = byteReadState128 := by rfl

theorem byteReadPrefix128 :
    byteObserveRun byteReadScript 128 byteObservationReady = byteReadState128 := by

  calc
    byteObserveRun byteReadScript 128 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 120 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 120 8
    _ = byteReadState128 := by rw [byteReadPrefix120]; exact byteReadSegment128


def byteReadState136 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 3,
        filterScl := 6,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 2,
        filterCount := 0,
        phase := 0,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := true }
      sr := 7,
      count := 4,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 136,
    captures := [24, 70, 116],
    captureValues := [true, true, true],
    shifts := [41, 87, 133],
    shiftedOrigins := [(some 24), (some 70), (some 116)],
    lastCapture := (some 116),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment136 :
    byteObserveRun byteReadScript 8 byteReadState128 = byteReadState136 := by rfl

theorem byteReadPrefix136 :
    byteObserveRun byteReadScript 136 byteObservationReady = byteReadState136 := by

  calc
    byteObserveRun byteReadScript 136 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 128 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 128 8
    _ = byteReadState136 := by rw [byteReadPrefix128]; exact byteReadSegment136


def byteReadState144 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 3,
        filterScl := 0,
        filterSda := 7,
        sampledScl := false,
        sampledSda := true,
        delayedScl := false,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 2,
        filterCount := 0,
        phase := 512,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := true }
      sr := 7,
      count := 4,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 144,
    captures := [24, 70, 116],
    captureValues := [true, true, true],
    shifts := [41, 87, 133],
    shiftedOrigins := [(some 24), (some 70), (some 116)],
    lastCapture := (some 116),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment144 :
    byteObserveRun byteReadScript 8 byteReadState136 = byteReadState144 := by rfl

theorem byteReadPrefix144 :
    byteObserveRun byteReadScript 144 byteObservationReady = byteReadState144 := by

  calc
    byteObserveRun byteReadScript 144 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 136 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 136 8
    _ = byteReadState144 := by rw [byteReadPrefix136]; exact byteReadSegment144


def byteReadState152 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 3,
        filterScl := 0,
        filterSda := 7,
        sampledScl := false,
        sampledSda := true,
        delayedScl := false,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 2,
        filterCount := 0,
        phase := 1024,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := true }
      sr := 7,
      count := 4,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 152,
    captures := [24, 70, 116],
    captureValues := [true, true, true],
    shifts := [41, 87, 133],
    shiftedOrigins := [(some 24), (some 70), (some 116)],
    lastCapture := (some 116),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment152 :
    byteObserveRun byteReadScript 8 byteReadState144 = byteReadState152 := by rfl

theorem byteReadPrefix152 :
    byteObserveRun byteReadScript 152 byteObservationReady = byteReadState152 := by

  calc
    byteObserveRun byteReadScript 152 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 144 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 144 8
    _ = byteReadState152 := by rw [byteReadPrefix144]; exact byteReadSegment152


def byteReadState160 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 1,
        filterSda := 7,
        sampledScl := false,
        sampledSda := true,
        delayedScl := false,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := true,
        count := 5,
        filterCount := 0,
        phase := 2048,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := true }
      sr := 7,
      count := 4,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 160,
    captures := [24, 70, 116],
    captureValues := [true, true, true],
    shifts := [41, 87, 133],
    shiftedOrigins := [(some 24), (some 70), (some 116)],
    lastCapture := (some 116),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment160 :
    byteObserveRun byteReadScript 8 byteReadState152 = byteReadState160 := by rfl

theorem byteReadPrefix160 :
    byteObserveRun byteReadScript 160 byteObservationReady = byteReadState160 := by

  calc
    byteObserveRun byteReadScript 160 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 152 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 152 8
    _ = byteReadState160 := by rw [byteReadPrefix152]; exact byteReadSegment160


def byteReadState168 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 7,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 0,
        filterCount := 0,
        phase := 2048,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := true }
      sr := 7,
      count := 4,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 168,
    captures := [24, 70, 116, 162],
    captureValues := [true, true, true, true],
    shifts := [41, 87, 133],
    shiftedOrigins := [(some 24), (some 70), (some 116)],
    lastCapture := (some 162),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment168 :
    byteObserveRun byteReadScript 8 byteReadState160 = byteReadState168 := by rfl

theorem byteReadPrefix168 :
    byteObserveRun byteReadScript 168 byteObservationReady = byteReadState168 := by

  calc
    byteObserveRun byteReadScript 168 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 160 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 160 8
    _ = byteReadState168 := by rw [byteReadPrefix160]; exact byteReadSegment168


def byteReadState176 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 7,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 0,
        filterCount := 0,
        phase := 4096,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := true }
      sr := 7,
      count := 4,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 176,
    captures := [24, 70, 116, 162],
    captureValues := [true, true, true, true],
    shifts := [41, 87, 133],
    shiftedOrigins := [(some 24), (some 70), (some 116)],
    lastCapture := (some 162),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment176 :
    byteObserveRun byteReadScript 8 byteReadState168 = byteReadState176 := by rfl

theorem byteReadPrefix176 :
    byteObserveRun byteReadScript 176 byteObservationReady = byteReadState176 := by

  calc
    byteObserveRun byteReadScript 176 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 168 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 168 8
    _ = byteReadState176 := by rw [byteReadPrefix168]; exact byteReadSegment176


def byteReadState184 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 3,
        filterScl := 4,
        filterSda := 7,
        sampledScl := false,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 0,
        filterCount := 0,
        phase := 0,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := true }
      sr := 15,
      count := 3,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 184,
    captures := [24, 70, 116, 162],
    captureValues := [true, true, true, true],
    shifts := [41, 87, 133, 179],
    shiftedOrigins := [(some 24), (some 70), (some 116), (some 162)],
    lastCapture := (some 162),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment184 :
    byteObserveRun byteReadScript 8 byteReadState176 = byteReadState184 := by rfl

theorem byteReadPrefix184 :
    byteObserveRun byteReadScript 184 byteObservationReady = byteReadState184 := by

  calc
    byteObserveRun byteReadScript 184 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 176 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 176 8
    _ = byteReadState184 := by rw [byteReadPrefix176]; exact byteReadSegment184


def byteReadState192 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 3,
        filterScl := 0,
        filterSda := 7,
        sampledScl := false,
        sampledSda := true,
        delayedScl := false,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 0,
        filterCount := 0,
        phase := 512,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := true }
      sr := 15,
      count := 3,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 192,
    captures := [24, 70, 116, 162],
    captureValues := [true, true, true, true],
    shifts := [41, 87, 133, 179],
    shiftedOrigins := [(some 24), (some 70), (some 116), (some 162)],
    lastCapture := (some 162),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment192 :
    byteObserveRun byteReadScript 8 byteReadState184 = byteReadState192 := by rfl

theorem byteReadPrefix192 :
    byteObserveRun byteReadScript 192 byteObservationReady = byteReadState192 := by

  calc
    byteObserveRun byteReadScript 192 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 184 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 184 8
    _ = byteReadState192 := by rw [byteReadPrefix184]; exact byteReadSegment192


def byteReadState200 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 3,
        filterScl := 0,
        filterSda := 7,
        sampledScl := false,
        sampledSda := true,
        delayedScl := false,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 0,
        filterCount := 0,
        phase := 1024,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := true }
      sr := 15,
      count := 3,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 200,
    captures := [24, 70, 116, 162],
    captureValues := [true, true, true, true],
    shifts := [41, 87, 133, 179],
    shiftedOrigins := [(some 24), (some 70), (some 116), (some 162)],
    lastCapture := (some 162),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment200 :
    byteObserveRun byteReadScript 8 byteReadState192 = byteReadState200 := by rfl

theorem byteReadPrefix200 :
    byteObserveRun byteReadScript 200 byteObservationReady = byteReadState200 := by

  calc
    byteObserveRun byteReadScript 200 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 192 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 192 8
    _ = byteReadState200 := by rw [byteReadPrefix192]; exact byteReadSegment200


def byteReadState208 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 3,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := false,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := true,
        count := 5,
        filterCount := 0,
        phase := 2048,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := true }
      sr := 15,
      count := 3,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 208,
    captures := [24, 70, 116, 162],
    captureValues := [true, true, true, true],
    shifts := [41, 87, 133, 179],
    shiftedOrigins := [(some 24), (some 70), (some 116), (some 162)],
    lastCapture := (some 162),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment208 :
    byteObserveRun byteReadScript 8 byteReadState200 = byteReadState208 := by rfl

theorem byteReadPrefix208 :
    byteObserveRun byteReadScript 208 byteObservationReady = byteReadState208 := by

  calc
    byteObserveRun byteReadScript 208 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 200 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 200 8
    _ = byteReadState208 := by rw [byteReadPrefix200]; exact byteReadSegment208


def byteReadState216 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 7,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 6,
        filterCount := 0,
        phase := 4096,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := true }
      sr := 15,
      count := 3,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 216,
    captures := [24, 70, 116, 162, 208],
    captureValues := [true, true, true, true, true],
    shifts := [41, 87, 133, 179],
    shiftedOrigins := [(some 24), (some 70), (some 116), (some 162)],
    lastCapture := (some 208),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment216 :
    byteObserveRun byteReadScript 8 byteReadState208 = byteReadState216 := by rfl

theorem byteReadPrefix216 :
    byteObserveRun byteReadScript 216 byteObservationReady = byteReadState216 := by

  calc
    byteObserveRun byteReadScript 216 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 208 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 208 8
    _ = byteReadState216 := by rw [byteReadPrefix208]; exact byteReadSegment216


def byteReadState224 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 7,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 6,
        filterCount := 0,
        phase := 0,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := true,
        busy := false,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := true }
      sr := 15,
      count := 3,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 224,
    captures := [24, 70, 116, 162, 208],
    captureValues := [true, true, true, true, true],
    shifts := [41, 87, 133, 179],
    shiftedOrigins := [(some 24), (some 70), (some 116), (some 162)],
    lastCapture := (some 208),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment224 :
    byteObserveRun byteReadScript 8 byteReadState216 = byteReadState224 := by rfl

theorem byteReadPrefix224 :
    byteObserveRun byteReadScript 224 byteObservationReady = byteReadState224 := by

  calc
    byteObserveRun byteReadScript 224 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 216 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 216 8
    _ = byteReadState224 := by rw [byteReadPrefix216]; exact byteReadSegment224


def byteReadState232 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 3,
        filterScl := 0,
        filterSda := 7,
        sampledScl := false,
        sampledSda := true,
        delayedScl := false,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 6,
        filterCount := 0,
        phase := 512,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := true }
      sr := 31,
      count := 2,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 232,
    captures := [24, 70, 116, 162, 208],
    captureValues := [true, true, true, true, true],
    shifts := [41, 87, 133, 179, 225],
    shiftedOrigins := [(some 24), (some 70), (some 116), (some 162), (some 208)],
    lastCapture := (some 208),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment232 :
    byteObserveRun byteReadScript 8 byteReadState224 = byteReadState232 := by rfl

theorem byteReadPrefix232 :
    byteObserveRun byteReadScript 232 byteObservationReady = byteReadState232 := by

  calc
    byteObserveRun byteReadScript 232 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 224 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 224 8
    _ = byteReadState232 := by rw [byteReadPrefix224]; exact byteReadSegment232


def byteReadState240 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 3,
        filterScl := 0,
        filterSda := 7,
        sampledScl := false,
        sampledSda := true,
        delayedScl := false,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 6,
        filterCount := 0,
        phase := 1024,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := true }
      sr := 31,
      count := 2,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 240,
    captures := [24, 70, 116, 162, 208],
    captureValues := [true, true, true, true, true],
    shifts := [41, 87, 133, 179, 225],
    shiftedOrigins := [(some 24), (some 70), (some 116), (some 162), (some 208)],
    lastCapture := (some 208),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment240 :
    byteObserveRun byteReadScript 8 byteReadState232 = byteReadState240 := by rfl

theorem byteReadPrefix240 :
    byteObserveRun byteReadScript 240 byteObservationReady = byteReadState240 := by

  calc
    byteObserveRun byteReadScript 240 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 232 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 232 8
    _ = byteReadState240 := by rw [byteReadPrefix232]; exact byteReadSegment240


def byteReadState248 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 3,
        filterScl := 0,
        filterSda := 7,
        sampledScl := false,
        sampledSda := true,
        delayedScl := false,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 6,
        filterCount := 0,
        phase := 2048,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := true }
      sr := 31,
      count := 2,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 248,
    captures := [24, 70, 116, 162, 208],
    captureValues := [true, true, true, true, true],
    shifts := [41, 87, 133, 179, 225],
    shiftedOrigins := [(some 24), (some 70), (some 116), (some 162), (some 208)],
    lastCapture := (some 208),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment248 :
    byteObserveRun byteReadScript 8 byteReadState240 = byteReadState248 := by rfl

theorem byteReadPrefix248 :
    byteObserveRun byteReadScript 248 byteObservationReady = byteReadState248 := by

  calc
    byteObserveRun byteReadScript 248 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 240 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 240 8
    _ = byteReadState248 := by rw [byteReadPrefix240]; exact byteReadSegment248


def byteReadState256 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 7,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 4,
        filterCount := 0,
        phase := 2048,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := true }
      sr := 31,
      count := 2,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 256,
    captures := [24, 70, 116, 162, 208, 254],
    captureValues := [true, true, true, true, true, true],
    shifts := [41, 87, 133, 179, 225],
    shiftedOrigins := [(some 24), (some 70), (some 116), (some 162), (some 208)],
    lastCapture := (some 254),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment256 :
    byteObserveRun byteReadScript 8 byteReadState248 = byteReadState256 := by rfl

theorem byteReadPrefix256 :
    byteObserveRun byteReadScript 256 byteObservationReady = byteReadState256 := by

  calc
    byteObserveRun byteReadScript 256 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 248 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 248 8
    _ = byteReadState256 := by rw [byteReadPrefix248]; exact byteReadSegment256


def byteReadState264 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 7,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 4,
        filterCount := 0,
        phase := 4096,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := true }
      sr := 31,
      count := 2,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 264,
    captures := [24, 70, 116, 162, 208, 254],
    captureValues := [true, true, true, true, true, true],
    shifts := [41, 87, 133, 179, 225],
    shiftedOrigins := [(some 24), (some 70), (some 116), (some 162), (some 208)],
    lastCapture := (some 254),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment264 :
    byteObserveRun byteReadScript 8 byteReadState256 = byteReadState264 := by rfl

theorem byteReadPrefix264 :
    byteObserveRun byteReadScript 264 byteObservationReady = byteReadState264 := by

  calc
    byteObserveRun byteReadScript 264 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 256 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 256 8
    _ = byteReadState264 := by rw [byteReadPrefix256]; exact byteReadSegment264


def byteReadState272 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 3,
        filterScl := 7,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 4,
        filterCount := 0,
        phase := 0,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := true }
      sr := 63,
      count := 1,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 272,
    captures := [24, 70, 116, 162, 208, 254],
    captureValues := [true, true, true, true, true, true],
    shifts := [41, 87, 133, 179, 225, 271],
    shiftedOrigins := [(some 24), (some 70), (some 116), (some 162), (some 208), (some 254)],
    lastCapture := (some 254),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment272 :
    byteObserveRun byteReadScript 8 byteReadState264 = byteReadState272 := by rfl

theorem byteReadPrefix272 :
    byteObserveRun byteReadScript 272 byteObservationReady = byteReadState272 := by

  calc
    byteObserveRun byteReadScript 272 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 264 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 264 8
    _ = byteReadState272 := by rw [byteReadPrefix264]; exact byteReadSegment272


def byteReadState280 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 3,
        filterScl := 0,
        filterSda := 7,
        sampledScl := false,
        sampledSda := true,
        delayedScl := false,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 4,
        filterCount := 0,
        phase := 512,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := true }
      sr := 63,
      count := 1,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 280,
    captures := [24, 70, 116, 162, 208, 254],
    captureValues := [true, true, true, true, true, true],
    shifts := [41, 87, 133, 179, 225, 271],
    shiftedOrigins := [(some 24), (some 70), (some 116), (some 162), (some 208), (some 254)],
    lastCapture := (some 254),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment280 :
    byteObserveRun byteReadScript 8 byteReadState272 = byteReadState280 := by rfl

theorem byteReadPrefix280 :
    byteObserveRun byteReadScript 280 byteObservationReady = byteReadState280 := by

  calc
    byteObserveRun byteReadScript 280 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 272 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 272 8
    _ = byteReadState280 := by rw [byteReadPrefix272]; exact byteReadSegment280


def byteReadState288 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 3,
        filterScl := 0,
        filterSda := 7,
        sampledScl := false,
        sampledSda := true,
        delayedScl := false,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 4,
        filterCount := 0,
        phase := 1024,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := true }
      sr := 63,
      count := 1,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 288,
    captures := [24, 70, 116, 162, 208, 254],
    captureValues := [true, true, true, true, true, true],
    shifts := [41, 87, 133, 179, 225, 271],
    shiftedOrigins := [(some 24), (some 70), (some 116), (some 162), (some 208), (some 254)],
    lastCapture := (some 254),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment288 :
    byteObserveRun byteReadScript 8 byteReadState280 = byteReadState288 := by rfl

theorem byteReadPrefix288 :
    byteObserveRun byteReadScript 288 byteObservationReady = byteReadState288 := by

  calc
    byteObserveRun byteReadScript 288 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 280 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 280 8
    _ = byteReadState288 := by rw [byteReadPrefix280]; exact byteReadSegment288


def byteReadState296 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 0,
        filterSda := 7,
        sampledScl := false,
        sampledSda := true,
        delayedScl := false,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := true,
        count := 5,
        filterCount := 0,
        phase := 2048,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := true }
      sr := 63,
      count := 1,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 296,
    captures := [24, 70, 116, 162, 208, 254],
    captureValues := [true, true, true, true, true, true],
    shifts := [41, 87, 133, 179, 225, 271],
    shiftedOrigins := [(some 24), (some 70), (some 116), (some 162), (some 208), (some 254)],
    lastCapture := (some 254),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment296 :
    byteObserveRun byteReadScript 8 byteReadState288 = byteReadState296 := by rfl

theorem byteReadPrefix296 :
    byteObserveRun byteReadScript 296 byteObservationReady = byteReadState296 := by

  calc
    byteObserveRun byteReadScript 296 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 288 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 288 8
    _ = byteReadState296 := by rw [byteReadPrefix288]; exact byteReadSegment296


def byteReadState304 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 7,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 2,
        filterCount := 0,
        phase := 2048,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := true }
      sr := 63,
      count := 1,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 304,
    captures := [24, 70, 116, 162, 208, 254, 300],
    captureValues := [true, true, true, true, true, true, true],
    shifts := [41, 87, 133, 179, 225, 271],
    shiftedOrigins := [(some 24), (some 70), (some 116), (some 162), (some 208), (some 254)],
    lastCapture := (some 300),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment304 :
    byteObserveRun byteReadScript 8 byteReadState296 = byteReadState304 := by rfl

theorem byteReadPrefix304 :
    byteObserveRun byteReadScript 304 byteObservationReady = byteReadState304 := by

  calc
    byteObserveRun byteReadScript 304 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 296 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 296 8
    _ = byteReadState304 := by rw [byteReadPrefix296]; exact byteReadSegment304


def byteReadState312 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 7,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 2,
        filterCount := 0,
        phase := 4096,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := true }
      sr := 63,
      count := 1,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 312,
    captures := [24, 70, 116, 162, 208, 254, 300],
    captureValues := [true, true, true, true, true, true, true],
    shifts := [41, 87, 133, 179, 225, 271],
    shiftedOrigins := [(some 24), (some 70), (some 116), (some 162), (some 208), (some 254)],
    lastCapture := (some 300),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment312 :
    byteObserveRun byteReadScript 8 byteReadState304 = byteReadState312 := by rfl

theorem byteReadPrefix312 :
    byteObserveRun byteReadScript 312 byteObservationReady = byteReadState312 := by

  calc
    byteObserveRun byteReadScript 312 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 304 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 304 8
    _ = byteReadState312 := by rw [byteReadPrefix304]; exact byteReadSegment312


def byteReadState320 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 3,
        filterScl := 6,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 2,
        filterCount := 0,
        phase := 0,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := true }
      sr := 127,
      count := 0,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 320,
    captures := [24, 70, 116, 162, 208, 254, 300],
    captureValues := [true, true, true, true, true, true, true],
    shifts := [41, 87, 133, 179, 225, 271, 317],
    shiftedOrigins := [(some 24), (some 70), (some 116), (some 162), (some 208), (some 254), (some 300)],
    lastCapture := (some 300),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment320 :
    byteObserveRun byteReadScript 8 byteReadState312 = byteReadState320 := by rfl

theorem byteReadPrefix320 :
    byteObserveRun byteReadScript 320 byteObservationReady = byteReadState320 := by

  calc
    byteObserveRun byteReadScript 320 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 312 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 312 8
    _ = byteReadState320 := by rw [byteReadPrefix312]; exact byteReadSegment320


def byteReadState328 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 3,
        filterScl := 0,
        filterSda := 7,
        sampledScl := false,
        sampledSda := true,
        delayedScl := false,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 2,
        filterCount := 0,
        phase := 512,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := true }
      sr := 127,
      count := 0,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 328,
    captures := [24, 70, 116, 162, 208, 254, 300],
    captureValues := [true, true, true, true, true, true, true],
    shifts := [41, 87, 133, 179, 225, 271, 317],
    shiftedOrigins := [(some 24), (some 70), (some 116), (some 162), (some 208), (some 254), (some 300)],
    lastCapture := (some 300),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment328 :
    byteObserveRun byteReadScript 8 byteReadState320 = byteReadState328 := by rfl

theorem byteReadPrefix328 :
    byteObserveRun byteReadScript 328 byteObservationReady = byteReadState328 := by

  calc
    byteObserveRun byteReadScript 328 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 320 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 320 8
    _ = byteReadState328 := by rw [byteReadPrefix320]; exact byteReadSegment328


def byteReadState336 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 3,
        filterScl := 0,
        filterSda := 7,
        sampledScl := false,
        sampledSda := true,
        delayedScl := false,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 2,
        filterCount := 0,
        phase := 1024,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := true }
      sr := 127,
      count := 0,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 336,
    captures := [24, 70, 116, 162, 208, 254, 300],
    captureValues := [true, true, true, true, true, true, true],
    shifts := [41, 87, 133, 179, 225, 271, 317],
    shiftedOrigins := [(some 24), (some 70), (some 116), (some 162), (some 208), (some 254), (some 300)],
    lastCapture := (some 300),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment336 :
    byteObserveRun byteReadScript 8 byteReadState328 = byteReadState336 := by rfl

theorem byteReadPrefix336 :
    byteObserveRun byteReadScript 336 byteObservationReady = byteReadState336 := by

  calc
    byteObserveRun byteReadScript 336 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 328 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 328 8
    _ = byteReadState336 := by rw [byteReadPrefix328]; exact byteReadSegment336


def byteReadState344 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 1,
        filterSda := 7,
        sampledScl := false,
        sampledSda := true,
        delayedScl := false,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := true,
        count := 5,
        filterCount := 0,
        phase := 2048,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := true }
      sr := 127,
      count := 0,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 344,
    captures := [24, 70, 116, 162, 208, 254, 300],
    captureValues := [true, true, true, true, true, true, true],
    shifts := [41, 87, 133, 179, 225, 271, 317],
    shiftedOrigins := [(some 24), (some 70), (some 116), (some 162), (some 208), (some 254), (some 300)],
    lastCapture := (some 300),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment344 :
    byteObserveRun byteReadScript 8 byteReadState336 = byteReadState344 := by rfl

theorem byteReadPrefix344 :
    byteObserveRun byteReadScript 344 byteObservationReady = byteReadState344 := by

  calc
    byteObserveRun byteReadScript 344 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 336 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 336 8
    _ = byteReadState344 := by rw [byteReadPrefix336]; exact byteReadSegment344


def byteReadState352 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 7,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 0,
        filterCount := 0,
        phase := 2048,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := true }
      sr := 127,
      count := 0,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 352,
    captures := [24, 70, 116, 162, 208, 254, 300, 346],
    captureValues := [true, true, true, true, true, true, true, true],
    shifts := [41, 87, 133, 179, 225, 271, 317],
    shiftedOrigins := [(some 24), (some 70), (some 116), (some 162), (some 208), (some 254), (some 300)],
    lastCapture := (some 346),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment352 :
    byteObserveRun byteReadScript 8 byteReadState344 = byteReadState352 := by rfl

theorem byteReadPrefix352 :
    byteObserveRun byteReadScript 352 byteObservationReady = byteReadState352 := by

  calc
    byteObserveRun byteReadScript 352 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 344 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 344 8
    _ = byteReadState352 := by rw [byteReadPrefix344]; exact byteReadSegment352


def byteReadState360 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 7,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 0,
        filterCount := 0,
        phase := 4096,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := true }
      sr := 127,
      count := 0,
      phase := 2,
      coreCmd := 8,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 360,
    captures := [24, 70, 116, 162, 208, 254, 300, 346],
    captureValues := [true, true, true, true, true, true, true, true],
    shifts := [41, 87, 133, 179, 225, 271, 317],
    shiftedOrigins := [(some 24), (some 70), (some 116), (some 162), (some 208), (some 254), (some 300)],
    lastCapture := (some 346),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment360 :
    byteObserveRun byteReadScript 8 byteReadState352 = byteReadState360 := by rfl

theorem byteReadPrefix360 :
    byteObserveRun byteReadScript 360 byteObservationReady = byteReadState360 := by

  calc
    byteObserveRun byteReadScript 360 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 352 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 352 8
    _ = byteReadState360 := by rw [byteReadPrefix352]; exact byteReadSegment360


def byteReadState368 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 3,
        filterScl := 4,
        filterSda := 7,
        sampledScl := false,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 0,
        filterCount := 0,
        phase := 0,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := true }
      sr := 255,
      count := 7,
      phase := 8,
      coreCmd := 4,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 368,
    captures := [24, 70, 116, 162, 208, 254, 300, 346],
    captureValues := [true, true, true, true, true, true, true, true],
    shifts := [41, 87, 133, 179, 225, 271, 317, 363],
    shiftedOrigins := [(some 24), (some 70), (some 116), (some 162), (some 208), (some 254), (some 300), (some 346)],
    lastCapture := (some 346),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment368 :
    byteObserveRun byteReadScript 8 byteReadState360 = byteReadState368 := by rfl

theorem byteReadPrefix368 :
    byteObserveRun byteReadScript 368 byteObservationReady = byteReadState368 := by

  calc
    byteObserveRun byteReadScript 368 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 360 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 360 8
    _ = byteReadState368 := by rw [byteReadPrefix360]; exact byteReadSegment368


def byteReadState376 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 3,
        filterScl := 0,
        filterSda := 7,
        sampledScl := false,
        sampledSda := true,
        delayedScl := false,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 0,
        filterCount := 0,
        phase := 8192,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := true }
      sr := 255,
      count := 7,
      phase := 8,
      coreCmd := 4,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 376,
    captures := [24, 70, 116, 162, 208, 254, 300, 346],
    captureValues := [true, true, true, true, true, true, true, true],
    shifts := [41, 87, 133, 179, 225, 271, 317, 363],
    shiftedOrigins := [(some 24), (some 70), (some 116), (some 162), (some 208), (some 254), (some 300), (some 346)],
    lastCapture := (some 346),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment376 :
    byteObserveRun byteReadScript 8 byteReadState368 = byteReadState376 := by rfl

theorem byteReadPrefix376 :
    byteObserveRun byteReadScript 376 byteObservationReady = byteReadState376 := by

  calc
    byteObserveRun byteReadScript 376 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 368 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 368 8
    _ = byteReadState376 := by rw [byteReadPrefix368]; exact byteReadSegment376


def byteReadState384 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 3,
        filterScl := 0,
        filterSda := 7,
        sampledScl := false,
        sampledSda := true,
        delayedScl := false,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 0,
        filterCount := 0,
        phase := 16384,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := true }
      sr := 255,
      count := 7,
      phase := 8,
      coreCmd := 4,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 384,
    captures := [24, 70, 116, 162, 208, 254, 300, 346],
    captureValues := [true, true, true, true, true, true, true, true],
    shifts := [41, 87, 133, 179, 225, 271, 317, 363],
    shiftedOrigins := [(some 24), (some 70), (some 116), (some 162), (some 208), (some 254), (some 300), (some 346)],
    lastCapture := (some 346),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment384 :
    byteObserveRun byteReadScript 8 byteReadState376 = byteReadState384 := by rfl

theorem byteReadPrefix384 :
    byteObserveRun byteReadScript 384 byteObservationReady = byteReadState384 := by

  calc
    byteObserveRun byteReadScript 384 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 376 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 376 8
    _ = byteReadState384 := by rw [byteReadPrefix376]; exact byteReadSegment384


def byteReadState392 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 3,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := false,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := true,
        count := 5,
        filterCount := 0,
        phase := 32768,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := true }
      sr := 255,
      count := 7,
      phase := 8,
      coreCmd := 4,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 392,
    captures := [24, 70, 116, 162, 208, 254, 300, 346],
    captureValues := [true, true, true, true, true, true, true, true],
    shifts := [41, 87, 133, 179, 225, 271, 317, 363],
    shiftedOrigins := [(some 24), (some 70), (some 116), (some 162), (some 208), (some 254), (some 300), (some 346)],
    lastCapture := (some 346),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteReadSegment392 :
    byteObserveRun byteReadScript 8 byteReadState384 = byteReadState392 := by rfl

theorem byteReadPrefix392 :
    byteObserveRun byteReadScript 392 byteObservationReady = byteReadState392 := by

  calc
    byteObserveRun byteReadScript 392 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 384 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 384 8
    _ = byteReadState392 := by rw [byteReadPrefix384]; exact byteReadSegment392


def byteReadState400 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 7,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := true,
        clkEn := false,
        slaveWait := false,
        count := 6,
        filterCount := 0,
        phase := 65536,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := true }
      sr := 255,
      count := 7,
      phase := 8,
      coreCmd := 4,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 400,
    captures := [24, 70, 116, 162, 208, 254, 300, 346, 392],
    captureValues := [true, true, true, true, true, true, true, true, true],
    shifts := [41, 87, 133, 179, 225, 271, 317, 363],
    shiftedOrigins := [(some 24), (some 70), (some 116), (some 162), (some 208), (some 254), (some 300), (some 346)],
    lastCapture := (some 392),
    writes := [399],
    writeLevels := [true],
    arbitration := [] }

theorem byteReadSegment400 :
    byteObserveRun byteReadScript 8 byteReadState392 = byteReadState400 := by rfl

theorem byteReadPrefix400 :
    byteObserveRun byteReadScript 400 byteObservationReady = byteReadState400 := by

  calc
    byteObserveRun byteReadScript 400 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 392 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 392 8
    _ = byteReadState400 := by rw [byteReadPrefix392]; exact byteReadSegment400


def byteReadState408 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 7,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 6,
        filterCount := 0,
        phase := 0,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := true,
        busy := false,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := true }
      sr := 255,
      count := 7,
      phase := 8,
      coreCmd := 4,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 408,
    captures := [24, 70, 116, 162, 208, 254, 300, 346, 392],
    captureValues := [true, true, true, true, true, true, true, true, true],
    shifts := [41, 87, 133, 179, 225, 271, 317, 363],
    shiftedOrigins := [(some 24), (some 70), (some 116), (some 162), (some 208), (some 254), (some 300), (some 346)],
    lastCapture := (some 392),
    writes := [399],
    writeLevels := [true],
    arbitration := [] }

theorem byteReadSegment408 :
    byteObserveRun byteReadScript 8 byteReadState400 = byteReadState408 := by rfl

theorem byteReadPrefix408 :
    byteObserveRun byteReadScript 408 byteObservationReady = byteReadState408 := by

  calc
    byteObserveRun byteReadScript 408 byteObservationReady =
        byteObserveRun byteReadScript 8
          (byteObserveRun byteReadScript 400 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 400 8
    _ = byteReadState408 := by rw [byteReadPrefix400]; exact byteReadSegment408


def byteReadState409 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 2,
        captureSda := 3,
        filterScl := 7,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 5,
        filterCount := 1,
        phase := 0,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := true }
      sr := 255,
      count := 7,
      phase := 0,
      coreCmd := 0,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := true,
      ackOut := true },
    tick := 409,
    captures := [24, 70, 116, 162, 208, 254, 300, 346, 392],
    captureValues := [true, true, true, true, true, true, true, true, true],
    shifts := [41, 87, 133, 179, 225, 271, 317, 363],
    shiftedOrigins := [(some 24), (some 70), (some 116), (some 162), (some 208), (some 254), (some 300), (some 346)],
    lastCapture := (some 392),
    writes := [399],
    writeLevels := [true],
    arbitration := [] }

theorem byteReadSegment409 :
    byteObserveRun byteReadScript 1 byteReadState408 = byteReadState409 := by rfl

theorem byteReadPrefix409 :
    byteObserveRun byteReadScript 409 byteObservationReady = byteReadState409 := by

  calc
    byteObserveRun byteReadScript 409 byteObservationReady =
        byteObserveRun byteReadScript 1
          (byteObserveRun byteReadScript 408 byteObservationReady) :=
      byteObserveRun_add byteReadScript byteObservationReady 408 1
    _ = byteReadState409 := by rw [byteReadPrefix408]; exact byteReadSegment409

theorem byteReadPhysicalState :
    byteClosedRun byteReadScript 409 byteClosedReady = byteReadState409.state := by
  simpa only [byteObservationReady] using
    (byteObserveRun_state byteReadScript byteObservationReady 409).symm.trans
      (congrArg ByteBusObservation.state byteReadPrefix409)


def byteWriteStopState8 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 7,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 0,
        filterCount := 0,
        phase := 1,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := true }
      sr := 165,
      count := 7,
      phase := 1,
      coreCmd := 1,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 8,
    captures := [],
    captureValues := [],
    shifts := [],
    shiftedOrigins := [],
    lastCapture := none,
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteWriteStopSegment8 :
    byteObserveRun byteWriteStopScript 8 byteObservationReady = byteWriteStopState8 := by rfl

theorem byteWriteStopPrefix8 :
    byteObserveRun byteWriteStopScript 8 byteObservationReady = byteWriteStopState8 := by

  exact byteWriteStopSegment8


def byteWriteStopState16 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 7,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 0,
        filterCount := 0,
        phase := 2,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := true }
      sr := 165,
      count := 7,
      phase := 1,
      coreCmd := 1,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 16,
    captures := [],
    captureValues := [],
    shifts := [],
    shiftedOrigins := [],
    lastCapture := none,
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteWriteStopSegment16 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState8 = byteWriteStopState16 := by rfl

theorem byteWriteStopPrefix16 :
    byteObserveRun byteWriteStopScript 16 byteObservationReady = byteWriteStopState16 := by

  calc
    byteObserveRun byteWriteStopScript 16 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 8 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 8 8
    _ = byteWriteStopState16 := by rw [byteWriteStopPrefix8]; exact byteWriteStopSegment16


def byteWriteStopState24 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 7,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 0,
        filterCount := 0,
        phase := 4,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := true }
      sr := 165,
      count := 7,
      phase := 1,
      coreCmd := 1,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 24,
    captures := [],
    captureValues := [],
    shifts := [],
    shiftedOrigins := [],
    lastCapture := none,
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteWriteStopSegment24 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState16 = byteWriteStopState24 := by rfl

theorem byteWriteStopPrefix24 :
    byteObserveRun byteWriteStopScript 24 byteObservationReady = byteWriteStopState24 := by

  calc
    byteObserveRun byteWriteStopScript 24 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 16 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 16 8
    _ = byteWriteStopState24 := by rw [byteWriteStopPrefix16]; exact byteWriteStopSegment24


def byteWriteStopState32 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 0,
        filterScl := 7,
        filterSda := 4,
        sampledScl := true,
        sampledSda := false,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 0,
        filterCount := 0,
        phase := 8,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := false }
      sr := 165,
      count := 7,
      phase := 1,
      coreCmd := 1,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 32,
    captures := [],
    captureValues := [],
    shifts := [],
    shiftedOrigins := [],
    lastCapture := none,
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteWriteStopSegment32 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState24 = byteWriteStopState32 := by rfl

theorem byteWriteStopPrefix32 :
    byteObserveRun byteWriteStopScript 32 byteObservationReady = byteWriteStopState32 := by

  calc
    byteObserveRun byteWriteStopScript 32 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 24 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 24 8
    _ = byteWriteStopState32 := by rw [byteWriteStopPrefix24]; exact byteWriteStopSegment32


def byteWriteStopState40 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 0,
        filterScl := 7,
        filterSda := 0,
        sampledScl := true,
        sampledSda := false,
        delayedScl := true,
        delayedSda := false,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 0,
        filterCount := 0,
        phase := 16,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := false }
      sr := 165,
      count := 7,
      phase := 1,
      coreCmd := 1,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 40,
    captures := [],
    captureValues := [],
    shifts := [],
    shiftedOrigins := [],
    lastCapture := none,
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteWriteStopSegment40 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState32 = byteWriteStopState40 := by rfl

theorem byteWriteStopPrefix40 :
    byteObserveRun byteWriteStopScript 40 byteObservationReady = byteWriteStopState40 := by

  calc
    byteObserveRun byteWriteStopScript 40 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 32 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 32 8
    _ = byteWriteStopState40 := by rw [byteWriteStopPrefix32]; exact byteWriteStopSegment40


def byteWriteStopState48 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 0,
        filterScl := 4,
        filterSda := 0,
        sampledScl := false,
        sampledSda := false,
        delayedScl := true,
        delayedSda := false,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 0,
        filterCount := 0,
        phase := 0,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := false }
      sr := 165,
      count := 7,
      phase := 4,
      coreCmd := 4,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 48,
    captures := [],
    captureValues := [],
    shifts := [],
    shiftedOrigins := [],
    lastCapture := none,
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteWriteStopSegment48 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState40 = byteWriteStopState48 := by rfl

theorem byteWriteStopPrefix48 :
    byteObserveRun byteWriteStopScript 48 byteObservationReady = byteWriteStopState48 := by

  calc
    byteObserveRun byteWriteStopScript 48 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 40 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 40 8
    _ = byteWriteStopState48 := by rw [byteWriteStopPrefix40]; exact byteWriteStopSegment48


def byteWriteStopState56 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 0,
        filterScl := 0,
        filterSda := 0,
        sampledScl := false,
        sampledSda := false,
        delayedScl := false,
        delayedSda := false,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 0,
        filterCount := 0,
        phase := 8192,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := false }
      sr := 165,
      count := 7,
      phase := 4,
      coreCmd := 4,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 56,
    captures := [],
    captureValues := [],
    shifts := [],
    shiftedOrigins := [],
    lastCapture := none,
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteWriteStopSegment56 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState48 = byteWriteStopState56 := by rfl

theorem byteWriteStopPrefix56 :
    byteObserveRun byteWriteStopScript 56 byteObservationReady = byteWriteStopState56 := by

  calc
    byteObserveRun byteWriteStopScript 56 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 48 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 48 8
    _ = byteWriteStopState56 := by rw [byteWriteStopPrefix48]; exact byteWriteStopSegment56


def byteWriteStopState64 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 3,
        filterScl := 0,
        filterSda := 3,
        sampledScl := false,
        sampledSda := true,
        delayedScl := false,
        delayedSda := false,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 0,
        filterCount := 0,
        phase := 16384,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := true }
      sr := 165,
      count := 7,
      phase := 4,
      coreCmd := 4,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 64,
    captures := [],
    captureValues := [],
    shifts := [],
    shiftedOrigins := [],
    lastCapture := none,
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteWriteStopSegment64 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState56 = byteWriteStopState64 := by rfl

theorem byteWriteStopPrefix64 :
    byteObserveRun byteWriteStopScript 64 byteObservationReady = byteWriteStopState64 := by

  calc
    byteObserveRun byteWriteStopScript 64 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 56 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 56 8
    _ = byteWriteStopState64 := by rw [byteWriteStopPrefix56]; exact byteWriteStopSegment64


def byteWriteStopState72 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 3,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := false,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := true,
        count := 5,
        filterCount := 0,
        phase := 32768,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := true }
      sr := 165,
      count := 7,
      phase := 4,
      coreCmd := 4,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 72,
    captures := [],
    captureValues := [],
    shifts := [],
    shiftedOrigins := [],
    lastCapture := none,
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteWriteStopSegment72 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState64 = byteWriteStopState72 := by rfl

theorem byteWriteStopPrefix72 :
    byteObserveRun byteWriteStopScript 72 byteObservationReady = byteWriteStopState72 := by

  calc
    byteObserveRun byteWriteStopScript 72 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 64 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 64 8
    _ = byteWriteStopState72 := by rw [byteWriteStopPrefix64]; exact byteWriteStopSegment72


def byteWriteStopState80 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 7,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := true,
        clkEn := false,
        slaveWait := false,
        count := 6,
        filterCount := 0,
        phase := 65536,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := true }
      sr := 165,
      count := 7,
      phase := 4,
      coreCmd := 4,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 80,
    captures := [72],
    captureValues := [true],
    shifts := [],
    shiftedOrigins := [],
    lastCapture := (some 72),
    writes := [79],
    writeLevels := [true],
    arbitration := [] }

theorem byteWriteStopSegment80 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState72 = byteWriteStopState80 := by rfl

theorem byteWriteStopPrefix80 :
    byteObserveRun byteWriteStopScript 80 byteObservationReady = byteWriteStopState80 := by

  calc
    byteObserveRun byteWriteStopScript 80 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 72 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 72 8
    _ = byteWriteStopState80 := by rw [byteWriteStopPrefix72]; exact byteWriteStopSegment80


def byteWriteStopState88 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 7,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 6,
        filterCount := 0,
        phase := 0,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := true,
        busy := true,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := true }
      sr := 165,
      count := 7,
      phase := 4,
      coreCmd := 4,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 88,
    captures := [72],
    captureValues := [true],
    shifts := [],
    shiftedOrigins := [],
    lastCapture := (some 72),
    writes := [79],
    writeLevels := [true],
    arbitration := [] }

theorem byteWriteStopSegment88 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState80 = byteWriteStopState88 := by rfl

theorem byteWriteStopPrefix88 :
    byteObserveRun byteWriteStopScript 88 byteObservationReady = byteWriteStopState88 := by

  calc
    byteObserveRun byteWriteStopScript 88 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 80 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 80 8
    _ = byteWriteStopState88 := by rw [byteWriteStopPrefix80]; exact byteWriteStopSegment88


def byteWriteStopState96 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 3,
        filterScl := 0,
        filterSda := 7,
        sampledScl := false,
        sampledSda := true,
        delayedScl := false,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 6,
        filterCount := 0,
        phase := 8192,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := true }
      sr := 75,
      count := 6,
      phase := 4,
      coreCmd := 4,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 96,
    captures := [72],
    captureValues := [true],
    shifts := [89],
    shiftedOrigins := [(some 72)],
    lastCapture := (some 72),
    writes := [79],
    writeLevels := [true],
    arbitration := [] }

theorem byteWriteStopSegment96 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState88 = byteWriteStopState96 := by rfl

theorem byteWriteStopPrefix96 :
    byteObserveRun byteWriteStopScript 96 byteObservationReady = byteWriteStopState96 := by

  calc
    byteObserveRun byteWriteStopScript 96 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 88 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 88 8
    _ = byteWriteStopState96 := by rw [byteWriteStopPrefix88]; exact byteWriteStopSegment96


def byteWriteStopState104 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 3,
        filterScl := 0,
        filterSda := 7,
        sampledScl := false,
        sampledSda := true,
        delayedScl := false,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 6,
        filterCount := 0,
        phase := 16384,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := false }
      sr := 75,
      count := 6,
      phase := 4,
      coreCmd := 4,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 104,
    captures := [72],
    captureValues := [true],
    shifts := [89],
    shiftedOrigins := [(some 72)],
    lastCapture := (some 72),
    writes := [79],
    writeLevels := [true],
    arbitration := [] }

theorem byteWriteStopSegment104 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState96 = byteWriteStopState104 := by rfl

theorem byteWriteStopPrefix104 :
    byteObserveRun byteWriteStopScript 104 byteObservationReady = byteWriteStopState104 := by

  calc
    byteObserveRun byteWriteStopScript 104 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 96 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 96 8
    _ = byteWriteStopState104 := by rw [byteWriteStopPrefix96]; exact byteWriteStopSegment104


def byteWriteStopState112 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 0,
        filterScl := 0,
        filterSda := 0,
        sampledScl := false,
        sampledSda := false,
        delayedScl := false,
        delayedSda := false,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 6,
        filterCount := 0,
        phase := 32768,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := false }
      sr := 75,
      count := 6,
      phase := 4,
      coreCmd := 4,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 112,
    captures := [72],
    captureValues := [true],
    shifts := [89],
    shiftedOrigins := [(some 72)],
    lastCapture := (some 72),
    writes := [79],
    writeLevels := [true],
    arbitration := [] }

theorem byteWriteStopSegment112 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState104 = byteWriteStopState112 := by rfl

theorem byteWriteStopPrefix112 :
    byteObserveRun byteWriteStopScript 112 byteObservationReady = byteWriteStopState112 := by

  calc
    byteObserveRun byteWriteStopScript 112 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 104 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 104 8
    _ = byteWriteStopState112 := by rw [byteWriteStopPrefix104]; exact byteWriteStopSegment112


def byteWriteStopState120 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 0,
        filterScl := 7,
        filterSda := 0,
        sampledScl := true,
        sampledSda := false,
        delayedScl := true,
        delayedSda := false,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 4,
        filterCount := 0,
        phase := 32768,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := false,
        sclOen := true,
        sdaOen := false }
      sr := 75,
      count := 6,
      phase := 4,
      coreCmd := 4,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 120,
    captures := [72, 118],
    captureValues := [true, false],
    shifts := [89],
    shiftedOrigins := [(some 72)],
    lastCapture := (some 118),
    writes := [79],
    writeLevels := [true],
    arbitration := [] }

theorem byteWriteStopSegment120 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState112 = byteWriteStopState120 := by rfl

theorem byteWriteStopPrefix120 :
    byteObserveRun byteWriteStopScript 120 byteObservationReady = byteWriteStopState120 := by

  calc
    byteObserveRun byteWriteStopScript 120 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 112 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 112 8
    _ = byteWriteStopState120 := by rw [byteWriteStopPrefix112]; exact byteWriteStopSegment120


def byteWriteStopState128 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 0,
        filterScl := 7,
        filterSda := 0,
        sampledScl := true,
        sampledSda := false,
        delayedScl := true,
        delayedSda := false,
        delayedSclOen := true,
        sdaChk := true,
        clkEn := false,
        slaveWait := false,
        count := 4,
        filterCount := 0,
        phase := 65536,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := false,
        sclOen := true,
        sdaOen := false }
      sr := 75,
      count := 6,
      phase := 4,
      coreCmd := 4,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 128,
    captures := [72, 118],
    captureValues := [true, false],
    shifts := [89],
    shiftedOrigins := [(some 72)],
    lastCapture := (some 118),
    writes := [79, 125],
    writeLevels := [true, false],
    arbitration := [] }

theorem byteWriteStopSegment128 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState120 = byteWriteStopState128 := by rfl

theorem byteWriteStopPrefix128 :
    byteObserveRun byteWriteStopScript 128 byteObservationReady = byteWriteStopState128 := by

  calc
    byteObserveRun byteWriteStopScript 128 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 120 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 120 8
    _ = byteWriteStopState128 := by rw [byteWriteStopPrefix120]; exact byteWriteStopSegment128


def byteWriteStopState136 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 0,
        filterScl := 7,
        filterSda := 0,
        sampledScl := true,
        sampledSda := false,
        delayedScl := true,
        delayedSda := false,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 4,
        filterCount := 0,
        phase := 0,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := false,
        sclOen := false,
        sdaOen := false }
      sr := 150,
      count := 5,
      phase := 4,
      coreCmd := 4,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 136,
    captures := [72, 118],
    captureValues := [true, false],
    shifts := [89, 135],
    shiftedOrigins := [(some 72), (some 118)],
    lastCapture := (some 118),
    writes := [79, 125],
    writeLevels := [true, false],
    arbitration := [] }

theorem byteWriteStopSegment136 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState128 = byteWriteStopState136 := by rfl

theorem byteWriteStopPrefix136 :
    byteObserveRun byteWriteStopScript 136 byteObservationReady = byteWriteStopState136 := by

  calc
    byteObserveRun byteWriteStopScript 136 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 128 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 128 8
    _ = byteWriteStopState136 := by rw [byteWriteStopPrefix128]; exact byteWriteStopSegment136


def byteWriteStopState144 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 0,
        filterScl := 0,
        filterSda := 0,
        sampledScl := false,
        sampledSda := false,
        delayedScl := false,
        delayedSda := false,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 4,
        filterCount := 0,
        phase := 8192,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := false,
        sclOen := false,
        sdaOen := false }
      sr := 150,
      count := 5,
      phase := 4,
      coreCmd := 4,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 144,
    captures := [72, 118],
    captureValues := [true, false],
    shifts := [89, 135],
    shiftedOrigins := [(some 72), (some 118)],
    lastCapture := (some 118),
    writes := [79, 125],
    writeLevels := [true, false],
    arbitration := [] }

theorem byteWriteStopSegment144 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState136 = byteWriteStopState144 := by rfl

theorem byteWriteStopPrefix144 :
    byteObserveRun byteWriteStopScript 144 byteObservationReady = byteWriteStopState144 := by

  calc
    byteObserveRun byteWriteStopScript 144 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 136 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 136 8
    _ = byteWriteStopState144 := by rw [byteWriteStopPrefix136]; exact byteWriteStopSegment144


def byteWriteStopState152 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 3,
        filterScl := 0,
        filterSda := 0,
        sampledScl := false,
        sampledSda := false,
        delayedScl := false,
        delayedSda := false,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 4,
        filterCount := 0,
        phase := 16384,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := false,
        sclOen := false,
        sdaOen := true }
      sr := 150,
      count := 5,
      phase := 4,
      coreCmd := 4,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 152,
    captures := [72, 118],
    captureValues := [true, false],
    shifts := [89, 135],
    shiftedOrigins := [(some 72), (some 118)],
    lastCapture := (some 118),
    writes := [79, 125],
    writeLevels := [true, false],
    arbitration := [] }

theorem byteWriteStopSegment152 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState144 = byteWriteStopState152 := by rfl

theorem byteWriteStopPrefix152 :
    byteObserveRun byteWriteStopScript 152 byteObservationReady = byteWriteStopState152 := by

  calc
    byteObserveRun byteWriteStopScript 152 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 144 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 144 8
    _ = byteWriteStopState152 := by rw [byteWriteStopPrefix144]; exact byteWriteStopSegment152


def byteWriteStopState160 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 0,
        filterSda := 7,
        sampledScl := false,
        sampledSda := true,
        delayedScl := false,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := true,
        count := 5,
        filterCount := 0,
        phase := 32768,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := false,
        sclOen := true,
        sdaOen := true }
      sr := 150,
      count := 5,
      phase := 4,
      coreCmd := 4,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 160,
    captures := [72, 118],
    captureValues := [true, false],
    shifts := [89, 135],
    shiftedOrigins := [(some 72), (some 118)],
    lastCapture := (some 118),
    writes := [79, 125],
    writeLevels := [true, false],
    arbitration := [] }

theorem byteWriteStopSegment160 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState152 = byteWriteStopState160 := by rfl

theorem byteWriteStopPrefix160 :
    byteObserveRun byteWriteStopScript 160 byteObservationReady = byteWriteStopState160 := by

  calc
    byteObserveRun byteWriteStopScript 160 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 152 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 152 8
    _ = byteWriteStopState160 := by rw [byteWriteStopPrefix152]; exact byteWriteStopSegment160


def byteWriteStopState168 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 7,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 2,
        filterCount := 0,
        phase := 32768,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := true }
      sr := 150,
      count := 5,
      phase := 4,
      coreCmd := 4,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 168,
    captures := [72, 118, 164],
    captureValues := [true, false, true],
    shifts := [89, 135],
    shiftedOrigins := [(some 72), (some 118)],
    lastCapture := (some 164),
    writes := [79, 125],
    writeLevels := [true, false],
    arbitration := [] }

theorem byteWriteStopSegment168 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState160 = byteWriteStopState168 := by rfl

theorem byteWriteStopPrefix168 :
    byteObserveRun byteWriteStopScript 168 byteObservationReady = byteWriteStopState168 := by

  calc
    byteObserveRun byteWriteStopScript 168 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 160 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 160 8
    _ = byteWriteStopState168 := by rw [byteWriteStopPrefix160]; exact byteWriteStopSegment168


def byteWriteStopState176 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 7,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := true,
        clkEn := false,
        slaveWait := false,
        count := 2,
        filterCount := 0,
        phase := 65536,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := true }
      sr := 150,
      count := 5,
      phase := 4,
      coreCmd := 4,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 176,
    captures := [72, 118, 164],
    captureValues := [true, false, true],
    shifts := [89, 135],
    shiftedOrigins := [(some 72), (some 118)],
    lastCapture := (some 164),
    writes := [79, 125, 171],
    writeLevels := [true, false, true],
    arbitration := [] }

theorem byteWriteStopSegment176 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState168 = byteWriteStopState176 := by rfl

theorem byteWriteStopPrefix176 :
    byteObserveRun byteWriteStopScript 176 byteObservationReady = byteWriteStopState176 := by

  calc
    byteObserveRun byteWriteStopScript 176 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 168 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 168 8
    _ = byteWriteStopState176 := by rw [byteWriteStopPrefix168]; exact byteWriteStopSegment176


def byteWriteStopState184 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 3,
        filterScl := 6,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 2,
        filterCount := 0,
        phase := 0,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := true }
      sr := 45,
      count := 4,
      phase := 4,
      coreCmd := 4,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 184,
    captures := [72, 118, 164],
    captureValues := [true, false, true],
    shifts := [89, 135, 181],
    shiftedOrigins := [(some 72), (some 118), (some 164)],
    lastCapture := (some 164),
    writes := [79, 125, 171],
    writeLevels := [true, false, true],
    arbitration := [] }

theorem byteWriteStopSegment184 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState176 = byteWriteStopState184 := by rfl

theorem byteWriteStopPrefix184 :
    byteObserveRun byteWriteStopScript 184 byteObservationReady = byteWriteStopState184 := by

  calc
    byteObserveRun byteWriteStopScript 184 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 176 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 176 8
    _ = byteWriteStopState184 := by rw [byteWriteStopPrefix176]; exact byteWriteStopSegment184


def byteWriteStopState192 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 3,
        filterScl := 0,
        filterSda := 7,
        sampledScl := false,
        sampledSda := true,
        delayedScl := false,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 2,
        filterCount := 0,
        phase := 8192,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := true }
      sr := 45,
      count := 4,
      phase := 4,
      coreCmd := 4,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 192,
    captures := [72, 118, 164],
    captureValues := [true, false, true],
    shifts := [89, 135, 181],
    shiftedOrigins := [(some 72), (some 118), (some 164)],
    lastCapture := (some 164),
    writes := [79, 125, 171],
    writeLevels := [true, false, true],
    arbitration := [] }

theorem byteWriteStopSegment192 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState184 = byteWriteStopState192 := by rfl

theorem byteWriteStopPrefix192 :
    byteObserveRun byteWriteStopScript 192 byteObservationReady = byteWriteStopState192 := by

  calc
    byteObserveRun byteWriteStopScript 192 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 184 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 184 8
    _ = byteWriteStopState192 := by rw [byteWriteStopPrefix184]; exact byteWriteStopSegment192


def byteWriteStopState200 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 0,
        filterScl := 0,
        filterSda := 6,
        sampledScl := false,
        sampledSda := true,
        delayedScl := false,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 2,
        filterCount := 0,
        phase := 16384,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := false }
      sr := 45,
      count := 4,
      phase := 4,
      coreCmd := 4,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 200,
    captures := [72, 118, 164],
    captureValues := [true, false, true],
    shifts := [89, 135, 181],
    shiftedOrigins := [(some 72), (some 118), (some 164)],
    lastCapture := (some 164),
    writes := [79, 125, 171],
    writeLevels := [true, false, true],
    arbitration := [] }

theorem byteWriteStopSegment200 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState192 = byteWriteStopState200 := by rfl

theorem byteWriteStopPrefix200 :
    byteObserveRun byteWriteStopScript 200 byteObservationReady = byteWriteStopState200 := by

  calc
    byteObserveRun byteWriteStopScript 200 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 192 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 192 8
    _ = byteWriteStopState200 := by rw [byteWriteStopPrefix192]; exact byteWriteStopSegment200


def byteWriteStopState208 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 0,
        filterScl := 1,
        filterSda := 0,
        sampledScl := false,
        sampledSda := false,
        delayedScl := false,
        delayedSda := false,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := true,
        count := 5,
        filterCount := 0,
        phase := 32768,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := false }
      sr := 45,
      count := 4,
      phase := 4,
      coreCmd := 4,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 208,
    captures := [72, 118, 164],
    captureValues := [true, false, true],
    shifts := [89, 135, 181],
    shiftedOrigins := [(some 72), (some 118), (some 164)],
    lastCapture := (some 164),
    writes := [79, 125, 171],
    writeLevels := [true, false, true],
    arbitration := [] }

theorem byteWriteStopSegment208 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState200 = byteWriteStopState208 := by rfl

theorem byteWriteStopPrefix208 :
    byteObserveRun byteWriteStopScript 208 byteObservationReady = byteWriteStopState208 := by

  calc
    byteObserveRun byteWriteStopScript 208 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 200 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 200 8
    _ = byteWriteStopState208 := by rw [byteWriteStopPrefix200]; exact byteWriteStopSegment208


def byteWriteStopState216 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 0,
        filterScl := 7,
        filterSda := 0,
        sampledScl := true,
        sampledSda := false,
        delayedScl := true,
        delayedSda := false,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 0,
        filterCount := 0,
        phase := 32768,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := false,
        sclOen := true,
        sdaOen := false }
      sr := 45,
      count := 4,
      phase := 4,
      coreCmd := 4,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 216,
    captures := [72, 118, 164, 210],
    captureValues := [true, false, true, false],
    shifts := [89, 135, 181],
    shiftedOrigins := [(some 72), (some 118), (some 164)],
    lastCapture := (some 210),
    writes := [79, 125, 171],
    writeLevels := [true, false, true],
    arbitration := [] }

theorem byteWriteStopSegment216 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState208 = byteWriteStopState216 := by rfl

theorem byteWriteStopPrefix216 :
    byteObserveRun byteWriteStopScript 216 byteObservationReady = byteWriteStopState216 := by

  calc
    byteObserveRun byteWriteStopScript 216 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 208 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 208 8
    _ = byteWriteStopState216 := by rw [byteWriteStopPrefix208]; exact byteWriteStopSegment216


def byteWriteStopState224 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 0,
        filterScl := 7,
        filterSda := 0,
        sampledScl := true,
        sampledSda := false,
        delayedScl := true,
        delayedSda := false,
        delayedSclOen := true,
        sdaChk := true,
        clkEn := false,
        slaveWait := false,
        count := 0,
        filterCount := 0,
        phase := 65536,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := false,
        sclOen := true,
        sdaOen := false }
      sr := 45,
      count := 4,
      phase := 4,
      coreCmd := 4,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 224,
    captures := [72, 118, 164, 210],
    captureValues := [true, false, true, false],
    shifts := [89, 135, 181],
    shiftedOrigins := [(some 72), (some 118), (some 164)],
    lastCapture := (some 210),
    writes := [79, 125, 171, 217],
    writeLevels := [true, false, true, false],
    arbitration := [] }

theorem byteWriteStopSegment224 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState216 = byteWriteStopState224 := by rfl

theorem byteWriteStopPrefix224 :
    byteObserveRun byteWriteStopScript 224 byteObservationReady = byteWriteStopState224 := by

  calc
    byteObserveRun byteWriteStopScript 224 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 216 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 216 8
    _ = byteWriteStopState224 := by rw [byteWriteStopPrefix216]; exact byteWriteStopSegment224


def byteWriteStopState232 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 0,
        filterScl := 4,
        filterSda := 0,
        sampledScl := false,
        sampledSda := false,
        delayedScl := true,
        delayedSda := false,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 0,
        filterCount := 0,
        phase := 0,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := false,
        sclOen := false,
        sdaOen := false }
      sr := 90,
      count := 3,
      phase := 4,
      coreCmd := 4,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 232,
    captures := [72, 118, 164, 210],
    captureValues := [true, false, true, false],
    shifts := [89, 135, 181, 227],
    shiftedOrigins := [(some 72), (some 118), (some 164), (some 210)],
    lastCapture := (some 210),
    writes := [79, 125, 171, 217],
    writeLevels := [true, false, true, false],
    arbitration := [] }

theorem byteWriteStopSegment232 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState224 = byteWriteStopState232 := by rfl

theorem byteWriteStopPrefix232 :
    byteObserveRun byteWriteStopScript 232 byteObservationReady = byteWriteStopState232 := by

  calc
    byteObserveRun byteWriteStopScript 232 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 224 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 224 8
    _ = byteWriteStopState232 := by rw [byteWriteStopPrefix224]; exact byteWriteStopSegment232


def byteWriteStopState240 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 0,
        filterScl := 0,
        filterSda := 0,
        sampledScl := false,
        sampledSda := false,
        delayedScl := false,
        delayedSda := false,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 0,
        filterCount := 0,
        phase := 8192,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := false,
        sclOen := false,
        sdaOen := false }
      sr := 90,
      count := 3,
      phase := 4,
      coreCmd := 4,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 240,
    captures := [72, 118, 164, 210],
    captureValues := [true, false, true, false],
    shifts := [89, 135, 181, 227],
    shiftedOrigins := [(some 72), (some 118), (some 164), (some 210)],
    lastCapture := (some 210),
    writes := [79, 125, 171, 217],
    writeLevels := [true, false, true, false],
    arbitration := [] }

theorem byteWriteStopSegment240 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState232 = byteWriteStopState240 := by rfl

theorem byteWriteStopPrefix240 :
    byteObserveRun byteWriteStopScript 240 byteObservationReady = byteWriteStopState240 := by

  calc
    byteObserveRun byteWriteStopScript 240 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 232 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 232 8
    _ = byteWriteStopState240 := by rw [byteWriteStopPrefix232]; exact byteWriteStopSegment240


def byteWriteStopState248 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 0,
        filterScl := 0,
        filterSda := 0,
        sampledScl := false,
        sampledSda := false,
        delayedScl := false,
        delayedSda := false,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 0,
        filterCount := 0,
        phase := 16384,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := false,
        sclOen := false,
        sdaOen := false }
      sr := 90,
      count := 3,
      phase := 4,
      coreCmd := 4,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 248,
    captures := [72, 118, 164, 210],
    captureValues := [true, false, true, false],
    shifts := [89, 135, 181, 227],
    shiftedOrigins := [(some 72), (some 118), (some 164), (some 210)],
    lastCapture := (some 210),
    writes := [79, 125, 171, 217],
    writeLevels := [true, false, true, false],
    arbitration := [] }

theorem byteWriteStopSegment248 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState240 = byteWriteStopState248 := by rfl

theorem byteWriteStopPrefix248 :
    byteObserveRun byteWriteStopScript 248 byteObservationReady = byteWriteStopState248 := by

  calc
    byteObserveRun byteWriteStopScript 248 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 240 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 240 8
    _ = byteWriteStopState248 := by rw [byteWriteStopPrefix240]; exact byteWriteStopSegment248


def byteWriteStopState256 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 0,
        filterScl := 3,
        filterSda := 0,
        sampledScl := true,
        sampledSda := false,
        delayedScl := false,
        delayedSda := false,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := true,
        count := 5,
        filterCount := 0,
        phase := 32768,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := false,
        sclOen := true,
        sdaOen := false }
      sr := 90,
      count := 3,
      phase := 4,
      coreCmd := 4,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 256,
    captures := [72, 118, 164, 210],
    captureValues := [true, false, true, false],
    shifts := [89, 135, 181, 227],
    shiftedOrigins := [(some 72), (some 118), (some 164), (some 210)],
    lastCapture := (some 210),
    writes := [79, 125, 171, 217],
    writeLevels := [true, false, true, false],
    arbitration := [] }

theorem byteWriteStopSegment256 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState248 = byteWriteStopState256 := by rfl

theorem byteWriteStopPrefix256 :
    byteObserveRun byteWriteStopScript 256 byteObservationReady = byteWriteStopState256 := by

  calc
    byteObserveRun byteWriteStopScript 256 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 248 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 248 8
    _ = byteWriteStopState256 := by rw [byteWriteStopPrefix248]; exact byteWriteStopSegment256


def byteWriteStopState264 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 0,
        filterScl := 7,
        filterSda := 0,
        sampledScl := true,
        sampledSda := false,
        delayedScl := true,
        delayedSda := false,
        delayedSclOen := true,
        sdaChk := true,
        clkEn := false,
        slaveWait := false,
        count := 6,
        filterCount := 0,
        phase := 65536,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := false,
        sclOen := true,
        sdaOen := false }
      sr := 90,
      count := 3,
      phase := 4,
      coreCmd := 4,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 264,
    captures := [72, 118, 164, 210, 256],
    captureValues := [true, false, true, false, false],
    shifts := [89, 135, 181, 227],
    shiftedOrigins := [(some 72), (some 118), (some 164), (some 210)],
    lastCapture := (some 256),
    writes := [79, 125, 171, 217, 263],
    writeLevels := [true, false, true, false, false],
    arbitration := [] }

theorem byteWriteStopSegment264 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState256 = byteWriteStopState264 := by rfl

theorem byteWriteStopPrefix264 :
    byteObserveRun byteWriteStopScript 264 byteObservationReady = byteWriteStopState264 := by

  calc
    byteObserveRun byteWriteStopScript 264 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 256 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 256 8
    _ = byteWriteStopState264 := by rw [byteWriteStopPrefix256]; exact byteWriteStopSegment264


def byteWriteStopState272 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 0,
        filterScl := 7,
        filterSda := 0,
        sampledScl := true,
        sampledSda := false,
        delayedScl := true,
        delayedSda := false,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 6,
        filterCount := 0,
        phase := 0,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := true,
        busy := true,
        al := false,
        dout := false,
        sclOen := false,
        sdaOen := false }
      sr := 90,
      count := 3,
      phase := 4,
      coreCmd := 4,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 272,
    captures := [72, 118, 164, 210, 256],
    captureValues := [true, false, true, false, false],
    shifts := [89, 135, 181, 227],
    shiftedOrigins := [(some 72), (some 118), (some 164), (some 210)],
    lastCapture := (some 256),
    writes := [79, 125, 171, 217, 263],
    writeLevels := [true, false, true, false, false],
    arbitration := [] }

theorem byteWriteStopSegment272 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState264 = byteWriteStopState272 := by rfl

theorem byteWriteStopPrefix272 :
    byteObserveRun byteWriteStopScript 272 byteObservationReady = byteWriteStopState272 := by

  calc
    byteObserveRun byteWriteStopScript 272 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 264 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 264 8
    _ = byteWriteStopState272 := by rw [byteWriteStopPrefix264]; exact byteWriteStopSegment272


def byteWriteStopState280 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 0,
        filterScl := 0,
        filterSda := 0,
        sampledScl := false,
        sampledSda := false,
        delayedScl := false,
        delayedSda := false,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 6,
        filterCount := 0,
        phase := 8192,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := false,
        sclOen := false,
        sdaOen := false }
      sr := 180,
      count := 2,
      phase := 4,
      coreCmd := 4,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 280,
    captures := [72, 118, 164, 210, 256],
    captureValues := [true, false, true, false, false],
    shifts := [89, 135, 181, 227, 273],
    shiftedOrigins := [(some 72), (some 118), (some 164), (some 210), (some 256)],
    lastCapture := (some 256),
    writes := [79, 125, 171, 217, 263],
    writeLevels := [true, false, true, false, false],
    arbitration := [] }

theorem byteWriteStopSegment280 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState272 = byteWriteStopState280 := by rfl

theorem byteWriteStopPrefix280 :
    byteObserveRun byteWriteStopScript 280 byteObservationReady = byteWriteStopState280 := by

  calc
    byteObserveRun byteWriteStopScript 280 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 272 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 272 8
    _ = byteWriteStopState280 := by rw [byteWriteStopPrefix272]; exact byteWriteStopSegment280


def byteWriteStopState288 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 0,
        filterScl := 0,
        filterSda := 0,
        sampledScl := false,
        sampledSda := false,
        delayedScl := false,
        delayedSda := false,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 6,
        filterCount := 0,
        phase := 16384,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := false,
        sclOen := false,
        sdaOen := true }
      sr := 180,
      count := 2,
      phase := 4,
      coreCmd := 4,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 288,
    captures := [72, 118, 164, 210, 256],
    captureValues := [true, false, true, false, false],
    shifts := [89, 135, 181, 227, 273],
    shiftedOrigins := [(some 72), (some 118), (some 164), (some 210), (some 256)],
    lastCapture := (some 256),
    writes := [79, 125, 171, 217, 263],
    writeLevels := [true, false, true, false, false],
    arbitration := [] }

theorem byteWriteStopSegment288 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState280 = byteWriteStopState288 := by rfl

theorem byteWriteStopPrefix288 :
    byteObserveRun byteWriteStopScript 288 byteObservationReady = byteWriteStopState288 := by

  calc
    byteObserveRun byteWriteStopScript 288 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 280 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 280 8
    _ = byteWriteStopState288 := by rw [byteWriteStopPrefix280]; exact byteWriteStopSegment288


def byteWriteStopState296 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 3,
        filterScl := 0,
        filterSda := 7,
        sampledScl := false,
        sampledSda := true,
        delayedScl := false,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 6,
        filterCount := 0,
        phase := 32768,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := false,
        sclOen := true,
        sdaOen := true }
      sr := 180,
      count := 2,
      phase := 4,
      coreCmd := 4,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 296,
    captures := [72, 118, 164, 210, 256],
    captureValues := [true, false, true, false, false],
    shifts := [89, 135, 181, 227, 273],
    shiftedOrigins := [(some 72), (some 118), (some 164), (some 210), (some 256)],
    lastCapture := (some 256),
    writes := [79, 125, 171, 217, 263],
    writeLevels := [true, false, true, false, false],
    arbitration := [] }

theorem byteWriteStopSegment296 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState288 = byteWriteStopState296 := by rfl

theorem byteWriteStopPrefix296 :
    byteObserveRun byteWriteStopScript 296 byteObservationReady = byteWriteStopState296 := by

  calc
    byteObserveRun byteWriteStopScript 296 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 288 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 288 8
    _ = byteWriteStopState296 := by rw [byteWriteStopPrefix288]; exact byteWriteStopSegment296


def byteWriteStopState304 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 7,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 4,
        filterCount := 0,
        phase := 32768,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := true }
      sr := 180,
      count := 2,
      phase := 4,
      coreCmd := 4,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 304,
    captures := [72, 118, 164, 210, 256, 302],
    captureValues := [true, false, true, false, false, true],
    shifts := [89, 135, 181, 227, 273],
    shiftedOrigins := [(some 72), (some 118), (some 164), (some 210), (some 256)],
    lastCapture := (some 302),
    writes := [79, 125, 171, 217, 263],
    writeLevels := [true, false, true, false, false],
    arbitration := [] }

theorem byteWriteStopSegment304 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState296 = byteWriteStopState304 := by rfl

theorem byteWriteStopPrefix304 :
    byteObserveRun byteWriteStopScript 304 byteObservationReady = byteWriteStopState304 := by

  calc
    byteObserveRun byteWriteStopScript 304 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 296 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 296 8
    _ = byteWriteStopState304 := by rw [byteWriteStopPrefix296]; exact byteWriteStopSegment304


def byteWriteStopState312 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 7,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := true,
        clkEn := false,
        slaveWait := false,
        count := 4,
        filterCount := 0,
        phase := 65536,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := true }
      sr := 180,
      count := 2,
      phase := 4,
      coreCmd := 4,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 312,
    captures := [72, 118, 164, 210, 256, 302],
    captureValues := [true, false, true, false, false, true],
    shifts := [89, 135, 181, 227, 273],
    shiftedOrigins := [(some 72), (some 118), (some 164), (some 210), (some 256)],
    lastCapture := (some 302),
    writes := [79, 125, 171, 217, 263, 309],
    writeLevels := [true, false, true, false, false, true],
    arbitration := [] }

theorem byteWriteStopSegment312 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState304 = byteWriteStopState312 := by rfl

theorem byteWriteStopPrefix312 :
    byteObserveRun byteWriteStopScript 312 byteObservationReady = byteWriteStopState312 := by

  calc
    byteObserveRun byteWriteStopScript 312 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 304 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 304 8
    _ = byteWriteStopState312 := by rw [byteWriteStopPrefix304]; exact byteWriteStopSegment312


def byteWriteStopState320 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 3,
        filterScl := 7,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 4,
        filterCount := 0,
        phase := 0,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := true }
      sr := 105,
      count := 1,
      phase := 4,
      coreCmd := 4,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 320,
    captures := [72, 118, 164, 210, 256, 302],
    captureValues := [true, false, true, false, false, true],
    shifts := [89, 135, 181, 227, 273, 319],
    shiftedOrigins := [(some 72), (some 118), (some 164), (some 210), (some 256), (some 302)],
    lastCapture := (some 302),
    writes := [79, 125, 171, 217, 263, 309],
    writeLevels := [true, false, true, false, false, true],
    arbitration := [] }

theorem byteWriteStopSegment320 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState312 = byteWriteStopState320 := by rfl

theorem byteWriteStopPrefix320 :
    byteObserveRun byteWriteStopScript 320 byteObservationReady = byteWriteStopState320 := by

  calc
    byteObserveRun byteWriteStopScript 320 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 312 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 312 8
    _ = byteWriteStopState320 := by rw [byteWriteStopPrefix312]; exact byteWriteStopSegment320


def byteWriteStopState328 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 3,
        filterScl := 0,
        filterSda := 7,
        sampledScl := false,
        sampledSda := true,
        delayedScl := false,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 4,
        filterCount := 0,
        phase := 8192,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := true }
      sr := 105,
      count := 1,
      phase := 4,
      coreCmd := 4,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 328,
    captures := [72, 118, 164, 210, 256, 302],
    captureValues := [true, false, true, false, false, true],
    shifts := [89, 135, 181, 227, 273, 319],
    shiftedOrigins := [(some 72), (some 118), (some 164), (some 210), (some 256), (some 302)],
    lastCapture := (some 302),
    writes := [79, 125, 171, 217, 263, 309],
    writeLevels := [true, false, true, false, false, true],
    arbitration := [] }

theorem byteWriteStopSegment328 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState320 = byteWriteStopState328 := by rfl

theorem byteWriteStopPrefix328 :
    byteObserveRun byteWriteStopScript 328 byteObservationReady = byteWriteStopState328 := by

  calc
    byteObserveRun byteWriteStopScript 328 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 320 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 320 8
    _ = byteWriteStopState328 := by rw [byteWriteStopPrefix320]; exact byteWriteStopSegment328


def byteWriteStopState336 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 0,
        filterScl := 0,
        filterSda := 7,
        sampledScl := false,
        sampledSda := true,
        delayedScl := false,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 4,
        filterCount := 0,
        phase := 16384,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := false }
      sr := 105,
      count := 1,
      phase := 4,
      coreCmd := 4,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 336,
    captures := [72, 118, 164, 210, 256, 302],
    captureValues := [true, false, true, false, false, true],
    shifts := [89, 135, 181, 227, 273, 319],
    shiftedOrigins := [(some 72), (some 118), (some 164), (some 210), (some 256), (some 302)],
    lastCapture := (some 302),
    writes := [79, 125, 171, 217, 263, 309],
    writeLevels := [true, false, true, false, false, true],
    arbitration := [] }

theorem byteWriteStopSegment336 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState328 = byteWriteStopState336 := by rfl

theorem byteWriteStopPrefix336 :
    byteObserveRun byteWriteStopScript 336 byteObservationReady = byteWriteStopState336 := by

  calc
    byteObserveRun byteWriteStopScript 336 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 328 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 328 8
    _ = byteWriteStopState336 := by rw [byteWriteStopPrefix328]; exact byteWriteStopSegment336


def byteWriteStopState344 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 0,
        filterScl := 0,
        filterSda := 0,
        sampledScl := false,
        sampledSda := false,
        delayedScl := false,
        delayedSda := false,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := true,
        count := 5,
        filterCount := 0,
        phase := 32768,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := false }
      sr := 105,
      count := 1,
      phase := 4,
      coreCmd := 4,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 344,
    captures := [72, 118, 164, 210, 256, 302],
    captureValues := [true, false, true, false, false, true],
    shifts := [89, 135, 181, 227, 273, 319],
    shiftedOrigins := [(some 72), (some 118), (some 164), (some 210), (some 256), (some 302)],
    lastCapture := (some 302),
    writes := [79, 125, 171, 217, 263, 309],
    writeLevels := [true, false, true, false, false, true],
    arbitration := [] }

theorem byteWriteStopSegment344 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState336 = byteWriteStopState344 := by rfl

theorem byteWriteStopPrefix344 :
    byteObserveRun byteWriteStopScript 344 byteObservationReady = byteWriteStopState344 := by

  calc
    byteObserveRun byteWriteStopScript 344 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 336 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 336 8
    _ = byteWriteStopState344 := by rw [byteWriteStopPrefix336]; exact byteWriteStopSegment344


def byteWriteStopState352 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 0,
        filterScl := 7,
        filterSda := 0,
        sampledScl := true,
        sampledSda := false,
        delayedScl := true,
        delayedSda := false,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 2,
        filterCount := 0,
        phase := 32768,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := false,
        sclOen := true,
        sdaOen := false }
      sr := 105,
      count := 1,
      phase := 4,
      coreCmd := 4,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 352,
    captures := [72, 118, 164, 210, 256, 302, 348],
    captureValues := [true, false, true, false, false, true, false],
    shifts := [89, 135, 181, 227, 273, 319],
    shiftedOrigins := [(some 72), (some 118), (some 164), (some 210), (some 256), (some 302)],
    lastCapture := (some 348),
    writes := [79, 125, 171, 217, 263, 309],
    writeLevels := [true, false, true, false, false, true],
    arbitration := [] }

theorem byteWriteStopSegment352 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState344 = byteWriteStopState352 := by rfl

theorem byteWriteStopPrefix352 :
    byteObserveRun byteWriteStopScript 352 byteObservationReady = byteWriteStopState352 := by

  calc
    byteObserveRun byteWriteStopScript 352 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 344 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 344 8
    _ = byteWriteStopState352 := by rw [byteWriteStopPrefix344]; exact byteWriteStopSegment352


def byteWriteStopState360 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 0,
        filterScl := 7,
        filterSda := 0,
        sampledScl := true,
        sampledSda := false,
        delayedScl := true,
        delayedSda := false,
        delayedSclOen := true,
        sdaChk := true,
        clkEn := false,
        slaveWait := false,
        count := 2,
        filterCount := 0,
        phase := 65536,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := false,
        sclOen := true,
        sdaOen := false }
      sr := 105,
      count := 1,
      phase := 4,
      coreCmd := 4,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 360,
    captures := [72, 118, 164, 210, 256, 302, 348],
    captureValues := [true, false, true, false, false, true, false],
    shifts := [89, 135, 181, 227, 273, 319],
    shiftedOrigins := [(some 72), (some 118), (some 164), (some 210), (some 256), (some 302)],
    lastCapture := (some 348),
    writes := [79, 125, 171, 217, 263, 309, 355],
    writeLevels := [true, false, true, false, false, true, false],
    arbitration := [] }

theorem byteWriteStopSegment360 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState352 = byteWriteStopState360 := by rfl

theorem byteWriteStopPrefix360 :
    byteObserveRun byteWriteStopScript 360 byteObservationReady = byteWriteStopState360 := by

  calc
    byteObserveRun byteWriteStopScript 360 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 352 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 352 8
    _ = byteWriteStopState360 := by rw [byteWriteStopPrefix352]; exact byteWriteStopSegment360


def byteWriteStopState368 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 0,
        filterScl := 6,
        filterSda := 0,
        sampledScl := true,
        sampledSda := false,
        delayedScl := true,
        delayedSda := false,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 2,
        filterCount := 0,
        phase := 0,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := false,
        sclOen := false,
        sdaOen := false }
      sr := 210,
      count := 0,
      phase := 4,
      coreCmd := 4,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 368,
    captures := [72, 118, 164, 210, 256, 302, 348],
    captureValues := [true, false, true, false, false, true, false],
    shifts := [89, 135, 181, 227, 273, 319, 365],
    shiftedOrigins := [(some 72), (some 118), (some 164), (some 210), (some 256), (some 302), (some 348)],
    lastCapture := (some 348),
    writes := [79, 125, 171, 217, 263, 309, 355],
    writeLevels := [true, false, true, false, false, true, false],
    arbitration := [] }

theorem byteWriteStopSegment368 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState360 = byteWriteStopState368 := by rfl

theorem byteWriteStopPrefix368 :
    byteObserveRun byteWriteStopScript 368 byteObservationReady = byteWriteStopState368 := by

  calc
    byteObserveRun byteWriteStopScript 368 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 360 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 360 8
    _ = byteWriteStopState368 := by rw [byteWriteStopPrefix360]; exact byteWriteStopSegment368


def byteWriteStopState376 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 0,
        filterScl := 0,
        filterSda := 0,
        sampledScl := false,
        sampledSda := false,
        delayedScl := false,
        delayedSda := false,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 2,
        filterCount := 0,
        phase := 8192,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := false,
        sclOen := false,
        sdaOen := false }
      sr := 210,
      count := 0,
      phase := 4,
      coreCmd := 4,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 376,
    captures := [72, 118, 164, 210, 256, 302, 348],
    captureValues := [true, false, true, false, false, true, false],
    shifts := [89, 135, 181, 227, 273, 319, 365],
    shiftedOrigins := [(some 72), (some 118), (some 164), (some 210), (some 256), (some 302), (some 348)],
    lastCapture := (some 348),
    writes := [79, 125, 171, 217, 263, 309, 355],
    writeLevels := [true, false, true, false, false, true, false],
    arbitration := [] }

theorem byteWriteStopSegment376 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState368 = byteWriteStopState376 := by rfl

theorem byteWriteStopPrefix376 :
    byteObserveRun byteWriteStopScript 376 byteObservationReady = byteWriteStopState376 := by

  calc
    byteObserveRun byteWriteStopScript 376 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 368 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 368 8
    _ = byteWriteStopState376 := by rw [byteWriteStopPrefix368]; exact byteWriteStopSegment376


def byteWriteStopState384 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 3,
        filterScl := 0,
        filterSda := 1,
        sampledScl := false,
        sampledSda := false,
        delayedScl := false,
        delayedSda := false,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 2,
        filterCount := 0,
        phase := 16384,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := false,
        sclOen := false,
        sdaOen := true }
      sr := 210,
      count := 0,
      phase := 4,
      coreCmd := 4,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 384,
    captures := [72, 118, 164, 210, 256, 302, 348],
    captureValues := [true, false, true, false, false, true, false],
    shifts := [89, 135, 181, 227, 273, 319, 365],
    shiftedOrigins := [(some 72), (some 118), (some 164), (some 210), (some 256), (some 302), (some 348)],
    lastCapture := (some 348),
    writes := [79, 125, 171, 217, 263, 309, 355],
    writeLevels := [true, false, true, false, false, true, false],
    arbitration := [] }

theorem byteWriteStopSegment384 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState376 = byteWriteStopState384 := by rfl

theorem byteWriteStopPrefix384 :
    byteObserveRun byteWriteStopScript 384 byteObservationReady = byteWriteStopState384 := by

  calc
    byteObserveRun byteWriteStopScript 384 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 376 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 376 8
    _ = byteWriteStopState384 := by rw [byteWriteStopPrefix376]; exact byteWriteStopSegment384


def byteWriteStopState392 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 1,
        filterSda := 7,
        sampledScl := false,
        sampledSda := true,
        delayedScl := false,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := true,
        count := 5,
        filterCount := 0,
        phase := 32768,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := false,
        sclOen := true,
        sdaOen := true }
      sr := 210,
      count := 0,
      phase := 4,
      coreCmd := 4,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 392,
    captures := [72, 118, 164, 210, 256, 302, 348],
    captureValues := [true, false, true, false, false, true, false],
    shifts := [89, 135, 181, 227, 273, 319, 365],
    shiftedOrigins := [(some 72), (some 118), (some 164), (some 210), (some 256), (some 302), (some 348)],
    lastCapture := (some 348),
    writes := [79, 125, 171, 217, 263, 309, 355],
    writeLevels := [true, false, true, false, false, true, false],
    arbitration := [] }

theorem byteWriteStopSegment392 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState384 = byteWriteStopState392 := by rfl

theorem byteWriteStopPrefix392 :
    byteObserveRun byteWriteStopScript 392 byteObservationReady = byteWriteStopState392 := by

  calc
    byteObserveRun byteWriteStopScript 392 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 384 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 384 8
    _ = byteWriteStopState392 := by rw [byteWriteStopPrefix384]; exact byteWriteStopSegment392


def byteWriteStopState400 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 7,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 0,
        filterCount := 0,
        phase := 32768,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := true }
      sr := 210,
      count := 0,
      phase := 4,
      coreCmd := 4,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 400,
    captures := [72, 118, 164, 210, 256, 302, 348, 394],
    captureValues := [true, false, true, false, false, true, false, true],
    shifts := [89, 135, 181, 227, 273, 319, 365],
    shiftedOrigins := [(some 72), (some 118), (some 164), (some 210), (some 256), (some 302), (some 348)],
    lastCapture := (some 394),
    writes := [79, 125, 171, 217, 263, 309, 355],
    writeLevels := [true, false, true, false, false, true, false],
    arbitration := [] }

theorem byteWriteStopSegment400 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState392 = byteWriteStopState400 := by rfl

theorem byteWriteStopPrefix400 :
    byteObserveRun byteWriteStopScript 400 byteObservationReady = byteWriteStopState400 := by

  calc
    byteObserveRun byteWriteStopScript 400 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 392 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 392 8
    _ = byteWriteStopState400 := by rw [byteWriteStopPrefix392]; exact byteWriteStopSegment400


def byteWriteStopState408 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 7,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := true,
        clkEn := false,
        slaveWait := false,
        count := 0,
        filterCount := 0,
        phase := 65536,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := true }
      sr := 210,
      count := 0,
      phase := 4,
      coreCmd := 4,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 408,
    captures := [72, 118, 164, 210, 256, 302, 348, 394],
    captureValues := [true, false, true, false, false, true, false, true],
    shifts := [89, 135, 181, 227, 273, 319, 365],
    shiftedOrigins := [(some 72), (some 118), (some 164), (some 210), (some 256), (some 302), (some 348)],
    lastCapture := (some 394),
    writes := [79, 125, 171, 217, 263, 309, 355, 401],
    writeLevels := [true, false, true, false, false, true, false, true],
    arbitration := [] }

theorem byteWriteStopSegment408 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState400 = byteWriteStopState408 := by rfl

theorem byteWriteStopPrefix408 :
    byteObserveRun byteWriteStopScript 408 byteObservationReady = byteWriteStopState408 := by

  calc
    byteObserveRun byteWriteStopScript 408 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 400 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 400 8
    _ = byteWriteStopState408 := by rw [byteWriteStopPrefix400]; exact byteWriteStopSegment408


def byteWriteStopState416 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 3,
        filterScl := 4,
        filterSda := 7,
        sampledScl := false,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 0,
        filterCount := 0,
        phase := 0,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := true }
      sr := 210,
      count := 0,
      phase := 8,
      coreCmd := 8,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 416,
    captures := [72, 118, 164, 210, 256, 302, 348, 394],
    captureValues := [true, false, true, false, false, true, false, true],
    shifts := [89, 135, 181, 227, 273, 319, 365],
    shiftedOrigins := [(some 72), (some 118), (some 164), (some 210), (some 256), (some 302), (some 348)],
    lastCapture := (some 394),
    writes := [79, 125, 171, 217, 263, 309, 355, 401],
    writeLevels := [true, false, true, false, false, true, false, true],
    arbitration := [] }

theorem byteWriteStopSegment416 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState408 = byteWriteStopState416 := by rfl

theorem byteWriteStopPrefix416 :
    byteObserveRun byteWriteStopScript 416 byteObservationReady = byteWriteStopState416 := by

  calc
    byteObserveRun byteWriteStopScript 416 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 408 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 408 8
    _ = byteWriteStopState416 := by rw [byteWriteStopPrefix408]; exact byteWriteStopSegment416


def byteWriteStopState424 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 3,
        filterScl := 0,
        filterSda := 7,
        sampledScl := false,
        sampledSda := true,
        delayedScl := false,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 0,
        filterCount := 0,
        phase := 512,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := true }
      sr := 210,
      count := 0,
      phase := 8,
      coreCmd := 8,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 424,
    captures := [72, 118, 164, 210, 256, 302, 348, 394],
    captureValues := [true, false, true, false, false, true, false, true],
    shifts := [89, 135, 181, 227, 273, 319, 365],
    shiftedOrigins := [(some 72), (some 118), (some 164), (some 210), (some 256), (some 302), (some 348)],
    lastCapture := (some 394),
    writes := [79, 125, 171, 217, 263, 309, 355, 401],
    writeLevels := [true, false, true, false, false, true, false, true],
    arbitration := [] }

theorem byteWriteStopSegment424 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState416 = byteWriteStopState424 := by rfl

theorem byteWriteStopPrefix424 :
    byteObserveRun byteWriteStopScript 424 byteObservationReady = byteWriteStopState424 := by

  calc
    byteObserveRun byteWriteStopScript 424 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 416 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 416 8
    _ = byteWriteStopState424 := by rw [byteWriteStopPrefix416]; exact byteWriteStopSegment424


def byteWriteStopState432 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 3,
        filterScl := 0,
        filterSda := 7,
        sampledScl := false,
        sampledSda := true,
        delayedScl := false,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 0,
        filterCount := 0,
        phase := 1024,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := true }
      sr := 210,
      count := 0,
      phase := 8,
      coreCmd := 8,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 432,
    captures := [72, 118, 164, 210, 256, 302, 348, 394],
    captureValues := [true, false, true, false, false, true, false, true],
    shifts := [89, 135, 181, 227, 273, 319, 365],
    shiftedOrigins := [(some 72), (some 118), (some 164), (some 210), (some 256), (some 302), (some 348)],
    lastCapture := (some 394),
    writes := [79, 125, 171, 217, 263, 309, 355, 401],
    writeLevels := [true, false, true, false, false, true, false, true],
    arbitration := [] }

theorem byteWriteStopSegment432 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState424 = byteWriteStopState432 := by rfl

theorem byteWriteStopPrefix432 :
    byteObserveRun byteWriteStopScript 432 byteObservationReady = byteWriteStopState432 := by

  calc
    byteObserveRun byteWriteStopScript 432 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 424 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 424 8
    _ = byteWriteStopState432 := by rw [byteWriteStopPrefix424]; exact byteWriteStopSegment432


def byteWriteStopState440 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 3,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := false,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := true,
        count := 5,
        filterCount := 0,
        phase := 2048,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := true }
      sr := 210,
      count := 0,
      phase := 8,
      coreCmd := 8,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 440,
    captures := [72, 118, 164, 210, 256, 302, 348, 394],
    captureValues := [true, false, true, false, false, true, false, true],
    shifts := [89, 135, 181, 227, 273, 319, 365],
    shiftedOrigins := [(some 72), (some 118), (some 164), (some 210), (some 256), (some 302), (some 348)],
    lastCapture := (some 394),
    writes := [79, 125, 171, 217, 263, 309, 355, 401],
    writeLevels := [true, false, true, false, false, true, false, true],
    arbitration := [] }

theorem byteWriteStopSegment440 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState432 = byteWriteStopState440 := by rfl

theorem byteWriteStopPrefix440 :
    byteObserveRun byteWriteStopScript 440 byteObservationReady = byteWriteStopState440 := by

  calc
    byteObserveRun byteWriteStopScript 440 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 432 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 432 8
    _ = byteWriteStopState440 := by rw [byteWriteStopPrefix432]; exact byteWriteStopSegment440


def byteWriteStopState448 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 7,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 6,
        filterCount := 0,
        phase := 4096,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := false,
        busy := true,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := true }
      sr := 210,
      count := 0,
      phase := 8,
      coreCmd := 8,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 448,
    captures := [72, 118, 164, 210, 256, 302, 348, 394, 440],
    captureValues := [true, false, true, false, false, true, false, true, true],
    shifts := [89, 135, 181, 227, 273, 319, 365],
    shiftedOrigins := [(some 72), (some 118), (some 164), (some 210), (some 256), (some 302), (some 348)],
    lastCapture := (some 440),
    writes := [79, 125, 171, 217, 263, 309, 355, 401],
    writeLevels := [true, false, true, false, false, true, false, true],
    arbitration := [] }

theorem byteWriteStopSegment448 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState440 = byteWriteStopState448 := by rfl

theorem byteWriteStopPrefix448 :
    byteObserveRun byteWriteStopScript 448 byteObservationReady = byteWriteStopState448 := by

  calc
    byteObserveRun byteWriteStopScript 448 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 440 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 440 8
    _ = byteWriteStopState448 := by rw [byteWriteStopPrefix440]; exact byteWriteStopSegment448


def byteWriteStopState456 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 7,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 6,
        filterCount := 0,
        phase := 0,
        startSeen := false,
        stopSeen := false,
        cmdStop := false,
        cmdAck := true,
        busy := true,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := true }
      sr := 210,
      count := 0,
      phase := 8,
      coreCmd := 8,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 456,
    captures := [72, 118, 164, 210, 256, 302, 348, 394, 440],
    captureValues := [true, false, true, false, false, true, false, true, true],
    shifts := [89, 135, 181, 227, 273, 319, 365],
    shiftedOrigins := [(some 72), (some 118), (some 164), (some 210), (some 256), (some 302), (some 348)],
    lastCapture := (some 440),
    writes := [79, 125, 171, 217, 263, 309, 355, 401],
    writeLevels := [true, false, true, false, false, true, false, true],
    arbitration := [] }

theorem byteWriteStopSegment456 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState448 = byteWriteStopState456 := by rfl

theorem byteWriteStopPrefix456 :
    byteObserveRun byteWriteStopScript 456 byteObservationReady = byteWriteStopState456 := by

  calc
    byteObserveRun byteWriteStopScript 456 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 448 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 448 8
    _ = byteWriteStopState456 := by rw [byteWriteStopPrefix448]; exact byteWriteStopSegment456


def byteWriteStopState464 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 3,
        filterScl := 0,
        filterSda := 7,
        sampledScl := false,
        sampledSda := true,
        delayedScl := false,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 6,
        filterCount := 0,
        phase := 32,
        startSeen := false,
        stopSeen := false,
        cmdStop := true,
        cmdAck := false,
        busy := true,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := true }
      sr := 210,
      count := 0,
      phase := 16,
      coreCmd := 2,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := true },
    tick := 464,
    captures := [72, 118, 164, 210, 256, 302, 348, 394, 440],
    captureValues := [true, false, true, false, false, true, false, true, true],
    shifts := [89, 135, 181, 227, 273, 319, 365],
    shiftedOrigins := [(some 72), (some 118), (some 164), (some 210), (some 256), (some 302), (some 348)],
    lastCapture := (some 440),
    writes := [79, 125, 171, 217, 263, 309, 355, 401],
    writeLevels := [true, false, true, false, false, true, false, true],
    arbitration := [] }

theorem byteWriteStopSegment464 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState456 = byteWriteStopState464 := by rfl

theorem byteWriteStopPrefix464 :
    byteObserveRun byteWriteStopScript 464 byteObservationReady = byteWriteStopState464 := by

  calc
    byteObserveRun byteWriteStopScript 464 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 456 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 456 8
    _ = byteWriteStopState464 := by rw [byteWriteStopPrefix456]; exact byteWriteStopSegment464


def byteWriteStopState472 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 3,
        filterScl := 0,
        filterSda := 7,
        sampledScl := false,
        sampledSda := true,
        delayedScl := false,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 6,
        filterCount := 0,
        phase := 64,
        startSeen := false,
        stopSeen := false,
        cmdStop := true,
        cmdAck := false,
        busy := true,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := false }
      sr := 210,
      count := 0,
      phase := 16,
      coreCmd := 2,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := true },
    tick := 472,
    captures := [72, 118, 164, 210, 256, 302, 348, 394, 440],
    captureValues := [true, false, true, false, false, true, false, true, true],
    shifts := [89, 135, 181, 227, 273, 319, 365],
    shiftedOrigins := [(some 72), (some 118), (some 164), (some 210), (some 256), (some 302), (some 348)],
    lastCapture := (some 440),
    writes := [79, 125, 171, 217, 263, 309, 355, 401],
    writeLevels := [true, false, true, false, false, true, false, true],
    arbitration := [] }

theorem byteWriteStopSegment472 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState464 = byteWriteStopState472 := by rfl

theorem byteWriteStopPrefix472 :
    byteObserveRun byteWriteStopScript 472 byteObservationReady = byteWriteStopState472 := by

  calc
    byteObserveRun byteWriteStopScript 472 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 464 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 464 8
    _ = byteWriteStopState472 := by rw [byteWriteStopPrefix464]; exact byteWriteStopSegment472


def byteWriteStopState480 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 0,
        filterScl := 0,
        filterSda := 0,
        sampledScl := false,
        sampledSda := false,
        delayedScl := false,
        delayedSda := false,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 6,
        filterCount := 0,
        phase := 128,
        startSeen := false,
        stopSeen := false,
        cmdStop := true,
        cmdAck := false,
        busy := true,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := false }
      sr := 210,
      count := 0,
      phase := 16,
      coreCmd := 2,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := true },
    tick := 480,
    captures := [72, 118, 164, 210, 256, 302, 348, 394, 440],
    captureValues := [true, false, true, false, false, true, false, true, true],
    shifts := [89, 135, 181, 227, 273, 319, 365],
    shiftedOrigins := [(some 72), (some 118), (some 164), (some 210), (some 256), (some 302), (some 348)],
    lastCapture := (some 440),
    writes := [79, 125, 171, 217, 263, 309, 355, 401],
    writeLevels := [true, false, true, false, false, true, false, true],
    arbitration := [] }

theorem byteWriteStopSegment480 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState472 = byteWriteStopState480 := by rfl

theorem byteWriteStopPrefix480 :
    byteObserveRun byteWriteStopScript 480 byteObservationReady = byteWriteStopState480 := by

  calc
    byteObserveRun byteWriteStopScript 480 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 472 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 472 8
    _ = byteWriteStopState480 := by rw [byteWriteStopPrefix472]; exact byteWriteStopSegment480


def byteWriteStopState488 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 0,
        filterScl := 7,
        filterSda := 0,
        sampledScl := true,
        sampledSda := false,
        delayedScl := true,
        delayedSda := false,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 4,
        filterCount := 0,
        phase := 128,
        startSeen := false,
        stopSeen := false,
        cmdStop := true,
        cmdAck := false,
        busy := true,
        al := false,
        dout := false,
        sclOen := true,
        sdaOen := false }
      sr := 210,
      count := 0,
      phase := 16,
      coreCmd := 2,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := true },
    tick := 488,
    captures := [72, 118, 164, 210, 256, 302, 348, 394, 440, 486],
    captureValues := [true, false, true, false, false, true, false, true, true, false],
    shifts := [89, 135, 181, 227, 273, 319, 365],
    shiftedOrigins := [(some 72), (some 118), (some 164), (some 210), (some 256), (some 302), (some 348)],
    lastCapture := (some 486),
    writes := [79, 125, 171, 217, 263, 309, 355, 401],
    writeLevels := [true, false, true, false, false, true, false, true],
    arbitration := [] }

theorem byteWriteStopSegment488 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState480 = byteWriteStopState488 := by rfl

theorem byteWriteStopPrefix488 :
    byteObserveRun byteWriteStopScript 488 byteObservationReady = byteWriteStopState488 := by

  calc
    byteObserveRun byteWriteStopScript 488 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 480 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 480 8
    _ = byteWriteStopState488 := by rw [byteWriteStopPrefix480]; exact byteWriteStopSegment488


def byteWriteStopState496 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 0,
        filterScl := 7,
        filterSda := 0,
        sampledScl := true,
        sampledSda := false,
        delayedScl := true,
        delayedSda := false,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 4,
        filterCount := 0,
        phase := 256,
        startSeen := false,
        stopSeen := false,
        cmdStop := true,
        cmdAck := false,
        busy := true,
        al := false,
        dout := false,
        sclOen := true,
        sdaOen := false }
      sr := 210,
      count := 0,
      phase := 16,
      coreCmd := 2,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := true },
    tick := 496,
    captures := [72, 118, 164, 210, 256, 302, 348, 394, 440, 486],
    captureValues := [true, false, true, false, false, true, false, true, true, false],
    shifts := [89, 135, 181, 227, 273, 319, 365],
    shiftedOrigins := [(some 72), (some 118), (some 164), (some 210), (some 256), (some 302), (some 348)],
    lastCapture := (some 486),
    writes := [79, 125, 171, 217, 263, 309, 355, 401],
    writeLevels := [true, false, true, false, false, true, false, true],
    arbitration := [] }

theorem byteWriteStopSegment496 :
    byteObserveRun byteWriteStopScript 8 byteWriteStopState488 = byteWriteStopState496 := by rfl

theorem byteWriteStopPrefix496 :
    byteObserveRun byteWriteStopScript 496 byteObservationReady = byteWriteStopState496 := by

  calc
    byteObserveRun byteWriteStopScript 496 byteObservationReady =
        byteObserveRun byteWriteStopScript 8
          (byteObserveRun byteWriteStopScript 488 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 488 8
    _ = byteWriteStopState496 := by rw [byteWriteStopPrefix488]; exact byteWriteStopSegment496


def byteWriteStopState503 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 1,
        filterScl := 7,
        filterSda := 0,
        sampledScl := true,
        sampledSda := false,
        delayedScl := true,
        delayedSda := false,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 5,
        filterCount := 1,
        phase := 0,
        startSeen := false,
        stopSeen := false,
        cmdStop := true,
        cmdAck := false,
        busy := true,
        al := false,
        dout := false,
        sclOen := true,
        sdaOen := true }
      sr := 210,
      count := 0,
      phase := 0,
      coreCmd := 0,
      coreTxd := true,
      shift := false,
      ld := false,
      cmdAck := true,
      ackOut := true },
    tick := 503,
    captures := [72, 118, 164, 210, 256, 302, 348, 394, 440, 486],
    captureValues := [true, false, true, false, false, true, false, true, true, false],
    shifts := [89, 135, 181, 227, 273, 319, 365],
    shiftedOrigins := [(some 72), (some 118), (some 164), (some 210), (some 256), (some 302), (some 348)],
    lastCapture := (some 486),
    writes := [79, 125, 171, 217, 263, 309, 355, 401],
    writeLevels := [true, false, true, false, false, true, false, true],
    arbitration := [] }

theorem byteWriteStopSegment503 :
    byteObserveRun byteWriteStopScript 7 byteWriteStopState496 = byteWriteStopState503 := by rfl

theorem byteWriteStopPrefix503 :
    byteObserveRun byteWriteStopScript 503 byteObservationReady = byteWriteStopState503 := by

  calc
    byteObserveRun byteWriteStopScript 503 byteObservationReady =
        byteObserveRun byteWriteStopScript 7
          (byteObserveRun byteWriteStopScript 496 byteObservationReady) :=
      byteObserveRun_add byteWriteStopScript byteObservationReady 496 7
    _ = byteWriteStopState503 := by rw [byteWriteStopPrefix496]; exact byteWriteStopSegment503

theorem byteWriteStopPhysicalState :
    byteClosedRun byteWriteStopScript 503 byteClosedReady = byteWriteStopState503.state := by
  simpa only [byteObservationReady] using
    (byteObserveRun_state byteWriteStopScript byteObservationReady 503).symm.trans
      (congrArg ByteBusObservation.state byteWriteStopPrefix503)


def byteStopState8 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 3,
        filterScl := 7,
        filterSda := 7,
        sampledScl := true,
        sampledSda := true,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 0,
        filterCount := 0,
        phase := 32,
        startSeen := false,
        stopSeen := false,
        cmdStop := true,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := true }
      sr := 0,
      count := 7,
      phase := 16,
      coreCmd := 2,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 8,
    captures := [],
    captureValues := [],
    shifts := [],
    shiftedOrigins := [],
    lastCapture := none,
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteStopSegment8 :
    byteObserveRun byteStopScript 8 byteObservationReady = byteStopState8 := by rfl

theorem byteStopPrefix8 :
    byteObserveRun byteStopScript 8 byteObservationReady = byteStopState8 := by

  exact byteStopSegment8


def byteStopState16 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 0,
        captureSda := 0,
        filterScl := 4,
        filterSda := 4,
        sampledScl := false,
        sampledSda := false,
        delayedScl := true,
        delayedSda := true,
        delayedSclOen := false,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 0,
        filterCount := 0,
        phase := 64,
        startSeen := false,
        stopSeen := false,
        cmdStop := true,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := false,
        sdaOen := false }
      sr := 0,
      count := 7,
      phase := 16,
      coreCmd := 2,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 16,
    captures := [],
    captureValues := [],
    shifts := [],
    shiftedOrigins := [],
    lastCapture := none,
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteStopSegment16 :
    byteObserveRun byteStopScript 8 byteStopState8 = byteStopState16 := by rfl

theorem byteStopPrefix16 :
    byteObserveRun byteStopScript 16 byteObservationReady = byteStopState16 := by

  calc
    byteObserveRun byteStopScript 16 byteObservationReady =
        byteObserveRun byteStopScript 8
          (byteObserveRun byteStopScript 8 byteObservationReady) :=
      byteObserveRun_add byteStopScript byteObservationReady 8 8
    _ = byteStopState16 := by rw [byteStopPrefix8]; exact byteStopSegment16


def byteStopState24 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 0,
        filterScl := 3,
        filterSda := 0,
        sampledScl := true,
        sampledSda := false,
        delayedScl := false,
        delayedSda := false,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := true,
        count := 5,
        filterCount := 0,
        phase := 128,
        startSeen := false,
        stopSeen := false,
        cmdStop := true,
        cmdAck := false,
        busy := false,
        al := false,
        dout := true,
        sclOen := true,
        sdaOen := false }
      sr := 0,
      count := 7,
      phase := 16,
      coreCmd := 2,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 24,
    captures := [],
    captureValues := [],
    shifts := [],
    shiftedOrigins := [],
    lastCapture := none,
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteStopSegment24 :
    byteObserveRun byteStopScript 8 byteStopState16 = byteStopState24 := by rfl

theorem byteStopPrefix24 :
    byteObserveRun byteStopScript 24 byteObservationReady = byteStopState24 := by

  calc
    byteObserveRun byteStopScript 24 byteObservationReady =
        byteObserveRun byteStopScript 8
          (byteObserveRun byteStopScript 16 byteObservationReady) :=
      byteObserveRun_add byteStopScript byteObservationReady 16 8
    _ = byteStopState24 := by rw [byteStopPrefix16]; exact byteStopSegment24


def byteStopState32 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 0,
        filterScl := 7,
        filterSda := 0,
        sampledScl := true,
        sampledSda := false,
        delayedScl := true,
        delayedSda := false,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 6,
        filterCount := 0,
        phase := 256,
        startSeen := false,
        stopSeen := false,
        cmdStop := true,
        cmdAck := false,
        busy := false,
        al := false,
        dout := false,
        sclOen := true,
        sdaOen := false }
      sr := 0,
      count := 7,
      phase := 16,
      coreCmd := 2,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 32,
    captures := [24],
    captureValues := [false],
    shifts := [],
    shiftedOrigins := [],
    lastCapture := (some 24),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteStopSegment32 :
    byteObserveRun byteStopScript 8 byteStopState24 = byteStopState32 := by rfl

theorem byteStopPrefix32 :
    byteObserveRun byteStopScript 32 byteObservationReady = byteStopState32 := by

  calc
    byteObserveRun byteStopScript 32 byteObservationReady =
        byteObserveRun byteStopScript 8
          (byteObserveRun byteStopScript 24 byteObservationReady) :=
      byteObserveRun_add byteStopScript byteObservationReady 24 8
    _ = byteStopState32 := by rw [byteStopPrefix24]; exact byteStopSegment32


def byteStopState40 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 0,
        filterScl := 7,
        filterSda := 0,
        sampledScl := true,
        sampledSda := false,
        delayedScl := true,
        delayedSda := false,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 6,
        filterCount := 0,
        phase := 0,
        startSeen := false,
        stopSeen := false,
        cmdStop := true,
        cmdAck := true,
        busy := false,
        al := false,
        dout := false,
        sclOen := true,
        sdaOen := true }
      sr := 0,
      count := 7,
      phase := 16,
      coreCmd := 2,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := false,
      ackOut := false },
    tick := 40,
    captures := [24],
    captureValues := [false],
    shifts := [],
    shiftedOrigins := [],
    lastCapture := (some 24),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteStopSegment40 :
    byteObserveRun byteStopScript 8 byteStopState32 = byteStopState40 := by rfl

theorem byteStopPrefix40 :
    byteObserveRun byteStopScript 40 byteObservationReady = byteStopState40 := by

  calc
    byteObserveRun byteStopScript 40 byteObservationReady =
        byteObserveRun byteStopScript 8
          (byteObserveRun byteStopScript 32 byteObservationReady) :=
      byteObserveRun_add byteStopScript byteObservationReady 32 8
    _ = byteStopState40 := by rw [byteStopPrefix32]; exact byteStopSegment40


def byteStopState41 : ByteBusObservation :=
  { state :=
    { bit := {
        captureScl := 3,
        captureSda := 1,
        filterScl := 7,
        filterSda := 0,
        sampledScl := true,
        sampledSda := false,
        delayedScl := true,
        delayedSda := false,
        delayedSclOen := true,
        sdaChk := false,
        clkEn := false,
        slaveWait := false,
        count := 5,
        filterCount := 1,
        phase := 0,
        startSeen := false,
        stopSeen := false,
        cmdStop := true,
        cmdAck := false,
        busy := false,
        al := false,
        dout := false,
        sclOen := true,
        sdaOen := true }
      sr := 0,
      count := 7,
      phase := 0,
      coreCmd := 0,
      coreTxd := false,
      shift := false,
      ld := false,
      cmdAck := true,
      ackOut := false },
    tick := 41,
    captures := [24],
    captureValues := [false],
    shifts := [],
    shiftedOrigins := [],
    lastCapture := (some 24),
    writes := [],
    writeLevels := [],
    arbitration := [] }

theorem byteStopSegment41 :
    byteObserveRun byteStopScript 1 byteStopState40 = byteStopState41 := by rfl

theorem byteStopPrefix41 :
    byteObserveRun byteStopScript 41 byteObservationReady = byteStopState41 := by

  calc
    byteObserveRun byteStopScript 41 byteObservationReady =
        byteObserveRun byteStopScript 1
          (byteObserveRun byteStopScript 40 byteObservationReady) :=
      byteObserveRun_add byteStopScript byteObservationReady 40 1
    _ = byteStopState41 := by rw [byteStopPrefix40]; exact byteStopSegment41

theorem byteStopPhysicalState :
    byteClosedRun byteStopScript 41 byteClosedReady = byteStopState41.state := by
  simpa only [byteObservationReady] using
    (byteObserveRun_state byteStopScript byteObservationReady 41).symm.trans
      (congrArg ByteBusObservation.state byteStopPrefix41)

/-- Input-side completion and RX delivery through the actual composed byte/bit
model. Neither an internal acknowledge nor output equality is assumed. -/
theorem byte_closed_read_delivery :
    (byteClosedRun byteReadScript 409 byteClosedReady).cmdAck = true ∧
    (byteClosedRun byteReadScript 409 byteClosedReady).phase = 0 ∧
    (byteClosedRun byteReadScript 409 byteClosedReady).sr = 255 ∧
    (byteClosedRun byteReadScript 409 byteClosedReady).ackOut = true ∧
    (byteClosedRun byteReadScript 409 byteClosedReady).bit.al = false := by
  rw [byteReadPhysicalState]
  decide

/-- Eight distinct actual filtered-edge identities, in source execution order,
reach the byte shift register. Repeated payloads cannot hide an event swap. -/
theorem byte_closed_read_event_identity :
    (byteObserveRun byteReadScript 409 byteObservationReady).shifts =
      [41, 87, 133, 179, 225, 271, 317, 363] ∧
    (byteObserveRun byteReadScript 409 byteObservationReady).shiftedOrigins =
      [some 24, some 70, some 116, some 162, some 208, some 254, some 300, some 346] ∧
    (byteObserveRun byteReadScript 409 byteObservationReady).arbitration = [] := by
  rw [byteReadPrefix409]
  decide

/-- START, a nontrivial transmitted byte, a released-slave NACK, and STOP all
complete internally. NACK is preserved as true; no peer success is invented. -/
theorem byte_closed_write_stop_delivery :
    (byteClosedRun byteWriteStopScript 503 byteClosedReady).cmdAck = true ∧
    (byteClosedRun byteWriteStopScript 503 byteClosedReady).phase = 0 ∧
    (byteClosedRun byteWriteStopScript 503 byteClosedReady).sr = 210 ∧
    (byteClosedRun byteWriteStopScript 503 byteClosedReady).ackOut = true ∧
    (byteClosedRun byteWriteStopScript 503 byteClosedReady).bit.sclOen = true ∧
    (byteClosedRun byteWriteStopScript 503 byteClosedReady).bit.sdaOen = true := by
  rw [byteWriteStopPhysicalState]
  decide

/-- Actual high-phase open-drain pin levels transmit 0xa5 MSB first; timestamps
are retained separately from payloads. -/
theorem byte_closed_write_pin_order :
    (byteObserveRun byteWriteStopScript 503 byteObservationReady).writes =
      [79, 125, 171, 217, 263, 309, 355, 401] ∧
    (byteObserveRun byteWriteStopScript 503 byteObservationReady).writeLevels =
      [true, false, true, false, false, true, false, true] ∧
    (byteObserveRun byteWriteStopScript 503 byteObservationReady).arbitration = [] := by
  rw [byteWriteStopPrefix503]
  decide

theorem byte_closed_stop_delivery :
    (byteClosedRun byteStopScript 41 byteClosedReady).cmdAck = true ∧
    (byteClosedRun byteStopScript 41 byteClosedReady).phase = 0 ∧
    (byteClosedRun byteStopScript 41 byteClosedReady).bit.sclOen = true ∧
    (byteClosedRun byteStopScript 41 byteClosedReady).bit.sdaOen = true ∧
    (byteObserveRun byteStopScript 41 byteObservationReady).shifts = [] := by
  rw [byteStopPhysicalState, byteStopPrefix41]
  decide

end Casper.Blocks.I2cInterface
