import Init

/-! Clocked primitive semantics for the exact four-antenna subsystem.
All state updates are synchronous. Reset has priority over increment/enable.
The unsigned-input full-precision subtraction is interpreted in Int, as in the
source. Because tap is a natural number, the comparison happens to agree with
Nat's truncated subtraction; negative_threshold_preserved records one instance.
Delay startup is explicitly zero. -/
namespace Casper.Blocks.XengDescramble4Ant

def countStep (modulus : Nat) (reset enable : Bool) (value : Nat) : Nat :=
  if reset then 0 else if enable then (value + 1) % modulus else value

def counter (modulus : Nat) (reset enable : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => countStep modulus (reset t) (enable t) (counter modulus reset enable t)

/-- Independent, unbounded number of serviced events since the last reset. -/
def sinceReset (reset enable : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => if reset t then 0 else sinceReset reset enable t + if enable t then 1 else 0

theorem counter_history (modulus : Nat) (positive : 0 < modulus)
    (reset enable : Nat → Bool) (t : Nat) :
    counter modulus reset enable t = sinceReset reset enable t % modulus := by
  have _ := positive
  induction t with
  | zero => simp [counter, sinceReset]
  | succ t ih =>
    simp only [counter, sinceReset, countStep]
    cases hr : reset t <;> cases he : enable t <;>
      simp [ih, Nat.add_mod]

theorem counter_bound (modulus : Nat) (positive : 0 < modulus)
    (reset enable : Nat → Bool) (t : Nat) : counter modulus reset enable t < modulus := by
  rw [counter_history modulus positive]
  exact Nat.mod_lt _ positive

structure ReadConfig where
  delay : Nat
  cutoff : Nat
  timerModulus : Nat
  addressModulus : Nat
  deriving DecidableEq, Repr

structure ReadState where
  timer : Nat := 0
  address : Nat := 0
  stopped : Bool := false
  deriving DecidableEq, Repr

def readTick (c : ReadConfig) (s : ReadState) : Bool := decide (c.delay ≤ s.timer)
def readFire (c : ReadConfig) (s : ReadState) : Bool := readTick c s && !s.stopped

def readStep (c : ReadConfig) (start : Bool) (s : ReadState) : ReadState :=
  { timer := countStep c.timerModulus (start || readTick c s) true s.timer
    address := countStep c.addressModulus start (readFire c s) s.address
    stopped := if start then false else s.stopped || decide (c.cutoff ≤ s.address) }

def readState (c : ReadConfig) (start : Nat → Bool) : Nat → ReadState
  | 0 => {}
  | t + 1 => readStep c (start t) (readState c start t)

def readEnable (c : ReadConfig) (start : Nat → Bool) (t : Nat) : Bool :=
  readFire c (readState c start t)

theorem read_reset_priority (c : ReadConfig) (s : ReadState) :
    readStep c true s = ({} : ReadState) := by
  simp [readStep, countStep]

theorem start_does_not_suppress_fire (c : ReadConfig) (s : ReadState)
    (tick : c.delay ≤ s.timer) (active : s.stopped = false) : readFire c s = true := by
  simp [readFire, readTick, tick, active]

theorem read_initial (c : ReadConfig) (start : Nat → Bool) :
    readState c start 0 = ({} : ReadState) ∧
    readEnable c start 0 = decide (c.delay = 0) := by
  simp [readState, readEnable, readFire, readTick]

/-- Arbitrary restart histories count actual read events, even on a reset clock. -/
theorem read_address_history (c : ReadConfig) (positive : 0 < c.addressModulus)
    (start : Nat → Bool) (t : Nat) :
    (readState c start t).address =
      sinceReset start (readEnable c start) t % c.addressModulus := by
  have h : ∀ n, (readState c start n).address = counter c.addressModulus start (readEnable c start) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [readState, readStep, counter, readEnable]; rw [← ih]
  rw [h, counter_history _ positive]

structure WriteInput where
  valid : Bool
  sync : Bool
  window : Bool
  deriving DecidableEq, Repr

structure WriteState where
  previousWindow : Bool := false
  windowCounter : Nat := 0
  syncDelay : Bool := false
  validDelay : Bool := false
  validDelay2 : Bool := false
  resetDelay : Bool := false
  geDelay : Bool := false
  zeroDelay : Bool := false
  nineDelay : Bool := false
  ninePrevious : Bool := false
  tap : Nat := 0
  line : Nat := 0
  element : Nat := 0
  regular : Nat := 0
  deriving DecidableEq, Repr

structure WriteConfig where
  pulseLength : Nat
  windowModulus : Nat
  deriving DecidableEq, Repr

def withinWindow (c : WriteConfig) (s : WriteState) : Bool :=
  decide (s.windowCounter ≤ c.pulseLength - 2)

def extendedWindow (c : WriteConfig) (i : WriteInput) (s : WriteState) : Bool :=
  i.window || s.previousWindow || withinWindow c s

def inputReset (i : WriteInput) (s : WriteState) : Bool :=
  s.syncDelay || (i.window && !s.previousWindow)

def lastTriangle (s : WriteState) : Bool := !s.geDelay
def blankWrite (s : WriteState) : Bool := s.zeroDelay && lastTriangle s
def writeEnable (s : WriteState) : Bool := s.validDelay2 && !blankWrite s
def writeAddress (s : WriteState) : Nat := if lastTriangle s then 9 else s.regular
def startRead (s : WriteState) : Bool := s.nineDelay && !s.ninePrevious

def writeStep (c : WriteConfig) (i : WriteInput) (s : WriteState) : WriteState :=
  { previousWindow := i.window
    windowCounter := countStep c.windowModulus (!i.window && s.previousWindow) (withinWindow c s) s.windowCounter
    syncDelay := i.sync
    validDelay := i.valid && extendedWindow c i s
    validDelay2 := s.validDelay
    resetDelay := inputReset i s
    geDelay := decide ((2 : Int) - (s.line : Int) ≤ (s.tap : Int))
    zeroDelay := decide (s.tap = 0)
    nineDelay := decide (s.element = 9)
    ninePrevious := s.nineDelay
    tap := countStep 3 (inputReset i s) (s.validDelay || decide (s.tap = 2)) s.tap
    line := countStep 4 (inputReset i s) (s.validDelay && decide (s.tap = 2)) s.line
    element := countStep 12 (inputReset i s) s.validDelay s.element
    regular := countStep 9 s.resetDelay (s.validDelay2 && !lastTriangle s) s.regular }

def writeState (c : WriteConfig) (input : Nat → WriteInput) : Nat → WriteState
  | 0 => {}
  | t + 1 => writeStep c (input t) (writeState c input t)

theorem write_initial_window (c : WriteConfig) :
    extendedWindow c ⟨false, false, false⟩ ({} : WriteState) = true := by
  simp [extendedWindow, withinWindow]

theorem forced_tap_wrap (c : WriteConfig) :
    (writeStep c ⟨false, false, false⟩ { tap := 2 }).tap = 0 ∧
    (writeStep c ⟨false, false, false⟩ { tap := 2 }).line = 0 := by
  simp [writeStep, inputReset, countStep]

theorem negative_threshold_preserved :
    decide ((2 : Int) - (3 : Int) ≤ (0 : Int)) = true ∧
    decide ((2 : Nat) - (3 : Nat) ≤ (0 : Nat)) = true := by decide

/-- A reset clears counter state but does not combinationally inhibit a pending write. -/
theorem pending_write_on_sync :
    writeEnable { validDelay2 := true, geDelay := true } = true := by decide

def syncStep (sync start old : Bool) : Bool :=
  if start then false else if sync then true else old

theorem sync_priority (old : Bool) : syncStep true true old = false := by
  simp [syncStep]

end Casper.Blocks.XengDescramble4Ant
