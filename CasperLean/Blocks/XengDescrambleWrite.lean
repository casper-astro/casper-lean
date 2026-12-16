import CasperLean.Blocks.XengDescrambleConfig

namespace CasperLean.Blocks.XengDescramble

/-- The unsigned, synchronous, count-limited primitive. Reset and terminal
rollover both load the configured start value; enable gates rollover. -/
def limitedCounter (width start terminal : Nat) (reset enable : Bool) (value : Nat) : Nat :=
  if reset then start else if enable then
    if value = terminal then start else (value + 1) % 2 ^ width
  else value

structure Input (α : Type) where
  acc : α
  valid : Bool
  sync : Bool
  window : Bool

structure WriteState (α : Type) where
  previousWindow : Bool
  windowCounter : Nat
  syncDelay : Bool
  dataDelay1 : α
  dataDelay2 : α
  validDelay1 : Bool
  validDelay2 : Bool
  resetDelay : Bool
  element : Nat
  tap : Nat
  line : Nat
  geDelay : Bool
  zeroDelay : Bool
  pivotDelay : Bool
  pivotPrevious : Bool
  front : Nat
  back : Nat

def writeInit (c : Config) (zero : α) : WriteState α :=
  ⟨false,0,false,zero,zero,false,false,false,0,0,0,false,false,false,false,0,pivot c⟩

def extensionActive (c : Config) (s : WriteState α) : Bool :=
  (s.windowCounter : Int) ≤ (pulseLength c : Int) - 2
def extendedWindow (c : Config) (s : WriteState α) (i : Input α) : Bool :=
  i.window || s.previousWindow || extensionActive c s
def resetInput (s : WriteState α) (i : Input α) : Bool :=
  s.syncDelay || (i.window && !s.previousWindow)
def lastTap (c : Config) (s : WriteState α) : Bool := s.tap == taps c - 1
def lastTriangle (s : WriteState α) : Bool := !s.geDelay
def blank (s : WriteState α) : Bool := s.zeroDelay && lastTriangle s
def writeEnable (s : WriteState α) : Bool := s.validDelay2 && !blank s
def writeAddress (s : WriteState α) : Nat := if lastTriangle s then s.back else s.front
def startRead (s : WriteState α) : Bool := s.pivotDelay && !s.pivotPrevious

def extenderNext (c : Config) (s : WriteState α) (i : Input α) : Nat :=
  if s.previousWindow && !i.window then 0
  else if extensionActive c s then (s.windowCounter + 1) % 2 ^ extenderWidth c
  else s.windowCounter

/-- Executable lowering of the control primitives in system_478. Payload
conjugation and casting are composed by the top-level circuit. -/
def writeStep (c : Config) (s : WriteState α) (i : Input α) : WriteState α where
  previousWindow := i.window
  windowCounter := extenderNext c s i
  syncDelay := i.sync
  dataDelay1 := i.acc
  dataDelay2 := s.dataDelay1
  validDelay1 := i.valid && extendedWindow c s i
  validDelay2 := s.validDelay1
  resetDelay := resetInput s i
  element := limitedCounter (validWidth c) 0 (validCount c - 1)
    (resetInput s i) s.validDelay1 s.element
  tap := limitedCounter (tapWidth c) 0 (taps c - 1)
    (resetInput s i) (lastTap c s || s.validDelay1) s.tap
  line := limitedCounter (antWidth c) 0 (c.antennas - 1)
    (resetInput s i) (lastTap c s && s.validDelay1) s.line
  geDelay := decide ((s.tap : Int) ≥ ((taps c : Int) - 1 - (s.line : Int)))
  zeroDelay := s.tap == 0
  pivotDelay := s.element == triggerPosition c
  pivotPrevious := s.pivotDelay
  front := limitedCounter (addressWidth c) 0 (pivot c - 1)
    s.resetDelay (s.validDelay2 && !lastTriangle s) s.front
  back := limitedCounter (addressWidth c) (pivot c) (elements c - 1)
    s.resetDelay (s.validDelay2 && lastTriangle s && !blank s) s.back

def writeRun (c : Config) (zero : α) (i : Nat → Input α) : Nat → WriteState α
  | 0 => writeInit c zero
  | t+1 => writeStep c (writeRun c zero i t) (i t)

/-- Independent register equations, written without the executable step,
its gate helpers, or its counter primitive. This includes every live state
component. Debug scopes, gateways, and the unused pos_cnt delay have no fanout
to the interface. -/
structure WriteClockLaws (c : Config) (s q : WriteState α) (i : Input α) : Prop where
  window : q.previousWindow = i.window
  extender : q.windowCounter =
    if s.previousWindow && !i.window then 0
    else if (s.windowCounter : Int) ≤ (pulseLength c : Int) - 2
      then (s.windowCounter + 1) % 2 ^ extenderWidth c else s.windowCounter
  sync : q.syncDelay = i.sync
  data1 : q.dataDelay1 = i.acc
  data2 : q.dataDelay2 = s.dataDelay1
  valid1 : q.validDelay1 = (i.valid &&
    (i.window || s.previousWindow || decide ((s.windowCounter : Int) ≤ (pulseLength c : Int) - 2)))
  valid2 : q.validDelay2 = s.validDelay1
  reset : q.resetDelay = (s.syncDelay || (i.window && !s.previousWindow))
  element : q.element =
    if s.syncDelay || (i.window && !s.previousWindow) then 0
    else if s.validDelay1 then
      if s.element = validCount c - 1 then 0 else (s.element + 1) % 2 ^ validWidth c
    else s.element
  tap : q.tap =
    if s.syncDelay || (i.window && !s.previousWindow) then 0
    else if (s.tap == taps c - 1) || s.validDelay1 then
      if s.tap = taps c - 1 then 0 else (s.tap + 1) % 2 ^ tapWidth c
    else s.tap
  line : q.line =
    if s.syncDelay || (i.window && !s.previousWindow) then 0
    else if (s.tap == taps c - 1) && s.validDelay1 then
      if s.line = c.antennas - 1 then 0 else (s.line + 1) % 2 ^ antWidth c
    else s.line
  triangle : q.geDelay = decide ((s.tap : Int) ≥ (taps c : Int) - 1 - (s.line : Int))
  zero : q.zeroDelay = (s.tap == 0)
  pivotValue : q.pivotDelay = (s.element == triggerPosition c)
  pivotPrevious : q.pivotPrevious = s.pivotDelay
  front : q.front =
    if s.resetDelay then 0 else if s.validDelay2 && s.geDelay then
      if s.front = pivot c - 1 then 0 else (s.front + 1) % 2 ^ addressWidth c
    else s.front
  back : q.back =
    if s.resetDelay then pivot c else if s.validDelay2 && !s.geDelay && !(s.zeroDelay && !s.geDelay) then
      if s.back = elements c - 1 then pivot c else (s.back + 1) % 2 ^ addressWidth c
    else s.back

theorem write_step_laws (c : Config) (s : WriteState α) (i : Input α) :
    WriteClockLaws c s (writeStep c s i) i := by
  constructor <;> simp [writeStep, extenderNext, extensionActive, extendedWindow,
    resetInput, limitedCounter, lastTap, lastTriangle, blank]

theorem write_execution_contract (c : Config) (zero : α) (i : Nat → Input α) (t : Nat) :
    WriteClockLaws c (writeRun c zero i t) (writeRun c zero i (t+1)) (i t) :=
  write_step_laws c _ _

/-- The declarative register equations determine every next-state component. -/
theorem write_clock_laws_unique (c : Config) (s q r : WriteState α) (i : Input α)
    (hq : WriteClockLaws c s q i) (hr : WriteClockLaws c s r i) : q = r := by
  cases q
  cases r
  cases hq
  cases hr
  simp_all

/-- Initial values and the independent clock equations determine the entire
unbounded control history, with no hypothesis about desired outputs. -/
theorem write_trace_unique (c : Config) (zero : α) (i : Nat → Input α)
    (trace : Nat → WriteState α)
    (h0 : trace 0 = writeInit c zero)
    (hs : ∀ t, WriteClockLaws c (trace t) (trace (t+1)) (i t)) :
    trace = writeRun c zero i := by
  funext t
  induction t with
  | zero => exact h0
  | succ t ih =>
    apply write_clock_laws_unique c (writeRun c zero i t) _ _ (i t)
    · simpa only [ih] using hs t
    · exact write_execution_contract c zero i t

theorem write_two_cycle_payload (c : Config) (zero : α) (i : Nat → Input α) (t : Nat) :
    (writeRun c zero i (t+2)).dataDelay2 = (i t).acc := by
  simp [writeRun, writeStep]

theorem write_two_cycle_valid (c : Config) (zero : α) (i : Nat → Input α) (t : Nat) :
    (writeRun c zero i (t+2)).validDelay2 =
    ((i t).valid && extendedWindow c (writeRun c zero i t) (i t)) := by
  simp [writeRun, writeStep]

theorem counter_reset_priority (w a b n : Nat) (en : Bool) :
    limitedCounter w a b true en n = a := by simp [limitedCounter]
theorem counter_disabled (w a b n : Nat) :
    limitedCounter w a b false false n = n := by simp [limitedCounter]
theorem counter_rollover (w a b : Nat) :
    limitedCounter w a b false true b = a := by simp [limitedCounter]

theorem reset_all_input_counters (c : Config) (s : WriteState α) (i : Input α)
    (h : resetInput s i = true) :
    (writeStep c s i).element = 0 ∧ (writeStep c s i).tap = 0 ∧
    (writeStep c s i).line = 0 := by simp [writeStep, h, limitedCounter]

/-- A stall at the terminal tap does not stall this controller. This source
behavior rules out the commonly assumed accepted-event-only tap schedule. -/
theorem stalled_terminal_tap (c : Config) (s : WriteState α) (i : Input α)
    (hr : resetInput s i = false) (hv : s.validDelay1 = false)
    (ht : s.tap = taps c - 1) :
    (writeStep c s i).tap = 0 ∧ (writeStep c s i).line = s.line ∧
    (writeStep c s i).element = s.element := by
  simp [writeStep, limitedCounter, lastTap, hr, hv, ht]

theorem blanking_not_input_drop (s : WriteState α) :
    writeEnable s = true ↔ s.validDelay2 = true ∧
      (s.zeroDelay = false ∨ s.geDelay = true) := by
  cases hv : s.validDelay2 <;> cases hz : s.zeroDelay <;> cases hg : s.geDelay <;>
    simp [writeEnable, blank, lastTriangle, hv, hz, hg]

theorem extender_startup_active (c : Config) (zero : α) (i : Input α)
    (h : 2 ≤ pulseLength c) : extendedWindow c (writeInit c zero) i = true := by
  have h' : (2 : Int) ≤ (pulseLength c : Int) := by omega
  simp [extendedWindow, writeInit, extensionActive, h']

theorem falling_edge_resets_extender (c : Config) (s : WriteState α) (i : Input α)
    (hp : s.previousWindow = true) (hw : i.window = false) :
    (writeStep c s i).windowCounter = 0 := by simp [writeStep, extenderNext, hp, hw]

theorem rising_window_resets_input (s : WriteState α) (i : Input α)
    (hp : s.previousWindow = false) (hw : i.window = true) :
    resetInput s i = true := by simp [resetInput, hp, hw]

theorem write_start_pulse (s : WriteState α) : startRead s = true ↔
    s.pivotDelay = true ∧ s.pivotPrevious = false := by
  cases hp : s.pivotDelay <;> cases hq : s.pivotPrevious <;> simp [startRead, hp, hq]

/-- Number of writes in one *unstalled* combinational tap/line traversal.
The odd-antenna counterexample is mathematical, not a simulation oracle. -/
def traversalWrites (c : Config) : Nat :=
  ((List.range c.antennas).flatMap fun (line : Nat) =>
    (List.range (taps c)).filter fun (tap : Nat) =>
      !(tap == 0 && decide ((tap : Int) < (taps c : Int) - 1 - (line : Int)))).length

theorem odd_triangle_obstruction :
    Resolved ⟨7,4,128,8⟩ ∧ traversalWrites ⟨7,4,128,8⟩ = 25 ∧
    elements ⟨7,4,128,8⟩ = 28 := by decide
theorem default_triangle_count : traversalWrites defaultConfig = elements defaultConfig := by decide

end CasperLean.Blocks.XengDescramble
