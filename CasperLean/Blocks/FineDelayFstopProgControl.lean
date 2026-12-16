import Std.Tactic

/-!
The resolved clocked control circuit of `casper_library_delays/finedelay_fstop_prog`.
All counters use the repository primitive convention: expose the old state, then
apply reset, enable, load, and increment in that order.  Fixed-point rate inputs
are decoded integer numerators with a fixed binary point.  The phase-load port
has binary point zero, as required by `Prim.stepState` for a counter load.

The independent contract below uses most-recent-event histories for registers,
channel/frame positions, and the pulse extender.  Only the genuine feedback
loops (the rate divider and fringe accumulator) need recursive scalar histories.
It does not call `step`, `run`, or any of the circuit's register/counter helpers.
-/

namespace Casper.Blocks.FineDelayFstopProg.Control

structure Config where
  channelBits : Nat
  frameBits : Nat
  cycleBits : Nat
  thetaBits : Nat
  stride : Nat
  laneStart : Nat
  terminal : Nat
  rateBinPt : Int := 0
  deriving DecidableEq, Repr

structure Input where
  sync : Bool
  enThetaFs : Bool
  thetaFract : Int
  thetaFs : Int
  fftFs : Int
  deriving DecidableEq, Repr

structure State where
  fractReg : Int
  rateReg : Int
  channel : Nat
  frame : Nat
  cycle : Nat
  fringe : Nat
  pulseCount : Nat
  prevThetaEn : Bool
  prevRateEq : Bool
  syncDelay : Bool
  loadDelay : Bool
  deriving DecidableEq, Repr

def modulus (bits : Nat) : Nat := 2 ^ bits

def word (bits : Nat) (value : Int) : Nat :=
  (value % (modulus bits : Int)).toNat

/-- The source fixes the pulse extender to `2^27` and therefore 28 counter bits. -/
def pulseSpan : Nat := 134217728

theorem pulseSpan_source : pulseSpan = 2 ^ 27 := by decide

def reg (old value : Int) (enable : Bool) : Int :=
  if enable then value else old

/-- The enabled, resettable, loadable unsigned up-counter primitive. -/
def counter (bits start stride old : Nat) (reset enable load : Bool)
    (loadValue : Int) : Nat :=
  if reset then start % modulus bits
  else if enable then
    if load then word bits loadValue else (old + stride) % modulus bits
  else old

@[simp] theorem counter_reset (bits start stride old : Nat)
    (enable load : Bool) (value : Int) :
    counter bits start stride old true enable load value = start % modulus bits := rfl

@[simp] theorem counter_hold (bits start stride old : Nat)
    (load : Bool) (value : Int) :
    counter bits start stride old false false load value = old := rfl

@[simp] theorem counter_load (bits start stride old : Nat) (value : Int) :
    counter bits start stride old false true true value = word bits value := rfl

@[simp] theorem counter_increment (bits start stride old : Nat) (value : Int) :
    counter bits start stride old false true false value =
      (old + stride) % modulus bits := rfl

/-- Equality of an unsigned counter and a decoded fixed-point rate input. -/
def eqRate (count : Nat) (raw binaryPoint : Int) : Bool :=
  if 0 ≤ binaryPoint then
    decide ((count : Int) * 2 ^ binaryPoint.toNat = raw)
  else
    decide ((count : Int) = raw * 2 ^ (-binaryPoint).toNat)

@[simp] theorem eqRate_integer (count : Nat) (raw : Int) :
    eqRate count raw 0 = decide ((count : Int) = raw) := by simp [eqRate]

def pulseActive (s : State) : Bool := decide (s.pulseCount ≠ pulseSpan)
def thetaEdge (s : State) (u : Input) : Bool := u.enThetaFs && !s.prevThetaEn
def rateEq (c : Config) (s : State) : Bool := eqRate s.cycle s.rateReg c.rateBinPt
def rateEdge (c : Config) (s : State) : Bool := rateEq c s && !s.prevRateEq
def frameEnd (c : Config) (s : State) : Bool := decide (s.frame = c.terminal)

/-- The selector is the *live* input; the divider uses the separately latched rate. -/
def phaseEnable (c : Config) (s : State) (u : Input) : Bool :=
  if u.fftFs = 0 then s.loadDelay else s.syncDelay || rateEdge c s

def initial (c : Config) : State where
  fractReg := 0
  rateReg := 0
  channel := c.laneStart % modulus c.channelBits
  frame := 0
  cycle := 0
  fringe := 0
  pulseCount := 0
  prevThetaEn := false
  prevRateEq := false
  syncDelay := false
  loadDelay := false

/-- One clock edge of the source-wired control components; outputs precede this edge. -/
def step (c : Config) (s : State) (u : Input) : State where
  fractReg := reg s.fractReg u.thetaFract u.sync
  rateReg := reg s.rateReg u.fftFs u.sync
  channel := counter c.channelBits c.laneStart c.stride s.channel u.sync true false 0
  frame := counter c.frameBits 0 1 s.frame u.sync true false 0
  cycle := counter c.cycleBits 0 1 s.cycle (u.sync || rateEdge c s)
    (frameEnd c s) false 0
  fringe := counter c.thetaBits 0 1 s.fringe false (phaseEnable c s u)
    s.loadDelay u.thetaFs
  pulseCount := counter 28 0 1 s.pulseCount (thetaEdge s u) (pulseActive s) false 0
  prevThetaEn := u.enThetaFs
  prevRateEq := rateEq c s
  syncDelay := u.sync
  loadDelay := u.sync && pulseActive s

/-- State after an arbitrary finite prefix of a total legal control history. -/
def run (c : Config) (u : Nat → Input) : Nat → State
  | 0 => initial c
  | t + 1 => step c (run c u t) (u t)

def WellFormed (s : State) : Prop := s.loadDelay = true → s.syncDelay = true

theorem initial_wellFormed (c : Config) : WellFormed (initial c) := by
  simp [WellFormed, initial]

theorem step_wellFormed (c : Config) (s : State) (u : Input) :
    WellFormed (step c s u) := by
  intro h
  simp only [step, Bool.and_eq_true] at h
  exact h.1

theorem run_wellFormed (c : Config) (u : Nat → Input) (t : Nat) :
    WellFormed (run c u t) := by
  cases t with
  | zero => exact initial_wellFormed c
  | succ t => exact step_wellFormed c (run c u t) (u t)

theorem load_implies_enable (c : Config) (s : State) (u : Input)
    (hs : WellFormed s) (hl : s.loadDelay = true) : phaseEnable c s u = true := by
  have hd := hs hl
  by_cases hz : u.fftFs = 0 <;> simp [phaseEnable, hz, hl, hd]

theorem load_priority (c : Config) (s : State) (u : Input)
    (hs : WellFormed s) (hl : s.loadDelay = true) :
    (step c s u).fringe = word c.thetaBits u.thetaFs := by
  simp [step, load_implies_enable c s u hs hl, hl]

theorem live_zero_hold (c : Config) (s : State) (u : Input)
    (hz : u.fftFs = 0) (hl : s.loadDelay = false) :
    (step c s u).fringe = s.fringe := by
  simp [step, phaseEnable, hz, hl]

theorem live_nonzero_increment (c : Config) (s : State) (u : Input)
    (hz : u.fftFs ≠ 0) (hl : s.loadDelay = false)
    (he : (s.syncDelay || rateEdge c s) = true) :
    (step c s u).fringe = (s.fringe + 1) % modulus c.thetaBits := by
  simp [step, phaseEnable, hz, hl, he]

theorem sync_capture (c : Config) (s : State) (u : Input) (h : u.sync = true) :
    (step c s u).fractReg = u.thetaFract ∧ (step c s u).rateReg = u.fftFs ∧
    (step c s u).channel = c.laneStart % modulus c.channelBits ∧
    (step c s u).frame = 0 ∧ (step c s u).cycle = 0 := by
  simp [step, reg, h, counter]

theorem register_hold (c : Config) (s : State) (u : Input) (h : u.sync = false) :
    (step c s u).fractReg = s.fractReg ∧ (step c s u).rateReg = s.rateReg := by
  simp [step, reg, h]

theorem run_congr_prefix (c : Config) (u v : Nat → Input) (t : Nat)
    (h : ∀ k, k < t → u k = v k) : run c u t = run c v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hp : ∀ k, k < t → u k = v k := by
      intro k hk
      exact h k (by omega)
    have ht : u t = v t := h t (by omega)
    simp [run, ih hp, ht]

/-! ## Independent event histories -/

/-- The identity of the last event strictly before the queried clock. -/
def latest (event : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | t + 1 => if event t then some t else latest event t

theorem latest_lt (event : Nat → Bool) (t k : Nat) (h : latest event t = some k) :
    k < t := by
  induction t with
  | zero => simp [latest] at h
  | succ t ih =>
    by_cases he : event t = true
    · simp [latest, he] at h
      omega
    · simp [latest, he] at h
      have hk := ih h
      omega

/-- Number of completed clocks since the latest event, or since power-up. -/
def age (event : Nat → Bool) (t : Nat) : Nat :=
  match latest event t with
  | none => t
  | some k => t - k - 1

@[simp] theorem age_zero (event : Nat → Bool) : age event 0 = 0 := rfl

theorem age_succ (event : Nat → Bool) (t : Nat) :
    age event (t + 1) = if event t then 0 else age event t + 1 := by
  by_cases he : event t = true
  · simp [age, latest, he]
  · cases hl : latest event t with
    | none => simp [age, latest, he, hl]
    | some k =>
      have hk := latest_lt event t k hl
      simp [age, latest, he, hl]
      omega

def held (event : Nat → Bool) (value : Nat → Int) (init : Int) (t : Nat) : Int :=
  match latest event t with
  | none => init
  | some k => value k

@[simp] theorem held_zero (event : Nat → Bool) (value : Nat → Int) (init : Int) :
    held event value init 0 = init := rfl

theorem held_succ (event : Nat → Bool) (value : Nat → Int) (init : Int) (t : Nat) :
    held event value init (t + 1) = if event t then value t else held event value init t := by
  by_cases he : event t = true <;> simp [held, latest, he]

def previous {α : Type} (init : α) (value : Nat → α) : Nat → α
  | 0 => init
  | t + 1 => value t

def syncHistory (u : Nat → Input) (t : Nat) : Bool := (u t).sync

def fractSpec (u : Nat → Input) (t : Nat) : Int :=
  held (syncHistory u) (fun k => (u k).thetaFract) 0 t

def rateSpec (u : Nat → Input) (t : Nat) : Int :=
  held (syncHistory u) (fun k => (u k).fftFs) 0 t

def channelSpec (c : Config) (u : Nat → Input) (t : Nat) : Nat :=
  (c.laneStart + age (syncHistory u) t * c.stride) % modulus c.channelBits

def frameSpec (c : Config) (u : Nat → Input) (t : Nat) : Nat :=
  age (syncHistory u) t % modulus c.frameBits

theorem run_fractReg (c : Config) (u : Nat → Input) (t : Nat) :
    (run c u t).fractReg = fractSpec u t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change reg (run c u t).fractReg (u t).thetaFract (u t).sync = fractSpec u (t + 1)
    rw [ih]
    exact (held_succ (syncHistory u) (fun k => (u k).thetaFract) 0 t).symm

theorem run_rateReg (c : Config) (u : Nat → Input) (t : Nat) :
    (run c u t).rateReg = rateSpec u t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change reg (run c u t).rateReg (u t).fftFs (u t).sync = rateSpec u (t + 1)
    rw [ih]
    exact (held_succ (syncHistory u) (fun k => (u k).fftFs) 0 t).symm

theorem run_channel (c : Config) (u : Nat → Input) (t : Nat) :
    (run c u t).channel = channelSpec c u t := by
  induction t with
  | zero => simp [run, initial, channelSpec]
  | succ t ih =>
    by_cases hs : (u t).sync = true
    · simp [run, step, counter, channelSpec, age_succ, syncHistory, hs]
    · simp [run, step, counter, channelSpec, age_succ, syncHistory, hs, ih,
        Nat.add_mul, Nat.mod_add_mod, Nat.add_assoc]

theorem run_frame (c : Config) (u : Nat → Input) (t : Nat) :
    (run c u t).frame = frameSpec c u t := by
  induction t with
  | zero => simp [run, initial, frameSpec]
  | succ t ih =>
    by_cases hs : (u t).sync = true
    · simp [run, step, counter, frameSpec, age_succ, syncHistory, hs]
    · simp [run, step, counter, frameSpec, age_succ, syncHistory, hs, ih, Nat.add_mod]

theorem run_prevThetaEn (c : Config) (u : Nat → Input) (t : Nat) :
    (run c u t).prevThetaEn = previous false (fun k => (u k).enThetaFs) t := by
  cases t <;> rfl

theorem run_syncDelay (c : Config) (u : Nat → Input) (t : Nat) :
    (run c u t).syncDelay = previous false (syncHistory u) t := by
  cases t <;> rfl

def risingInput (u : Nat → Input) (t : Nat) : Bool :=
  (u t).enThetaFs && !(previous false (fun k => (u k).enThetaFs) t)

/-- Independent saturating age counter; unlike the circuit it has no bit width. -/
def pulseTimer (u : Nat → Input) : Nat → Nat
  | 0 => 0
  | t + 1 => if risingInput u t then 0 else min pulseSpan (pulseTimer u t + 1)

theorem pulseTimer_le (u : Nat → Input) (t : Nat) : pulseTimer u t ≤ pulseSpan := by
  cases t with
  | zero => simp [pulseTimer]
  | succ t =>
    simp only [pulseTimer]
    split
    · omega
    · exact Nat.min_le_left _ _

theorem pulseTimer_age (u : Nat → Input) (t : Nat) :
    pulseTimer u t = min pulseSpan (age (risingInput u) t) := by
  induction t with
  | zero => simp [pulseTimer]
  | succ t ih =>
    by_cases he : risingInput u t = true
    · simp [pulseTimer, age_succ, he]
    · simp only [pulseTimer, age_succ, he, Bool.false_eq_true, ↓reduceIte, ih]
      omega

theorem run_pulseCount (c : Config) (u : Nat → Input) (t : Nat) :
    (run c u t).pulseCount = pulseTimer u t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hb := pulseTimer_le u t
    have hedge : thetaEdge (run c u t) (u t) = risingInput u t := by
      simp [thetaEdge, risingInput, run_prevThetaEn]
    by_cases he : risingInput u t = true
    · simp [run, step, counter, hedge, he, pulseTimer]
    · by_cases hs : pulseTimer u t = pulseSpan
      · simp [run, step, counter, hedge, he, pulseActive, ih, pulseTimer, hs]
      · have hlt : pulseTimer u t + 1 < modulus 28 := by
          have hm : modulus 28 = 268435456 := by decide
          have hp : pulseSpan = 134217728 := rfl
          omega
        have hm : (pulseTimer u t + 1) % modulus 28 = pulseTimer u t + 1 :=
          Nat.mod_eq_of_lt hlt
        have hmin : min pulseSpan (pulseTimer u t + 1) = pulseTimer u t + 1 := by omega
        simp [run, step, counter, hedge, he, pulseActive, ih, pulseTimer, hs, hm, hmin]

def pulseSpec (u : Nat → Input) (t : Nat) : Bool :=
  decide (age (risingInput u) t < pulseSpan)

theorem run_pulseActive (c : Config) (u : Nat → Input) (t : Nat) :
    pulseActive (run c u t) = pulseSpec u t := by
  rw [pulseActive, run_pulseCount, pulseTimer_age]
  unfold pulseSpec
  have he : (min pulseSpan (age (risingInput u) t) ≠ pulseSpan) ↔
      age (risingInput u) t < pulseSpan := by omega
  simp only [he]

def loadSpec (u : Nat → Input) (t : Nat) : Bool :=
  previous false (fun k => (u k).sync && pulseSpec u k) t

theorem run_loadDelay (c : Config) (u : Nat → Input) (t : Nat) :
    (run c u t).loadDelay = loadSpec u t := by
  cases t with
  | zero => rfl
  | succ t =>
    simp [run, step, loadSpec, previous, run_pulseActive]

theorem loadSpec_implies_sync (u : Nat → Input) (t : Nat)
    (h : loadSpec u t = true) : previous false (syncHistory u) t = true := by
  cases t with
  | zero => simp [loadSpec, previous] at h
  | succ t =>
    simp only [loadSpec, previous, Bool.and_eq_true] at h
    exact h.1

/-- The divider count and previous comparison bit, specified from event histories. -/
def cycleSpec (c : Config) (u : Nat → Input) : Nat → Nat × Bool
  | 0 => (0, false)
  | t + 1 =>
    let old := cycleSpec c u t
    let equal := eqRate old.1 (rateSpec u t) c.rateBinPt
    let edge := equal && !old.2
    (if (u t).sync || edge then 0
      else if frameSpec c u t = c.terminal then (old.1 + 1) % modulus c.cycleBits
      else old.1, equal)

theorem run_cycle_pair (c : Config) (u : Nat → Input) (t : Nat) :
    ((run c u t).cycle, (run c u t).prevRateEq) = cycleSpec c u t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hc := congrArg Prod.fst ih
    have he := congrArg Prod.snd ih
    dsimp only at hc he
    simp [run, step, counter, cycleSpec, frameEnd, rateEdge, rateEq,
      run_rateReg, run_frame, hc, he]

theorem run_cycle (c : Config) (u : Nat → Input) (t : Nat) :
    (run c u t).cycle = (cycleSpec c u t).1 :=
  congrArg Prod.fst (run_cycle_pair c u t)

theorem run_prevRateEq (c : Config) (u : Nat → Input) (t : Nat) :
    (run c u t).prevRateEq = (cycleSpec c u t).2 :=
  congrArg Prod.snd (run_cycle_pair c u t)

def rateEdgeSpec (c : Config) (u : Nat → Input) (t : Nat) : Bool :=
  eqRate (cycleSpec c u t).1 (rateSpec u t) c.rateBinPt && !(cycleSpec c u t).2

theorem run_rateEdge (c : Config) (u : Nat → Input) (t : Nat) :
    rateEdge c (run c u t) = rateEdgeSpec c u t := by
  simp [rateEdge, rateEq, rateEdgeSpec, run_cycle, run_prevRateEq, run_rateReg]

/-- A phase advance uses the live nonzero selector and either delayed sync or rate edge. -/
def advanceSpec (c : Config) (u : Nat → Input) (t : Nat) : Bool :=
  decide ((u t).fftFs ≠ 0) &&
    (previous false (syncHistory u) t || rateEdgeSpec c u t)

/-- Public recurrence: load wins; otherwise an enabled event advances exactly one word. -/
def fringeSpec (c : Config) (u : Nat → Input) : Nat → Nat
  | 0 => 0
  | t + 1 =>
    if loadSpec u t then word c.thetaBits (u t).thetaFs
    else if advanceSpec c u t then (fringeSpec c u t + 1) % modulus c.thetaBits
    else fringeSpec c u t

theorem run_fringe (c : Config) (u : Nat → Input) (t : Nat) :
    (run c u t).fringe = fringeSpec c u t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    by_cases hl : loadSpec u t = true
    · have hs := loadSpec_implies_sync u t hl
      by_cases hz : (u t).fftFs = 0 <;>
        simp [run, step, counter, phaseEnable, fringeSpec, run_loadDelay, run_syncDelay,
          run_rateEdge, hl, hs, hz]
    · by_cases hz : (u t).fftFs = 0 <;>
        simp [run, step, counter, phaseEnable, fringeSpec, advanceSpec,
          run_loadDelay, run_syncDelay, run_rateEdge, hl, hz, ih]

/-- All visible control state after every finite prefix, without a correctness assumption. -/
theorem control_contract (c : Config) (u : Nat → Input) (t : Nat) :
    (run c u t).fractReg = fractSpec u t ∧
    (run c u t).rateReg = rateSpec u t ∧
    (run c u t).channel = channelSpec c u t ∧
    (run c u t).frame = frameSpec c u t ∧
    (run c u t).cycle = (cycleSpec c u t).1 ∧
    (run c u t).prevRateEq = (cycleSpec c u t).2 ∧
    (run c u t).fringe = fringeSpec c u t ∧
    (run c u t).pulseCount = min pulseSpan (age (risingInput u) t) ∧
    (run c u t).prevThetaEn = previous false (fun k => (u k).enThetaFs) t ∧
    (run c u t).syncDelay = previous false (syncHistory u) t ∧
    (run c u t).loadDelay = loadSpec u t := by
  exact ⟨run_fractReg c u t, run_rateReg c u t, run_channel c u t, run_frame c u t,
    run_cycle c u t, run_prevRateEq c u t, run_fringe c u t,
    (run_pulseCount c u t).trans (pulseTimer_age u t),
    run_prevThetaEn c u t, run_syncDelay c u t, run_loadDelay c u t⟩

/-! ## Distinguishing legal histories and source quirks -/

def quietInput : Input := ⟨false, false, 0, 0, 0⟩
def quietHistory : Nat → Input := fun _ => quietInput

theorem latest_false (t : Nat) : latest (fun _ => false) t = none := by
  induction t with
  | zero => rfl
  | succ t ih => simp [latest, ih]

theorem age_false (t : Nat) : age (fun _ => false) t = t := by
  simp [age, latest_false]

theorem quiet_rising (t : Nat) : risingInput quietHistory t = false := by
  simp [risingInput, quietHistory, quietInput]

theorem quiet_pulse_age (t : Nat) : age (risingInput quietHistory) t = t := by
  have he : risingInput quietHistory = fun _ => false := by
    funext k
    exact quiet_rising k
  rw [he, age_false]

/-- The source pulse extender is active at power-up without any enable request. -/
theorem pulse_startup_active (c : Config) : pulseActive (initial c) = true := by
  simp [pulseActive, initial, pulseSpan]

theorem quiet_pulse_exact (c : Config) (t : Nat) :
    pulseActive (run c quietHistory t) = decide (t < pulseSpan) := by
  rw [run_pulseActive]
  simp [pulseSpec, quiet_pulse_age]

theorem quiet_pulse_expires (c : Config) :
    pulseActive (run c quietHistory pulseSpan) = false := by
  simp [quiet_pulse_exact]

def heldHighInput : Input := { quietInput with enThetaFs := true }
def heldHighHistory : Nat → Input := fun _ => heldHighInput

theorem heldHigh_rising_zero : risingInput heldHighHistory 0 = true := rfl

theorem heldHigh_rising_succ (t : Nat) : risingInput heldHighHistory (t + 1) = false := rfl

theorem heldHigh_last_rise (t : Nat) :
    latest (risingInput heldHighHistory) (t + 1) = some 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [latest, heldHigh_rising_succ]
    exact ih

theorem heldHigh_pulse_exact (c : Config) (t : Nat) :
    pulseActive (run c heldHighHistory (t + 1)) = decide (t < pulseSpan) := by
  rw [run_pulseActive]
  simp [pulseSpec, age, heldHigh_last_rise]

/-- Holding enable high does not extend forever: only rising edges restart the timer. -/
theorem heldHigh_pulse_expires (c : Config) :
    pulseActive (run c heldHighHistory (pulseSpan + 1)) = false := by
  simp [heldHigh_pulse_exact]

def witnessConfig : Config := ⟨4, 3, 3, 4, 2, 0, 3, 0⟩
def selectorWitness : State := { initial witnessConfig with fringe := 3, syncDelay := true }

theorem live_zero_witness :
    (step witnessConfig selectorWitness { quietInput with fftFs := 0 }).fringe = 3 := by decide

theorem live_nonzero_witness :
    (step witnessConfig selectorWitness { quietInput with fftFs := 1 }).fringe = 4 := by decide

theorem live_negative_witness :
    (step witnessConfig selectorWitness { quietInput with fftFs := -1 }).fringe = 4 := by decide

def loadWitness : State :=
  { initial witnessConfig with fringe := 3, syncDelay := true, loadDelay := true }

theorem live_theta_load_witness :
    (step witnessConfig loadWitness { quietInput with thetaFs := -1, fftFs := 0 }).fringe = 15 := by
  decide

theorem fixed_point_rate_witness : eqRate 3 6 1 = true ∧ eqRate 3 3 1 = false ∧
    eqRate 4 2 (-1) = true := by decide

theorem zero_width_word (value : Int) : word 0 value = 0 := by
  simp [word, modulus]


/-! ## The shared, retriggerable nine-clock synchronization timer -/

/-- Literal four-bit down-counter wiring of `sync_delay` at `DelayLen = 9`. -/
def syncStep (count : Nat) (input : Bool) : Nat :=
  if input || decide (count ≠ 0) then
    if input then 9 % modulus 4
    else (count + modulus 4 - 1 % modulus 4) % modulus 4
  else count

def syncRun (u : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => syncStep (syncRun u t) (u t)

def syncOutput (u : Nat → Bool) (t : Nat) : Bool := decide (syncRun u t = 1)

/-- The primitive never wraps on reachable states: it saturates at zero. -/
theorem syncStep_countdown (count : Nat) (input : Bool) (h : count ≤ 9) :
    syncStep count input = if input then 9 else count - 1 := by
  cases input with
  | true => simp [syncStep, modulus]
  | false =>
    by_cases hz : count = 0
    · simp [syncStep, hz]
    · have he : count + 16 - 1 = (count - 1) + 16 := by omega
      have hl : count - 1 < 16 := by omega
      simp [syncStep, hz, modulus, he, Nat.mod_eq_of_lt hl]

theorem syncRun_le (u : Nat → Bool) (t : Nat) : syncRun u t ≤ 9 := by
  induction t with
  | zero => simp [syncRun]
  | succ t ih =>
    rw [syncRun, syncStep_countdown _ _ ih]
    split <;> omega

def syncSpec (u : Nat → Bool) (t : Nat) : Nat :=
  match latest u t with
  | none => 0
  | some k => 9 - (t - k - 1)

theorem syncSpec_succ (u : Nat → Bool) (t : Nat) :
    syncSpec u (t + 1) = if u t then 9 else syncSpec u t - 1 := by
  by_cases hu : u t = true
  · simp [syncSpec, latest, hu]
  · cases hl : latest u t with
    | none => simp [syncSpec, latest, hu, hl]
    | some k =>
      have hk := latest_lt u t k hl
      simp [syncSpec, latest, hu, hl]
      omega

/-- Exact synchronization state for every history, including overlapping requests. -/
theorem sync_contract (u : Nat → Bool) (t : Nat) : syncRun u t = syncSpec u t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [syncRun, syncStep_countdown _ _ (syncRun_le u t), syncSpec_succ, ih]

/-- A pulse is emitted precisely nine clocks after the most recent preceding high input. -/
theorem sync_output_identity (u : Nat → Bool) (t : Nat) :
    syncOutput u t = true ↔ ∃ k, latest u t = some k ∧ t = k + 9 := by
  rw [syncOutput, sync_contract]
  cases hl : latest u t with
  | none => simp [syncSpec, hl]
  | some k =>
    have hk := latest_lt u t k hl
    simp [syncSpec, hl]
    omega

theorem latest_after_event (event : Nat → Bool) (k d : Nat) (hk : event k = true)
    (hn : ∀ j, k < j → j < k + d + 1 → event j = false) :
    latest event (k + d + 1) = some k := by
  induction d with
  | zero => simp [latest, hk]
  | succ d ih =>
    have hprior : ∀ j, k < j → j < k + d + 1 → event j = false := by
      intro j hj htop
      exact hn j hj (by omega)
    have hlast : event (k + d + 1) = false := hn _ (by omega) (by omega)
    have heq : k + (d + 1) + 1 = (k + d + 1) + 1 := by omega
    rw [heq, latest, hlast]
    exact ih hprior

/-- An input pulse is delivered when no newer pulse arrives during its nine-clock wait. -/
theorem sync_isolated_delivery (u : Nat → Bool) (k : Nat) (hk : u k = true)
    (hgap : ∀ j, k < j → j < k + 9 → u j = false) :
    syncOutput u (k + 9) = true := by
  apply (sync_output_identity u (k + 9)).2
  refine ⟨k, ?_, rfl⟩
  exact latest_after_event u k 8 hk hgap

@[simp] theorem sync_startup (u : Nat → Bool) : syncOutput u 0 = false := rfl

def oneSync (k : Nat) : Nat → Bool := fun t => decide (t = k)

theorem one_sync_delivery (k : Nat) : syncOutput (oneSync k) (k + 9) = true := by
  apply sync_isolated_delivery
  · simp [oneSync]
  · intro j hj _
    simp [oneSync]
    omega

/-- Two adjacent requests overwrite the first expiration; this is not a Boolean delay. -/
theorem sync_retrigger_witness :
    syncOutput (fun t => decide (t = 0 ∨ t = 1)) 9 = false ∧
    syncOutput (fun t => decide (t = 0 ∨ t = 1)) 10 = true := by decide


/-! The word-width invariant includes the total zero-bit model (modulus one). -/
theorem modulus_positive (bits : Nat) : 0 < modulus bits := Nat.two_pow_pos bits

theorem word_bound (bits : Nat) (value : Int) : word bits value < modulus bits := by
  have hn : 0 < modulus bits := modulus_positive bits
  have hp : (0 : Int) < (modulus bits : Int) := by omega
  have hzero : (modulus bits : Int) ≠ 0 := by omega
  have hlo := Int.emod_nonneg value hzero
  have hhi := Int.emod_lt_of_pos value hp
  unfold word
  omega

theorem counter_bound (bits start stride old : Nat) (reset enable load : Bool)
    (value : Int) (h : old < modulus bits) :
    counter bits start stride old reset enable load value < modulus bits := by
  unfold counter
  split
  · exact Nat.mod_lt _ (modulus_positive bits)
  · split
    · split
      · exact word_bound bits value
      · exact Nat.mod_lt _ (modulus_positive bits)
    · exact h

def CounterBounds (c : Config) (s : State) : Prop :=
  s.channel < modulus c.channelBits ∧ s.frame < modulus c.frameBits ∧
  s.cycle < modulus c.cycleBits ∧ s.fringe < modulus c.thetaBits

theorem initial_counter_bounds (c : Config) : CounterBounds c (initial c) := by
  exact ⟨Nat.mod_lt _ (modulus_positive _), modulus_positive _,
    modulus_positive _, modulus_positive _⟩

theorem step_counter_bounds (c : Config) (s : State) (u : Input)
    (h : CounterBounds c s) : CounterBounds c (step c s u) := by
  exact ⟨counter_bound _ _ _ _ _ _ _ _ h.1,
    counter_bound _ _ _ _ _ _ _ _ h.2.1,
    counter_bound _ _ _ _ _ _ _ _ h.2.2.1,
    counter_bound c.thetaBits 0 1 s.fringe false (phaseEnable c s u)
      s.loadDelay u.thetaFs h.2.2.2⟩

theorem run_counter_bounds (c : Config) (u : Nat → Input) (t : Nat) :
    CounterBounds c (run c u t) := by
  induction t with
  | zero => exact initial_counter_bounds c
  | succ t ih => exact step_counter_bounds c _ _ ih

theorem all_state_widths (c : Config) (u : Nat → Input) (t : Nat) :
    (run c u t).channel < modulus c.channelBits ∧
    (run c u t).frame < modulus c.frameBits ∧
    (run c u t).cycle < modulus c.cycleBits ∧
    (run c u t).fringe < modulus c.thetaBits ∧
    (run c u t).pulseCount ≤ pulseSpan := by
  have h := run_counter_bounds c u t
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ?_⟩
  rw [run_pulseCount]
  exact pulseTimer_le u t

end Casper.Blocks.FineDelayFstopProg.Control
