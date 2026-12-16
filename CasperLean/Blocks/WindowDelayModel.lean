import Std.Tactic
import Init.Data.Nat.Log2

/-!
Source-traced resolved Boolean circuit for `casper_library_delays/window_delay`.
The physical edge-Delay initialization is unspecified in the pinned XML, so both
initial predecessor bits are explicit arguments. All clocks below are sample
clocks. `lag` is the child DelayLen, namely the parent integer delay minus one.
No theorem in this module claims to execute MATLAB, System Generator, or HDL.
-/
namespace Casper.WindowDelay

/-- A missing result means an unrepresented raw/vendor elaboration case, not an
assertion that the parent (which has no validation callback) rejects it. -/
def resolveDelay (delay : Int) : Option Nat :=
  if 1 ≤ delay then some (delay - 1).toNat else none

theorem configurations_exhaustive (delay : Int) :
    delay ≤ 0 ∨ delay = 1 ∨ delay = 2 ∨ 3 ≤ delay := by omega

theorem resolveDelay_nonpositive (delay : Int) (h : delay ≤ 0) :
    resolveDelay delay = none := by simp [resolveDelay, show ¬ 1 ≤ delay by omega]

theorem resolveDelay_positive (delay : Int) (h : 1 ≤ delay) :
    resolveDelay delay = some (delay - 1).toNat := by simp [resolveDelay, h]

theorem resolveDelay_of_lag (lag : Nat) :
    resolveDelay (Int.ofNat lag + 1) = some lag := by simp [resolveDelay]; omega

theorem resolveDelay_boundary :
    resolveDelay 0 = none ∧ resolveDelay 1 = some 0 ∧
    resolveDelay 2 = some 1 ∧ resolveDelay 3 = some 2 ∧
    resolveDelay 10 = some 9 := by decide

/-- Bit length computed by the integer branch of sync_delay_init.m. -/
def shiftWidth (n : Nat) : Nat :=
  if n = 0 then 0 else shiftWidth (n >>> 1) + 1
decreasing_by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega

/-- Second output of log2(double(n)) on the represented integral value. -/
def binaryExponent (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1

theorem shift_width_step (n : Nat) :
    shiftWidth n = if n = 0 then 0 else shiftWidth (n / 2) + 1 := by
  rw [shiftWidth, Nat.shiftRight_eq_div_pow, Nat.pow_one]

theorem shift_width_exact (n : Nat) : shiftWidth n = binaryExponent n := by
  rw [shift_width_step]
  split
  next h => subst n; rfl
  next h =>
    rw [shift_width_exact (n / 2)]
    unfold binaryExponent
    rw [Nat.log2_def n]
    split <;> split <;> first | omega | split <;> omega
decreasing_by omega

theorem exponent_interval (n : Nat) (h : n ≠ 0) :
    2 ^ (binaryExponent n - 1) ≤ n ∧ n < 2 ^ binaryExponent n := by
  simpa only [binaryExponent, ite_eq_right h, Nat.add_sub_cancel] using
    (Nat.log2_eq_iff h).mp (Eq.refl n.log2)

/-- The xBlock generator, distinct from the unchanged inline SID 237 mask. -/
def generatorWidth (integerClass : Bool) (lag : Nat) : Nat :=
  if lag > 0 then max 2 (if integerClass then shiftWidth lag else binaryExponent lag)
  else 2

/-- Exact natural interpretation of the inline mask's max(2,ceil(log2(lag+1))). -/
def counterWidth (lag : Nat) : Nat := max 2 (lag.log2 + 1)

theorem generator_width_exact (integerClass : Bool) (lag : Nat) :
    generatorWidth integerClass lag = counterWidth lag := by
  by_cases h : lag = 0
  · subst lag; rfl
  · simp [generatorWidth, shift_width_exact, binaryExponent, counterWidth, h, Nat.pos_of_ne_zero h]

private theorem log2_capacity (n : Nat) : n < 2 ^ (n.log2 + 1) := by
  rw [Nat.log2_def]
  split
  next hn =>
    have hb := log2_capacity (n / 2)
    simp only [Nat.pow_succ] at hb ⊢
    omega
  next hn => simp only [Nat.pow_succ, Nat.pow_zero]; omega
decreasing_by exact Nat.log2_terminates _ ‹_›

/-- Both generator branches agree with the exact word model and hold the full load. -/
theorem counter_width_capacity (lag : Nat) (integerClass : Bool) :
    generatorWidth integerClass lag = counterWidth lag ∧
    2 ≤ generatorWidth integerClass lag ∧ lag < 2 ^ generatorWidth integerClass lag := by
  rw [generator_width_exact]
  refine ⟨rfl, Nat.le_max_left _ _, ?_⟩
  have h := log2_capacity lag
  unfold counterWidth
  by_cases hlarge : 2 ≤ lag.log2 + 1
  · rw [Nat.max_eq_right hlarge]
    exact h
  · have hz : lag.log2 = 0 := by omega
    simp only [hz, Nat.zero_add, Nat.pow_one] at h
    simp [hz]
    omega

theorem counter_width_at_least_two (lag : Nat) : 2 ≤ counterWidth lag := by
  exact Nat.le_max_left _ _

theorem generator_minimal (n width : Nat) (cls : Bool)
    (floorWidth : 2 ≤ width) (fits : n < 2 ^ width) :
    generatorWidth cls n ≤ width := by
  rw [generator_width_exact]
  refine Nat.max_le.mpr ⟨floorWidth, ?_⟩
  by_cases h : n = 0
  · subst n; change 0 + 1 ≤ width; omega
  · exact (Nat.log2_lt h).mpr fits

theorem generator_power_of_two (k : Nat) (cls : Bool) :
    generatorWidth cls (2 ^ k) = max 2 (k + 1) := by
  have h : 2 ^ k ≠ (0 : Nat) := Nat.ne_of_gt (Nat.pow_pos (by decide))
  have hk : (2 ^ k : Nat).log2 = k := by
    apply (Nat.log2_eq_iff h).mpr
    rw [Nat.pow_succ]
    omega
  rw [generator_width_exact, counterWidth, hk]

/-- The source's two active-high edge operators after its fixed initializer. -/
inductive EdgeOperator where
  | nor
  | and
  deriving DecidableEq, Repr

def edgeLogic : EdgeOperator → Bool → Bool → Bool
  | .nor, current, previous => !(!current || previous)
  | .and, current, previous => !current && previous

def rise (current previous : Bool) : Bool := current && !previous

def fall (current previous : Bool) : Bool := !current && previous

theorem edge_rising (current previous : Bool) :
    edgeLogic .nor current previous = rise current previous := by
  cases current <;> cases previous <;> rfl

theorem edge_falling (current previous : Bool) :
    edgeLogic .and current previous = fall current previous := rfl

theorem edges_exclusive (current prevRise prevFall : Bool) :
    (rise current prevRise && fall current prevFall) = false := by
  cases current <;> cases prevRise <;> cases prevFall <;> rfl

/-- Exact guarded unsigned countdown: load has priority; zero holds. -/
def counterStep (lag : Nat) (pulse : Bool) (count : Nat) : Nat :=
  if pulse then lag else count - 1

/-- Source counter operation with unsigned modular word arithmetic explicit. -/
def wordCounterStep (width lag : Nat) (pulse : Bool) (count : Nat) : Nat :=
  if pulse then lag % (2 ^ width)
  else if count = 0 then 0 else (count - 1) % (2 ^ width)

theorem counterStep_bound (lag count : Nat) (pulse : Bool) (h : count ≤ lag) :
    counterStep lag pulse count ≤ lag := by
  cases pulse <;> simp [counterStep] <;> omega

theorem counter_word_refinement (lag count : Nat) (pulse : Bool) (h : count ≤ lag) :
    wordCounterStep (counterWidth lag) lag pulse count = counterStep lag pulse count := by
  have cap := (counter_width_capacity lag true).2.2
  rw [generator_width_exact] at cap
  have hcount : count - 1 < 2 ^ counterWidth lag := by omega
  cases pulse <;> simp [wordCounterStep, counterStep, Nat.mod_eq_of_lt cap,
    Nat.mod_eq_of_lt hcount]
  intro hz
  omega

/-- The counter mux bypasses at DelayLen=0; otherwise its old count is compared
with one before the next load/decrement, including simultaneous due-and-reload. -/
def timerOutput (lag count : Nat) (pulse : Bool) : Bool :=
  if lag = 0 then pulse else count == 1

/-- The represented primitive's priority is explicit. Reachable parent states
also prove its two controls are never simultaneously asserted. -/
def registerNext (q data reset enable : Bool) : Bool :=
  if reset then false else if enable then data else q

theorem register_reset_priority (q data enable : Bool) :
    registerNext q data true enable = false := rfl

theorem register_enabled (q data : Bool) :
    registerNext q data false true = data := rfl

theorem register_hold (q data : Bool) :
    registerNext q data false false = q := rfl

theorem register_window (q set reset : Bool) :
    registerNext q set reset set = (if reset then false else set || q) := by
  cases q <;> cases set <;> cases reset <;> rfl

inductive TimerSide where
  | rising
  | falling
  deriving DecidableEq, Repr

def selectTimer (side : TimerSide) (rising falling : Bool) : Bool :=
  match side with
  | .rising => rising
  | .falling => falling

/-- Typed fixed parent wiring, interpreted by `stepCircuit`. -/
structure Circuit where
  risingOperator : EdgeOperator
  fallingOperator : EdgeOperator
  risingLag : Nat
  fallingLag : Nat
  registerData : TimerSide
  registerReset : TimerSide
  registerEnable : TimerSide
  registerInit : Bool
  deriving DecidableEq, Repr

def sourceCircuit (lag : Nat) : Circuit :=
  { risingOperator := .nor, fallingOperator := .and,
    risingLag := lag, fallingLag := lag,
    registerData := .rising, registerReset := .falling,
    registerEnable := .rising, registerInit := false }

structure State where
  prevRise : Bool
  prevFall : Bool
  risingCount : Nat
  fallingCount : Nat
  q : Bool
  deriving DecidableEq, Repr

def initialState (c : Circuit) (riseInit fallInit : Bool) : State :=
  { prevRise := riseInit, prevFall := fallInit,
    risingCount := 0, fallingCount := 0, q := c.registerInit }

structure Signals where
  risingEdge : Bool
  fallingEdge : Bool
  delayedRise : Bool
  delayedFall : Bool
  deriving DecidableEq, Repr

def signals (c : Circuit) (s : State) (input : Bool) : Signals :=
  { risingEdge := edgeLogic c.risingOperator input s.prevRise,
    fallingEdge := edgeLogic c.fallingOperator input s.prevFall,
    delayedRise := timerOutput c.risingLag s.risingCount
      (edgeLogic c.risingOperator input s.prevRise),
    delayedFall := timerOutput c.fallingLag s.fallingCount
      (edgeLogic c.fallingOperator input s.prevFall) }

def stepFromSignals (c : Circuit) (s : State) (input : Bool) (v : Signals) : State :=
  { prevRise := input, prevFall := input,
    risingCount := counterStep c.risingLag v.risingEdge s.risingCount,
    fallingCount := counterStep c.fallingLag v.fallingEdge s.fallingCount,
    q := registerNext s.q
      (selectTimer c.registerData v.delayedRise v.delayedFall)
      (selectTimer c.registerReset v.delayedRise v.delayedFall)
      (selectTimer c.registerEnable v.delayedRise v.delayedFall) }

def stepCircuit (c : Circuit) (s : State) (input : Bool) : State :=
  stepFromSignals c s input (signals c s input)

def runCircuit (c : Circuit) (riseInit fallInit : Bool) (input : Nat → Bool) : Nat → State
  | 0 => initialState c riseInit fallInit
  | t + 1 => stepCircuit c (runCircuit c riseInit fallInit input t) (input t)

def run (lag : Nat) (riseInit fallInit : Bool) (input : Nat → Bool) (t : Nat) : State :=
  runCircuit (sourceCircuit lag) riseInit fallInit input t

/-- Always-present logical observations. Gateway order is input, set, reset, q;
these are debug Gateway Out branches, not four extra Simulink output ports. -/
structure Observation where
  out : Bool
  gatewayInput : Bool
  gatewaySet : Bool
  gatewayReset : Bool
  gatewayOutput : Bool
  deriving DecidableEq, Repr

def observe (lag : Nat) (s : State) (input : Bool) : Observation :=
  { out := s.q, gatewayInput := input,
    gatewaySet := timerOutput lag s.risingCount (rise input s.prevRise),
    gatewayReset := timerOutput lag s.fallingCount (fall input s.prevFall),
    gatewayOutput := s.q }

@[simp] theorem run_zero (lag : Nat) (riseInit fallInit : Bool) (input : Nat → Bool) :
    run lag riseInit fallInit input 0 =
      ⟨riseInit, fallInit, 0, 0, false⟩ := rfl

@[simp] theorem run_succ (lag : Nat) (riseInit fallInit : Bool) (input : Nat → Bool) (t : Nat) :
    run lag riseInit fallInit input (t+1) =
      stepCircuit (sourceCircuit lag) (run lag riseInit fallInit input t) (input t) := rfl

theorem source_wiring (lag : Nat) :
    (sourceCircuit lag).risingOperator = .nor ∧
    (sourceCircuit lag).fallingOperator = .and ∧
    (sourceCircuit lag).risingLag = lag ∧ (sourceCircuit lag).fallingLag = lag ∧
    (sourceCircuit lag).registerData = .rising ∧
    (sourceCircuit lag).registerReset = .falling ∧
    (sourceCircuit lag).registerEnable = .rising ∧
    (sourceCircuit lag).registerInit = false := by simp [sourceCircuit]

theorem stepCircuit_source (lag : Nat) (s : State) (x : Bool) :
    stepCircuit (sourceCircuit lag) s x =
      { prevRise := x, prevFall := x,
        risingCount := counterStep lag (rise x s.prevRise) s.risingCount,
        fallingCount := counterStep lag (fall x s.prevFall) s.fallingCount,
        q := registerNext s.q
          (timerOutput lag s.risingCount (rise x s.prevRise))
          (timerOutput lag s.fallingCount (fall x s.prevFall))
          (timerOutput lag s.risingCount (rise x s.prevRise)) } := by
  simp [stepCircuit, stepFromSignals, signals, sourceCircuit, selectTimer,
    edge_rising, edge_falling]

/-! The generator is a second source artifact. Its optional ports never
change the saved parent's one-input interface. -/
structure XBlock where
  name : String
  kind : String
  settings : List (String × String)
  inputs : List String

def xConstant (name value width : String) : XBlock :=
  ⟨name, "Constant", [("arith_type","Unsigned"), ("const",value), ("n_bits",width),
    ("bin_pt","0"), ("explicit_period","on")], []⟩

def xLogic (name op a b : String) : XBlock :=
  ⟨name, "Logical", [("logical_function",op), ("latency","0")], [a,b]⟩

def xCompare (name mode a b : String) : XBlock :=
  ⟨name, "Relational", [("mode",mode), ("latency","0")], [a,b]⟩

def useCounter (lag : Nat) (prog : Bool) : Bool := !(lag == 0 && !prog)

def xInputs (en prog : Bool) : List String :=
  ["In"] ++ (if en then ["en"] else []) ++ (if prog then ["delay"] else [])

def xBlocks (lag : Nat) (en prog : Bool) : List XBlock :=
  let qualify := en && useCounter lag prog
  let accepted := if qualify then "QualifySync" else "In"
  let enabled := if en then "Logical1" else "Logical"
  let due := if qualify then "DueSync" else "Relational"
  [xConstant "Constant" "1" "BitWidth", xConstant "Constant1" "0" "BitWidth",
   xConstant "Constant2" "DelayLen" "BitWidth", xConstant "Constant3" "UseCounter" "1"] ++
  (if qualify then [xLogic "QualifySync" "AND" "In" "en"] else []) ++
  (if en then [xLogic "Logical1" "AND" "Logical" "en"] else []) ++
  [⟨"Counter", "Counter", [("operation","Down"), ("n_bits","BitWidth"), ("load_pin","on"),
    ("en","on"), ("use_rpm","on")], [accepted, if prog then "delay" else "Constant2", enabled]⟩,
   xLogic "Logical" "OR" accepted "Relational1"] ++
  (if qualify then
    [⟨"CounterAdvanced", "Delay", [("latency","1"), ("en","off")], [enabled]⟩,
     xLogic "DueSync" "AND" "Relational" "CounterAdvanced"] else []) ++
  (if prog then
    [xCompare "DelayIsZero" "a=b" "delay" "Constant1",
     xLogic "ZeroDelaySync" "AND" accepted "DelayIsZero",
     xLogic "ProgrammableSync" "OR" due "ZeroDelaySync"] else []) ++
  [⟨"Mux", "Mux", [("arith_type","Signed  (2's comp)"), ("n_bits","8"), ("bin_pt","2"),
    ("latency","0")], ["Constant3","In", if prog then "ProgrammableSync" else due]⟩,
   xCompare "Relational" "a=b" "Constant" "Counter",
   xCompare "Relational1" "a!=b" "Counter" "Constant1"]

structure Generator where
  bitWidth : Nat
  delayLen : Nat
  selectCounter : Bool
  inputs : List String
  nodes : List XBlock
  output : String × String

def generateTimer (cls : Bool) (lag : Nat) (en prog : Bool) : Generator :=
  ⟨generatorWidth cls lag, lag, useCounter lag prog, xInputs en prog,
    xBlocks lag en prog, ("Mux","Out")⟩

theorem fixed_load_fits (cls : Bool) (lag : Nat) (en : Bool) :
    let g := generateTimer cls lag en false
    g.bitWidth = counterWidth lag ∧ g.delayLen = lag ∧
      g.delayLen < 2 ^ g.bitWidth ∧ g.delayLen % (2 ^ g.bitWidth) = lag ∧
      g.selectCounter = decide (lag ≠ 0) := by
  have h := counter_width_capacity lag cls
  exact ⟨h.1, rfl, h.2.2, Nat.mod_eq_of_lt h.2.2, by by_cases h0 : lag = 0 <;> simp [generateTimer, useCounter, h0]⟩

/-- Inputs on each generated clock, including simultaneous due and zero triggers. -/
def generatedPins (lag : Nat) (en prog input enable advanced : Bool) (count delay : Nat) :
    Bool × Nat × Bool × Bool :=
  let sel := useCounter lag prog
  let accepted := input && (!(en && sel) || enable)
  let ce := (accepted || count != 0) && (!en || enable)
  let due := count == 1 && (!(en && sel) || advanced)
  (accepted, if prog then delay else lag, ce,
   if sel then due || (prog && accepted && delay == 0) else input)

theorem generated_fixed_pins (lag count delay : Nat) (input enable advanced : Bool) :
    generatedPins lag false false input enable advanced count delay =
      (input, lag, input || count != 0, timerOutput lag count input) := by
  by_cases h : lag = 0 <;> simp [generatedPins, useCounter, timerOutput, h]

theorem generated_enabled_pins (lag count delay : Nat) (input enable advanced prog : Bool)
    (h : lag ≠ 0 ∨ prog = true) :
    generatedPins lag true prog input enable advanced count delay =
    (input && enable, if prog then delay else lag, (input || count != 0) && enable,
      (count == 1 && advanced) || (prog && input && enable && delay == 0)) := by
  have hs : useCounter lag prog = true := by rcases h with h | h <;> simp [useCounter, h]
  cases enable <;> cases prog <;> simp [generatedPins, hs]

theorem xConstant_unfold (name value width : String) :
    xConstant name value width = (⟨name, "Constant", [("arith_type","Unsigned"), ("const",value), ("n_bits",width),
    ("bin_pt","0"), ("explicit_period","on")], []⟩) := rfl

theorem xLogic_unfold (name op a b : String) :
    xLogic name op a b = (⟨name, "Logical", [("logical_function",op), ("latency","0")], [a,b]⟩) := rfl

theorem xCompare_unfold (name mode a b : String) :
    xCompare name mode a b = (⟨name, "Relational", [("mode",mode), ("latency","0")], [a,b]⟩) := rfl

theorem useCounter_unfold (lag : Nat) (prog : Bool) :
    useCounter lag prog = (!(lag == 0 && !prog)) := rfl

theorem xInputs_unfold (en prog : Bool) :
    xInputs en prog = (["In"] ++ (if en then ["en"] else []) ++ (if prog then ["delay"] else [])) := rfl

theorem xBlocks_unfold (lag : Nat) (en prog : Bool) :
    xBlocks lag en prog =
  (let qualify := en && useCounter lag prog
  let accepted := if qualify then "QualifySync" else "In"
  let enabled := if en then "Logical1" else "Logical"
  let due := if qualify then "DueSync" else "Relational"
  [xConstant "Constant" "1" "BitWidth", xConstant "Constant1" "0" "BitWidth",
   xConstant "Constant2" "DelayLen" "BitWidth", xConstant "Constant3" "UseCounter" "1"] ++
  (if qualify then [xLogic "QualifySync" "AND" "In" "en"] else []) ++
  (if en then [xLogic "Logical1" "AND" "Logical" "en"] else []) ++
  [⟨"Counter", "Counter", [("operation","Down"), ("n_bits","BitWidth"), ("load_pin","on"),
    ("en","on"), ("use_rpm","on")], [accepted, if prog then "delay" else "Constant2", enabled]⟩,
   xLogic "Logical" "OR" accepted "Relational1"] ++
  (if qualify then
    [⟨"CounterAdvanced", "Delay", [("latency","1"), ("en","off")], [enabled]⟩,
     xLogic "DueSync" "AND" "Relational" "CounterAdvanced"] else []) ++
  (if prog then
    [xCompare "DelayIsZero" "a=b" "delay" "Constant1",
     xLogic "ZeroDelaySync" "AND" accepted "DelayIsZero",
     xLogic "ProgrammableSync" "OR" due "ZeroDelaySync"] else []) ++
  [⟨"Mux", "Mux", [("arith_type","Signed  (2's comp)"), ("n_bits","8"), ("bin_pt","2"),
    ("latency","0")], ["Constant3","In", if prog then "ProgrammableSync" else due]⟩,
   xCompare "Relational" "a=b" "Constant" "Counter",
   xCompare "Relational1" "a!=b" "Counter" "Constant1"]) := rfl

theorem generateTimer_unfold (cls : Bool) (lag : Nat) (en prog : Bool) :
    generateTimer cls lag en prog = (⟨generatorWidth cls lag, lag, useCounter lag prog, xInputs en prog,
    xBlocks lag en prog, ("Mux","Out")⟩) := rfl

/-! Resolved MATLAB arrays. Dimension lists are MATLAB size vectors. Finite
components are the exact values after conversion to their MATLAB classes. -/

inductive NumericClass where
  | double | single | int8 | uint8 | int16 | uint16 | int32 | uint32 | int64 | uint64 | logical
  deriving DecidableEq

inductive Part where
  | finite (x : Rat)
  | posInf | negInf | nan
  deriving DecidableEq

structure Scalar where
  re : Part
  im : Part := .finite 0

def partEqual (nanOK : Bool) (x y : Part) : Bool :=
  match x, y with
  | .nan, .nan => nanOK
  | _, _ => decide (x = y)

def scalarEqual (nanOK : Bool) (x y : Scalar) : Bool :=
  partEqual nanOK x.re y.re && partEqual nanOK x.im y.im

def codeUnits (c : Char) : List UInt16 :=
  let n := c.toNat
  if n < 65536 then [n.toUInt16]
  else [((n - 65536) / 1024 + 55296).toUInt16, ((n - 65536) % 1024 + 56320).toUInt16]

def utf16 (s : String) : List UInt16 := s.toList.flatMap codeUnits

inductive Value where
  | numeric (cls : NumericClass) (dims : List Nat) (data : List Scalar)
  | text (s : String)
  | chars (dims : List Nat) (data : List UInt16)
  | string (s : String)
  | cell (dims : List Nat) (items : List Value)

def number (x : Rat) (cls : NumericClass := .double) : Value :=
  .numeric cls [1,1] [{re := .finite x}]

def missing : Value := .numeric .double [1,1] [{re := .nan}]

def rowCell (xs : List Value) : Value := .cell [1,xs.length] xs

def dimensions : Value → List Nat
  | .numeric _ ds _ | .chars ds _ | .cell ds _ => ds
  | .text s => if s.isEmpty then [0,0] else [1,(utf16 s).length]
  | .string _ => [1,1]

def isEmptyValue : Value → Bool
  | .text s => s.isEmpty
  | v => (dimensions v).contains 0

inductive ValueClass where
  | numeric (c : NumericClass)
  | char | string | cell
  deriving DecidableEq

def valueClass : Value → ValueClass
  | .numeric c _ _ => .numeric c
  | .chars .. | .text _ => .char
  | .string _ => .string
  | .cell .. => .cell

/-- Compare names in code units, so explicit char arrays follow the same
path as literal text. No lossy conversion of isolated surrogates. -/
def nameUnits : Value → Option (List UInt16)
  | .text s | .string s => some (utf16 s)
  | .chars [1,n] us => if n = us.length then some us else none
  | .chars [0,0] [] => some []
  | _ => none

def strcmpUnits : Value → Option (List UInt16)
  | .cell [1,1] [v] => nameUnits v
  | v => nameUnits v

def strcmp (a b : Value) : Bool :=
  match a, b with
  | .text x, .text y => x == y
  | _, _ => match strcmpUnits a, strcmpUnits b with
    | some x, some y => x == y
    | _, _ => false

def asNumbers : Value → List Scalar
  | .numeric _ _ xs => xs
  | .chars _ us => us.map fun u => {re := .finite u.toNat}
  | .text s => (utf16 s).map fun u => {re := .finite u.toNat}
  | _ => []

def pairwiseEqual {α : Type} (test : α → α → Bool) (xs ys : List α) : Bool :=
  xs.length == ys.length && (xs.zipWith test ys).all id

mutual
  def arrayEqual (strict nanOK : Bool) (a b : Value) : Bool :=
    (!strict || decide (valueClass a = valueClass b)) &&
    match a, b with
    | .cell ds xs, .cell es ys => ds == es && itemsEqual strict nanOK xs ys
    | .cell .., _ | _, .cell .. => false
    | .string _, _ | _, .string _ => strcmp a b
    | _, _ => dimensions a == dimensions b &&
        pairwiseEqual (scalarEqual nanOK) (asNumbers a) (asNumbers b)

  def itemsEqual (strict nanOK : Bool) : List Value → List Value → Bool
    | [], [] => true
    | x :: xs, y :: ys => arrayEqual strict nanOK x y && itemsEqual strict nanOK xs ys
    | _, _ => false
end

def isequal := arrayEqual false false
def isequaln := arrayEqual false true
def sameValues := arrayEqual true true

theorem recursive_snapshot (ds es : List Nat) (xs ys : List Value) :
    sameValues (.cell ds xs) (.cell es ys) = (ds == es && itemsEqual true true xs ys) := rfl

theorem snapshot_cons (a b : Value) (xs ys : List Value) :
    itemsEqual true true (a :: xs) (b :: ys) =
      (sameValues a b && itemsEqual true true xs ys) := rfl

theorem typed_numeric (a b : NumericClass) (ds es : List Nat) (xs ys : List Scalar) :
    sameValues (.numeric a ds xs) (.numeric b es ys) =
      (decide (a = b) && (ds == es && pairwiseEqual (scalarEqual true) xs ys)) := by
  cases a <;> cases b <;> rfl

theorem numeric_comparison (a b : NumericClass) (ds es : List Nat) (xs ys : List Scalar)
    (nanOK : Bool) :
    arrayEqual false nanOK (.numeric a ds xs) (.numeric b es ys) =
      (ds == es && pairwiseEqual (scalarEqual nanOK) xs ys) := rfl

theorem scalar_shape (x : Rat) (cls : NumericClass) :
    dimensions (number x cls) = [1,1] ∧ dimensions (rowCell [number x cls]) = [1,1] :=
  ⟨rfl, rfl⟩

theorem empty_axes (cls : NumericClass) (left right : List Nat) :
    isEmptyValue (.numeric cls (left ++ 0 :: right) []) = true ∧
    isEmptyValue (.cell (left ++ 0 :: right) []) = true ∧
    isEmptyValue (.chars (left ++ 0 :: right) []) = true := by
  simp [isEmptyValue, dimensions]

theorem component_comparison (nanOK : Bool) (a b : Scalar) :
    scalarEqual nanOK a b =
      ((if a.re = .nan ∧ b.re = .nan then nanOK else decide (a.re = b.re)) &&
       (if a.im = .nan ∧ b.im = .nan then nanOK else decide (a.im = b.im))) := by
  have h : ∀ x y, partEqual nanOK x y =
      (if x = .nan ∧ y = .nan then nanOK else decide (x = y)) := by
    intro x y; cases x <;> cases y <;> rfl
  rw [scalarEqual, h, h]

theorem comparison_boundaries :
    isequal (.text "𝄞") (.chars [1,2] [55348,56606]) = true ∧
    isequal (.text "A") (number 65 .uint64) = true ∧
    isequaln (number 1 .logical) (number 1 .single) = true ∧
    sameValues (number 1 .logical) (number 1 .single) = false ∧
    sameValues (number 3) (.numeric .double [1,1] [⟨.finite 3,.finite 0⟩]) = true ∧
    scalarEqual true ⟨.posInf,.nan⟩ ⟨.negInf,.nan⟩ = false ∧
    scalarEqual true ⟨.posInf,.nan⟩ ⟨.posInf,.nan⟩ = true ∧
    scalarEqual false ⟨.posInf,.nan⟩ ⟨.posInf,.nan⟩ = false ∧
    sameValues (.chars [0,2] []) (.chars [2,0] []) = false ∧
    isEmptyValue (.cell [3,0,2] []) = true ∧ isEmptyValue (.text "") = true := by decide

/-- The first hit and first defaults are separate so a later explicit key
wins over an earlier defaults list. Only odd slots can be keys. -/
structure Matches where
  direct : Option (Option Value)
  fallback : Option (Option Value)

mutual
  def searchArgs (key : Value) : List Value → Matches
    | [] => ⟨none,none⟩
    | [k] => ⟨if strcmp key k then some none else none,
              if strcmp (.text "defaults") k then some none else none⟩
    | k :: v :: rest =>
      let later := searchArgs key rest
      ⟨if strcmp key k then some (some v) else later.direct,
       if strcmp (.text "defaults") k then some (unpackDefaults key v) else later.fallback⟩

  def unpackDefaults (key : Value) : Value → Option Value
    | .cell _ xs =>
      let nested := searchArgs key xs
      (nested.direct.or nested.fallback).getD (some missing)
    | _ => none
end

/-- none denotes invalid indexing/unpacking. An absent key returns double NaN. -/
def getVar (key : Value) (args : List Value) : Option Value :=
  let hits := searchArgs key args
  (hits.direct.or hits.fallback).getD (some missing)

theorem first_name_wins (key v : Value) (rest : List Value) (h : strcmp key key = true) :
    getVar key (key :: v :: rest) = some v := by
  simp only [getVar, searchArgs, h, ↓reduceIte]
  rfl

theorem recursive_defaults (key : Value) (ds : List Nat) (xs : List Value)
    (h : strcmp key (.text "defaults") = false) :
    getVar key [.text "defaults", .cell ds xs] = getVar key xs := by
  simp only [getVar, searchArgs, h]
  rfl

theorem serialized_lookup :
    getVar (.text "x") [.text "y", .text "x", .text "defaults",
      rowCell [.text "defaults", rowCell [.chars [1,1] [120],number 4]]] =
      some (number 4) ∧
    strcmp (.cell [1,1] [.text "y"]) (.chars [1,1] [121]) = true ∧
    strcmp (.cell [1,2] [.text "y", .text "z"]) (.text "y") = false := ⟨rfl, rfl, rfl⟩

theorem codeUnits_unfold (c : Char) :
    codeUnits c = (let n := c.toNat
  if n < 65536 then [n.toUInt16]
  else [((n - 65536) / 1024 + 55296).toUInt16, ((n - 65536) % 1024 + 56320).toUInt16]) := rfl

theorem utf16_unfold (s : String) :
    utf16 s = (s.toList.flatMap codeUnits) := rfl


/-- External results of MaskVariables, raw text and eval_param, keyed by
the corresponding mask name. Only empty supplied values trigger the probe. -/
inductive Probe where
  | literal | blank | failed
  | evaluated (value : Value)

inductive Failure where
  | maskType | evalParam | emptyMaskParam | invalidField | selection
  deriving DecidableEq

abbrev ProbeAt := Value → Probe
abbrev HashCell := Value → Nat

def validateEmpty (probe : ProbeAt) (name supplied : Value) : Option Failure :=
  if isEmptyValue supplied then
    match probe name with
    | .literal | .blank => none
    | .failed => some .evalParam
    | .evaluated actual => if isEmptyValue actual then none else some .emptyMaskParam
  else none

def validateArgs (probe : ProbeAt) : List Value → Option Failure
  | k :: v :: rest => (validateEmpty probe k v).or (validateArgs probe rest)
  | _ => none

abbrev Fields := List (List UInt16 × Value)

/-- Last setfield wins. Non-character names are outside valid field syntax. -/
def setFields : List Value → Option Fields
  | [] => some []
  | [_] => none
  | k :: v :: rest => do
    let key ← nameUnits k
    let tail ← setFields rest
    if tail.any (fun p => p.1 == key) then return tail
    return (key,v) :: tail

structure UserData where
  state : Option Nat
  version : Option Value
  snapshot : Option Value
  parameters : Fields

def libraryData (fields : Fields) : UserData := ⟨none, none, none, fields⟩

def cacheHit (hash : HashCell) (old : UserData) (args : List Value) : Bool :=
  match old.version, old.state, old.snapshot with
  | some ver, some h, some saved =>
      isequal ver (number 3) && h == hash (rowCell args) && sameValues saved (rowCell args)
  | _, _, _ => false

def sameState (probe : ProbeAt) (hash : HashCell) (old : UserData)
    (args : List Value) : Except Failure Bool :=
  match validateArgs probe args with
  | some err => .error err
  | none => .ok (cacheHit hash old args)

theorem validation_first (probe : ProbeAt) (hash : HashCell) (old : UserData)
    (args : List Value) (err : Failure) (h : validateArgs probe args = some err) :
    sameState probe hash old args = .error err := by rw [sameState, h]

theorem cache_requirements (hash : HashCell) (args : List Value) (ver saved : Value)
    (h : Nat) (ps : Fields) :
    cacheHit hash ⟨some h, some ver, some saved, ps⟩ args = true ↔
      isequal ver (number 3) = true ∧ h = hash (rowCell args) ∧
        sameValues saved (rowCell args) = true := by
  simp [cacheHit, and_assoc]

theorem absent_version_misses (hash : HashCell) (args : List Value)
    (state : Option Nat) (snap : Option Value) (ps : Fields) :
    cacheHit hash ⟨state, none, snap, ps⟩ args = false := rfl

theorem hash_collision_misses (ver saved : Value) (ps : Fields) (args : List Value)
    (hash : HashCell) (h : sameValues saved (rowCell args) = false) :
    cacheHit hash ⟨some (hash (rowCell args)), some ver, some saved, ps⟩ args = false := by
  simp [cacheHit, h]

def fieldsEqual (eqv : Value → Value → Bool) (a b : Fields) : Bool :=
  a.length == b.length && a.all fun (k,v) =>
    b.any fun (j,w) => k == j && eqv v w

def optionalEqual : Option Value → Option Value → Bool
  | some a, some b => isequaln a b
  | none, none => true
  | _, _ => false

def dataEqual (a b : UserData) : Bool :=
  a.state == b.state && optionalEqual a.version b.version &&
    optionalEqual a.snapshot b.snapshot && fieldsEqual isequaln a.parameters b.parameters

def sameClasses (a b : Fields) : Bool :=
  fieldsEqual (fun v w => decide (valueClass v = valueClass w)) a b

structure SaveArgs where
  separate : Bool
  key : Value
  params : List Value

def splitKey : List Value → SaveArgs
  | .cell ds xs :: rest => ⟨true, .cell ds xs, rest⟩
  | args => ⟨false, rowCell args, args⟩

def unpackKey : Value → List Value
  | .cell _ xs => xs
  | _ => []

def savedData (library : Bool) (hash : HashCell) (key : Value) (ps : Fields) : UserData :=
  if library then libraryData ps else ⟨some (hash key), some (number 3), some key, ps⟩

inductive Saved where
  | odd | unchanged
  | write (data : UserData)

def saveState (library persistent : Bool) (probe : ProbeAt) (hash : HashCell)
    (old : UserData) (args : List Value) : Except Failure Saved := do
  let a := splitKey args
  if a.params.length % 2 != 0 then return .odd
  let some ps := setFields a.params | throw .invalidField
  let fresh := savedData library hash a.key ps
  if a.separate && persistent && dataEqual old fresh then
    if (← sameState probe hash old (unpackKey a.key)) && sameClasses old.parameters ps then
      return .unchanged
  return .write fresh

theorem saved_snapshot (hash : HashCell) (key : Value) (ps : Fields) :
    savedData false hash key ps = ⟨some (hash key), some (number 3), some key, ps⟩ ∧
    savedData true hash key ps = ⟨none, none, none, ps⟩ := ⟨rfl, rfl⟩

theorem separate_key_save (lib persist : Bool) (probe : ProbeAt) (hash : HashCell)
    (old : UserData) (ds : List Nat) (xs params : List Value) (ps : Fields)
    (even : params.length % 2 = 0) (fields : setFields params = some ps) :
    let fresh := savedData lib hash (.cell ds xs) ps
    saveState lib persist probe hash old (.cell ds xs :: params) =
      if persist && dataEqual old fresh then
        match sameState probe hash old xs with
        | .error e => .error e
        | .ok hit => if hit && sameClasses old.parameters ps then .ok .unchanged else .ok (.write fresh)
      else .ok (.write fresh) := by
  simp [saveState, splitKey, even, fields, unpackKey]
  split
  · cases sameState probe hash old xs <;> rfl
  · rfl

theorem save_examples :
    saveState false true (fun _ => .literal) (fun _ => 7) (libraryData [])
      [.text "odd"] = .ok .odd ∧
    saveState false true (fun _ => .literal) (fun _ => 7)
      (savedData false (fun _ => 7) (rowCell [number 1]) [([120], number 1)])
      [rowCell [number 1], .text "x", number 1] = .ok .unchanged ∧
    saveState false true (fun _ => .literal) (fun _ => 7)
      (savedData false (fun _ => 7) (rowCell [number 1]) [([120], number 1)])
      [rowCell [number 1], .chars [1,1] [120], number 1 .uint8] =
        .ok (.write (savedData false (fun _ => 7) (rowCell [number 1]) [([120],number 1 .uint8)])) :=
  ⟨rfl, rfl, rfl⟩

/-! The edge callback takes x_out before y_in, unlike the mask declaration order. -/
structure EdgeMask where
  edge : Value
  polarity : Value
  xIn : Value
  xOut : Value
  yIn : Value
  yOut : Value

def edgeArgs (m : EdgeMask) : List Value :=
  [.text "edge", m.edge, .text "polarity", m.polarity, .text "x_in", m.xIn,
   .text "x_out", m.xOut, .text "y_in", m.yIn, .text "y_out", m.yOut]

def edgeDefaults : EdgeMask :=
  ⟨.text "Rising", .text "Active High",
   .text "[0,0.08,0.08,0.16,0.16,0.24,0.24,0.32,0.32,0.4]",
   .text "[0.6,0.68,0.68,0.76,0.76,0.84,0.84,0.92,0.92,1]",
   .text "[-1,-1,-1,-1,-1,-1,-1,-1,-1,-1]", .text "[-1,-1,-1,-1,-1,-1,-1,-1,-1,-1]"⟩

def edgeKey (m : EdgeMask) : List Value :=
  .text "defaults" :: rowCell (edgeArgs edgeDefaults) :: edgeArgs m

def childMask (rising : Bool) : EdgeMask :=
  ⟨.text (if rising then "Rising" else "Falling"), .text "Active High",
   .text "[0 0.08 0.08 0.16 0.16 0.24 0.24 0.32 0.32 0.4]",
   .text "[0.6 0.68 0.68 0.76 0.76 0.84 0.84 0.92 0.92 1]",
   .text (if rising then "[-1 -1  1  1  1  1  1  1  1  1]" else "[1  1 -1 -1 -1 -1 -1 -1 -1 -1]"),
   .text "[-1 -1  1  1 -1 -1 -1 -1 -1 -1]"⟩

structure Drawing where
  op : String
  yIn : String
  yOut : String

def selectDrawing (edge polarity : Value) : Option Drawing := do
  let high := strcmp polarity (.text "Active High")
  guard (high || strcmp polarity (.text "Active Low"))
  let out := if high then "[-1 -1  1  1 -1 -1 -1 -1 -1 -1]" else "[1  1 -1 -1  1  1  1  1  1  1]"
  if strcmp edge (.text "Rising") then
    return ⟨if high then "NOR" else "OR", "[-1 -1  1  1  1  1  1  1  1  1]", out⟩
  if strcmp edge (.text "Falling") then
    return ⟨if high then "AND" else "NAND", "[1  1 -1 -1 -1 -1 -1 -1 -1 -1]", out⟩
  guard (strcmp edge (.text "Both"))
  return ⟨if high then "XNOR" else "XOR", "[-1 -1  1  1  1  1 -1 -1 -1 -1]",
    if high then "[-1 -1  1  1 -1 -1  1  1 -1 -1]" else "[1  1 -1 -1  1  1 -1 -1  1  1]"⟩

def drawEdge (m : EdgeMask) : Option Drawing := do
  let edge ← getVar (.text "edge") (edgeKey m)
  let polarity ← getVar (.text "polarity") (edgeKey m)
  selectDrawing edge polarity

def populate (m : EdgeMask) (d : Drawing) : EdgeMask :=
  {m with yIn := .text d.yIn, yOut := .text d.yOut}

def iconReads := ["x_in", "x_out", "y_in", "y_out"]

def callbackOrder (library hit : Bool) : List String :=
  ["check_mask_type", "same_state"] ++
    (if hit then [] else
      ["munge_block"] ++ (if library then [] else ["LinkStatus"]) ++
      ["edge", "polarity", "edge_op", "y_in", "y_out", "AttributesFormatString",
       "save_state", "UserData", "UserDataPersistent"]) ++ iconReads

structure EdgeResult where
  order : List String
  op : String
  data : UserData

def edgeInit (maskType : Value) (library : Bool) (probe : ProbeAt) (hash : HashCell)
    (old : UserData) (stored : String) (m : EdgeMask) : Except Failure EdgeResult := do
  unless strcmp maskType (.text "edge_detect") do throw .maskType
  if ← sameState probe hash old (edgeKey m) then
    return ⟨callbackOrder library true, stored, old⟩
  let some d := drawEdge m | throw .selection
  let .write fresh ← saveState library true probe hash old (edgeKey (populate m d))
    | throw .invalidField
  return ⟨callbackOrder library false, d.op, fresh⟩

theorem edge_validation_first (lib : Bool) (probe : ProbeAt) (hash : HashCell)
    (old : UserData) (stored : String) (m : EdgeMask) (e : Failure)
    (h : validateArgs probe (edgeKey m) = some e) :
    edgeInit (.text "edge_detect") lib probe hash old stored m = .error e := by
  unfold edgeInit
  rw [validation_first probe hash old _ e h]
  rfl

theorem edge_mask_type_first (maskType : Value) (lib : Bool) (probe : ProbeAt) (hash : HashCell)
    (old : UserData) (stored : String) (m : EdgeMask)
    (h : strcmp maskType (.text "edge_detect") = false) :
    edgeInit maskType lib probe hash old stored m = .error .maskType := by
  simp [edgeInit, h]
  rfl

theorem edge_selection_failure (lib : Bool) (probe : ProbeAt) (hash : HashCell)
    (old : UserData) (stored : String) (m : EdgeMask)
    (hmiss : sameState probe hash old (edgeKey m) = .ok false)
    (hdraw : drawEdge m = none) :
    edgeInit (.text "edge_detect") lib probe hash old stored m = .error .selection := by
  unfold edgeInit
  rw [hmiss]
  simp [hdraw]
  rfl

theorem edge_cache_return (lib : Bool) (probe : ProbeAt) (hash : HashCell)
    (old : UserData) (stored : String) (m : EdgeMask)
    (h : sameState probe hash old (edgeKey m) = .ok true) :
    edgeInit (.text "edge_detect") lib probe hash old stored m =
      .ok ⟨["check_mask_type", "same_state", "x_in", "x_out", "y_in", "y_out"], stored, old⟩ := by
  unfold edgeInit
  rw [h]
  rfl

def installedEdge (rising : Bool) (hash : HashCell) (ps : Fields) :=
  edgeInit (.text "edge_detect") true (fun _ => .literal) hash
    (libraryData ps) "NOR" (childMask rising)

theorem installed_edge_contract (rising : Bool) (hash : HashCell) (ps : Fields) :
    installedEdge rising hash ps =
      .ok ⟨["check_mask_type", "same_state", "munge_block", "edge", "polarity", "edge_op",
             "y_in", "y_out", "AttributesFormatString", "save_state", "UserData",
             "UserDataPersistent", "x_in", "x_out", "y_in", "y_out"],
          if rising then "NOR" else "AND",
          libraryData ((setFields (edgeKey (childMask rising))).getD [])⟩ := by
  cases rising <;> rfl

theorem evaluated_empty_rejected (hash : HashCell) (old : UserData) (dims : List Nat)
    (h : dims.contains 0 = true) :
    edgeInit (.text "edge_detect") false (fun _ => .evaluated (number 1)) hash old "NOR"
      {edgeDefaults with edge := .numeric .double dims []} = .error .emptyMaskParam := by
  apply edge_validation_first
  change (validateEmpty _ _ (.numeric .double dims [])).or _ = _
  simp only [validateEmpty, isEmptyValue, dimensions, h, ↓reduceIte]
  rfl

theorem drawing_options :
    (drawEdge (childMask true)).map Drawing.op = some "NOR" ∧
    (drawEdge (childMask false)).map Drawing.op = some "AND" ∧
    (selectDrawing (.text "Both") (.text "Active High")).map Drawing.op = some "XNOR" ∧
    (selectDrawing (.text "Rising") (.text "Active Low")).map Drawing.op = some "OR" ∧
    (selectDrawing (.text "Falling") (.text "Active Low")).map Drawing.op = some "NAND" ∧
    (selectDrawing (.text "Both") (.text "Active Low")).map Drawing.op = some "XOR" ∧
    callbackOrder false false = ["check_mask_type", "same_state", "munge_block", "LinkStatus",
      "edge", "polarity", "edge_op", "y_in", "y_out", "AttributesFormatString", "save_state",
      "UserData", "UserDataPersistent", "x_in", "x_out", "y_in", "y_out"] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem edgeArgs_unfold (m : EdgeMask) :
    edgeArgs m = ([.text "edge", m.edge, .text "polarity", m.polarity, .text "x_in", m.xIn,
   .text "x_out", m.xOut, .text "y_in", m.yIn, .text "y_out", m.yOut]) := rfl

theorem edgeDefaults_unfold  :
    edgeDefaults = (⟨.text "Rising", .text "Active High",
   .text "[0,0.08,0.08,0.16,0.16,0.24,0.24,0.32,0.32,0.4]",
   .text "[0.6,0.68,0.68,0.76,0.76,0.84,0.84,0.92,0.92,1]",
   .text "[-1,-1,-1,-1,-1,-1,-1,-1,-1,-1]", .text "[-1,-1,-1,-1,-1,-1,-1,-1,-1,-1]"⟩) := rfl

theorem edgeKey_unfold (m : EdgeMask) :
    edgeKey m = (.text "defaults" :: rowCell (edgeArgs edgeDefaults) :: edgeArgs m) := rfl

theorem childMask_unfold (rising : Bool) :
    childMask rising = (⟨.text (if rising then "Rising" else "Falling"), .text "Active High",
   .text "[0 0.08 0.08 0.16 0.16 0.24 0.24 0.32 0.32 0.4]",
   .text "[0.6 0.68 0.68 0.76 0.76 0.84 0.84 0.92 0.92 1]",
   .text (if rising then "[-1 -1  1  1  1  1  1  1  1  1]" else "[1  1 -1 -1 -1 -1 -1 -1 -1 -1]"),
   .text "[-1 -1  1  1 -1 -1 -1 -1 -1 -1]"⟩) := rfl

theorem populate_unfold (m : EdgeMask) (d : Drawing) :
    populate m d = ({m with yIn := .text d.yIn, yOut := .text d.yOut}) := rfl


/-- Canonical SID inventory for audit. This does not insert a deletion pass
in the mask callback. -/
def insertHandle (h : Nat) : List Nat → List Nat
  | [] => [h]
  | x :: xs => if h < x then h :: x :: xs else if h = x then x :: xs else x :: insertHandle h xs

def handles (hs : List Nat) := hs.foldr insertHandle []

theorem insert_handle_mem (h k : Nat) (xs : List Nat) :
    k ∈ insertHandle h xs ↔ k = h ∨ k ∈ xs := by
  induction xs with
  | nil => simp [insertHandle]
  | cons x xs ih =>
    rw [insertHandle]
    split
    · simp
    · split
      · subst h; simp
      · simp only [List.mem_cons, ih]; grind

theorem insert_handle_order (h : Nat) (xs : List Nat) (hs : xs.Pairwise (· < ·)) :
    (insertHandle h xs).Pairwise (· < ·) := by
  induction xs with
  | nil => simp [insertHandle]
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.pairwise_cons.mp hs
    rw [insertHandle]
    split
    · apply List.pairwise_cons.mpr
      refine ⟨?_,hs⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | member
      · assumption
      · exact Nat.lt_trans ‹h < x› (hx y member)
    · split
      · exact hs
      · apply List.pairwise_cons.mpr
        refine ⟨?_,ih ht⟩
        intro y hy
        rcases (insert_handle_mem _ _ _).mp hy with rfl | member
        · omega
        · exact hx _ member

theorem handle_inventory (xs : List Nat) :
    (handles xs).Pairwise (· < ·) ∧ ∀ k, k ∈ handles xs ↔ k ∈ xs := by
  induction xs with
  | nil => simp [handles]
  | cons x xs ih =>
    change (insertHandle x (handles xs)).Pairwise _ ∧ ∀ k, k ∈ insertHandle x (handles xs) ↔ _
    exact ⟨insert_handle_order _ _ ih.1, fun k => by rw [insert_handle_mem, ih.2, List.mem_cons]⟩


/-! Saved graph inventory. A wire specifies both block SIDs and both port indices.
Node parameter sets keep the literal workspace expressions in the archive. -/
abbrev Settings := List (String × String)

structure Block where
  sid : Nat
  name : String
  kind : String
  properties : Settings
  parameters : Settings

structure Wire where
  src : Nat
  srcPort : Nat
  dst : Nat
  dstPort : Nat

structure SystemGraph where
  sid : Nat
  nodes : List Block
  wires : List Wire

def parent2Properties : Settings :=
  [("Ports", "[1, 1]"), ("LibraryVersion", "1.4"), ("SourceBlock", "xbsIndex_r4/Gateway Out"),
    ("SourceType", "Xilinx Gateway Out Block")]

theorem parent2Properties_exact :
    parent2Properties =
    [("Ports", "[1, 1]"), ("LibraryVersion", "1.4"), ("SourceBlock", "xbsIndex_r4/Gateway Out"),
    ("SourceType", "Xilinx Gateway Out Block")] := rfl

def parent2Parameters : Settings :=
  [("MultithreadedSim", "auto"), ("inherit_from_input", "off"), ("hdl_port", "on"), ("rows", "1"),
    ("columns", "1"), ("UseAsDAC", "off"), ("DACChannel", "'1'"), ("interface", "None"),
    ("automatic_assignment", "on"), ("address_offset", "hex2dec('00')"), ("intf_name", "''"),
    ("intf_description", "''"), ("timing_constraint", "None"), ("locs_specified", "off"),
    ("LOCs", "\x7b}"), ("io_standard", "\x7b}"), ("xl_use_area", "off"),
    ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"),
    ("block_type", "gatewayout"), ("block_version", "9.2.01")]

theorem parent2Parameters_exact :
    parent2Parameters =
    [("MultithreadedSim", "auto"), ("inherit_from_input", "off"), ("hdl_port", "on"), ("rows", "1"),
    ("columns", "1"), ("UseAsDAC", "off"), ("DACChannel", "'1'"), ("interface", "None"),
    ("automatic_assignment", "on"), ("address_offset", "hex2dec('00')"), ("intf_name", "''"),
    ("intf_description", "''"), ("timing_constraint", "None"), ("locs_specified", "off"),
    ("LOCs", "\x7b}"), ("io_standard", "\x7b}"), ("xl_use_area", "off"),
    ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"),
    ("block_type", "gatewayout"), ("block_version", "9.2.01")] := rfl

def parent6Properties : Settings :=
  [("Ports", "[3, 1]"), ("LibraryVersion", "1.4"), ("SourceBlock", "xbsIndex_r4/Register"),
    ("SourceType", "Xilinx Register Block")]

theorem parent6Properties_exact :
    parent6Properties =
    [("Ports", "[3, 1]"), ("LibraryVersion", "1.4"), ("SourceBlock", "xbsIndex_r4/Register"),
    ("SourceType", "Xilinx Register Block")] := rfl

def parent6Parameters : Settings :=
  [("MultithreadedSim", "auto"), ("init", "0"), ("rst", "on"), ("en", "on"), ("dbl_ovrd", "off"),
    ("xl_use_area", "off"), ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"),
    ("block_type", "register"), ("block_version", "9.2.01")]

theorem parent6Parameters_exact :
    parent6Parameters =
    [("MultithreadedSim", "auto"), ("init", "0"), ("rst", "on"), ("en", "on"), ("dbl_ovrd", "off"),
    ("xl_use_area", "off"), ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"),
    ("block_type", "register"), ("block_version", "9.2.01")] := rfl

def parent7Properties : Settings :=
  [("Ports", "[4]"), ("NumInputPorts", "4"), ("Floating", "off")]

theorem parent7Properties_exact :
    parent7Properties =
    [("Ports", "[4]"), ("NumInputPorts", "4"), ("Floating", "off")] := rfl

def parent13Properties : Settings :=
  [("Ports", "[1, 1]"), ("BackgroundColor", "[0.501961, 1.000000, 0.501961]"),
    ("LibraryVersion", "5.0"), ("UserDataPersistent", "on"),
    ("SourceBlock", "casper_library_misc/edge_detect"), ("SourceType", "edge_detect"),
    ("SourceProductName", "CASPER DSP Blockset")]

theorem parent13Properties_exact :
    parent13Properties =
    [("Ports", "[1, 1]"), ("BackgroundColor", "[0.501961, 1.000000, 0.501961]"),
    ("LibraryVersion", "5.0"), ("UserDataPersistent", "on"),
    ("SourceBlock", "casper_library_misc/edge_detect"), ("SourceType", "edge_detect"),
    ("SourceProductName", "CASPER DSP Blockset")] := rfl

def parent13Parameters : Settings :=
  [("RTWMemSecFuncInitTerm", "Inherit from model"), ("RTWMemSecFuncExecute", "Inherit from model"),
    ("RTWMemSecDataConstants", "Inherit from model"),
    ("RTWMemSecDataInternal", "Inherit from model"),
    ("RTWMemSecDataParameters", "Inherit from model"), ("ContentPreviewEnabled", "off"),
    ("edge", "Falling"), ("polarity", "Active High"),
    ("x_in", "[0 0.08 0.08 0.16 0.16 0.24 0.24 0.32 0.32 0.4]"),
    ("y_in", "[1  1 -1 -1 -1 -1 -1 -1 -1 -1]"),
    ("x_out", "[0.6 0.68 0.68 0.76 0.76 0.84 0.84 0.92 0.92 1]"),
    ("y_out", "[-1 -1  1  1 -1 -1 -1 -1 -1 -1]")]

theorem parent13Parameters_exact :
    parent13Parameters =
    [("RTWMemSecFuncInitTerm", "Inherit from model"), ("RTWMemSecFuncExecute", "Inherit from model"),
    ("RTWMemSecDataConstants", "Inherit from model"),
    ("RTWMemSecDataInternal", "Inherit from model"),
    ("RTWMemSecDataParameters", "Inherit from model"), ("ContentPreviewEnabled", "off"),
    ("edge", "Falling"), ("polarity", "Active High"),
    ("x_in", "[0 0.08 0.08 0.16 0.16 0.24 0.24 0.32 0.32 0.4]"),
    ("y_in", "[1  1 -1 -1 -1 -1 -1 -1 -1 -1]"),
    ("x_out", "[0.6 0.68 0.68 0.76 0.76 0.84 0.84 0.92 0.92 1]"),
    ("y_out", "[-1 -1  1  1 -1 -1 -1 -1 -1 -1]")] := rfl

def parent14Parameters : Settings :=
  [("RTWMemSecFuncInitTerm", "Inherit from model"), ("RTWMemSecFuncExecute", "Inherit from model"),
    ("RTWMemSecDataConstants", "Inherit from model"),
    ("RTWMemSecDataInternal", "Inherit from model"),
    ("RTWMemSecDataParameters", "Inherit from model"), ("ContentPreviewEnabled", "off"),
    ("edge", "Rising"), ("polarity", "Active High"),
    ("x_in", "[0 0.08 0.08 0.16 0.16 0.24 0.24 0.32 0.32 0.4]"),
    ("y_in", "[-1 -1  1  1  1  1  1  1  1  1]"),
    ("x_out", "[0.6 0.68 0.68 0.76 0.76 0.84 0.84 0.92 0.92 1]"),
    ("y_out", "[-1 -1  1  1 -1 -1 -1 -1 -1 -1]")]

theorem parent14Parameters_exact :
    parent14Parameters =
    [("RTWMemSecFuncInitTerm", "Inherit from model"), ("RTWMemSecFuncExecute", "Inherit from model"),
    ("RTWMemSecDataConstants", "Inherit from model"),
    ("RTWMemSecDataInternal", "Inherit from model"),
    ("RTWMemSecDataParameters", "Inherit from model"), ("ContentPreviewEnabled", "off"),
    ("edge", "Rising"), ("polarity", "Active High"),
    ("x_in", "[0 0.08 0.08 0.16 0.16 0.24 0.24 0.32 0.32 0.4]"),
    ("y_in", "[-1 -1  1  1  1  1  1  1  1  1]"),
    ("x_out", "[0.6 0.68 0.68 0.76 0.76 0.84 0.84 0.92 0.92 1]"),
    ("y_out", "[-1 -1  1  1 -1 -1 -1 -1 -1 -1]")] := rfl

def parent15Properties : Settings :=
  [("Ports", "[1, 1]"), ("LibraryVersion", "1.37"), ("SourceBlock", "$bdroot/sync_delay"),
    ("SourceType", "sync_delay")]

theorem parent15Properties_exact :
    parent15Properties =
    [("Ports", "[1, 1]"), ("LibraryVersion", "1.37"), ("SourceBlock", "$bdroot/sync_delay"),
    ("SourceType", "sync_delay")] := rfl

def parent15Parameters : Settings :=
  [("RTWMemSecFuncInitTerm", "Inherit from model"), ("RTWMemSecFuncExecute", "Inherit from model"),
    ("RTWMemSecDataConstants", "Inherit from model"),
    ("RTWMemSecDataInternal", "Inherit from model"),
    ("RTWMemSecDataParameters", "Inherit from model"), ("ContentPreviewEnabled", "off"),
    ("DelayLen", "delay-1")]

theorem parent15Parameters_exact :
    parent15Parameters =
    [("RTWMemSecFuncInitTerm", "Inherit from model"), ("RTWMemSecFuncExecute", "Inherit from model"),
    ("RTWMemSecDataConstants", "Inherit from model"),
    ("RTWMemSecDataInternal", "Inherit from model"),
    ("RTWMemSecDataParameters", "Inherit from model"), ("ContentPreviewEnabled", "off"),
    ("DelayLen", "delay-1")] := rfl

def parent12Properties : Settings :=
  [("VectorParamsAs1DForOutWhenUnconnected", "off")]

theorem parent12Properties_exact :
    parent12Properties =
    [("VectorParamsAs1DForOutWhenUnconnected", "off")] := rfl

def parentNodes : List Block :=
  [⟨1, "in", "Inport", [], []⟩,
   ⟨2, "Gateway Out2", "Reference", parent2Properties, parent2Parameters⟩,
   ⟨3, "Gateway Out3", "Reference", parent2Properties, parent2Parameters⟩,
   ⟨4, "Gateway Out55", "Reference", parent2Properties, parent2Parameters⟩,
   ⟨5, "Gateway Out56", "Reference", parent2Properties, parent2Parameters⟩,
   ⟨6, "Register", "Reference", parent6Properties, parent6Parameters⟩,
   ⟨7, "Scope1", "Scope", parent7Properties, []⟩,
   ⟨13, "negedge", "Reference", parent13Properties, parent13Parameters⟩,
   ⟨14, "posedge3", "Reference", parent13Properties, parent14Parameters⟩,
   ⟨15, "sync_delay", "Reference", parent15Properties, parent15Parameters⟩,
   ⟨16, "sync_delay1", "Reference", parent15Properties, parent15Parameters⟩,
   ⟨12, "out", "Outport", parent12Properties, []⟩]

theorem parentNodes_exact :
    parentNodes =
    [⟨1, "in", "Inport", [], []⟩,
   ⟨2, "Gateway Out2", "Reference", parent2Properties, parent2Parameters⟩,
   ⟨3, "Gateway Out3", "Reference", parent2Properties, parent2Parameters⟩,
   ⟨4, "Gateway Out55", "Reference", parent2Properties, parent2Parameters⟩,
   ⟨5, "Gateway Out56", "Reference", parent2Properties, parent2Parameters⟩,
   ⟨6, "Register", "Reference", parent6Properties, parent6Parameters⟩,
   ⟨7, "Scope1", "Scope", parent7Properties, []⟩,
   ⟨13, "negedge", "Reference", parent13Properties, parent13Parameters⟩,
   ⟨14, "posedge3", "Reference", parent13Properties, parent14Parameters⟩,
   ⟨15, "sync_delay", "Reference", parent15Properties, parent15Parameters⟩,
   ⟨16, "sync_delay1", "Reference", parent15Properties, parent15Parameters⟩,
   ⟨12, "out", "Outport", parent12Properties, []⟩] := rfl

def parentWires : List Wire :=
  [⟨4, 1, 7, 1⟩,
   ⟨5, 1, 7, 2⟩,
   ⟨2, 1, 7, 3⟩,
   ⟨3, 1, 7, 4⟩,
   ⟨1, 1, 13, 1⟩,
   ⟨1, 1, 14, 1⟩,
   ⟨1, 1, 4, 1⟩,
   ⟨14, 1, 15, 1⟩,
   ⟨13, 1, 16, 1⟩,
   ⟨15, 1, 6, 1⟩,
   ⟨15, 1, 6, 3⟩,
   ⟨15, 1, 5, 1⟩,
   ⟨16, 1, 6, 2⟩,
   ⟨16, 1, 2, 1⟩,
   ⟨6, 1, 12, 1⟩,
   ⟨6, 1, 3, 1⟩]

theorem parentWires_exact :
    parentWires =
    [⟨4, 1, 7, 1⟩,
   ⟨5, 1, 7, 2⟩,
   ⟨2, 1, 7, 3⟩,
   ⟨3, 1, 7, 4⟩,
   ⟨1, 1, 13, 1⟩,
   ⟨1, 1, 14, 1⟩,
   ⟨1, 1, 4, 1⟩,
   ⟨14, 1, 15, 1⟩,
   ⟨13, 1, 16, 1⟩,
   ⟨15, 1, 6, 1⟩,
   ⟨15, 1, 6, 3⟩,
   ⟨15, 1, 5, 1⟩,
   ⟨16, 1, 6, 2⟩,
   ⟨16, 1, 2, 1⟩,
   ⟨6, 1, 12, 1⟩,
   ⟨6, 1, 3, 1⟩] := rfl

def parentSystem : SystemGraph :=
  ⟨240, parentNodes, parentWires⟩

theorem parentSystem_exact :
    parentSystem =
    ⟨240, parentNodes, parentWires⟩ := rfl

def timer2Properties : Settings :=
  [("Ports", "[0, 1]"), ("LibraryVersion", "1.4"), ("SourceBlock", "xbsIndex_r4/Constant"),
    ("SourceType", "Xilinx Constant Block Block")]

theorem timer2Properties_exact :
    timer2Properties =
    [("Ports", "[0, 1]"), ("LibraryVersion", "1.4"), ("SourceBlock", "xbsIndex_r4/Constant"),
    ("SourceType", "Xilinx Constant Block Block")] := rfl

def timer2Parameters : Settings :=
  [("MultithreadedSim", "auto"), ("const", "1"), ("gui_display_data_type", "Fixed-point"),
    ("arith_type", "Unsigned"), ("n_bits", "BitWidth"), ("bin_pt", "0"), ("preci_type", "Single"),
    ("exp_width", "8"), ("frac_width", "24"), ("explicit_period", "on"), ("period", "1"),
    ("equ", "P=C"), ("opselect", "C"), ("inp2", "PCIN>>17"), ("opr", "+"), ("inp1", "P"),
    ("carry", "CIN"), ("dbl_ovrd", "off"), ("has_advanced_control", "0"), ("block_type", "constant"),
    ("block_version", "9.1.01")]

theorem timer2Parameters_exact :
    timer2Parameters =
    [("MultithreadedSim", "auto"), ("const", "1"), ("gui_display_data_type", "Fixed-point"),
    ("arith_type", "Unsigned"), ("n_bits", "BitWidth"), ("bin_pt", "0"), ("preci_type", "Single"),
    ("exp_width", "8"), ("frac_width", "24"), ("explicit_period", "on"), ("period", "1"),
    ("equ", "P=C"), ("opselect", "C"), ("inp2", "PCIN>>17"), ("opr", "+"), ("inp1", "P"),
    ("carry", "CIN"), ("dbl_ovrd", "off"), ("has_advanced_control", "0"), ("block_type", "constant"),
    ("block_version", "9.1.01")] := rfl

def timer3Parameters : Settings :=
  [("MultithreadedSim", "auto"), ("const", "0"), ("gui_display_data_type", "Fixed-point"),
    ("arith_type", "Unsigned"), ("n_bits", "BitWidth"), ("bin_pt", "0"), ("preci_type", "Single"),
    ("exp_width", "8"), ("frac_width", "24"), ("explicit_period", "on"), ("period", "1"),
    ("equ", "P=C"), ("opselect", "C"), ("inp2", "PCIN>>17"), ("opr", "+"), ("inp1", "P"),
    ("carry", "CIN"), ("dbl_ovrd", "off"), ("has_advanced_control", "0"), ("block_type", "constant"),
    ("block_version", "9.1.01")]

theorem timer3Parameters_exact :
    timer3Parameters =
    [("MultithreadedSim", "auto"), ("const", "0"), ("gui_display_data_type", "Fixed-point"),
    ("arith_type", "Unsigned"), ("n_bits", "BitWidth"), ("bin_pt", "0"), ("preci_type", "Single"),
    ("exp_width", "8"), ("frac_width", "24"), ("explicit_period", "on"), ("period", "1"),
    ("equ", "P=C"), ("opselect", "C"), ("inp2", "PCIN>>17"), ("opr", "+"), ("inp1", "P"),
    ("carry", "CIN"), ("dbl_ovrd", "off"), ("has_advanced_control", "0"), ("block_type", "constant"),
    ("block_version", "9.1.01")] := rfl

def timer4Parameters : Settings :=
  [("MultithreadedSim", "auto"), ("const", "DelayLen"), ("gui_display_data_type", "Fixed-point"),
    ("arith_type", "Unsigned"), ("n_bits", "BitWidth"), ("bin_pt", "0"), ("preci_type", "Single"),
    ("exp_width", "8"), ("frac_width", "24"), ("explicit_period", "on"), ("period", "1"),
    ("equ", "P=C"), ("opselect", "C"), ("inp2", "PCIN>>17"), ("opr", "+"), ("inp1", "P"),
    ("carry", "CIN"), ("dbl_ovrd", "off"), ("has_advanced_control", "0"), ("block_type", "constant"),
    ("block_version", "9.1.01")]

theorem timer4Parameters_exact :
    timer4Parameters =
    [("MultithreadedSim", "auto"), ("const", "DelayLen"), ("gui_display_data_type", "Fixed-point"),
    ("arith_type", "Unsigned"), ("n_bits", "BitWidth"), ("bin_pt", "0"), ("preci_type", "Single"),
    ("exp_width", "8"), ("frac_width", "24"), ("explicit_period", "on"), ("period", "1"),
    ("equ", "P=C"), ("opselect", "C"), ("inp2", "PCIN>>17"), ("opr", "+"), ("inp1", "P"),
    ("carry", "CIN"), ("dbl_ovrd", "off"), ("has_advanced_control", "0"), ("block_type", "constant"),
    ("block_version", "9.1.01")] := rfl

def timer5Parameters : Settings :=
  [("MultithreadedSim", "auto"), ("const", "UseCounter"), ("gui_display_data_type", "Fixed-point"),
    ("arith_type", "Unsigned"), ("n_bits", "1"), ("bin_pt", "0"), ("preci_type", "Single"),
    ("exp_width", "8"), ("frac_width", "24"), ("explicit_period", "on"), ("period", "1"),
    ("equ", "P=C"), ("opselect", "C"), ("inp2", "PCIN>>17"), ("opr", "+"), ("inp1", "P"),
    ("carry", "CIN"), ("dbl_ovrd", "off"), ("has_advanced_control", "0"), ("block_type", "constant"),
    ("block_version", "9.1.01")]

theorem timer5Parameters_exact :
    timer5Parameters =
    [("MultithreadedSim", "auto"), ("const", "UseCounter"), ("gui_display_data_type", "Fixed-point"),
    ("arith_type", "Unsigned"), ("n_bits", "1"), ("bin_pt", "0"), ("preci_type", "Single"),
    ("exp_width", "8"), ("frac_width", "24"), ("explicit_period", "on"), ("period", "1"),
    ("equ", "P=C"), ("opselect", "C"), ("inp2", "PCIN>>17"), ("opr", "+"), ("inp1", "P"),
    ("carry", "CIN"), ("dbl_ovrd", "off"), ("has_advanced_control", "0"), ("block_type", "constant"),
    ("block_version", "9.1.01")] := rfl

def timer6Properties : Settings :=
  [("Ports", "[3, 1]"), ("LibraryVersion", "1.4"), ("SourceBlock", "xbsIndex_r4/Counter"),
    ("SourceType", "Xilinx Counter Block")]

theorem timer6Properties_exact :
    timer6Properties =
    [("Ports", "[3, 1]"), ("LibraryVersion", "1.4"), ("SourceBlock", "xbsIndex_r4/Counter"),
    ("SourceType", "Xilinx Counter Block")] := rfl

def timer6Parameters : Settings :=
  [("MultithreadedSim", "auto"), ("cnt_type", "Free Running"), ("cnt_to", "Inf"),
    ("operation", "Down"), ("start_count", "0"), ("cnt_by_val", "1"), ("arith_type", "Unsigned"),
    ("n_bits", "BitWidth"), ("bin_pt", "0"), ("load_pin", "on"), ("rst", "off"), ("en", "on"),
    ("explicit_period", "on"), ("period", "1"), ("use_behavioral_HDL", "off"),
    ("implementation", "Fabric"), ("use_rpm", "on"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
    ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"), ("block_type", "counter"),
    ("block_version", "9.1.01")]

theorem timer6Parameters_exact :
    timer6Parameters =
    [("MultithreadedSim", "auto"), ("cnt_type", "Free Running"), ("cnt_to", "Inf"),
    ("operation", "Down"), ("start_count", "0"), ("cnt_by_val", "1"), ("arith_type", "Unsigned"),
    ("n_bits", "BitWidth"), ("bin_pt", "0"), ("load_pin", "on"), ("rst", "off"), ("en", "on"),
    ("explicit_period", "on"), ("period", "1"), ("use_behavioral_HDL", "off"),
    ("implementation", "Fabric"), ("use_rpm", "on"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
    ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"), ("block_type", "counter"),
    ("block_version", "9.1.01")] := rfl

def timer7Properties : Settings :=
  [("Ports", "[2, 1]"), ("LibraryVersion", "1.4"), ("SourceBlock", "xbsIndex_r4/Logical"),
    ("SourceType", "Xilinx Logical Block Block")]

theorem timer7Properties_exact :
    timer7Properties =
    [("Ports", "[2, 1]"), ("LibraryVersion", "1.4"), ("SourceBlock", "xbsIndex_r4/Logical"),
    ("SourceType", "Xilinx Logical Block Block")] := rfl

def timer7Parameters : Settings :=
  [("MultithreadedSim", "auto"), ("logical_function", "OR"), ("inputs", "2"), ("en", "off"),
    ("latency", "0"), ("precision", "Full"), ("arith_type", "Unsigned"), ("n_bits", "8"),
    ("bin_pt", "2"), ("align_bp", "on"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
    ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"), ("block_type", "logical"),
    ("block_version", "9.1.01")]

theorem timer7Parameters_exact :
    timer7Parameters =
    [("MultithreadedSim", "auto"), ("logical_function", "OR"), ("inputs", "2"), ("en", "off"),
    ("latency", "0"), ("precision", "Full"), ("arith_type", "Unsigned"), ("n_bits", "8"),
    ("bin_pt", "2"), ("align_bp", "on"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
    ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"), ("block_type", "logical"),
    ("block_version", "9.1.01")] := rfl

def timer8Properties : Settings :=
  [("Ports", "[3, 1]"), ("LibraryVersion", "1.4"), ("SourceBlock", "xbsIndex_r4/Mux"),
    ("SourceType", "Xilinx Bus Multiplexer Block")]

theorem timer8Properties_exact :
    timer8Properties =
    [("Ports", "[3, 1]"), ("LibraryVersion", "1.4"), ("SourceBlock", "xbsIndex_r4/Mux"),
    ("SourceType", "Xilinx Bus Multiplexer Block")] := rfl

def timer8Parameters : Settings :=
  [("MultithreadedSim", "auto"), ("inputs", "2"), ("en", "off"), ("latency", "0"),
    ("precision", "Full"), ("arith_type", "Signed  (2's comp)"), ("n_bits", "8"), ("bin_pt", "2"),
    ("quantization", "Truncate"), ("overflow", "Wrap"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
    ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"), ("block_type", "mux"),
    ("block_version", "9.1.01")]

theorem timer8Parameters_exact :
    timer8Parameters =
    [("MultithreadedSim", "auto"), ("inputs", "2"), ("en", "off"), ("latency", "0"),
    ("precision", "Full"), ("arith_type", "Signed  (2's comp)"), ("n_bits", "8"), ("bin_pt", "2"),
    ("quantization", "Truncate"), ("overflow", "Wrap"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
    ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"), ("block_type", "mux"),
    ("block_version", "9.1.01")] := rfl

def timer9Properties : Settings :=
  [("Ports", "[2, 1]"), ("LibraryVersion", "1.4"), ("SourceBlock", "xbsIndex_r4/Relational"),
    ("SourceType", "Xilinx Arithmetic Relational Operator Block")]

theorem timer9Properties_exact :
    timer9Properties =
    [("Ports", "[2, 1]"), ("LibraryVersion", "1.4"), ("SourceBlock", "xbsIndex_r4/Relational"),
    ("SourceType", "Xilinx Arithmetic Relational Operator Block")] := rfl

def timer9Parameters : Settings :=
  [("MultithreadedSim", "auto"), ("mode", "a=b"), ("op_type", "Bool"), ("en", "off"),
    ("latency", "0"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
    ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"),
    ("block_type", "relational"), ("block_version", "9.1.01")]

theorem timer9Parameters_exact :
    timer9Parameters =
    [("MultithreadedSim", "auto"), ("mode", "a=b"), ("op_type", "Bool"), ("en", "off"),
    ("latency", "0"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
    ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"),
    ("block_type", "relational"), ("block_version", "9.1.01")] := rfl

def timer10Parameters : Settings :=
  [("MultithreadedSim", "auto"), ("mode", "a!=b"), ("op_type", "Bool"), ("en", "off"),
    ("latency", "0"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
    ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"),
    ("block_type", "relational"), ("block_version", "9.1.01")]

theorem timer10Parameters_exact :
    timer10Parameters =
    [("MultithreadedSim", "auto"), ("mode", "a!=b"), ("op_type", "Bool"), ("en", "off"),
    ("latency", "0"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
    ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"),
    ("block_type", "relational"), ("block_version", "9.1.01")] := rfl

def timer11Properties : Settings :=
  [("Ports", "[]"), ("LibraryVersion", "1.215"), ("SourceBlock", "xbsReplacements_r4/Warning"),
    ("SourceType", "")]

theorem timer11Properties_exact :
    timer11Properties =
    [("Ports", "[]"), ("LibraryVersion", "1.215"), ("SourceBlock", "xbsReplacements_r4/Warning"),
    ("SourceType", "")] := rfl

def timer11Parameters : Settings :=
  [("RTWMemSecFuncInitTerm", "Inherit from model"), ("RTWMemSecFuncExecute", "Inherit from model"),
    ("RTWMemSecDataConstants", "Inherit from model"),
    ("RTWMemSecDataInternal", "Inherit from model"),
    ("RTWMemSecDataParameters", "Inherit from model"), ("ContentPreviewEnabled", "off"),
    ("period", "1")]

theorem timer11Parameters_exact :
    timer11Parameters =
    [("RTWMemSecFuncInitTerm", "Inherit from model"), ("RTWMemSecFuncExecute", "Inherit from model"),
    ("RTWMemSecDataConstants", "Inherit from model"),
    ("RTWMemSecDataInternal", "Inherit from model"),
    ("RTWMemSecDataParameters", "Inherit from model"), ("ContentPreviewEnabled", "off"),
    ("period", "1")] := rfl

def timerNodes : List Block :=
  [⟨1, "In", "Inport", [], []⟩,
   ⟨2, "Constant", "Reference", timer2Properties, timer2Parameters⟩,
   ⟨3, "Constant1", "Reference", timer2Properties, timer3Parameters⟩,
   ⟨4, "Constant2", "Reference", timer2Properties, timer4Parameters⟩,
   ⟨5, "Constant3", "Reference", timer2Properties, timer5Parameters⟩,
   ⟨6, "Counter", "Reference", timer6Properties, timer6Parameters⟩,
   ⟨7, "Logical", "Reference", timer7Properties, timer7Parameters⟩,
   ⟨8, "Mux", "Reference", timer8Properties, timer8Parameters⟩,
   ⟨9, "Relational", "Reference", timer9Properties, timer9Parameters⟩,
   ⟨10, "Relational1", "Reference", timer9Properties, timer10Parameters⟩,
   ⟨11, "warn period Logical0", "Reference", timer11Properties, timer11Parameters⟩,
   ⟨12, "warn period Relational10", "Reference", timer11Properties, timer11Parameters⟩,
   ⟨13, "Out", "Outport", parent12Properties, []⟩]

theorem timerNodes_exact :
    timerNodes =
    [⟨1, "In", "Inport", [], []⟩,
   ⟨2, "Constant", "Reference", timer2Properties, timer2Parameters⟩,
   ⟨3, "Constant1", "Reference", timer2Properties, timer3Parameters⟩,
   ⟨4, "Constant2", "Reference", timer2Properties, timer4Parameters⟩,
   ⟨5, "Constant3", "Reference", timer2Properties, timer5Parameters⟩,
   ⟨6, "Counter", "Reference", timer6Properties, timer6Parameters⟩,
   ⟨7, "Logical", "Reference", timer7Properties, timer7Parameters⟩,
   ⟨8, "Mux", "Reference", timer8Properties, timer8Parameters⟩,
   ⟨9, "Relational", "Reference", timer9Properties, timer9Parameters⟩,
   ⟨10, "Relational1", "Reference", timer9Properties, timer10Parameters⟩,
   ⟨11, "warn period Logical0", "Reference", timer11Properties, timer11Parameters⟩,
   ⟨12, "warn period Relational10", "Reference", timer11Properties, timer11Parameters⟩,
   ⟨13, "Out", "Outport", parent12Properties, []⟩] := rfl

def timerWires : List Wire :=
  [⟨6, 1, 10, 1⟩,
   ⟨6, 1, 9, 2⟩,
   ⟨3, 1, 10, 2⟩,
   ⟨2, 1, 9, 1⟩,
   ⟨4, 1, 6, 2⟩,
   ⟨1, 1, 6, 1⟩,
   ⟨1, 1, 7, 1⟩,
   ⟨1, 1, 8, 2⟩,
   ⟨7, 1, 6, 3⟩,
   ⟨10, 1, 7, 2⟩,
   ⟨9, 1, 8, 3⟩,
   ⟨5, 1, 8, 1⟩,
   ⟨8, 1, 13, 1⟩]

theorem timerWires_exact :
    timerWires =
    [⟨6, 1, 10, 1⟩,
   ⟨6, 1, 9, 2⟩,
   ⟨3, 1, 10, 2⟩,
   ⟨2, 1, 9, 1⟩,
   ⟨4, 1, 6, 2⟩,
   ⟨1, 1, 6, 1⟩,
   ⟨1, 1, 7, 1⟩,
   ⟨1, 1, 8, 2⟩,
   ⟨7, 1, 6, 3⟩,
   ⟨10, 1, 7, 2⟩,
   ⟨9, 1, 8, 3⟩,
   ⟨5, 1, 8, 1⟩,
   ⟨8, 1, 13, 1⟩] := rfl

def timerSystem : SystemGraph :=
  ⟨237, timerNodes, timerWires⟩

theorem timerSystem_exact :
    timerSystem =
    ⟨237, timerNodes, timerWires⟩ := rfl

def edge2Properties : Settings :=
  [("Ports", "[1, 1]"), ("LibraryVersion", "1.4"), ("SourceBlock", "xbsIndex_r4/Delay"),
    ("SourceType", "Xilinx Delay Block")]

theorem edge2Properties_exact :
    edge2Properties =
    [("Ports", "[1, 1]"), ("LibraryVersion", "1.4"), ("SourceBlock", "xbsIndex_r4/Delay"),
    ("SourceType", "Xilinx Delay Block")] := rfl

def edge2Parameters : Settings :=
  [("MultithreadedSim", "auto"), ("rst", "off"), ("en", "off"), ("latency", "1"),
    ("reg_retiming", "off"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
    ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"), ("block_type", "delay"),
    ("block_version", "10.1.3")]

theorem edge2Parameters_exact :
    edge2Parameters =
    [("MultithreadedSim", "auto"), ("rst", "off"), ("en", "off"), ("latency", "1"),
    ("reg_retiming", "off"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
    ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"), ("block_type", "delay"),
    ("block_version", "10.1.3")] := rfl

def edge3Properties : Settings :=
  [("Ports", "[1, 1]"), ("LibraryVersion", "1.4"), ("SourceBlock", "xbsIndex_r4/Inverter"),
    ("SourceType", "Xilinx Inverter Block")]

theorem edge3Properties_exact :
    edge3Properties =
    [("Ports", "[1, 1]"), ("LibraryVersion", "1.4"), ("SourceBlock", "xbsIndex_r4/Inverter"),
    ("SourceType", "Xilinx Inverter Block")] := rfl

def edge3Parameters : Settings :=
  [("MultithreadedSim", "auto"), ("en", "off"), ("latency", "0"), ("dbl_ovrd", "off"),
    ("xl_use_area", "off"), ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"),
    ("block_type", "inv"), ("block_version", "10.1.3")]

theorem edge3Parameters_exact :
    edge3Parameters =
    [("MultithreadedSim", "auto"), ("en", "off"), ("latency", "0"), ("dbl_ovrd", "off"),
    ("xl_use_area", "off"), ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"),
    ("block_type", "inv"), ("block_version", "10.1.3")] := rfl

def edge4Parameters : Settings :=
  [("MultithreadedSim", "auto"), ("logical_function", "NOR"), ("inputs", "2"), ("en", "off"),
    ("latency", "0"), ("precision", "Full"), ("arith_type", "Unsigned"), ("n_bits", "8"),
    ("bin_pt", "2"), ("align_bp", "on"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
    ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"), ("block_type", "logical"),
    ("block_version", "10.1.3")]

theorem edge4Parameters_exact :
    edge4Parameters =
    [("MultithreadedSim", "auto"), ("logical_function", "NOR"), ("inputs", "2"), ("en", "off"),
    ("latency", "0"), ("precision", "Full"), ("arith_type", "Unsigned"), ("n_bits", "8"),
    ("bin_pt", "2"), ("align_bp", "on"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
    ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("has_advanced_control", "0"), ("block_type", "logical"),
    ("block_version", "10.1.3")] := rfl

def edgeNodes : List Block :=
  [⟨1, "in", "Inport", [], []⟩,
   ⟨2, "Delay", "Reference", edge2Properties, edge2Parameters⟩,
   ⟨3, "Inverter", "Reference", edge3Properties, edge3Parameters⟩,
   ⟨4, "edge_op", "Reference", timer7Properties, edge4Parameters⟩,
   ⟨5, "out", "Outport", parent12Properties, []⟩]

theorem edgeNodes_exact :
    edgeNodes =
    [⟨1, "in", "Inport", [], []⟩,
   ⟨2, "Delay", "Reference", edge2Properties, edge2Parameters⟩,
   ⟨3, "Inverter", "Reference", edge3Properties, edge3Parameters⟩,
   ⟨4, "edge_op", "Reference", timer7Properties, edge4Parameters⟩,
   ⟨5, "out", "Outport", parent12Properties, []⟩] := rfl

def edgeWires : List Wire :=
  [⟨2, 1, 4, 2⟩,
   ⟨1, 1, 2, 1⟩,
   ⟨1, 1, 3, 1⟩,
   ⟨4, 1, 5, 1⟩,
   ⟨3, 1, 4, 1⟩]

theorem edgeWires_exact :
    edgeWires =
    [⟨2, 1, 4, 2⟩,
   ⟨1, 1, 2, 1⟩,
   ⟨1, 1, 3, 1⟩,
   ⟨4, 1, 5, 1⟩,
   ⟨3, 1, 4, 1⟩] := rfl

def edgeSystem : SystemGraph :=
  ⟨56, edgeNodes, edgeWires⟩

theorem edgeSystem_exact :
    edgeSystem =
    ⟨56, edgeNodes, edgeWires⟩ := rfl

inductive Subsystem where
  | block (instanceSid : Nat) (system : SystemGraph) (children : List Subsystem)

def savedHierarchy : Subsystem :=
  .block 240 parentSystem [.block 13 edgeSystem [], .block 14 edgeSystem [],
    .block 15 timerSystem [], .block 16 timerSystem []]

mutual
  def systems (path : List Nat) : Subsystem → List (List Nat × SystemGraph)
    | .block sid g kids => (path ++ [sid],g) :: descendants (path ++ [sid]) kids

  def descendants (path : List Nat) : List Subsystem → List (List Nat × SystemGraph)
    | [] => []
    | t :: ts => systems path t ++ descendants path ts
end

def allNodes (t : Subsystem) : List (List Nat × Block) :=
  (systems [] t).flatMap fun (p,g) => g.nodes.map fun b => (p,b)

def allWires (t : Subsystem) : List (List Nat × Wire) :=
  (systems [] t).flatMap fun (p,g) => g.wires.map fun w => (p,w)

theorem systems_unfold (p : List Nat) (sid : Nat) (g : SystemGraph) (kids : List Subsystem) :
    systems p (.block sid g kids) = (p ++ [sid],g) :: descendants (p ++ [sid]) kids := rfl

theorem descendants_unfold (p : List Nat) (t : Subsystem) (ts : List Subsystem) :
    descendants p [] = [] ∧ descendants p (t :: ts) = systems p t ++ descendants p ts := ⟨rfl,rfl⟩

theorem hierarchy_exact :
    systems [] savedHierarchy = [([240],parentSystem), ([240,13],edgeSystem), ([240,14],edgeSystem),
      ([240,15],timerSystem), ([240,16],timerSystem)] := rfl

theorem recursive_nodes_exact :
    allNodes savedHierarchy =
      parentNodes.map (fun b => ([240],b)) ++ edgeNodes.map (fun b => ([240,13],b)) ++
      edgeNodes.map (fun b => ([240,14],b)) ++ timerNodes.map (fun b => ([240,15],b)) ++
      timerNodes.map (fun b => ([240,16],b)) ∧ (allNodes savedHierarchy).length = 48 := ⟨rfl,rfl⟩

theorem recursive_wires_exact :
    allWires savedHierarchy =
      parentWires.map (fun w => ([240],w)) ++ edgeWires.map (fun w => ([240,13],w)) ++
      edgeWires.map (fun w => ([240,14],w)) ++ timerWires.map (fun w => ([240,15],w)) ++
      timerWires.map (fun w => ([240,16],w)) ∧ (allWires savedHierarchy).length = 52 := ⟨rfl,rfl⟩

def inventory (g : SystemGraph) := handles (g.nodes.map Block.sid)

theorem sid_inventory :
    inventory parentSystem = [1,2,3,4,5,6,7,12,13,14,15,16] ∧
    inventory edgeSystem = [1,2,3,4,5] ∧ inventory timerSystem = [1,2,3,4,5,6,7,8,9,10,11,12,13] ∧
    handles [16,13,15,14,13,15] = [13,14,15,16] := ⟨rfl,rfl,rfl,rfl⟩

def parameter (g : SystemGraph) (sid : Nat) (key : String) : Option String := do
  let b ← g.nodes.find? fun b => b.sid == sid
  b.parameters.lookup key

def feeding (g : SystemGraph) (sid port : Nat) : Option Nat := do
  let w ← g.wires.find? fun w => w.dst == sid && w.dstPort == port
  guard (w.srcPort == 1)
  return w.src

def maskAt (g : SystemGraph) (sid : Nat) : Option EdgeMask := do
  let arg := fun k => (parameter g sid k).map Value.text
  return ⟨← arg "edge", ← arg "polarity", ← arg "x_in", ← arg "x_out", ← arg "y_in", ← arg "y_out"⟩

theorem instance_masks :
    maskAt parentSystem 13 = some (childMask false) ∧
    maskAt parentSystem 14 = some (childMask true) := ⟨rfl,rfl⟩

def resolveOperator (g : SystemGraph) (timer : Nat) (hash : HashCell) : Option EdgeOperator := do
  let sid ← feeding g timer 1
  guard (feeding g sid 1 == some 1)
  let m ← maskAt g sid
  let stored ← parameter edgeSystem 4 "logical_function"
  let .ok result := edgeInit (.text "edge_detect") true (fun _ => .literal) hash
      (libraryData []) stored m | none
  match result.op with
  | "NOR" => some .nor
  | "AND" => some .and
  | _ => none

def registerSource (g : SystemGraph) (port : Nat) : Option TimerSide :=
  match feeding g 6 port with
  | some 15 => some .rising
  | some 16 => some .falling
  | _ => none

def compileParent (g : SystemGraph) (hash : HashCell) (delay : Int) : Option Circuit := do
  let lag ← resolveDelay delay
  guard (parameter g 15 "DelayLen" == some "delay-1" && parameter g 16 "DelayLen" == some "delay-1")
  guard (parameter g 6 "rst" == some "on" && parameter g 6 "en" == some "on")
  guard (feeding g 12 1 == some 6)
  return ⟨← resolveOperator g 15 hash, ← resolveOperator g 16 hash, lag, lag,
    ← registerSource g 1, ← registerSource g 2, ← registerSource g 3, (← parameter g 6 "init") != "0"⟩

def parentDefault : Int := 10
def timerDefault : Nat := 4

theorem compile_parent (delay : Int) (hash : HashCell) :
    compileParent parentSystem hash delay = (resolveDelay delay).map sourceCircuit := by
  unfold compileParent
  cases resolveDelay delay <;> rfl

theorem registerSource_failure (g : SystemGraph) (port : Nat)
    (h : feeding g 6 port ≠ some 15 ∧ feeding g 6 port ≠ some 16) :
    registerSource g port = none := by
  unfold registerSource
  cases hfeed : feeding g 6 port with
  | none => rfl
  | some n =>
    cases n with
    | zero => rfl
    | succ k =>
      match k with
      | 14 => exact absurd hfeed h.1
      | 15 => exact absurd hfeed h.2
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 => rfl
      | n + 16 => rfl

theorem resolveOperator_failure (g : SystemGraph) (timer : Nat) (hash : HashCell)
    (h : feeding g timer 1 = none ∨
         (∃ sid, feeding g timer 1 = some sid ∧
           (feeding g sid 1 ≠ some 1 ∨
            maskAt g sid = none ∨
            (∃ m err, maskAt g sid = some m ∧
              edgeInit (.text "edge_detect") true (fun _ => .literal) hash
                (libraryData []) "NOR" m = .error err)))) :
    resolveOperator g timer hash = none := by
  unfold resolveOperator
  rcases h with hnone | ⟨sid, hsid, hbody⟩
  · simp [hnone]
  · simp only [hsid]
    rcases hbody with hfeed | hmask | ⟨m, err, hm, herr⟩
    · simp [guard, hfeed]
    · simp [guard, hmask]
    · have hstored : parameter edgeSystem 4 "logical_function" = some "NOR" := rfl
      by_cases hfeed : feeding g sid 1 = some 1
      · simp [guard, hfeed, hm, hstored, herr]
      · simp [guard, hfeed]

theorem compile_parent_parameter_failure (g : SystemGraph) (hash : HashCell) (delay : Int)
    (h : parameter g 15 "DelayLen" ≠ some "delay-1" ∨
         parameter g 16 "DelayLen" ≠ some "delay-1" ∨
         parameter g 6 "rst" ≠ some "on" ∨
         parameter g 6 "en" ≠ some "on" ∨
         parameter g 6 "init" = none) :
    compileParent g hash delay = none := by
  unfold compileParent
  cases resolveDelay delay with
  | none => rfl
  | some lag =>
    rcases h with h15 | h16 | hrst | hen | hinit
    · simp [guard, h15]
    · simp [guard, h16]
    · simp [guard, hrst]
    · simp [guard, hen]
    · simp only [hinit]
      cases (parameter g 15 "DelayLen" == some "delay-1" &&
             parameter g 16 "DelayLen" == some "delay-1") <;>
      cases (parameter g 6 "rst" == some "on" && parameter g 6 "en" == some "on") <;>
      cases (feeding g 12 1 == some 6) <;>
      cases resolveOperator g 15 hash <;>
      cases resolveOperator g 16 hash <;>
      cases registerSource g 1 <;>
      cases registerSource g 2 <;>
      cases registerSource g 3 <;> rfl

theorem compile_parent_routing_failure (g : SystemGraph) (hash : HashCell) (delay : Int)
    (h : feeding g 12 1 ≠ some 6 ∨
         registerSource g 1 = none ∨
         registerSource g 2 = none ∨
         registerSource g 3 = none) :
    compileParent g hash delay = none := by
  unfold compileParent
  cases resolveDelay delay with
  | none => rfl
  | some lag =>
    rcases h with hout | hr1 | hr2 | hr3
    · simp [guard, hout]
    · simp only [hr1]
      cases (parameter g 15 "DelayLen" == some "delay-1" &&
             parameter g 16 "DelayLen" == some "delay-1") <;>
      cases (parameter g 6 "rst" == some "on" && parameter g 6 "en" == some "on") <;>
      cases (feeding g 12 1 == some 6) <;>
      cases resolveOperator g 15 hash <;>
      cases resolveOperator g 16 hash <;> rfl
    · simp only [hr2]
      cases (parameter g 15 "DelayLen" == some "delay-1" &&
             parameter g 16 "DelayLen" == some "delay-1") <;>
      cases (parameter g 6 "rst" == some "on" && parameter g 6 "en" == some "on") <;>
      cases (feeding g 12 1 == some 6) <;>
      cases resolveOperator g 15 hash <;>
      cases resolveOperator g 16 hash <;>
      cases registerSource g 1 <;> rfl
    · simp only [hr3]
      cases (parameter g 15 "DelayLen" == some "delay-1" &&
             parameter g 16 "DelayLen" == some "delay-1") <;>
      cases (parameter g 6 "rst" == some "on" && parameter g 6 "en" == some "on") <;>
      cases (feeding g 12 1 == some 6) <;>
      cases resolveOperator g 15 hash <;>
      cases resolveOperator g 16 hash <;>
      cases registerSource g 1 <;>
      cases registerSource g 2 <;> rfl

theorem compile_parent_topology_failure (g : SystemGraph) (hash : HashCell) (delay : Int)
    (h : resolveOperator g 15 hash = none ∨ resolveOperator g 16 hash = none) :
    compileParent g hash delay = none := by
  unfold compileParent
  cases resolveDelay delay with
  | none => rfl
  | some lag =>
    rcases h with h15 | h16
    · simp only [h15]
      cases (parameter g 15 "DelayLen" == some "delay-1" &&
             parameter g 16 "DelayLen" == some "delay-1") <;>
      cases (parameter g 6 "rst" == some "on" && parameter g 6 "en" == some "on") <;>
      cases (feeding g 12 1 == some 6) <;> rfl
    · simp only [h16]
      cases (parameter g 15 "DelayLen" == some "delay-1" &&
             parameter g 16 "DelayLen" == some "delay-1") <;>
      cases (parameter g 6 "rst" == some "on" && parameter g 6 "en" == some "on") <;>
      cases (feeding g 12 1 == some 6) <;>
      cases resolveOperator g 15 hash <;> rfl

theorem default_circuit (hash : HashCell) :
    parentDefault = 10 ∧ timerDefault = 4 ∧
    compileParent parentSystem hash parentDefault = some (sourceCircuit 9) := by
  rw [compile_parent]
  exact ⟨rfl,rfl,rfl⟩

theorem allNodes_unfold (t : Subsystem) :
    allNodes t = ((systems [] t).flatMap fun (p,g) => g.nodes.map fun b => (p,b)) := rfl

theorem allWires_unfold (t : Subsystem) :
    allWires t = ((systems [] t).flatMap fun (p,g) => g.wires.map fun w => (p,w)) := rfl


theorem compiled_run (lag : Nat) (hash : HashCell) (r f : Bool) (input : Nat → Bool) (t : Nat) :
    (compileParent parentSystem hash (Int.ofNat lag + 1)).map
      (fun c => runCircuit c r f input t) = some (run lag r f input t) := by
  rw [compile_parent, resolveDelay_of_lag]
  rfl

theorem validation_branches (k v actual : Value) :
    validateEmpty (fun _ => .literal) k v = none ∧
    validateEmpty (fun _ => .blank) k v = none ∧
    validateEmpty (fun _ => .failed) k v =
      (if isEmptyValue v then some .evalParam else none) ∧
    validateEmpty (fun _ => .evaluated actual) k v =
      (if isEmptyValue v && !isEmptyValue actual then some .emptyMaskParam else none) := by
  cases h : isEmptyValue v <;> cases g : isEmptyValue actual <;> simp [validateEmpty, h, g]

theorem typed_version_gate :
    cacheHit (fun _ => 4) ⟨some 4, some (number 3 .uint32), some (rowCell []), []⟩ [] = true ∧
    cacheHit (fun _ => 4) ⟨some 4, some (.chars [1,1] [3]), some (rowCell []), []⟩ [] = true ∧
    cacheHit (fun _ => 4) ⟨some 4, some (number 2), some (rowCell []), []⟩ [] = false ∧
    cacheHit (fun _ => 4) ⟨some 5, some (number 3), some (rowCell []), []⟩ [] = false ∧
    sameValues (rowCell [rowCell [number 1]]) (rowCell [rowCell [number 1 .uint64]]) = false ∧
    isequaln (rowCell [rowCell [number 1]]) (rowCell [rowCell [number 1 .uint64]]) = true ∧
    isequal missing missing = false ∧ sameValues missing missing = true := by decide

theorem defaults_precedence (x y : Value) :
    getVar (.text "edge") [.text "defaults",rowCell [.text "edge",x],.text "edge",y] = some y ∧
    getVar (.text "edge") [.text "defaults",rowCell [.text "edge",x],
      .text "defaults",rowCell [.text "edge",y]] = some x ∧
    getVar (.text "edge") [.text "other",.text "edge"] = some missing ∧
    getVar (.text "edge") [.text "edge"] = none ∧
    getVar (.text "edge") [.text "defaults",number 0] = none := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem char_name_equivalence (s : String) :
    nameUnits (.chars [1,(utf16 s).length] (utf16 s)) = nameUnits (.text s) := by
  simp [nameUnits]

theorem utf16_boundaries :
    utf16 "a" = [97] ∧ utf16 "😀" = [55357,56832] ∧
    dimensions (.text "a😀") = [1,3] ∧ dimensions (.text "") = [0,0] ∧
    dimensions (.string "") = [1,1] ∧
    sameValues (.text "😀") (.chars [1,2] [55357,56832]) = true ∧
    sameValues (.text "😀") (.chars [2,1] [55357,56832]) = false ∧
    sameValues (.text "a") (.string "a") = false ∧
    isequal (.text "a") (.string "a") = true := by decide

end Casper.WindowDelay
