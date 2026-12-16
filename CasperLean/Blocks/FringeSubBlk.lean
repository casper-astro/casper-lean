import Std

/-!
Resolved, synchronous semantics of the pinned static Fringe_sub_blk subsystem.
The integer input theta is a resolved load-port code, not a MATLAB real value.
Vendor control priorities are explicit parameters; delay startup is zero-filled.
The independent history model counts events without finite-width registers and
records the last effective phase load and subsequent unit increments.
-/

namespace Casper.FringeSubBlk

inductive Priority where
  | controlFirst
  | enableFirst
  deriving DecidableEq, Repr

structure Policies where
  cycleReset : Priority := .controlFirst
  pulseReset : Priority := .controlFirst
  phaseLoad : Priority := .enableFirst
  deriving DecidableEq, Repr

structure Config where
  channelBits : Nat
  channelTarget : Nat
  thetaBits : Nat
  thetaBinaryBits : Int
  cycleBits : Nat
  pulseBits : Nat
  pulseTarget : Nat
  deriving DecidableEq, Repr

def modulus (bits : Nat) : Int := (2 : Int) ^ bits

def word (bits : Nat) (value : Int) : Int := value % modulus bits

def channelTargetWord (c : Config) : Int := word c.channelBits c.channelTarget

def pulseTargetWord (c : Config) : Int := word c.pulseBits c.pulseTarget

def signed (bits : Nat) (value : Int) : Int :=
  if 2 * word bits value < modulus bits then word bits value
  else word bits value - modulus bits

/-- Every rational rate is allowed; finite fixed-point rates form a subset.
The strictly positive denominator avoids partial arithmetic. -/
structure Rate where
  numerator : Int
  denominatorPred : Nat := 0
  deriving DecidableEq, Repr

def Rate.denominator (rate : Rate) : Int := (rate.denominatorPred : Int) + 1

def Rate.matches (rate : Rate) (count : Int) : Bool :=
  rate.numerator == count * rate.denominator

def Rate.nonzero (rate : Rate) : Bool := rate.numerator != 0

def zeroRate : Rate := ⟨0, 0⟩

structure Input where
  sync : Bool
  theta : Int
  enTheta : Bool
  rate : Rate
  deriving DecidableEq, Repr

def idleInput : Input := ⟨false, 0, false, zeroRate⟩

/-- Exactly the registers in the chosen primitive model; no event labels or
contract witnesses are stored by the implementation. -/
structure State where
  channel : Int
  cycle : Int
  rate : Rate
  previousEqual : Bool
  pulse : Int
  previousEn : Bool
  loadDelay : Bool
  syncDelay : Bool
  phase : Int
  delayOne : Int
  delayTwo : Int
  deriving DecidableEq, Repr

def initial : State := ⟨0, 0, zeroRate, false, 0, false, false, false, 0, 0, 0⟩

def rising (current previous : Bool) : Bool := current && !previous

def controlFires (priority : Priority) (control enable : Bool) : Bool :=
  match priority with
  | .controlFirst => control
  | .enableFirst => enable && control

/-- A finite unsigned resettable counter, including both resolved priorities. -/
def resetCounter (priority : Priority) (bits : Nat) (old : Int)
    (reset enable : Bool) : Int :=
  match priority with
  | .controlFirst => if reset then 0 else if enable then word bits (old + 1) else old
  | .enableFirst => if enable then (if reset then 0 else word bits (old + 1)) else old

/-- A finite unsigned loadable counter; a load samples the current payload. -/
def loadCounter (priority : Priority) (bits : Nat) (old payload : Int)
    (load enable : Bool) : Int :=
  match priority with
  | .controlFirst => if load then word bits payload else if enable then word bits (old + 1) else old
  | .enableFirst => if enable then (if load then word bits payload else word bits (old + 1)) else old

def equality (state : State) : Bool := state.rate.matches state.cycle

def rateEdge (state : State) : Bool := rising (equality state) state.previousEqual

def channelEnd (c : Config) (state : State) : Bool := state.channel == channelTargetWord c

def pulseActive (c : Config) (state : State) : Bool := state.pulse != pulseTargetWord c

def phaseEnable (state : State) (input : Input) : Bool :=
  if input.rate.nonzero then state.syncDelay || rateEdge state else state.loadDelay

def effectiveLoad (policies : Policies) (state : State) (input : Input) : Bool :=
  controlFires policies.phaseLoad state.loadDelay (phaseEnable state input)

/-- Direct primitive composition of the source graph, evaluated before the clock.
The source graph and port correspondence are recorded by FringeSubBlkSource. -/
def step (c : Config) (policies : Policies) (state : State) (input : Input) : State :=
  { channel := resetCounter .controlFirst c.channelBits state.channel input.sync true
    cycle := resetCounter policies.cycleReset c.cycleBits state.cycle
      (input.sync || rateEdge state) (channelEnd c state)
    rate := if input.sync then input.rate else state.rate
    previousEqual := equality state
    pulse := resetCounter policies.pulseReset c.pulseBits state.pulse
      (rising input.enTheta state.previousEn) (pulseActive c state)
    previousEn := input.enTheta
    loadDelay := input.sync && pulseActive c state
    syncDelay := input.sync
    phase := loadCounter policies.phaseLoad c.thetaBits state.phase input.theta
      state.loadDelay (phaseEnable state input)
    delayOne := state.phase
    delayTwo := state.delayOne }

def run (c : Config) (policies : Policies) (inputs : Nat → Input) : Nat → State
  | 0 => initial
  | t + 1 => step c policies (run c policies inputs t) (inputs t)

structure Output where
  code : Int
  width : Nat
  binaryPoint : Int
  deriving DecidableEq, Repr

def output (c : Config) (state : State) : Output :=
  ⟨signed c.thetaBits state.delayTwo, c.thetaBits, c.thetaBinaryBits⟩

def execute (c : Config) (policies : Policies) (inputs : Nat → Input) (t : Nat) : Output :=
  output c (run c policies inputs t)

/-! Independent event accounting. These definitions do not call step or run.
Unbounded service counts are reduced only when compared to a source word.
The phase value is the last load code plus a count, rather than an iterated
finite-width addition. Delay timing is specified by sampling at t-2. -/

inductive Action where
  | load (clock : Nat) (payload : Int)
  | increment
  | hold
  deriving DecidableEq, Repr

structure Ledger where
  loadClock : Option Nat
  seed : Int
  increments : Nat
  deriving DecidableEq, Repr

def emptyLedger : Ledger := ⟨none, 0, 0⟩

def Ledger.total (ledger : Ledger) : Int := ledger.seed + (ledger.increments : Int)

def account (ledger : Ledger) (action : Action) : Ledger :=
  match action with
  | .load clock payload => ⟨some clock, payload, 0⟩
  | .increment => { ledger with increments := ledger.increments + 1 }
  | .hold => ledger

def countEvents (priority : Priority) (count : Nat) (reset enable : Bool) : Nat :=
  if controlFires priority reset enable then 0 else if enable then count + 1 else count

structure History where
  channelClocks : Nat
  cycleEvents : Nat
  pulseEvents : Nat
  sampledRate : Rate
  previousEquality : Bool
  previousEnable : Bool
  previousQualifiedSync : Bool
  previousSync : Bool
  ledger : Ledger
  deriving DecidableEq, Repr

def emptyHistory : History := ⟨0, 0, 0, zeroRate, false, false, false, false, emptyLedger⟩

def historyEquality (c : Config) (history : History) : Bool :=
  history.sampledRate.matches (word c.cycleBits history.cycleEvents)

def historyEdge (c : Config) (history : History) : Bool :=
  historyEquality c history && !history.previousEquality

def historyChannelEnd (c : Config) (history : History) : Bool :=
  word c.channelBits history.channelClocks == channelTargetWord c

def historyPulseActive (c : Config) (history : History) : Bool :=
  word c.pulseBits history.pulseEvents != pulseTargetWord c

def historyPhaseEnable (c : Config) (history : History) (input : Input) : Bool :=
  if input.rate.nonzero then history.previousSync || historyEdge c history
  else history.previousQualifiedSync

def historyLoad (c : Config) (policies : Policies) (history : History) (input : Input) : Bool :=
  controlFires policies.phaseLoad history.previousQualifiedSync (historyPhaseEnable c history input)

def historyAction (c : Config) (policies : Policies) (t : Nat) (history : History)
    (input : Input) : Action :=
  if historyLoad c policies history input then .load t input.theta
  else if historyPhaseEnable c history input then .increment else .hold

def historyStep (c : Config) (policies : Policies) (t : Nat) (history : History)
    (input : Input) : History :=
  { channelClocks := if input.sync then 0 else history.channelClocks + 1
    cycleEvents := countEvents policies.cycleReset history.cycleEvents
      (input.sync || historyEdge c history) (historyChannelEnd c history)
    pulseEvents := countEvents policies.pulseReset history.pulseEvents
      (input.enTheta && !history.previousEnable) (historyPulseActive c history)
    sampledRate := if input.sync then input.rate else history.sampledRate
    previousEquality := historyEquality c history
    previousEnable := input.enTheta
    previousQualifiedSync := input.sync && historyPulseActive c history
    previousSync := input.sync
    ledger := account history.ledger (historyAction c policies t history input) }

def history (c : Config) (policies : Policies) (inputs : Nat → Input) : Nat → History
  | 0 => emptyHistory
  | t + 1 => historyStep c policies t (history c policies inputs t) (inputs t)

def expectedPhase (c : Config) (h : History) : Int := word c.thetaBits h.ledger.total

def specification (c : Config) (policies : Policies) (inputs : Nat → Input) (t : Nat) : Output :=
  ⟨if t < 2 then 0 else signed c.thetaBits (history c policies inputs (t - 2)).ledger.total,
    c.thetaBits, c.thetaBinaryBits⟩

structure Corresponds (c : Config) (state : State) (h : History) : Prop where
  channel : state.channel = word c.channelBits h.channelClocks
  cycle : state.cycle = word c.cycleBits h.cycleEvents
  pulse : state.pulse = word c.pulseBits h.pulseEvents
  rate : state.rate = h.sampledRate
  equalMemory : state.previousEqual = h.previousEquality
  enableMemory : state.previousEn = h.previousEnable
  qualifiedSync : state.loadDelay = h.previousQualifiedSync
  syncMemory : state.syncDelay = h.previousSync
  phase : state.phase = expectedPhase c h

def defaultConfig : Config := ⟨9, 511, 20, 17, 17, 5, 27⟩

def defaultPolicies : Policies := {}

/-- The formal interface is total. Vendor admissibility of zero-width words,
source expression evaluation, and nonintegral Constant conversion are separate. -/
def Supported (c : Config) : Prop :=
  (c.channelTarget : Int) < modulus c.channelBits ∧
  (c.pulseTarget : Int) < modulus c.pulseBits

/-! Resolved mask values in edge_detect_init and its state helpers.
Matrix entries are exact real values or IEEE exceptional values. A cell
stores its dimensions and a column-major spine (cons / nil). Restrict
external inputs to well-formed arrays, class labels and name/value pairs.
This representation makes scalar and singleton matrix shapes identical. -/

inductive MaskNumber where
  | finite (value : Rat)
  | nan | posInf | negInf
  deriving DecidableEq

inductive MaskValue where
  | matrix (cls : String) (rows cols : Nat) (data : List MaskNumber)
  | cell (rows cols : Nat) (items : MaskValue)
  | cons (item rest : MaskValue)
  | nil
  deriving DecidableEq

def maskScalar (cls : String) (n : Nat) : MaskValue :=
  .matrix cls 1 1 [.finite n]

def maskText (s : String) : MaskValue :=
  .matrix "char" (if s.isEmpty then 0 else 1) s.length
    (s.toList.map fun ch => .finite ch.toNat)

def cellRow (xs : List MaskValue) : MaskValue :=
  .cell (if xs.isEmpty then 0 else 1) xs.length (xs.foldr MaskValue.cons .nil)

/-- MATLAB numeric, logical and char arrays can agree across classes.
Preserve every dimension, cell boundary and entry, including NaN positions. -/
def untypedValue : MaskValue → MaskValue
  | .matrix _ r c xs => .matrix "double" r c xs
  | .cell r c xs => .cell r c (untypedValue xs)
  | .cons v vs => .cons (untypedValue v) (untypedValue vs)
  | .nil => .nil

def hasNaN : MaskValue → Bool
  | .matrix _ _ _ xs => xs.contains .nan
  | .cell _ _ xs => hasNaN xs
  | .cons v vs => hasNaN v || hasNaN vs
  | .nil => false

def isequaln (a b : MaskValue) : Bool := decide (untypedValue a = untypedValue b)

def isequal (a b : MaskValue) : Bool := isequaln a b && !hasNaN a && !hasNaN b

/-- Class and size comparison at every level plus leaf isequaln is precisely
structural equality for these canonical typed values (including paired NaNs). -/
def sameValues (a b : MaskValue) : Bool := decide (a = b)

theorem scalar_shape (cls : String) (n : Nat) :
    maskScalar cls n = .matrix cls 1 1 [.finite n] := rfl

theorem cell_row_shape (v : MaskValue) (vs : List MaskValue) :
    cellRow (v :: vs) = .cell 1 (vs.length + 1)
      (.cons v (vs.foldr MaskValue.cons .nil)) := rfl

theorem typed_array_iff (a b : String) (r c s d : Nat) (xs ys : List MaskNumber) :
    sameValues (.matrix a r c xs) (.matrix b s d ys) = true ↔
      a = b ∧ r = s ∧ c = d ∧ xs = ys := by simp [sameValues]

theorem typed_cell_iff (r c s d : Nat) (x y xs ys : MaskValue) :
    sameValues (.cell r c (.cons x xs)) (.cell s d (.cons y ys)) = true ↔
      r = s ∧ c = d ∧ x = y ∧ xs = ys := by simp [sameValues]

theorem numeric_comparison_iff (a b : String) (r c s d : Nat) (xs ys : List MaskNumber) :
    isequaln (.matrix a r c xs) (.matrix b s d ys) = true ↔
      r = s ∧ c = d ∧ xs = ys := by simp [isequaln, untypedValue]

theorem char_codes_exact (s : String) :
    maskText s = .matrix "char" (if s.length = 0 then 0 else 1) s.length
      (s.toList.map fun ch => MaskNumber.finite (ch.toNat : Rat)) := by
  simp [maskText, String.isEmpty_iff, String.length_eq_zero_iff]

theorem untyped_matrix_exact (cls : String) (r c : Nat) (xs : List MaskNumber) :
    untypedValue (.matrix cls r c xs) = .matrix "double" r c xs := by
  rfl

/-- A column-major cell keeps its shape and every entry in order, including
the recursively normalized contents of any nested cells. -/
theorem untyped_cell_exact (r c : Nat) (xs : List MaskValue) :
    untypedValue (.cell r c (xs.foldr MaskValue.cons .nil)) =
      .cell r c ((xs.map untypedValue).foldr MaskValue.cons .nil) := by
  rw [untypedValue]
  congr 1
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.foldr_cons, List.map_cons, untypedValue, ih]

theorem isequaln_cell_iff (r c s d : Nat) (xs ys : List MaskValue) :
    isequaln (.cell r c (xs.foldr MaskValue.cons .nil))
      (.cell s d (ys.foldr MaskValue.cons .nil)) = true ↔
      r = s ∧ c = d ∧ xs.map untypedValue = ys.map untypedValue := by
  have spine (us vs : List MaskValue) :
      us.foldr MaskValue.cons .nil = vs.foldr MaskValue.cons .nil ↔ us = vs := by
    induction us generalizing vs with
    | nil => cases vs <;> simp
    | cons u us ih => cases vs <;> simp [ih]
  simp only [isequaln, decide_eq_true_eq, untyped_cell_exact, MaskValue.cell.injEq, spine]

theorem matrix_nan_iff (cls : String) (r c : Nat) (xs : List MaskNumber) :
    hasNaN (.matrix cls r c xs) = true ↔ MaskNumber.nan ∈ xs := by
  simp [hasNaN]

theorem cell_nan_iff (r c : Nat) (xs : List MaskValue) :
    hasNaN (.cell r c (xs.foldr MaskValue.cons .nil)) = true ↔
      ∃ x ∈ xs, hasNaN x = true := by
  rw [hasNaN, ← List.any_eq_true]
  induction xs with
  | nil => simp [hasNaN]
  | cons x xs ih => simp only [List.foldr_cons, hasNaN, List.any_cons, Bool.or_eq_true, ih]

theorem isequal_iff (a b : MaskValue) :
    isequal a b = true ↔
      untypedValue a = untypedValue b ∧ hasNaN a = false ∧ hasNaN b = false := by
  simp [isequal, isequaln, and_assoc]

theorem isequal_symmetric (a b : MaskValue) : isequal a b = isequal b a := by
  rw [Bool.eq_iff_iff, isequal_iff, isequal_iff]
  constructor <;> rintro ⟨h, ha, hb⟩ <;> exact ⟨h.symm, hb, ha⟩

theorem paired_nan_at_any_position (before after : List MaskValue) (x : MaskValue)
    (nan : hasNaN x = true) :
    let row := cellRow (before ++ x :: after)
    isequaln row row = true ∧ isequal row row = false := by
  have found : hasNaN (cellRow (before ++ x :: after)) = true := by
    unfold cellRow
    rw [cell_nan_iff]
    exact ⟨x, by simp, nan⟩
  simp [isequal, isequaln, found]

theorem char_logical_one :
    let ch := maskText (String.singleton (Char.ofNat 1))
    let yes := maskScalar "logical" 1
    isequal ch yes = true ∧ isequal yes ch = true ∧
    isequal (cellRow [maskText "v", ch]) (cellRow [maskText "v", maskScalar "uint8" 1]) = true ∧
    isequal (cellRow [maskText "v", maskScalar "double" 1]) (cellRow [maskText "v", yes]) = true := by
  decide

theorem nested_comparison (a b : String) (x y : List MaskNumber) (tail : MaskValue) :
    isequaln (.cell 1 2 (.cons (.matrix a 1 1 x) tail))
      (.cell 1 2 (.cons (.matrix b 1 1 y) tail)) = true ↔ x = y := by
  simp [isequaln, untypedValue]

theorem comparison_examples :
    let nan := MaskValue.matrix "double" 1 1 [.nan]
    let row := cellRow [nan, maskText "Az"]
    isequaln row row = true ∧ isequal row row = false ∧ sameValues row row = true ∧
    isequal (maskScalar "uint8" 3) (.matrix "double" 1 1 [.finite 3]) = true ∧
    isequal (maskText "A") (maskScalar "double" 65) = true ∧
    isequaln (maskText "a") (maskText "A") = false ∧
    isequaln (maskText "Ł") (maskScalar "double" 321) = true ∧
    sameValues (cellRow [maskScalar "uint8" 3]) (cellRow [maskScalar "double" 3]) = false ∧
    isequaln (.cell 2 1 (.cons nan (.cons (maskText "Az") .nil))) row = false := by decide

/-- The first matched name wins, even when its value is NaN. A defaults
pair carries a nested argument list and is itself a searchable name. -/
inductive MaskArgs where
  | nil
  | arg (name : String) (value : MaskValue) (rest : MaskArgs)
  | defaults (values rest : MaskArgs)

def keyItems : MaskArgs → List MaskValue
  | .nil => []
  | .arg name value rest => maskText name :: value :: keyItems rest
  | .defaults values rest => maskText "defaults" :: cellRow (keyItems values) :: keyItems rest

def directValue (name : String) : MaskArgs → Option MaskValue
  | .nil => none
  | .arg key v rest => if name == key then some v else directValue name rest
  | .defaults values rest =>
    if name == "defaults" then some (cellRow (keyItems values)) else directValue name rest

def getVar (name : String) : MaskArgs → MaskValue
  | .nil => .matrix "double" 1 1 [.nan]
  | .arg key v rest => if name == key then v else getVar name rest
  | .defaults values rest =>
    if name == "defaults" then cellRow (keyItems values)
    else (directValue name rest).getD (getVar name values)

theorem first_argument_wins (k : String) (v : MaskValue) (rest : MaskArgs) :
    getVar k (.arg k v rest) = v := by simp [getVar]

theorem recursive_defaults (k : String) (nested rest : MaskArgs)
    (other : k ≠ "defaults") (missing : directValue k rest = none) :
    getVar k (.defaults nested rest) = getVar k nested := by
  simp [getVar, other, missing]

theorem lookup_order (x y : MaskValue) :
    let fallback := MaskArgs.arg "edge" x .nil
    let nested := MaskArgs.defaults fallback .nil
    getVar "edge" (.defaults nested (.arg "edge" y (.arg "edge" x .nil))) = y ∧
    getVar "edge" (.arg "label" (maskText "edge") (.defaults nested (.defaults
      (.arg "edge" y .nil) .nil))) = x ∧
    getVar "defaults" (.defaults nested .nil) = cellRow (keyItems nested) ∧
    getVar "Edge" nested = .matrix "double" 1 1 [.nan] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Hash equality is deliberately parameterized. Even a constant hash must
not allow two distinct typed keys to share a cache hit. -/
structure SavedState where
  version : Option MaskValue
  hash : Option Nat
  snapshot : Option MaskValue
  parameters : List (String × MaskValue)

def sameState (hashcell : MaskValue → Nat) (old : SavedState) (key : MaskValue) : Bool :=
  old.version.any (fun v => isequal v (maskScalar "double" 3)) &&
  old.hash == some (hashcell key) && old.snapshot.any (sameValues key)

theorem cache_hit_iff (hashcell : MaskValue → Nat) (old : SavedState) (key : MaskValue) :
    sameState hashcell old key = true ↔
      (∃ cls, old.version = some (.matrix cls 1 1 [.finite 3])) ∧
      old.hash = some (hashcell key) ∧ old.snapshot = some key := by
  cases old with
  | mk version hash snapshot parameters =>
    simp only [sameState, Bool.and_eq_true, beq_iff_eq, and_assoc]
    apply and_congr
    · cases version with
      | none => simp
      | some v =>
        cases v <;> simp [isequal, isequaln, untypedValue, maskScalar, hasNaN]
        all_goals intro _ _ h; subst_vars; decide
    · apply and_congr_right
      intro _
      cases snapshot <;> simp [sameValues, eq_comm]

theorem collision_rejected (hashcell : MaskValue → Nat) (old : SavedState) (key : MaskValue)
    (changed : old.snapshot ≠ some key) : sameState hashcell old key = false := by
  cases h : sameState hashcell old key with
  | false => rfl
  | true => exact (changed ((cache_hit_iff _ _ _).mp h).2.2).elim

/-- Parameter struct construction is last-write-wins. Its equality ignores
field order, and the separate-key no-write check additionally tests classes. -/
def parameterFields : MaskArgs → List (String × MaskValue)
  | .nil => []
  | .arg k v rest =>
    let tail := parameterFields rest
    (k, (tail.lookup k).getD v) :: tail.filter (fun p => p.1 != k)
  | .defaults vs rest =>
    let tail := parameterFields rest
    ("defaults", (tail.lookup "defaults").getD (cellRow (keyItems vs))) ::
      tail.filter (fun p => p.1 != "defaults")

def savedState (hashcell : MaskValue → Nat) (library : Bool) (key : MaskValue)
    (params : MaskArgs) : SavedState :=
  if library then ⟨none, none, none, parameterFields params⟩
  else ⟨some (maskScalar "double" 3), some (hashcell key), some key, parameterFields params⟩

def topClass : MaskValue → String
  | .matrix cls _ _ _ => cls
  | _ => "cell"

def sameParameters (old fresh : List (String × MaskValue)) : Bool :=
  old.length == fresh.length && fresh.all fun (k, v) =>
    (old.lookup k).any fun u => isequaln u v && topClass u == topClass v

/-- Expanding state_args{:} and collecting varargin again makes a row. -/
def expandedKey : MaskValue → MaskValue
  | .cell r c xs => .cell (if r * c = 0 then 0 else 1) (r * c) xs
  | other => other

/-- A separate key is varargin{1} only when the first argument is a cell.
The mask's ordinary string-first call always writes, even on a library. -/
def saveState (hashcell : MaskValue → Nat) (old : SavedState) (library persistent : Bool)
    (separate : Option MaskValue) (params : MaskArgs) : Option SavedState :=
  let key := separate.getD (cellRow (keyItems params))
  let fresh := savedState hashcell library key params
  if separate.isSome && persistent && !library &&
      old.version.any (fun v => isequaln v (maskScalar "double" 3)) &&
      old.hash == fresh.hash && old.snapshot.any (fun v => isequaln v key) &&
      sameState hashcell old (expandedKey key) && sameParameters old.parameters fresh.parameters
    then none else some fresh

theorem ordinary_save (h : MaskValue → Nat) (old : SavedState) (persistent : Bool)
    (args : MaskArgs) :
    saveState h old false persistent none args =
      some ⟨some (.matrix "double" 1 1 [.finite 3]), some (h (cellRow (keyItems args))),
        some (cellRow (keyItems args)), parameterFields args⟩ ∧
    saveState h old true persistent none args = some ⟨none, none, none, parameterFields args⟩ :=
  ⟨rfl, rfl⟩

theorem snapshot_round_trip (h : MaskValue → Nat) (args : MaskArgs) (key : MaskValue) :
    sameState h (savedState h false key args) key = true ∧
    sameState h (savedState h true key args) key = false := by
  rw [cache_hit_iff]
  exact ⟨⟨⟨"double", rfl⟩, rfl, rfl⟩, rfl⟩

theorem separate_key_writes :
    let h := fun _ : MaskValue => 0
    let key := cellRow [maskScalar "single" 3]
    let args := MaskArgs.arg "v" (maskScalar "double" 1) .nil
    let old := savedState h false key args
    (saveState h old false true (some key) args).isNone = true ∧
    (saveState h old false false (some key) args).isSome = true ∧
    (saveState h old false true (some (cellRow [maskScalar "double" 3])) args).isSome = true ∧
    (saveState h old false true (some key) (.arg "v" (maskScalar "single" 1) .nil)).isSome = true ∧
    (saveState h old true true (some key) args).isSome = true := by decide

/-- With a fixed separate key and one cell-valued parameter, replacing
one entry suppresses the write exactly when its normalized value agrees. -/
theorem persistent_cell_field_iff (h : MaskValue → Nat) (before after : List MaskValue)
    (x y : MaskValue) :
    let key := cellRow [maskText "key"]
    let params := fun v => MaskArgs.arg "v" (cellRow (before ++ v :: after)) .nil
    let old := savedState h false key (params x)
    (saveState h old false true (some key) (params y)).isNone = true ↔
      untypedValue x = untypedValue y := by
  dsimp only
  have hit := (snapshot_round_trip h (.arg "v" (cellRow (before ++ x :: after)) .nil)
    (cellRow [maskText "key"])).1
  have expanded : expandedKey (cellRow [maskText "key"]) = cellRow [maskText "key"] := rfl
  simp only [saveState, Option.getD_some, expanded, hit]
  have self (v : MaskValue) : isequaln v v = true := by simp [isequaln]
  have rowClass (vs : List MaskValue) : topClass (cellRow vs) = "cell" := rfl
  simp [savedState, parameterFields, sameParameters, rowClass, self]
  unfold cellRow
  rw [isequaln_cell_iff]
  simp

theorem separate_column_rewrites :
    let key := MaskValue.cell 2 1 (.cons (maskText "x") (.cons (maskScalar "double" 2) .nil))
    let old := savedState (fun _ => 0) false key .nil
    (saveState (fun _ => 0) old false true (some key) .nil).isSome = true := by decide

theorem parameter_shadow (v w : MaskValue) :
    parameterFields (.arg "edge" v (.arg "edge" w .nil)) = [("edge", w)] ∧
    getVar "edge" (.arg "edge" v (.arg "edge" w .nil)) = v := ⟨rfl, rfl⟩

/-! The serialized mask orders y_in before x_out, but the actual callback
and defaults both pass x_out first. Preserve the evaluated strings verbatim. -/
structure EdgeMask where
  edge : String
  polarity : String
  xIn : String
  yIn : String
  xOut : String
  yOut : String
  deriving DecidableEq

def edgeMask : EdgeMask :=
  ⟨"Rising", "Active High",
   "[0 0.08 0.08 0.16 0.16 0.24 0.24 0.32 0.32 0.4]",
   "[-1 -1  1  1  1  1  1  1  1  1]",
   "[0.6 0.68 0.68 0.76 0.76 0.84 0.84 0.92 0.92 1]",
   "[-1 -1  1  1 -1 -1 -1 -1 -1 -1]"⟩

def edgeFallback : EdgeMask :=
  ⟨"Rising", "Active High",
   "[0,0.08,0.08,0.16,0.16,0.24,0.24,0.32,0.32,0.4]",
   "[-1,-1,-1,-1,-1,-1,-1,-1,-1,-1]",
   "[0.6,0.68,0.68,0.76,0.76,0.84,0.84,0.92,0.92,1]",
   "[-1,-1,-1,-1,-1,-1,-1,-1,-1,-1]"⟩

def edgeCallback (m : EdgeMask) : MaskArgs :=
  .arg "edge" (maskText m.edge) <| .arg "polarity" (maskText m.polarity) <|
  .arg "x_in" (maskText m.xIn) <| .arg "x_out" (maskText m.xOut) <|
  .arg "y_in" (maskText m.yIn) <| .arg "y_out" (maskText m.yOut) .nil

def edgeArgs (m : EdgeMask) : MaskArgs :=
  .defaults (edgeCallback edgeFallback) (edgeCallback m)

def edgeKey (m : EdgeMask) : MaskValue := cellRow (keyItems (edgeArgs m))

def risingRedraw (m : EdgeMask) : EdgeMask :=
  {m with yIn := "[-1 -1  1  1  1  1  1  1  1  1]", yOut := "[-1 -1  1  1 -1 -1 -1 -1 -1 -1]"}

def edgeUserData : SavedState := ⟨none, none, none, parameterFields (edgeArgs edgeMask)⟩

def edgeLibraryData : SavedState := {edgeUserData with hash := some 96397712}

theorem legacy_records_miss (h : MaskValue → Nat) (key : MaskValue) :
    edgeUserData = ⟨none, none, none, parameterFields (edgeArgs edgeMask)⟩ ∧
    edgeLibraryData = ⟨none, some 96397712, none, parameterFields (edgeArgs edgeMask)⟩ ∧
    sameState h edgeUserData key = false ∧ sameState h edgeLibraryData key = false :=
  ⟨rfl, rfl, rfl, rfl⟩

inductive EdgeAction where
  | maskError | cacheHit | otherBranch
  | risingHigh (gate : String) (write : Option SavedState)

def initializeEdge (h : MaskValue → Nat) (old : SavedState) (library : Bool)
    (maskType : String) (m : EdgeMask) : EdgeAction :=
  if maskType != "edge_detect" then .maskError
  else if sameState h old (edgeKey m) then .cacheHit
  else if sameValues (getVar "edge" (edgeArgs m)) (maskText "Rising") &&
      sameValues (getVar "polarity" (edgeArgs m)) (maskText "Active High") then
    .risingHigh "NOR" (saveState h old library true none (edgeArgs (risingRedraw m)))
  else .otherBranch

theorem edge_fallback_values :
    edgeFallback = ⟨"Rising", "Active High",
      "[0,0.08,0.08,0.16,0.16,0.24,0.24,0.32,0.32,0.4]",
      "[-1,-1,-1,-1,-1,-1,-1,-1,-1,-1]",
      "[0.6,0.68,0.68,0.76,0.76,0.84,0.84,0.92,0.92,1]",
      "[-1,-1,-1,-1,-1,-1,-1,-1,-1,-1]"⟩ := by decide

theorem edge_callback_pairs (m : EdgeMask) :
    edgeCallback m =
      .arg "edge" (maskText m.edge) (.arg "polarity" (maskText m.polarity)
        (.arg "x_in" (maskText m.xIn) (.arg "x_out" (maskText m.xOut)
          (.arg "y_in" (maskText m.yIn) (.arg "y_out" (maskText m.yOut) .nil))))) := rfl

theorem edge_callback_key (m : EdgeMask) :
    edgeKey m = cellRow [maskText "defaults", cellRow [
      maskText "edge", maskText "Rising", maskText "polarity", maskText "Active High",
      maskText "x_in", maskText "[0,0.08,0.08,0.16,0.16,0.24,0.24,0.32,0.32,0.4]",
      maskText "x_out", maskText "[0.6,0.68,0.68,0.76,0.76,0.84,0.84,0.92,0.92,1]",
      maskText "y_in", maskText "[-1,-1,-1,-1,-1,-1,-1,-1,-1,-1]",
      maskText "y_out", maskText "[-1,-1,-1,-1,-1,-1,-1,-1,-1,-1]"],
      maskText "edge", maskText m.edge, maskText "polarity", maskText m.polarity,
      maskText "x_in", maskText m.xIn, maskText "x_out", maskText m.xOut,
      maskText "y_in", maskText m.yIn, maskText "y_out", maskText m.yOut] := by
  unfold edgeKey edgeArgs
  rw [edge_fallback_values, edge_callback_pairs, edge_callback_pairs]
  rfl

theorem edge_resolved_options (m : EdgeMask) :
    getVar "edge" (edgeArgs m) = maskText m.edge ∧
    getVar "polarity" (edgeArgs m) = maskText m.polarity := ⟨rfl, rfl⟩

theorem edge_saved_values :
    edgeMask = ⟨"Rising", "Active High",
      "[0 0.08 0.08 0.16 0.16 0.24 0.24 0.32 0.32 0.4]",
      "[-1 -1  1  1  1  1  1  1  1  1]",
      "[0.6 0.68 0.68 0.76 0.76 0.84 0.84 0.92 0.92 1]",
      "[-1 -1  1  1 -1 -1 -1 -1 -1 -1]"⟩ ∧
    risingRedraw edgeMask = edgeMask := ⟨rfl, rfl⟩

theorem edge_redraw_key (x y u v : String) :
    risingRedraw ⟨"Rising", "Active High", x, u, y, v⟩ =
      ⟨"Rising", "Active High", x, "[-1 -1  1  1  1  1  1  1  1  1]",
        y, "[-1 -1  1  1 -1 -1 -1 -1 -1 -1]"⟩ := rfl

theorem legacy_edge_redraw (h : MaskValue → Nat) :
    initializeEdge h edgeUserData false "edge_detect" edgeMask =
      .risingHigh "NOR" (some ⟨some (maskScalar "double" 3), some (h (edgeKey edgeMask)),
        some (edgeKey edgeMask), parameterFields (edgeArgs edgeMask)⟩) ∧
    initializeEdge h edgeLibraryData true "edge_detect" edgeMask =
      .risingHigh "NOR" (some ⟨none, none, none, parameterFields (edgeArgs edgeMask)⟩) :=
  ⟨rfl, rfl⟩

theorem stale_plot_redraw (h : MaskValue → Nat) (x y u v : String) :
    let m : EdgeMask := ⟨"Rising", "Active High", x, u, y, v⟩
    let saved : EdgeMask := ⟨"Rising", "Active High", x, "[-1 -1  1  1  1  1  1  1  1  1]",
      y, "[-1 -1  1  1 -1 -1 -1 -1 -1 -1]"⟩
    initializeEdge h edgeUserData false "edge_detect" m =
      .risingHigh "NOR" (some (savedState h false (edgeKey saved) (edgeArgs saved))) := by
  dsimp only
  unfold initializeEdge
  rw [(legacy_records_miss h _).2.2.1, (edge_resolved_options _).1,
    (edge_resolved_options _).2, edge_redraw_key]
  simp [sameValues, saveState, edgeKey]

theorem edge_cache_order (h : MaskValue → Nat) (m : EdgeMask) :
    let old := savedState h false (edgeKey m) (edgeArgs m)
    initializeEdge h old false "wrong" m = .maskError ∧
    initializeEdge h old false "edge_detect" m = .cacheHit := by
  dsimp only
  refine ⟨rfl, ?_⟩
  unfold initializeEdge
  rw [(snapshot_round_trip h (edgeArgs m) (edgeKey m)).1]
  rfl

end Casper.FringeSubBlk
