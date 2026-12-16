import CasperLean.Blocks.Cmult4bitSlConjStructure

/-!
Executable exact, single-rate, full-precision model of SID 147.
Raw integer coefficients represent fixed-point values in units of 2^(-binPoint).
All inherited widths, signednesses and integer binary points are represented.
The source does not supply the vendor's type-propagation or startup algorithm.
The observed pipeline starts with no input events; this is not an HDL value.
-/
namespace Casper.Cmult4bitSlConj

structure PortFormat where
  width : Nat
  signed : Bool
  binPoint : Int
  deriving DecidableEq

abbrev Formats := InputPort → PortFormat
abbrev Values := InputPort → Int
abbrev ProductValues := ProductPort → Int
abbrev ResultValues := OutputPort → Int
abbrev Words (f : Formats) := (p : InputPort) → BitVec (f p).width

def decodeWord (f : PortFormat) (x : BitVec f.width) : Int :=
  if f.signed then x.toInt else Int.ofNat x.toNat

def decodeWords (f : Formats) (x : Words f) : Values :=
  fun p => decodeWord (f p) (x p)

def legalFormats (f : Formats) : Prop := ∀ p, 0 < (f p).width

structure Config where
  multLatency : Nat
  addLatency : Nat
  deriving DecidableEq

inductive ConfigError where
  | negativeMultLatency | negativeAddLatency
  deriving DecidableEq

/-- Explicit formal resolver; CASPER has no initializer enforcing this order. -/
def resolve (multLatency addLatency : Int) : Except ConfigError Config :=
  if multLatency < 0 then .error .negativeMultLatency
  else if addLatency < 0 then .error .negativeAddLatency
  else .ok ⟨multLatency.toNat, addLatency.toNat⟩

def defaultConfig : Config := ⟨1, 0⟩
def totalLatency (c : Config) : Nat := c.multLatency + c.addLatency

/-- Source-routed child multiplication, with no quantization or wrapping. -/
def mulChildren (x : Values) : ProductValues :=
  fun p => x (mulInputs p).1 * x (mulInputs p).2

def productPoint (f : Formats) (p : ProductPort) : Int :=
  (f (mulInputs p).1).binPoint + (f (mulInputs p).2).binPoint

def outputPoint (f : Formats) (p : OutputPort) : Int :=
  max (productPoint f (addInputs p).1) (productPoint f (addInputs p).2)

/-- Exact left shift to a finer common binary point. All uses have source ≤ target. -/
def align (target source : Int) (coefficient : Int) : Int :=
  coefficient * 2 ^ (target - source).toNat

/-- Source-routed AddSub children, including the archived subtraction order. -/
def addChildren (f : Formats) (x : ProductValues) : ResultValues :=
  fun p =>
    if isSubtraction p then
      align (outputPoint f p) (productPoint f (addInputs p).1) (x (addInputs p).1) -
      align (outputPoint f p) (productPoint f (addInputs p).2) (x (addInputs p).2)
    else
      align (outputPoint f p) (productPoint f (addInputs p).1) (x (addInputs p).1) +
      align (outputPoint f p) (productPoint f (addInputs p).2) (x (addInputs p).2)

/-- Independent public fixed-point layout; no executable routing is consulted. -/
def publicPoint (f : Formats) : OutputPort → Int
  | .real => max ((f .a).binPoint + (f .c).binPoint)
                 ((f .b).binPoint + (f .d).binPoint)
  | .imag => max ((f .b).binPoint + (f .c).binPoint)
                 ((f .a).binPoint + (f .d).binPoint)

/-- Independent mathematical contract for (a+bi)(c-di), in exact integer units. -/
def publicSpec (f : Formats) (x : Values) : ResultValues
  | .real =>
      (x .a * x .c) * 2 ^ (publicPoint f .real - ((f .a).binPoint + (f .c).binPoint)).toNat +
      (x .b * x .d) * 2 ^ (publicPoint f .real - ((f .b).binPoint + (f .d).binPoint)).toNat
  | .imag =>
      (x .b * x .c) * 2 ^ (publicPoint f .imag - ((f .b).binPoint + (f .c).binPoint)).toNat -
      (x .a * x .d) * 2 ^ (publicPoint f .imag - ((f .a).binPoint + (f .d).binPoint)).toNat

structure Input where
  token : Nat
  values : Values

/-- origin is a ghost sample index; token is arbitrary user event identity. -/
structure Tagged (α : Type) where
  origin : Nat
  token : Nat
  payload : α

abbrev ProductFrame := Tagged ProductValues
abbrev ResultFrame := Tagged ResultValues
abbrev Trace (α : Type) := Nat → Option α

def productSample (tick : Nat) (x : Input) : ProductFrame :=
  ⟨tick, x.token, mulChildren x.values⟩

def addSample (f : Formats) (x : ProductFrame) : ResultFrame :=
  ⟨x.origin, x.token, addChildren f x.payload⟩

def specSample (f : Formats) (tick : Nat) (x : Input) : ResultFrame :=
  ⟨tick, x.token, publicSpec f x.values⟩

/-- An executable trace interpreter for a register chain, with empty startup. -/
def delay (latency : Nat) (x : Trace α) : Trace α :=
  fun t => if latency ≤ t then x (t - latency) else none

/-- Only indices below the configured latency denote actual registers. -/
abbrev DelayState (α : Type) := Nat → Option α

def emptyDelay : DelayState α := fun _ => none

def delayNext (latency : Nat) (s : DelayState α) (x : Option α) : DelayState α :=
  fun i => if i < latency then (if i + 1 < latency then s (i + 1) else x) else none

def delayRead (latency : Nat) (s : DelayState α) (x : Option α) : Option α :=
  if latency = 0 then x else s 0

/-- Independent closed form for the state of a primitive register chain. -/
def delayStateAt (latency : Nat) (x : Trace α) (t : Nat) : DelayState α :=
  fun i => if i < latency ∧ latency ≤ t + i then x (t + i - latency) else none

structure CircuitState where
  mult : DelayState ProductFrame
  add : DelayState ResultFrame

def initialState : CircuitState := ⟨emptyDelay, emptyDelay⟩

def productStep (c : Config) (tick : Nat) (s : CircuitState) (x : Option Input) :
    Option ProductFrame :=
  delayRead c.multLatency s.mult (x.map (productSample tick))

def resultStep (f : Formats) (c : Config) (tick : Nat) (s : CircuitState)
    (x : Option Input) : Option ResultFrame :=
  delayRead c.addLatency s.add ((productStep c tick s x).map (addSample f))

def advance (f : Formats) (c : Config) (tick : Nat) (s : CircuitState)
    (x : Option Input) : CircuitState :=
  ⟨delayNext c.multLatency s.mult (x.map (productSample tick)),
   delayNext c.addLatency s.add ((productStep c tick s x).map (addSample f))⟩

/-- Concrete two-stage register-state execution over any finite prefix. -/
def runState (f : Formats) (c : Config) (inputs : Trace Input) : Nat → CircuitState
  | 0 => initialState
  | t + 1 => advance f c t (runState f c inputs t) (inputs t)

def runOut (f : Formats) (c : Config) (inputs : Trace Input) (t : Nat) : Option ResultFrame :=
  resultStep f c t (runState f c inputs t) (inputs t)

def productStream (c : Config) (inputs : Trace Input) : Trace ProductFrame :=
  delay c.multLatency (fun t => (inputs t).map (productSample t))

def sumStream (f : Formats) (c : Config) (inputs : Trace Input) : Trace ResultFrame :=
  fun t => (productStream c inputs t).map (addSample f)

/-- The six arithmetic children with their actual two latency groups. -/
def execute (f : Formats) (c : Config) (inputs : Trace Input) : Trace ResultFrame :=
  delay c.addLatency (sumStream f c inputs)

def stateAt (f : Formats) (c : Config) (inputs : Trace Input) (t : Nat) : CircuitState :=
  ⟨delayStateAt c.multLatency (fun k => (inputs k).map (productSample k)) t,
   delayStateAt c.addLatency (sumStream f c inputs) t⟩

/-- Exact same-shape inherited vector/matrix lanes, including the empty shape. -/
def runLanes (n : Nat) (formats : Fin n → Formats) (c : Config)
    (inputs : Fin n → Trace Input) (t : Nat) : Fin n → Option ResultFrame :=
  fun lane => runOut (formats lane) c (inputs lane) t

theorem resolve_nonnegative (m a : Int) (hm : 0 ≤ m) (ha : 0 ≤ a) :
    resolve m a = .ok ⟨m.toNat, a.toNat⟩ := by
  simp [resolve, Int.not_lt.mpr hm, Int.not_lt.mpr ha]

theorem resolve_negative_mult (m a : Int) (hm : m < 0) :
    resolve m a = .error .negativeMultLatency := by
  simp [resolve, hm]

theorem resolve_negative_add (m a : Int) (hm : 0 ≤ m) (ha : a < 0) :
    resolve m a = .error .negativeAddLatency := by
  simp [resolve, Int.not_lt.mpr hm, ha]

theorem resolve_default : resolve 1 0 = .ok defaultConfig := by rfl

theorem configuration_coverage (m a : Int) :
    (m < 0 ∧ resolve m a = .error .negativeMultLatency) ∨
    (0 ≤ m ∧ a < 0 ∧ resolve m a = .error .negativeAddLatency) ∨
    (0 ≤ m ∧ 0 ≤ a ∧ resolve m a = .ok ⟨m.toNat, a.toNat⟩) := by
  by_cases hm : m < 0
  · exact Or.inl ⟨hm, resolve_negative_mult m a hm⟩
  · have hmn : 0 ≤ m := by omega
    by_cases ha : a < 0
    · exact Or.inr (Or.inl ⟨hmn, ha, resolve_negative_add m a hmn ha⟩)
    · have han : 0 ≤ a := by omega
      exact Or.inr (Or.inr ⟨hmn, han, resolve_nonnegative m a hmn han⟩)

theorem latency_partition (c : Config) :
    (c.multLatency = 0 ∧ c.addLatency = 0) ∨
    (c.multLatency = 0 ∧ 0 < c.addLatency) ∨
    (0 < c.multLatency ∧ c.addLatency = 0) ∨
    (0 < c.multLatency ∧ 0 < c.addLatency) := by
  omega

end Casper.Cmult4bitSlConj
