import CasperLean.Blocks.SpeadPackConfig

namespace Casper.SpeadPack

structure Input where
  ready : Bool
  valid : Bool
  data : Nat
  header : Nat → Nat

/-- The source Assert interface supplies already typed unsigned values. -/
def LegalInput (c : Config) (x : Nat → Input) : Prop :=
  ∀ t, (x t).data < 2 ^ c.wordBits ∧ ∀ i, 1 ≤ i → i ≤ c.headers →
    (x t).header i < 2 ^ c.valueBits

def idleInput : Input := ⟨false, false, 0, fun _ => 0⟩

/-- Delay fill is model zero, not an inferred vendor value or HDL X. -/
def delay (d t : Nat) (x : Nat → Nat) : Nat := if d ≤ t then x (t - d) else 0

def delayBool (d t : Nat) (x : Nat → Bool) : Bool := if d ≤ t then x (t - d) else false

def rising (x : Nat → Bool) (t : Nat) : Bool := x t && !(delayBool 1 t x)

def payloadValid (c : Config) (x : Nat → Input) (t : Nat) : Bool :=
  delayBool c.payloadDelay t (fun k => (x k).valid)

structure Control where
  armed : Bool
  headerArmed : Bool
  selector : Nat
  dataCount : Nat
  deriving DecidableEq, Repr

def initialControl : Control := ⟨false, false, 0, 0⟩

def newSync (x : Nat → Input) (t : Nat) (s : Control) : Bool :=
  s.armed && rising (fun k => (x k).valid) t

def writingHeader (c : Config) (s : Control) : Bool :=
  s.headerArmed && decide (s.selector < c.slots)

def busy (c : Config) (x : Nat → Input) (t : Nat) (s : Control) : Bool :=
  writingHeader c s || payloadValid c x t

/-- Source Counter, Count Limited: the limit transition is retained in the primitive. -/
def limitedCounter (limit value : Nat) (rst en : Bool) : Nat :=
  if rst then 0 else if en then (if value = limit then 0 else value + 1) else value

/-- Source Counter, Free Running: finite-width increment, reset dominant. -/
def freeCounter (modulus value : Nat) (rst en : Bool) : Nat :=
  if rst then 0 else if en then (value + 1) % modulus else value

/-- Source Register with enable and reset; reset dominates simultaneous events. -/
def register (value data rst en : Bool) : Bool :=
  if rst then false else if en then data else value

def step (c : Config) (x : Nat → Input) (t : Nat) (s : Control) : Control :=
  { armed := register s.armed (x t).ready (rising (fun k => (x k).valid) t) (x t).ready
    headerArmed := register s.headerArmed (newSync x t s)
      (rising (payloadValid c x) t) (newSync x t s)
    selector := limitedCounter c.slots s.selector (newSync x t s) (writingHeader c s)
    dataCount := freeCounter c.counterModulus s.dataCount (newSync x t s) (payloadValid c x t) }

/-- Executable synchronous circuit, before clock t; covers every finite prefix. -/
def run (c : Config) (x : Nat → Input) : Nat → Control
  | 0 => initialControl
  | t + 1 => step c x t (run c x t)

/-- Concatenation of fixed-width unsigned fields. -/
def concatenate (loBits hi lo : Nat) : Nat := hi * 2 ^ loBits + lo

def prefixWord (c : Config) : Nat :=
  concatenate 56 83 (concatenate 48 (c.version % 256)
    (concatenate 40 ((c.wordBits - c.valueBits) / 8 % 256)
      (concatenate 32 (c.valueBits / 8 % 256) (c.headers % 65536))))

def narrowedLength (c : Config) (value : Nat) : Nat :=
  match c.narrowing with
  | .wrap => value % 2 ^ (c.valueBits - c.padBits)
  | .saturate => min value (2 ^ (c.valueBits - c.padBits) - 1)

/-- Every generated header path has its ordinal delay. The length Convert is
combinational (`latency = 0`, `pipeline = off`), so item four has no extra stage. -/
def headerDelay (_c : Config) (i : Nat) : Nat := i + 1

def headerLow (c : Config) (x : Nat → Input) (t i : Nat) : Nat :=
  if i = 4 then narrowedLength c (delay (headerDelay c i) t (fun k => (x k).header i % 2 ^ c.valueBits)) * 2 ^ c.padBits
  else delay (i + 1) t (fun k => (x k).header i % 2 ^ c.valueBits) % 2 ^ c.valueBits

def itemWord (c : Config) (x : Nat → Input) (t i : Nat) : Nat :=
  concatenate c.valueBits (c.headerIds[i - 1]?.getD 0) (headerLow c x t i)

inductive Origin where
  | fill
  | preamble
  | item (index : Nat) (inputClock : Option Nat)
  | payload (inputClock : Option Nat)
  deriving DecidableEq, Repr

def delayedClock (d t : Nat) : Option Nat := if d ≤ t then some (t - d) else none

structure Selected where
  value : Nat
  origin : Origin
  deriving DecidableEq, Repr

/-- The named source mux has selector 0 prefix, 1..H items, H+1 payload. -/
def mux (c : Config) (x : Nat → Input) (t selector : Nat) : Selected :=
  if selector = 0 then ⟨prefixWord c, .preamble⟩
  else if selector ≤ c.headers then
    ⟨itemWord c x t selector, .item selector (delayedClock (headerDelay c selector) t)⟩
  else
    ⟨delay c.payloadDelay t (fun k => (x k).data), .payload (delayedClock c.payloadDelay t)⟩

structure Output where
  data : Nat
  valid : Bool
  eof : Bool
  overflow : Bool
  origin : Origin
  deriving DecidableEq, Repr

/-- Full-precision subtraction is represented in Int, preserving the zero-length case. -/
def eofCompare (c : Config) (x : Nat → Input) (t : Nat) (s : Control) : Bool :=
  decide ((s.dataCount : Int) = (delay 5 t (fun k => (x k).header 4 % 2 ^ c.valueBits) : Int) - 1)

def overflowAt (c : Config) (x : Nat → Input) (t : Nat) : Bool :=
  busy c x t (run c x t) && newSync x t (run c x t)

/-- The mux, validity and EOF each have one output register; overflow is combinational.
Origin is a proof-only event tag and is not an extra physical port. -/
def output (c : Config) (x : Nat → Input) : Nat → Output
  | 0 => ⟨0, false, false, overflowAt c x 0, .fill⟩
  | t + 1 =>
    let selected := mux c x t (run c x t).selector
    ⟨selected.value % 2 ^ c.wordBits, busy c x t (run c x t),
      eofCompare c x t (run c x t), overflowAt c x (t + 1), selected.origin⟩

/-- No enabled-event reinterpretation: prefixes restrict the same wall-clock stream. -/
def executePrefix (c : Config) (x : Nat → Input) (n : Nat) : Fin n → Output :=
  fun i => output c x i.val

end Casper.SpeadPack
