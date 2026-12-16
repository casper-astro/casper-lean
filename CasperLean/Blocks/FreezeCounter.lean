/-
  The fixed freeze_cntr subsystem, mlib_devel m2025a, SLX SID 57.
  -/
import CasperLean.Core.Netlist

namespace Casper.Blocks.FreezeCounter
open Casper.HW

/-- The resolved address width. Zero remains a supported Lean drawing; vendor
legality of raw mask expressions is a separate question. -/
abbrev Config := Nat

theorem configurations_exhaustive (w : Config) : w = 0 ∨ ∃ k : Nat, w = k+1 := by
  cases w with
  | zero => exact Or.inl rfl
  | succ k => exact Or.inr ⟨k,rfl⟩

inductive Node
  | en | rst | counter | notReset | notDone | writeGate | countGate
  | addrSlice | doneSlice | addr | we | done
  deriving DecidableEq, Repr

def boolTy : Ty := { w := 1, bool := true }
def bit (b : Bool) : TV := ⟨boolTy, if b then 1 else 0⟩
def word (w q : Nat) : TV := ⟨{ w := w }, q⟩
def capacity (w : Nat) : Nat := 2 ^ w

def counterCfg (w : Nat) : CounterCfg :=
  { w := w + 1, rst := true, en := true }

/-- All twelve source blocks and thirteen destination wires, with no opaque
child semantics or assumed child-correctness premise. -/
def drawing (w : Nat) : Netlist Node where
  blocks := [(.en, .inport 1), (.rst, .inport 2),
    (.counter, .counter (counterCfg w)), (.notReset, .inverter 0),
    (.notDone, .inverter 0), (.writeGate, .logical .and 2 0),
    (.countGate, .logical .and 2 0), (.addrSlice, .sliceL w 0 false),
    (.doneSlice, .sliceU 1 0 true), (.addr, .outport 1),
    (.we, .outport 2), (.done, .outport 3)]
  wires := [⟨.notDone, 1, .countGate, 2⟩, ⟨.addrSlice, 1, .addr, 1⟩,
    ⟨.rst, 1, .counter, 1⟩, ⟨.rst, 1, .notReset, 1⟩,
    ⟨.countGate, 1, .counter, 2⟩, ⟨.countGate, 1, .writeGate, 2⟩,
    ⟨.en, 1, .countGate, 1⟩, ⟨.doneSlice, 1, .done, 1⟩,
    ⟨.doneSlice, 1, .notDone, 1⟩, ⟨.counter, 1, .addrSlice, 1⟩,
    ⟨.counter, 1, .doneSlice, 1⟩, ⟨.notReset, 1, .writeGate, 1⟩,
    ⟨.writeGate, 1, .we, 1⟩]
  name
    | .en => "en" | .rst => "rst" | .counter => "Counter3"
    | .notReset => "Inverter" | .notDone => "Inverter1"
    | .writeGate => "Logical1" | .countGate => "Logical5"
    | .addrSlice => "enable" | .doneSlice => "enable1"
    | .addr => "addr" | .we => "we" | .done => "done"

/-- An explicit model resolution diagnostic, not a claimed MATLAB exception.
No negative integer is silently coerced to a zero-width configuration. -/
def resolve (width : Int) : Except String Nat :=
  if width < 0 then .error "freeze_cntr: negative resolved width"
  else .ok width.toNat

def fuel (t : Nat) : Nat := 4 * t + 8

/-- Actual recursive Netlist.eval, with a proved sufficient recursion budget.
Ports are one-based. This does not assert equivalence to Netlist.run. -/
def execute (w : Nat) (inp : Nat → Nat → Option TV) (port t : Nat) : Option TV :=
  match port with
  | 1 => (drawing w).eval inp (fuel t) t .addr 1
  | 2 => (drawing w).eval inp (fuel t) t .we 1
  | 3 => (drawing w).eval inp (fuel t) t .done 1
  | _ => none

/-- Three public streams, containing clocks zero through T inclusive. -/
def run (w : Nat) (inp : Nat → Nat → Option TV) (T : Nat) : Array (Array (Option TV)) :=
  (List.range 3).toArray.map fun p =>
    (List.range (T + 1)).toArray.map fun t => execute w inp (p + 1) t

def inputs (en rst : Nat → Bool) (p t : Nat) : Option TV :=
  if p = 1 then some (bit (en t)) else if p = 2 then some (bit (rst t)) else none

/-! Independent total word-level contract. None of these definitions calls the
drawing, evaluator, primitive semantics, execution function, or prefix runner. -/

def low (x : TV) : Bool := decide (x.bits % 2 = 1)

/-- The counter counts to the capacity and freezes. Missing control inputs and
non-Boolean enable metadata poison the modeled state even during reset. -/
def next (w : Nat) (q : Option Nat) (en rst : Option TV) : Option Nat := do
  let q ← q
  let e ← en
  let r ← rst
  if e.ty = boolTy then
    some (if low r then 0 else if low e && decide (q < capacity w) then q + 1 else q)
  else none

def state (w : Nat) (en rst : Nat → Option TV) : Nat → Option Nat
  | 0 => some 0
  | t + 1 => next w (state w en rst t) (en t) (rst t)

def address (w : Nat) (q : Option Nat) : Option TV :=
  q.map fun n => word w (n % capacity w)

def finished (w : Nat) (q : Option Nat) : Option TV :=
  q.map fun n => bit (decide (capacity w ≤ n))

/-- Raw noncanonical reset words are retained: the source inverter gives a high
bit exactly when the Boolean-typed raw reset word equals zero. -/
def write (w : Nat) (q : Option Nat) (en rst : Option TV) : Option TV := do
  let n ← q
  let e ← en
  let r ← rst
  if e.ty = boolTy ∧ r.ty = boolTy then
    some (bit (decide (r.bits = 0) && low e && decide (n < capacity w)))
  else none

def Contract (w : Nat) (en rst : Nat → Option TV) (port t : Nat) : Option TV :=
  match port with
  | 1 => address w (state w en rst t)
  | 2 => write w (state w en rst t) (en t) (rst t)
  | 3 => finished w (state w en rst t)
  | _ => none

/-! Independent Boolean history specification: an unbounded list of requested
event identities since the last reset, including requests after completion.
It neither runs a counter nor gates the input list on any output or state. -/

def requests (en rst : Nat → Bool) : Nat → List Nat
  | 0 => []
  | t + 1 => if rst t then [] else if en t then requests en rst t ++ [t]
    else requests en rst t

def count (w : Nat) (en rst : Nat → Bool) (t : Nat) : Nat :=
  min (requests en rst t).length (capacity w)

def writes (w : Nat) (en rst : Nat → Bool) (t : Nat) : Bool :=
  !rst t && en t && decide ((requests en rst t).length < capacity w)

def BooleanContract (w : Nat) (en rst : Nat → Bool) (port t : Nat) : Option TV :=
  match port with
  | 1 => some (word w (count w en rst t % capacity w))
  | 2 => some (bit (writes w en rst t))
  | 3 => some (bit (decide (capacity w ≤ (requests en rst t).length)))
  | _ => none

end Casper.Blocks.FreezeCounter
