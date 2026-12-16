/-
The m2025a negedge_delay subsystem (casper_library_misc, SID 77).
The edge_detect child is flattened with its own delay, inverter and AND.
The public execution API uses the actual recursive Netlist.eval interpreter.
-/
import CasperLean.Blocks.EdgeDetectComplete

namespace Casper.Blocks.NegedgeDelay
open Casper.HW

inductive Node | inp | childDelay | invert | edge | constant | counter | delay | rel | gate | out
  deriving DecidableEq, Repr

def boolTy : Ty := {w := 1, bool := true}
def bit (b : Bool) : TV := edgeBit b
def low (v : TV) : Bool := decide (v.bits % 2 = 1)

def counter (w : ℕ) : Prim := .counter {w := w, rst := true, en := true}
def constant (w : ℕ) (raw : ℤ) : Prim := .constant {w := w} raw "pulse_len-2"

/-- Every resolved unsigned counter width and signed integer raw constant.
This includes zero width and out-of-range constants as explicit model cases. -/
def drawing (w : ℕ) (raw : ℤ) : Netlist Node where
  blocks := [(.inp, .inport 1), (.childDelay, .delay 1 false),
    (.invert, .inverter 0), (.edge, .logical .and 2 0),
    (.constant, constant w raw), (.counter, counter w), (.delay, .delay 1 true),
    (.rel, .relational "a<=b" 0), (.gate, .logical .or 3 0), (.out, .outport 1)]
  wires := [⟨.inp,1,.childDelay,1⟩, ⟨.inp,1,.invert,1⟩,
    ⟨.invert,1,.edge,1⟩, ⟨.childDelay,1,.edge,2⟩,
    ⟨.edge,1,.counter,1⟩, ⟨.rel,1,.counter,2⟩,
    ⟨.counter,1,.rel,1⟩, ⟨.constant,1,.rel,2⟩,
    ⟨.inp,1,.delay,1⟩, ⟨.inp,1,.gate,1⟩, ⟨.delay,1,.gate,2⟩,
    ⟨.rel,1,.gate,3⟩, ⟨.gate,1,.out,1⟩]
  name
    | .inp => "in" | .childDelay => "negedge/Delay" | .invert => "negedge/Inverter"
    | .edge => "negedge/edge_op" | .constant => "Constant5" | .counter => "Counter3"
    | .delay => "Delay" | .rel => "Relational5" | .gate => "Logical" | .out => "out"

def width (n : ℕ) : ℕ := if n = 0 then 0 else Nat.log2 n + 1

inductive WidthFailure | nonfinite | nonreal
  deriving DecidableEq, Repr

structure Resolved where
  bits : ℕ
  raw : ℤ
  minimumDialog : Bool
  deriving DecidableEq, Repr

/-- Exact integer resolution of the mathematical mask expression. The dialog
is retained separately: the source does not throw, return or clear the drawing.
Negative inputs have no finite real unsigned width. These are resolution
diagnostics, not invented MATLAB exception semantics. -/
def resolve (pulse_len : ℤ) : Except WidthFailure Resolved :=
  if pulse_len < -1 then .error .nonreal
  else if pulse_len = -1 then .error .nonfinite
  else .ok ⟨width pulse_len.toNat, pulse_len-2, decide (pulse_len < 3)⟩

def generate (pulse_len : ℤ) : Except WidthFailure (Netlist Node) :=
  (resolve pulse_len).map fun c => drawing c.bits c.raw

/-- Sufficient interpreter fuel, increasing with elapsed time through feedback. -/
def fuel (t : ℕ) : ℕ := 2*t+8

def execute (w : ℕ) (raw : ℤ) (x : ℕ → Option TV) (t : ℕ) : Option TV :=
  (drawing w raw).eval (fun p u => if p=1 then x u else none) (fuel t) t .out 1

/-- One public output stream, including clock zero and clock T. -/
def run (w : ℕ) (raw : ℤ) (x : ℕ → Option TV) (T : ℕ) : Array (Array (Option TV)) :=
  #[(List.range (T+1)).toArray.map (execute w raw x)]

/-! Independent public specifications: none calls execute, run, eval, the
drawing, or any Prim operation. -/

def limit (w : ℕ) (raw : ℤ) : ℕ := min raw.toNat (2^w-1)

/-- The delay model guards on the current sample even when reading a past one. -/
def previousWord (x : ℕ → Option TV) (t : ℕ) : Option TV := do
  let now ← x t
  if t=0 then some {now with bits := 0} else x (t-1)

def countNext (w K : ℕ) (q : Option ℕ) (e : Option TV) : Option ℕ := do
  let c ← q
  let e ← e
  pure (if low e then 0 else if c ≤ K then (c+1) % 2^w else c)

def wordCount (w : ℕ) (raw : ℤ) (x : ℕ → Option TV) : ℕ → Option ℕ
  | 0 => some 0
  | t+1 => countNext w (limit w raw) (wordCount w raw x t)
      (EdgeWordContract .falling true x t)

def wordOutput (K : ℕ) (q : Option ℕ) (now past : Option TV) : Option TV := do
  let now ← now
  let past ← past
  let c ← q
  if past.ty = now.ty ∧ boolTy = now.ty then
    some (bit (low now || low past || decide (c ≤ K)))
  else none

def WordContract (w : ℕ) (raw : ℤ) (x : ℕ → Option TV) (t : ℕ) : Option TV :=
  wordOutput (limit w raw) (wordCount w raw x t) (x t) (previousWord x t)

def previous (x : ℕ → Bool) (t : ℕ) : Bool := if t=0 then false else x (t-1)
def falling (x : ℕ → Bool) (t : ℕ) : Bool := !(x t) && previous x t

end Casper.Blocks.NegedgeDelay
