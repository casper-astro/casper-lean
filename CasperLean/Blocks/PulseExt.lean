/-
The `casper_library_misc/pulse_ext` drawing (SID 109).
The public mask has one expression, `pulse_len`, and computes
`bits = ceil(log2(pulse_len+1))`.  There is no `pulse_ext_init.m` and
no CASPER validation branch.  `pulseExt` resolves integer mask values;
`pulseExtDrawing` also exposes every resolved unsigned width/constant pair.
Power-on starts in an idle (`active = 0`, `Counter3 = 0`) state so `in = 0`
never emits a spurious startup pulse burst, while rising edges extend for the
exact resolved duration `min pulse_len (2^bits - 1)`.
-/
import CasperLean.Blocks.Timing

namespace Casper.Blocks
open Casper.HW

inductive PulseExtV | inp | edge | constant | counter | one | active | rel | gate | out
  deriving DecidableEq, Repr

/-- Exact unsigned width selected for a resolved nonnegative integer mask.
Zero deliberately remains width zero: the source contains no minimum-width clamp. -/
def pulseExtWidth (n : ℕ) : ℕ := if n = 0 then 0 else Nat.log2 n + 1

/-- Up-counter reset on rising edges and enabled only while an active pulse is in progress. -/
def pulseExtCounter (w : ℕ) : Prim :=
  .counter {w := w, rst := true, en := true}

/-- The actual previously certified child runner, never an assumed edge contract. -/
def pulseExtEdge : Prim :=
  .lib "casper_library_misc/edge_detect"
    [("edge", "Rising"), ("polarity", "Active High")] 1 1
    (Netlist.sem 0 (edgeDetect "Rising" "Active High"))

def pulseExtConstant (w L : ℕ) : Prim :=
  .constant {w := w} L "pulse_len"

def pulseExtOne : Prim :=
  .constant {w := 1, bool := true} 1 "1" (some "Boolean")

def pulseExtActive : Prim :=
  .regRE false true 0

def pulseExtGate : Prim :=
  .logical .and 2 0

/-- Resolved static drawing. Block order keeps `Counter3` at index 3 and places
acyclic control blocks before the counter/comparator/gate feedback component. -/
def pulseExtDrawing (w L : ℕ) : Netlist PulseExtV where
  blocks := [(.inp, .inport 1), (.edge, pulseExtEdge),
    (.constant, pulseExtConstant w L), (.counter, pulseExtCounter w),
    (.one, pulseExtOne), (.active, pulseExtActive),
    (.rel, .relational "a!=b" 0), (.gate, pulseExtGate), (.out, .outport 1)]
  wires := [⟨.inp, 1, .edge, 1⟩, ⟨.edge, 1, .counter, 1⟩,
    ⟨.gate, 1, .counter, 2⟩, ⟨.one, 1, .active, 1⟩,
    ⟨.edge, 1, .active, 2⟩, ⟨.counter, 1, .rel, 1⟩,
    ⟨.constant, 1, .rel, 2⟩, ⟨.active, 1, .gate, 1⟩,
    ⟨.rel, 1, .gate, 2⟩, ⟨.gate, 1, .out, 1⟩]
  name
    | .inp => "in" | .edge => "posedge" | .constant => "Constant5"
    | .counter => "Counter3" | .one => "Constant1" | .active => "active"
    | .rel => "Relational5" | .gate => "Logical" | .out => "out"

/-- Integer mask resolver. Negative values have no finite real unsigned width
under the mask expression. -/
def pulseExt (pulse_len : ℤ) : Except String (Netlist PulseExtV) :=
  if pulse_len < 0 then .error "pulse_ext: mask logarithm has no finite real width"
  else .ok (pulseExtDrawing (pulseExtWidth pulse_len.toNat) pulse_len.toNat)

/-- Saturated unsigned constant represented by the resolved drawing. -/
def pulseExtLimit (w L : ℕ) : ℕ := min L (2^w - 1)

/-- Primitive execution recurrence for the startup-arming latch. -/
def pulseExtActiveTrace (edge : ℕ → Option TV) : ℕ → Option TV
  | 0 => pulseExtActive.initState [pulseExtOne.evalComb [], edge 0]
  | t+1 => pulseExtActive.stepState (pulseExtActiveTrace edge t) [pulseExtOne.evalComb [], edge t]

/-- Primitive execution recurrence, parameterized by the actual child's edge
stream and startup latch stream. -/
def pulseExtCountStepTrace (w L : ℕ) (edge act : ℕ → Option TV) : ℕ → Option TV
  | 0 => (pulseExtCounter w).initState []
  | t+1 =>
    let count := pulseExtCountStepTrace w L edge act t
    let active := do
      let a ← act t
      let c ← count
      let k ← (pulseExtConstant w L).evalComb []
      let r ← (Prim.relational "a!=b" 0).evalComb [c,k]
      pulseExtGate.evalComb [a,r]
    (pulseExtCounter w).stepState count [edge t,active]

def pulseExtOutputStepTrace (w L : ℕ) (edge act : ℕ → Option TV) (t : ℕ) : Option TV := do
  let a ← act t
  let c ← pulseExtCountStepTrace w L edge act t
  let k ← (pulseExtConstant w L).evalComb []
  let r ← (Prim.relational "a!=b" 0).evalComb [c,k]
  pulseExtGate.evalComb [a,r]

/-- Primitive execution recurrence, parameterized by the actual child's reset
stream. This is an intermediate execution equation, not the public specification. -/
def pulseExtCountTrace (w L : ℕ) (edge : ℕ → Option TV) (t : ℕ) : Option TV :=
  pulseExtCountStepTrace w L edge (pulseExtActiveTrace edge) t

def pulseExtOutputTrace (w L : ℕ) (edge : ℕ → Option TV) (t : ℕ) : Option TV :=
  pulseExtOutputStepTrace w L edge (pulseExtActiveTrace edge) t

end Casper.Blocks
