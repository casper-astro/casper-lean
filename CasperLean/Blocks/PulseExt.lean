/-
The pinned m2025a `casper_library_misc/pulse_ext` drawing (SID 109).
The public mask has one expression, `pulse_len`, and computes
`bits = ceil(log2(pulse_len+1))`.  There is no `pulse_ext_init.m` and
no CASPER validation branch.  `pulseExt` resolves integer mask values;
`pulseExtDrawing` also exposes every resolved unsigned width/constant pair.
Raw MATLAB evaluation and vendor zero-width legality are external boundaries.
-/
import CasperLean.Blocks.Timing

namespace Casper.Blocks
open Casper.HW

inductive PulseExtV | inp | edge | constant | counter | rel | out
  deriving DecidableEq, Repr

/-- Exact unsigned width selected for a resolved nonnegative integer mask.
Zero deliberately remains width zero: the source contains no minimum-width clamp. -/
def pulseExtWidth (n : ℕ) : ℕ := if n = 0 then 0 else Nat.log2 n + 1

/-- The only sequential primitive at the parent level. Reset has priority over
enable in `Prim.stepState`; the comparator supplies its enable port. -/
def pulseExtCounter (w : ℕ) : Prim :=
  .counter {w := w, rst := true, en := true}

/-- The actual previously certified child runner, never an assumed edge contract. -/
def pulseExtEdge : Prim :=
  .lib "casper_library_misc/edge_detect"
    [("edge", "Rising"), ("polarity", "Active High")] 1 1
    (Netlist.sem 0 (edgeDetect "Rising" "Active High"))

def pulseExtConstant (w L : ℕ) : Prim :=
  .constant {w := w} L "pulse_len"

/-- Resolved static drawing. Block order is topological outside the counter
feedback component; names, public ports and every source wire are retained. -/
def pulseExtDrawing (w L : ℕ) : Netlist PulseExtV where
  blocks := [(.inp, .inport 1), (.edge, pulseExtEdge),
    (.constant, pulseExtConstant w L), (.counter, pulseExtCounter w),
    (.rel, .relational "a!=b" 0), (.out, .outport 1)]
  wires := [⟨.inp, 1, .edge, 1⟩, ⟨.edge, 1, .counter, 1⟩,
    ⟨.rel, 1, .counter, 2⟩, ⟨.counter, 1, .rel, 1⟩,
    ⟨.constant, 1, .rel, 2⟩, ⟨.rel, 1, .out, 1⟩]
  name
    | .inp => "in" | .edge => "posedge" | .constant => "Constant5"
    | .counter => "Counter3" | .rel => "Relational5" | .out => "out"

/-- Integer mask resolver. Negative values have no finite real unsigned width
under the mask expression. This diagnostic is a Lean resolution result, not a
claim that the source has an explicit error message or validation callback.
The zero-width result is retained as an executable model extension. -/
def pulseExt (pulse_len : ℤ) : Except String (Netlist PulseExtV) :=
  if pulse_len < 0 then .error "pulse_ext: mask logarithm has no finite real width"
  else .ok (pulseExtDrawing (pulseExtWidth pulse_len.toNat) pulse_len.toNat)

/-- Saturated unsigned constant represented by the resolved drawing. This also
covers wider/narrower resolved widths independently of the integer mask adapter. -/
def pulseExtLimit (w L : ℕ) : ℕ := min L (2^w - 1)

/-- Primitive execution recurrence, parameterized by the actual child's reset
stream. This is an intermediate execution equation, not the public specification. -/
def pulseExtCountTrace (w L : ℕ) (edge : ℕ → Option TV) : ℕ → Option TV
  | 0 => (pulseExtCounter w).initState []
  | t+1 =>
    let count := pulseExtCountTrace w L edge t
    let active := do
      let c ← count
      let k ← (pulseExtConstant w L).evalComb []
      (Prim.relational "a!=b" 0).evalComb [c,k]
    (pulseExtCounter w).stepState count [edge t,active]

def pulseExtOutputTrace (w L : ℕ) (edge : ℕ → Option TV) (t : ℕ) : Option TV := do
  let c ← pulseExtCountTrace w L edge t
  let k ← (pulseExtConstant w L).evalComb []
  (Prim.relational "a!=b" 0).evalComb [c,k]

end Casper.Blocks
