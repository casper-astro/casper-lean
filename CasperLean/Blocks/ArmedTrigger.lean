/-
  The fixed armed_trigger subsystem, mlib_devel m2025a, SLX SID 2.
    The embedded edge detector is flattened, not replaced by a correctness oracle.
-/
import CasperLean.Blocks.EdgeDetectComplete

namespace Casper.Blocks.ArmedTrigger
open Casper.HW

/-- The only public configuration is the fixed library drawing. -/
inductive Config | fixed
  deriving DecidableEq, Repr

theorem configurations_exhaustive (c : Config) : c = .fixed := by cases c; rfl

inductive Node | arm | trigger | zero | armed | gate | delay | invert | edge | out
  deriving DecidableEq, Repr

def boolTy : Ty := {w := 1, bool := true}
def bit (b : Bool) : TV := edgeBit b

/-- The seven parent blocks with the embedded child's three computational nodes
flattened into their parent. Child in/out boundary wires are identified, not delayed. -/
def drawing : Netlist Node where
  blocks := [(.arm, .inport 1), (.trigger, .inport 2),
    (.zero, .constant boolTy 0 "0"), (.armed, .regRE true true 1),
    (.gate, .logical .and 2 0), (.delay, .delay 1 false),
    (.invert, .inverter 0), (.edge, .logical .nor 2 0), (.out, .outport 1)]
  wires := [⟨.zero, 1, .armed, 1⟩, ⟨.edge, 1, .armed, 2⟩,
    ⟨.gate, 1, .armed, 3⟩, ⟨.armed, 1, .gate, 1⟩,
    ⟨.trigger, 1, .gate, 2⟩, ⟨.gate, 1, .out, 1⟩,
    ⟨.arm, 1, .delay, 1⟩, ⟨.arm, 1, .invert, 1⟩,
    ⟨.invert, 1, .edge, 1⟩, ⟨.delay, 1, .edge, 2⟩]
  name
    | .arm => "arm" | .trigger => "trig_in" | .zero => "Constant2"
    | .armed => "armed" | .gate => "Logical" | .delay => "edge_detect/Delay"
    | .invert => "edge_detect/Inverter" | .edge => "edge_detect/edge_op"
    | .out => "trig_out"

def generate (_ : Config) : Netlist Node := drawing

/-- A sufficient recursion budget; it grows with elapsed clocks because the
actual reference interpreter recursively follows the register's feedback. -/
def fuel (t : ℕ) : ℕ := 2 * t + 6

/-- Public executable entry point: the actual recursive Netlist.eval.
No assertion of equivalence to the distinct optimized Netlist.run is implicit. -/
def execute (inp : ℕ → ℕ → Option TV) (t : ℕ) : Option TV :=
  drawing.eval inp (fuel t) t .out 1

/-- One output stream, including clock zero and clock T. -/
def run (inp : ℕ → ℕ → Option TV) (T : ℕ) : Array (Array (Option TV)) :=
  #[(List.range (T + 1)).toArray.map (execute inp)]

/-! Independent public specifications. None of these definitions calls the
netlist, Prim.evalComb/stepState, execute, or run. -/

/-- Low-bit control decoding, including noncanonical model words. -/
def low (v : TV) : Bool := decide (v.bits % 2 = 1)

/-- Total word-level register contract. Missing controls and incompatible trigger
metadata produce absence, even when reset is asserted, matching the separately
proved primitive bridge. Such absence is not a physical validity port. -/
def wordNext (q : Option Bool) (e x : Option TV) : Option Bool := do
  let q ← q
  let e ← e
  let x ← x
  if x.ty = boolTy then
    some (if low e then true else q && !(low x))
  else none

def wordState (a x : ℕ → Option TV) : ℕ → Option Bool
  | 0 => some true
  | t + 1 => wordNext (wordState a x t) (EdgeWordContract .rising true a t) (x t)

def wordOutput (q : Option Bool) (x : Option TV) : Option TV := do
  let q ← q
  let x ← x
  if x.ty = boolTy then some (bit (q && low x)) else none

def WordContract (a x : ℕ → Option TV) (t : ℕ) : Option TV :=
  wordOutput (wordState a x t) (x t)

def rise (a : ℕ → Bool) (t : ℕ) : Bool := a t && !(edgePrevious a t)

/-- Independent Boolean state specification; reset/rearming has priority. -/
def ready (a x : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | t + 1 => rise a t || (ready a x t && !(x t))

def fires (a x : ℕ → Bool) (t : ℕ) : Bool := ready a x t && x t

/-- The history predicate does not execute a machine: either initial credit has
not been consumed, or a prior rising arm edge has no subsequent high trigger. -/
def Available (a x : ℕ → Bool) (t : ℕ) : Prop :=
  (∀ k < t, x k = false) ∨
    ∃ r < t, rise a r = true ∧ ∀ k, r < k → k < t → x k = false

def booleanInputs (a x : ℕ → Bool) (p t : ℕ) : Option TV :=
  if p = 1 then some (bit (a t)) else if p = 2 then some (bit (x t)) else none

end Casper.Blocks.ArmedTrigger
