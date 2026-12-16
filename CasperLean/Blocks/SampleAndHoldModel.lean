/-
  Source-grounded sample_and_hold, m2025a, casper_library_misc SID 158.
  The delay is on control, not data. Source and trust boundaries are documented
  in the Lean model. No vendor correctness axiom is used.
-/
import CasperLean.Core.EvalLemmas
import Mathlib.Data.Nat.Log

namespace Casper.SampleAndHold
open Casper.HW

/-- Every resolved unsigned counter width and integer Constant value. Saturation
is retained; zero width is a model case, not an assertion of vendor legality. -/
structure Config where
  width : ℕ
  raw : ℤ
  deriving DecidableEq, Repr

def boolTy : Ty := { w := 1, bool := true }
def bit (b : Bool) : TV := ⟨boolTy, if b then 1 else 0⟩
def low (v : TV) : Bool := decide (v.bits % 2 = 1)
def countTV (c : Config) (n : ℕ) : TV := ⟨{ w := c.width }, n⟩
def zeroLike (v : TV) : TV := { v with bits := 0 }

/-- Independent arithmetic description of the unsigned saturated constant. -/
def limit (c : Config) : ℕ := (max 0 (min (((2 ^ c.width : ℕ) - 1 : ℕ) : ℤ) c.raw)).toNat
def period (c : Config) : ℕ := limit c + 1

/-- Exact integer mask adapter. This error is a Lean resolution diagnostic,
not a MATLAB validation branch. Raw expressions/fractions/nonfinite inputs are
not silently rounded. Period one deliberately retains the literal width zero. -/
def resolve (p : ℤ) : Except String Config :=
  if 0 < p then .ok ⟨Nat.clog 2 p.toNat, p - 1⟩
  else .error "sample_and_hold: period logarithm has no finite real unsigned width"

inductive Node | sync | data | constant | counter | compare | gate | delay | register | out
  deriving DecidableEq, Repr

def counterPrim (c : Config) : Prim := .counter { w := c.width, rst := true }
def constantPrim (c : Config) : Prim := .constant { w := c.width } c.raw "period-1"

/-- Actual nine-node, nine-wire transcription. No child is replaced by a
semantic oracle. All six computational primitives are the shared core's. -/
def drawing (c : Config) : Netlist Node where
  blocks := [(.sync, .inport 1), (.data, .inport 2),
    (.constant, constantPrim c), (.counter, counterPrim c),
    (.compare, .relational "a>=b" 0), (.gate, .logical .or 2 0),
    (.delay, .delay 1 true), (.register, .regRE false true 0), (.out, .outport 1)]
  wires := [⟨.counter, 1, .compare, 1⟩, ⟨.constant, 1, .compare, 2⟩,
    ⟨.compare, 1, .gate, 1⟩, ⟨.sync, 1, .gate, 2⟩,
    ⟨.gate, 1, .counter, 1⟩, ⟨.gate, 1, .delay, 1⟩,
    ⟨.delay, 1, .register, 2⟩, ⟨.data, 1, .register, 1⟩,
    ⟨.register, 1, .out, 1⟩]
  name
    | .sync => "sync" | .data => "in" | .constant => "Constant3"
    | .counter => "Counter4" | .compare => "Relational" | .gate => "Logical"
    | .delay => "Delay10" | .register => "Register" | .out => "out"

def generate (p : ℤ) : Except String (Netlist Node) := (resolve p).map drawing

/-- Sufficient reference-interpreter fuel at arbitrary elapsed time. -/
def fuel (t : ℕ) : ℕ := 3 * t + 10
def execute (c : Config) (inp : ℕ → ℕ → Option TV) (t : ℕ) : Option TV :=
  (drawing c).eval inp (fuel t) t .out 1
def run (c : Config) (inp : ℕ → ℕ → Option TV) (T : ℕ) : Array (Array (Option TV)) :=
  #[(List.range (T + 1)).toArray.map (execute c inp)]

/-! Independent total optional-word specification. These definitions do not
call Netlist, Prim, execute, or run. The history specification in Schedule
will further identify exact contributing input events on present Boolean input. -/

def wordTriggerAt (c : Config) (q : Option ℕ) (s : Option TV) : Option Bool := do
  let n ← q
  let s ← s
  if s.ty = boolTy then some (low s || decide (limit c ≤ n)) else none

def wordNextCount (c : Config) (q : Option ℕ) (s : Option TV) : Option ℕ := do
  let n ← q
  let tr ← wordTriggerAt c q s
  some (if tr then 0 else (n + 1) % 2 ^ c.width)

def wordCount (c : Config) (sync : ℕ → Option TV) : ℕ → Option ℕ
  | 0 => some 0
  | t + 1 => wordNextCount c (wordCount c sync t) (sync t)

def wordTrigger (c : Config) (sync : ℕ → Option TV) (t : ℕ) : Option Bool :=
  wordTriggerAt c (wordCount c sync t) (sync t)

/-- Recursive eval's Delay checks the current control even when reading the
previous one. This is modeled absence, not a physical validity output. -/
def wordEnable (c : Config) (sync : ℕ → Option TV) (t : ℕ) : Option Bool := do
  let _ ← wordTrigger c sync t
  if t = 0 then some false else wordTrigger c sync (t - 1)

def wordNextHeld (q d : Option TV) (en : Option Bool) : Option TV := do
  let q ← q
  let d ← d
  let en ← en
  some (if en then d else q)

def wordHeld (c : Config) (sync data : ℕ → Option TV) : ℕ → Option TV
  | 0 => (data 0).map zeroLike
  | t + 1 => wordNextHeld (wordHeld c sync data t) (data t) (wordEnable c sync t)

def WordContract (c : Config) (inp : ℕ → ℕ → Option TV) (t : ℕ) : Option TV :=
  wordHeld c (inp 1) (inp 2) t

def inputs (sync : ℕ → Bool) (data : ℕ → TV) (port t : ℕ) : Option TV :=
  if port = 1 then some (bit (sync t)) else if port = 2 then some (data t) else none

theorem generated_structure (c : Config) :
    (drawing c).blocks.length = 9 ∧ (drawing c).wires.length = 9 ∧
      ((drawing c).blocks.map Prod.fst).Nodup := by
  refine ⟨rfl, rfl, ?_⟩
  simp [drawing]

theorem public_ports (c : Config) :
    ((drawing c).blocks.filterMap fun (n,p) => match p with
      | .inport k => some (n,k) | _ => none) = [(.sync,1),(.data,2)] ∧
    ((drawing c).blocks.filterMap fun (n,p) => match p with
      | .outport k => some (n,k) | _ => none) = [(.out,1)] := by
  exact ⟨rfl, rfl⟩

theorem control_wiring (c : Config) :
    (drawing c).driver .register 1 = some (.data,1) ∧
    (drawing c).driver .register 2 = some (.delay,1) ∧
    (drawing c).driver .delay 1 = some (.gate,1) ∧
    (drawing c).driver .counter 1 = some (.gate,1) ∧
    (drawing c).prim .register = some (.regRE false true 0) ∧
    (drawing c).prim .delay = some (.delay 1 true) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Complete source-name/port wiring inventory, not only a block count. -/
theorem source_wiring (c : Config) :
    ((drawing c).wires.map fun w =>
      ((drawing c).name w.src, w.sp, (drawing c).name w.dst, w.dp)) =
    [("Counter4",1,"Relational",1),("Constant3",1,"Relational",2),
     ("Relational",1,"Logical",1),("sync",1,"Logical",2),
     ("Logical",1,"Counter4",1),("Logical",1,"Delay10",1),
     ("Delay10",1,"Register",2),("in",1,"Register",1),("Register",1,"out",1)] := rfl

theorem source_primitives (c : Config) :
    (drawing c).prim .constant = some (constantPrim c) ∧
    (drawing c).prim .counter = some (counterPrim c) ∧
    (drawing c).prim .compare = some (.relational "a>=b" 0) ∧
    (drawing c).prim .gate = some (.logical .or 2 0) ∧
    (drawing c).prim .delay = some (.delay 1 true) ∧
    (drawing c).prim .register = some (.regRE false true 0) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem configurations_exhaustive (c : Config) :
    c.width = 0 ∨ (0 < c.width ∧ c.raw ≤ 0) ∨
      (0 < c.width ∧ 0 < c.raw ∧ c.raw < (2 ^ c.width : ℕ)) ∨
      (0 < c.width ∧ (2 ^ c.width : ℕ) ≤ c.raw) := by omega

end Casper.SampleAndHold
