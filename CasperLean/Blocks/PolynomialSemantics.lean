import CasperLean.Blocks.PolynomialArithmetic
import CasperLean.Core.Ports

/-!
# Executable source circuit and independent event-indexed contract

The executable entry point is `execute`, the recursive interpreter of the
generated `Circuit`.  It is deliberately not a claim about the repository's
different `Netlist.run` interpreter or about MATLAB/vendor execution.

Each source Mult/AddSub latency is represented at its node.  Coefficient
delays, the pre-multiplier x-delay chain, the a0 delay, and final conversion
latency are all represented separately.  `powerSpec`, `sumSpec` and
`publicSpec` are event-indexed mathematical recurrences: they do not invoke
the circuit generator or its interpreter.  `execute_contract` connects the
two for every configuration, every profile and every input history.

Unspecified AddSub operation/precision and final Convert signedness are
explicit resolved profile data.  A fresh-vendor Add/Full/Signed profile is
one instance, not an assertion about an unset vendor default.  Error-mode
conversion is absence in this Lean model, not a hardware validity pin.
-/

namespace Casper.Polynomial

abbrev Trace (α : Type) := Int → Option α

structure Inputs (α : Type) where
  misc : Trace α
  x : Trace Word
  coefficient : Nat → Nat → Trace Word

structure Cast where
  format : Format
  quantization : Quantization
  overflow : Overflow
  width_pos : 0 < format.width
  deriving Repr

/-- Resolved inherited vendor choices.  No desired-output premise is stored. -/
structure Profile where
  subtract : Nat → Nat → Bool
  precision : Nat → Nat → Option Cast
  outputSigned : Nat → Bool

def fullAddition : Profile :=
  { subtract := fun _ _ => false, precision := fun _ _ => none,
    outputSigned := fun _ => true }

def map₂ (f : α → β → γ) (a : Option α) (b : Option β) : Option γ :=
  a.bind fun x => b.map fun y => f x y

theorem map₂_mul_comm (a b : Option Dyadic) :
    map₂ Dyadic.mul a b = map₂ Dyadic.mul b a := by
  cases a <;> cases b <;> simp [map₂, Dyadic.mul_comm]

def castDyadic (cast : Option Cast) (x : Dyadic) : Option Dyadic :=
  match cast with
  | none => some x
  | some c => (convert c.format c.quantization c.overflow x).map wordValue

def stageValue (p : Profile) (poly stage : Nat) (a b : Dyadic) : Option Dyadic :=
  castDyadic (p.precision poly stage)
    (if p.subtract poly stage then Dyadic.sub a b else Dyadic.add a b)

def stageOption (p : Profile) (poly stage : Nat)
    (a b : Option Dyadic) : Option Dyadic :=
  a.bind fun x => b.bind fun y => stageValue p poly stage x y

def xFormat (c : ActiveConfig) : Format :=
  { width := xWidth c, signed := true, binPt := c.binPtIn }

def outputFormat (c : ActiveConfig) (p : Profile) (poly : Nat) : Format :=
  { width := c.bitsOut, signed := p.outputSigned poly, binPt := c.binPtOut }

/-- Source convx, preserving the complete output word and its format. -/
def xInputWord (c : ActiveConfig) (i : Inputs α) (t : Int) : Option Word :=
  (i.x t).bind fun w =>
    convert (xFormat c) .truncate .wrap (wordValue w)

/-- Numeric power input derived from the complete convx output. -/
def xInput (c : ActiveConfig) (i : Inputs α) (t : Int) : Option Dyadic :=
  (xInputWord c i t).map wordValue

def coefficientInput (i : Inputs α) (poly coefficient : Nat) (t : Int) :
    Option Dyadic := (i.coefficient poly coefficient t).map wordValue

/-- A source-wired numeric circuit; every register latency is explicit. -/
inductive Circuit where
  | x
  | coefficient (poly coefficient : Nat)
  | delay (latency : Nat) (input : Circuit)
  | multiply (latency : Nat) (left right : Circuit)
  | accumulate (latency poly stage : Nat) (left right : Circuit)
  deriving Repr

/-- Recursive, causal circuit interpreter.  Primitive values are concrete. -/
def evaluate (c : ActiveConfig) (p : Profile) (i : Inputs α) :
    Circuit → Int → Option Dyadic
  | .x, t => xInput c i t
  | .coefficient poly coefficient, t => coefficientInput i poly coefficient t
  | .delay latency input, t => evaluate c p i input (t - (latency : Int))
  | .multiply latency left right, t =>
    map₂ Dyadic.mul (evaluate c p i left (t - (latency : Int)))
      (evaluate c p i right (t - (latency : Int)))
  | .accumulate latency poly stage left right, t =>
    stageOption p poly stage (evaluate c p i left (t - (latency : Int)))
      (evaluate c p i right (t - (latency : Int)))

/-- Chain of individual x_d delays. The tap for x^(k+2) has k registers
of latency L. Only after wiring that multiplier can the next tap advance. -/
def tapCircuit (latency : Nat) : Nat → Circuit
  | 0 => .x
  | k + 1 => .delay latency (tapCircuit latency k)

def powerCircuit (degree latency : Nat) : Nat → Circuit
  | 0 => .x
  | k + 1 => .multiply latency (tapCircuit latency k) (powerCircuit degree latency k)

def termCircuit (degree latency poly : Nat) : Nat → Circuit
  | 0 => .delay latency (.coefficient poly 0)
  | k + 1 => .multiply latency
      (powerCircuit degree latency k)
      (if k = 0 then .coefficient poly 1
       else .delay (k * latency) (.coefficient poly (k + 1)))

def sumCircuit (degree latency poly : Nat) : Nat → Circuit
  | 0 => termCircuit degree latency poly 0
  | k + 1 => .accumulate latency poly (k + 1)
      (sumCircuit degree latency poly k)
      (termCircuit degree latency poly (k + 1))

/-- Independent input-event product.  Its clock e is the coefficient event,
not the running node clock; every recursive factor retains that event. -/
def powerSpec (degree latency : Nat) (x : Trace Dyadic) : Nat → Int → Option Dyadic
  | 0, e => x e
  | k + 1, e => map₂ Dyadic.mul (x e) (powerSpec degree latency x k e)

def termSpec (degree latency : Nat) (x : Trace Dyadic)
    (coefficient : Nat → Trace Dyadic) : Nat → Int → Option Dyadic
  | 0, e => coefficient 0 e
  | k + 1, e => map₂ Dyadic.mul (coefficient (k + 1) e)
      (powerSpec degree latency x k e)

/-- Mathematical ordered sum at ONE coefficient event, including every
resolved Add/Sub operation and any explicit intermediate quantization. -/
def sumSpec (degree latency : Nat) (p : Profile) (poly : Nat)
    (x : Trace Dyadic) (coefficient : Nat → Trace Dyadic) :
    Nat → Int → Option Dyadic
  | 0, e => coefficient 0 e
  | k + 1, e => stageOption p poly (k + 1)
      (sumSpec degree latency p poly x coefficient k e)
      (termSpec degree latency x coefficient (k + 1) e)

theorem tap_semantics (c : ActiveConfig) (p : Profile) (i : Inputs α)
    (latency k : Nat) (t : Int) :
    evaluate c p i (tapCircuit latency k) t = xInput c i (t - (k * latency : Nat)) := by
  induction k generalizing t with
  | zero => simp [tapCircuit, evaluate]
  | succ k ih =>
    simp only [tapCircuit, evaluate, ih, Nat.add_mul, Nat.one_mul, Int.natCast_add]
    congr 1
    omega

theorem powerCircuit_semantics (c : ActiveConfig) (p : Profile) (i : Inputs α)
    (degree latency k : Nat) (e : Int) :
    evaluate c p i (powerCircuit degree latency k) (e + (k * latency : Nat)) =
      powerSpec degree latency (xInput c i) k e := by
  induction k with
  | zero => simp [powerCircuit, evaluate, powerSpec]
  | succ k ih =>
    have time : e + ((k + 1) * latency : Nat) - (latency : Int) =
        e + (k * latency : Nat) := by
      simp only [Nat.add_mul, Nat.one_mul, Int.natCast_add]
      omega
    simp only [powerCircuit, evaluate, time, tap_semantics, powerSpec, ih, Int.add_sub_cancel]

theorem termCircuit_semantics (c : ActiveConfig) (p : Profile) (i : Inputs α)
    (degree latency poly k : Nat) (e : Int) :
    evaluate c p i (termCircuit degree latency poly (k + 1))
        (e + ((k + 1) * latency : Nat)) =
      termSpec degree latency (xInput c i) (coefficientInput i poly) (k + 1) e := by
  have time : e + ((k + 1) * latency : Nat) - (latency : Int) =
      e + (k * latency : Nat) := by
    simp only [Nat.add_mul, Nat.one_mul, Int.natCast_add]
    omega
  have coefficientTime : e + (k * latency : Nat) - (k * latency : Nat) = e := by omega
  simp only [termCircuit, evaluate, time, powerCircuit_semantics, termSpec]
  rw [map₂_mul_comm]
  split
  · subst k
    simp [evaluate]
  · simp only [evaluate, coefficientTime]

theorem sumCircuit_semantics (c : ActiveConfig) (p : Profile) (i : Inputs α)
    (degree latency poly n : Nat) (e : Int) :
    evaluate c p i (sumCircuit degree latency poly n)
        (e + ((n + 1) * latency : Nat)) =
      sumSpec degree latency p poly (xInput c i) (coefficientInput i poly) n e := by
  induction n with
  | zero => simp [sumCircuit, termCircuit, evaluate, sumSpec]
  | succ n ih =>
    have time : e + ((n + 1 + 1) * latency : Nat) - (latency : Int) =
        e + ((n + 1) * latency : Nat) := by
      simp only [Nat.add_mul, Nat.one_mul, Int.natCast_add]
      omega
    simp only [sumCircuit, evaluate, time, ih, termCircuit_semantics, sumSpec]

/-- Ordered ports and latency of all recursively generated nodes, including
the direct degree-one coefficient edge. -/
theorem generated_stages (d l p k : Nat) :
    tapCircuit l 0 = .x ∧ tapCircuit l (k+1) = .delay l (tapCircuit l k) ∧
    powerCircuit d l 0 = .x ∧
    powerCircuit d l (k+1) = .multiply l (tapCircuit l k) (powerCircuit d l k) ∧
    termCircuit d l p 0 = .delay l (.coefficient p 0) ∧
    termCircuit d l p 1 = .multiply l .x (.coefficient p 1) ∧
    termCircuit d l p (k+2) = .multiply l (powerCircuit d l (k+1))
      (.delay ((k+1)*l) (.coefficient p (k+2))) ∧
    sumCircuit d l p 0 = .delay l (.coefficient p 0) ∧
    sumCircuit d l p (k+1) = .accumulate l p (k+1) (sumCircuit d l p k)
      (termCircuit d l p (k+1)) := by
  repeat' first | rfl | constructor

structure Outputs (α : Type) where
  misc : Option α
  x : Option Word
  values : List (Option Word)
  deriving Repr

def convertOutput (c : ActiveConfig) (p : Profile) (poly : Nat) (value : Option Dyadic) :
    Option Word := value.bind (convert (outputFormat c p poly) c.quantization c.overflow)

def executeValue (c : ActiveConfig) (p : Profile) (i : Inputs α)
    (poly : Nat) (t : Int) : Option Word :=
  convertOutput c p poly (evaluate c p i
    (sumCircuit (activeDegree c) c.multLatency poly (activeDegree c))
    (t - (c.convLatency : Int)))

def publicValueSpec (c : ActiveConfig) (p : Profile) (i : Inputs α)
    (poly : Nat) (t : Int) : Option Word :=
  convertOutput c p poly
    (sumSpec (activeDegree c) c.multLatency p poly (xInput c i)
      (coefficientInput i poly) (activeDegree c) (t - (valueLatency c : Int)))

/-- The final source x delay follows the accumulated prefix delay chain. -/
def xCircuit (c : ActiveConfig) : Circuit :=
  .delay (xFinalLatency c) (tapCircuit c.multLatency (activeDegree c - 2))

theorem xCircuit_semantics (c : ActiveConfig) (p : Profile) (i : Inputs α) (t : Int) :
    evaluate c p i (xCircuit c) t = xInput c i (t - (sidebandLatency c : Int)) := by
  have h := x_total_latency c
  have ht : t - (xFinalLatency c : Int) - (xPrefixLatency c : Int) =
      t - (sidebandLatency c : Int) := by omega
  simp only [xCircuit, evaluate, tap_semantics]
  rw [← ht]
  rfl

/-- The public x path carries the complete converted word through both delays. -/
def xWordCircuit (c : ActiveConfig) (i : Inputs α) (t : Int) : Option Word :=
  xInputWord c i (t - (xFinalLatency c : Int) - (xPrefixLatency c : Int))

theorem xWordCircuit_semantics (c : ActiveConfig) (i : Inputs α) (t : Int) :
    xWordCircuit c i t = xInputWord c i (t - (sidebandLatency c : Int)) := by
  have h := x_total_latency c
  have ht : t - (xFinalLatency c : Int) - (xPrefixLatency c : Int) =
      t - (sidebandLatency c : Int) := by omega
  simp only [xWordCircuit, ht]

theorem x_word_numeric_bridge (c : ActiveConfig) (p : Profile) (i : Inputs α) (t : Int) :
    (xWordCircuit c i t).map wordValue = evaluate c p i (xCircuit c) t := by
  rw [xWordCircuit_semantics, xCircuit_semantics]
  rfl

def executeActive (c : ActiveConfig) (p : Profile) (i : Inputs α) (t : Int) : Outputs α :=
  { misc := i.misc (t - (sidebandLatency c : Int)),
    x := xWordCircuit c i t,
    values := (List.range c.nPolys).map fun poly => executeValue c p i poly t }

def publicActiveSpec (c : ActiveConfig) (p : Profile) (i : Inputs α) (t : Int) : Outputs α :=
  { misc := i.misc (t - (sidebandLatency c : Int)),
    x := xInputWord c i (t - (sidebandLatency c : Int)),
    values := (List.range c.nPolys).map fun poly => publicValueSpec c p i poly t }

def execute (r : Resolved) (p : Profile) (i : Inputs α) (t : Int) : Outputs α :=
  match r with
  | .bypass => { misc := i.misc t, x := i.x t, values := [] }
  | .active c => executeActive c p i t

def publicSpec (r : Resolved) (p : Profile) (i : Inputs α) (t : Int) : Outputs α :=
  match r with
  | .bypass => { misc := i.misc t, x := i.x t, values := [] }
  | .active c => publicActiveSpec c p i t

theorem executeValue_contract (c : ActiveConfig) (p : Profile) (i : Inputs α)
    (poly : Nat) (t : Int) : executeValue c p i poly t = publicValueSpec c p i poly t := by
  have time : t - (c.convLatency : Int) =
      (t - (valueLatency c : Int)) + ((activeDegree c + 1) * c.multLatency : Nat) := by
    simp only [valueLatency, Int.natCast_add]
    omega
  simp only [executeValue, time, sumCircuit_semantics, publicValueSpec]

/-- Complete source-circuit to independent public-contract equality.  No
child-correctness, StepContract, or refinement hypothesis is assumed. -/
theorem execute_contract (r : Resolved) (p : Profile) (i : Inputs α) (t : Int) :
    execute r p i t = publicSpec r p i t := by
  cases r with
  | bypass => rfl
  | active c =>
    simp only [execute, publicSpec, executeActive, publicActiveSpec, xWordCircuit_semantics,
      executeValue_contract]

theorem public_output_shape (c : ActiveConfig) (p : Profile) (i : Inputs α) (t : Int) :
    (executeActive c p i t).values.length = c.nPolys := by
  simp [executeActive]

/-- A finite observation of the same unbounded semantics; no rebuild/flush
occurs when an observer extends its horizon. -/
def run (r : Resolved) (p : Profile) (i : Inputs α) (horizon : Nat) : List (Outputs α) :=
  (List.range horizon).map fun (t : Nat) => execute r p i (t : Int)

theorem run_contract (r : Resolved) (p : Profile) (i : Inputs α) (horizon : Nat) :
    run r p i horizon =
      (List.range horizon).map (fun (t : Nat) => publicSpec r p i (t : Int)) := by
  simp only [run, execute_contract]

end Casper.Polynomial

namespace Casper.Polynomial.Simulink
open Casper.Simulink Casper.HW

/-- Inherited port formats. Each coefficient may have its own binary point. -/
structure Layout where
  misc : Ty
  x : Format
  coeff : Nat → Nat → Format

def ty (f : Format) : Ty :=
  { w := f.width, arith := if f.signed then .signed else .unsigned, bp := f.binPt }

def count : Resolved → Nat | .bypass => 0 | .active c => c.nPolys
def terms : Resolved → Nat | .bypass => 0 | .active c => activeDegree c + 1
def latency : Resolved → Nat | .bypass => 0 | .active c => sidebandLatency c

def inputs (r : Resolved) (l : Layout) : Ports :=
  join (single l.misc) (join (single (ty l.x))
    ⟨Grid (count r) (terms r), fun i => ty (l.coeff i.1 i.2), true⟩)

def outputs (r : Resolved) (l : Layout) (p : Profile) : Ports :=
  let xf := match r with | .bypass => l.x | .active c => xFormat c
  let yf := fun i => match r with | .bypass => l.x | .active c => outputFormat c p i
  join (single l.misc) (join (single (ty xf))
    ⟨Fin (count r), fun i => ty (yf i), true⟩)

/-- Traces are absent before clock zero. The misc path carries the alignment marker. -/
def encode (r : Resolved) (l : Layout) (x : Stream (inputs r l)) :
    Inputs (Nat × Bool) where
  misc t := if t < 0 then none else
    some (((x t.toNat).data (.inl ())).toNat, (x t.toNat).sync)
  x t := if t < 0 then none else some ⟨l.x, ((x t.toNat).data (.inr (.inl ()))).toNat⟩
  coefficient i j t :=
    if t < 0 then none else
    if hi : i < count r then
      if hj : j < terms r then
        some ⟨l.coeff i j, ((x t.toNat).data (.inr (.inr (⟨i, hi⟩, ⟨j, hj⟩)))).toNat⟩
      else none
    else none

def decode (r : Resolved) (l : Layout) (p : Profile) (y : Outputs (Nat × Bool)) :
    PortFrame (outputs r l p) :=
  let side := y.misc.getD (0, false)
  ⟨fun i => BitVec.ofNat _ (match i with
    | .inl _ => side.1
    | .inr (.inl _) => (y.x.map Word.raw).getD 0
    | .inr (.inr k) => ((y.values[k.val]?.join).map Word.raw).getD 0), side.2⟩

def block (r : Resolved) (l : Layout) (p : Profile) :
    SimulinkBlock (inputs r l) (outputs r l p) :=
  ⟨fun x t => decode r l p (execute r p (encode r l x) t)⟩

theorem spec (r : Resolved) (l : Layout) (p : Profile) :
    Spec (block r l p) (fun x t => decode r l p (publicSpec r p (encode r l x) t)) := by
  intro x
  funext t
  exact congrArg (decode r l p) (execute_contract r p (encode r l x) t)

theorem sync (r : Resolved) (l : Layout) (p : Profile) :
    SyncContract (block r l p) (latency r) := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  rw [spec r l p x]
  funext t
  cases r with
  | bypass =>
    have h : ¬ (t : Int) < 0 := by omega
    simp only [pulses, decode, publicSpec, encode, h, ↓reduceIte]
    rfl
  | active c =>
    change ((if (t : Int) - sidebandLatency c < 0 then none else
      some (((x ((t : Int) - sidebandLatency c).toNat).data (.inl ())).toNat,
        (x ((t : Int) - sidebandLatency c).toNat).sync)).getD (0, false)).2 =
          shift (sidebandLatency c) false (pulses x) t
    have ht : ((t : Int) - sidebandLatency c).toNat = t - sidebandLatency c := by omega
    have h : ((t : Int) - sidebandLatency c < 0) ↔ ¬ sidebandLatency c ≤ t := by omega
    simp only [ht, shift, h, ite_not]
    split <;> rfl

end Casper.Polynomial.Simulink
