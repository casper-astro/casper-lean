import CasperLean.Blocks.U2nArithmetic
import CasperLean.Blocks.U2nState

/-!
The source-shaped, executable expression interpreter for the pinned static u2n
subsystem. Delay nodes use explicit zero-initialized finite registers; the state
bridge is in U2nState. This is a separate interpreter, not Netlist.run.
-/
namespace Casper.U2n

structure Mask where
  logWidth : Int
  logBinaryPoint : Int
  hidden : Bool := false
  deriving DecidableEq, Repr

def maskDefaults : Mask := ⟨9, 7, false⟩

structure InputFormat where
  width : Int
  signed : Bool
  binaryPoint : Int
  deriving DecidableEq, Repr

structure Config where
  inputWidth : Nat
  logWidth : Nat
  logBinaryPoint : Int
  inputSigned : Bool
  inputBinaryPoint : Int
  deriving DecidableEq, Repr

inductive ResolutionError | inputTooNarrow | radialWidthNonpositive
  deriving DecidableEq, Repr

/-- Model-domain adapter, not a claim about the vendor's diagnostics or order.
No integer binary point or signed input mode is silently discarded. -/
def resolve (m : Mask) (i : InputFormat) : Except ResolutionError Config :=
  if i.width < 11 then .error .inputTooNarrow
  else if m.logWidth ≤ 0 then .error .radialWidthNonpositive
  else .ok ⟨i.width.toNat, m.logWidth.toNat, m.logBinaryPoint, i.signed, i.binaryPoint⟩

/-- Fully resolved bit images. Only addresses 0 through 2047 are ever observed.
These data contain no correctness hypotheses or assumed child behavior. -/
structure Images where
  radial : Nat → Nat
  sine : Nat → Nat

def combine (f : Nat → Nat → Nat) : Option Nat → Option Nat → Option Nat
  | some a, some b => some (f a b)
  | _, _ => none

inductive Expr
  | input
  | constant (word : Nat)
  | slice (offset width : Nat) (input : Expr)
  | top (input : Expr)
  | radial (address : Expr)
  | sine (address : Expr)
  | xor1 (a b : Expr)
  | invert1 (a : Expr)
  | concat (lowWidth : Nat) (high low : Expr)
  | multiply (radial phase : Expr)
  | delay (cycles : Nat) (input : Expr)
  deriving DecidableEq, Repr

/-- Structural recursion is the actual primitive interpreter. Missing inputs
propagate through combinational operations; they do not mean a clock enable. -/
def eval (c : Config) (images : Images) (input : Signal) : Expr → Signal
  | .input => input
  | .constant w => fun _ => some w
  | .slice offset width e => fun t => (eval c images input e t).map
      (fun w => w / 2 ^ offset % 2 ^ width)
  | .top e => fun t => (eval c images input e t).map
      (fun w => w / 2 ^ (c.inputWidth - 11) % 2048)
  | .radial e => fun t => (eval c images input e t).map (radialRaw c.logWidth images.radial)
  | .sine e => fun t => (eval c images input e t).map (sineRaw images.sine)
  | .xor1 a b => fun t => combine (fun x y => (x % 2 + y % 2) % 2)
      (eval c images input a t) (eval c images input b t)
  | .invert1 a => fun t => (eval c images input a t).map (fun w => 1 - w % 2)
  | .concat n a b => fun t => combine (fun x y => x * 2 ^ n + y % 2 ^ n)
      (eval c images input a t) (eval c images input b t)
  | .multiply a b => fun t => combine (fullProduct c.logWidth)
      (eval c images input a t) (eval c images input b t)
  | .delay d a => delaySignal d (eval c images input a)

def bottom : Expr := .slice 0 11 .input
def top : Expr := .top .input
def bit10 : Expr := .slice 10 1 bottom
def bit9 : Expr := .slice 9 1 bottom
def low9 : Expr := .slice 0 9 bottom
def phaseSin : Expr := .delay 1 bottom
def phaseXor : Expr := .delay 1 (.xor1 bit10 bit9)
def phaseInv : Expr := .delay 1 (.invert1 bit9)
def phaseCos : Expr := .concat 9 (.concat 1 phaseXor phaseInv) low9
def radialRom : Expr := .delay 6 (.radial top)
def radialDelay : Expr := .delay 1 radialRom
def sineRamA : Expr := .delay 1 (.sine phaseSin)
def sineRamB : Expr := .delay 1 (.sine phaseCos)
def sineDelay : Expr := .delay 1 sineRamA
def cosineDelay : Expr := .delay 1 sineRamB
def n1 : Expr := .delay 3 (.multiply radialDelay sineDelay)
def n2 : Expr := .delay 3 (.multiply radialDelay cosineDelay)

/-- All register banks, including both read ports of the immutable dual-port RAM.
The diagnostic Gateway Outs and Scope do not drive either public output. -/
def registerBanks : List (String × Nat × Expr) :=
  [("log_lut", 6, .radial top), ("Delay", 1, radialRom),
   ("phase_gen/Delay3", 1, bottom),
   ("phase_gen/Logical", 1, .xor1 bit10 bit9),
   ("phase_gen/Inverter", 1, .invert1 bit9),
   ("sincos_lut/A", 1, .sine phaseSin), ("sincos_lut/B", 1, .sine phaseCos),
   ("Delay1", 1, sineRamA), ("Delay2", 1, sineRamB),
   ("r_sin", 3, .multiply radialDelay sineDelay),
   ("r_cos", 3, .multiply radialDelay cosineDelay)]

def machineState (c : Config) (images : Images) (input : Signal) (t : Nat) :
    List (List (Option Nat)) :=
  registerBanks.map fun bank => List.ofFn (runRegisters bank.2.1
    (eval c images input bank.2.2) t)

structure Word where
  raw : Nat
  width : Nat
  binaryPoint : Int
  signed : Bool
  deriving DecidableEq, Repr

def pack (c : Config) (raw : Nat) : Word :=
  ⟨raw, c.logWidth + 8, c.logBinaryPoint + 7, true⟩

def output (c : Config) (images : Images) (input : Signal) (t : Nat) :
    Option Word × Option Word :=
  ((eval c images input n1 t).map (pack c), (eval c images input n2 t).map (pack c))

/-- Finite prefixes of the same infinite-history execution, ordered n1 then n2. -/
def run (c : Config) (images : Images) (input : Signal) (horizon : Nat) :
    Array (Array (Option Word)) :=
  #[Array.ofFn (fun t : Fin (horizon + 1) => (output c images input t).1),
    Array.ofFn (fun t : Fin (horizon + 1) => (output c images input t).2)]

/-- Ghost event occurrences follow the same wiring but never inspect payloads.
Three occurrences of the old angular event in cosine are the two XOR inputs
and the inverter input. -/
def origins : Expr → Nat → List Nat
  | .input, t => [t]
  | .constant _, _ => []
  | .slice _ _ a, t | .top a, t | .radial a, t | .sine a, t | .invert1 a, t => origins a t
  | .xor1 a b, t | .concat _ a b, t | .multiply a b, t => origins a t ++ origins b t
  | .delay d a, t => if t < d then [] else origins a (t-d)

theorem configuration_coverage (m : Mask) (i : InputFormat) :
    (i.width < 11 ∧ resolve m i = .error .inputTooNarrow) ∨
    (11 ≤ i.width ∧ m.logWidth ≤ 0 ∧ resolve m i = .error .radialWidthNonpositive) ∨
    (11 ≤ i.width ∧ 0 < m.logWidth ∧
      resolve m i = .ok ⟨i.width.toNat, m.logWidth.toNat, m.logBinaryPoint,
        i.signed, i.binaryPoint⟩) := by
  by_cases hi : i.width < 11
  · exact Or.inl ⟨hi, by simp [resolve, hi]⟩
  · by_cases hw : m.logWidth ≤ 0
    · exact Or.inr (Or.inl ⟨by omega, hw, by simp [resolve, hi, hw]⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega, by simp [resolve, hi, hw]⟩)

theorem hidden_irrelevant (m : Mask) (i : InputFormat) (b : Bool) :
    resolve {m with hidden := b} i = resolve m i := rfl

theorem default_resolves (i : InputFormat) (hi : 11 ≤ i.width) :
    resolve maskDefaults i = .ok ⟨i.width.toNat, 9, 7, i.signed, i.binaryPoint⟩ := by
  simp [resolve, maskDefaults, show ¬ i.width < 11 by omega]

theorem register_inventory : registerBanks.length = 11 ∧
    (registerBanks.map (fun bank => bank.2.1)).sum = 20 := by decide

theorem state_initial (c : Config) (images : Images) (input : Signal) :
    machineState c images input 0 =
      registerBanks.map (fun bank => List.replicate bank.2.1 (some 0)) := by
  have hreg : ∀ n, List.ofFn (initialRegisters n) = List.replicate n (some 0) := fun n => by
    apply List.ext_getElem <;> simp [initialRegisters]
  simp [machineState, runRegisters, hreg]

theorem represented_delay_state (c : Config) (images : Images) (input : Signal)
    (e : Expr) (d t : Nat) (hd : 0 < d) :
    eval c images input (.delay d e) t =
      runRegisters d (eval c images input e) t ⟨d-1, by omega⟩ := by
  exact delaySignal_eq_registers d hd (eval c images input e) t

theorem output_metadata (c : Config) (raw : Nat) :
    (pack c raw).width = c.logWidth + 8 ∧
    (pack c raw).binaryPoint = c.logBinaryPoint + 7 ∧
    (pack c raw).signed = true ∧ (pack c raw).raw = raw := ⟨rfl, rfl, rfl, rfl⟩

theorem run_shape (c : Config) (images : Images) (input : Signal) (horizon : Nat) :
    (run c images input horizon).size = 2 ∧
    (run c images input horizon)[0]!.size = horizon + 1 ∧
    (run c images input horizon)[1]!.size = horizon + 1 := by
  simp [run]

end Casper.U2n
