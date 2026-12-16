import CasperLean.Blocks.BiRealUnscr2xConfig
import CasperLean.Blocks.BiRealUnscr2xControl
import CasperLean.Blocks.BiRealUnscr2xPacking
import CasperLean.Blocks.ReorderFamilyContract
import CasperLean.Blocks.HilbertFamilyGraph

/-! Executable, source-named component circuit. Children execute their accepted
stateful semantics. Counter and enabled register observe pre-edge state; every
other parent pipeline advances on wall-clock edges. -/
namespace Casper.BiRealUnscr2x

structure Input where
  sync : Bool
  en : Bool
  even : ReorderFamily.Word
  odd : ReorderFamily.Word

structure BusEvent where
  word : ReorderFamily.Word
  origin : Option Nat
  oddStream : Bool
  deriving DecidableEq, Repr

def inputEnable (c : Config) (x : Nat → Input) (t : Nat) : Bool :=
  if c.async then (x t).en else true

def childInput (c : Config) (x : Nat → Input) (odd : Bool) (t : Nat) :
    ReorderFamily.Input :=
  ⟨(x t).sync, inputEnable c x t, fun _ => if odd then (x t).odd else (x t).even⟩

def childInitial (initial : Nat → ReorderFamily.Word) : Nat → ReorderFamily.LaneData :=
  fun address _ => initial address

def evenOutput (c : Config) (x : Nat → Input)
    (initial : Nat → ReorderFamily.Word) (t : Nat) : ReorderFamily.Output :=
  ReorderFamily.circuitAt c.even (childInput c x false) (childInitial initial) t

def oddOutput (c : Config) (x : Nat → Input)
    (initial : Nat → ReorderFamily.Word) (t : Nat) : ReorderFamily.Output :=
  ReorderFamily.circuitAt c.odd (childInput c x true) (childInitial initial) t

def zeroBus (c : Config) : ReorderFamily.Word := ⟨0, 2*c.lanes*c.width, false, 0⟩

/-- Source-interface domain for the packed buses. The total executable semantics
also projects malformed words, but that extension is not source correspondence. -/
def CanonicalWord (c : Config) (word : ReorderFamily.Word) : Prop :=
  word.width = 2*c.lanes*c.width ∧ word.signed = false ∧ word.binaryPoint = 0 ∧
  word.bits < 2^(2*c.lanes*c.width)

def CanonicalInputs (c : Config) (x : Nat → Input)
    (ei oi : Nat → ReorderFamily.Word) : Prop :=
  (∀ t, CanonicalWord c (x t).even ∧ CanonicalWord c (x t).odd) ∧
  (∀ address, CanonicalWord c (ei address) ∧ CanonicalWord c (oi address))

theorem canonical_zero (c : Config) : CanonicalWord c (zeroBus c) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  exact Nat.pow_pos (by decide)

def outputEvent (c : Config) (odd : Bool) (out : ReorderFamily.Output) : BusEvent :=
  ⟨out.data.headD (zeroBus c), out.origin, odd⟩

def counterReset (c : Config) (even : Nat → ReorderFamily.Output) (t : Nat) : Bool :=
  if c.async then (even t).syncOut && (even t).valid else (even t).syncOut

def counterEnable (c : Config) (even : Nat → ReorderFamily.Output) (t : Nat) : Bool :=
  if c.async then (even t).valid else true

def oddEnable (c : Config) (odd : Nat → ReorderFamily.Output) (t : Nat) : Bool :=
  if c.async then (odd t).valid else true

def count (c : Config) (even : Nat → ReorderFamily.Output) (t : Nat) : Nat :=
  counterCell (period c) (counterReset c even) (counterEnable c even) t

def oddDelay (c : Config) (odd : Nat → ReorderFamily.Output) (t : Nat) : Option BusEvent :=
  enabledCell (oddEnable c odd) (fun k => some (outputEvent c true (odd k))) t

def selected (c : Config) (even odd : Nat → ReorderFamily.Output) (t : Nat) : Option BusEvent :=
  if count c even t = 0 then some (outputEvent c false (even t)) else oddDelay c odd t

def evenDelay (c : Config) (even : Nat → ReorderFamily.Output) (t : Nat) : Option BusEvent :=
  Blocks.HilbertFamily.pipeline 1 (fun k => some (outputEvent c false (even k))) t

def muxDelay (c : Config) (even odd : Nat → ReorderFamily.Output) (t : Nat) : Option BusEvent :=
  Blocks.HilbertFamily.pipeline 1 (selected c even odd) t

def pairOptions {α β : Type} (a : Option α) (b : Option β) : Option (α × β) := do
  let x ← a
  let y ← b
  pure (x, y)

def joined (c : Config) (even odd : Nat → ReorderFamily.Output) (t : Nat) :
    Option (BusEvent × BusEvent) :=
  pairOptions (evenDelay c even t) (muxDelay c even odd t)

/-- Packed complex lanes are MSB first, real then imaginary in each lane.
All numerical values are signed fixed-point integers with c.binaryPoint metadata.
The modulo projection also gives a total interpretation to noncanonical words. -/
def component (c : Config) (word : ReorderFamily.Word) (i : Fin c.lanes)
    (imag : Bool) : Int :=
  let index := 2*i.val + if imag then 1 else 0
  let offset := c.width * (2*c.lanes - 1 - index)
  let h := Blocks.HilbertFamily.halfRange (c.width-1)
  Blocks.HilbertFamily.decodeSigned h (Int.ofNat (word.bits / 2^offset) % (2*h))

def decodeBus (c : Config) (word : ReorderFamily.Word) :
    Fin c.lanes → Blocks.HilbertFamily.Complex Int :=
  fun i => ⟨component c word i false, component c word i true⟩

def decodePair (c : Config) (pair : BusEvent × BusEvent) :
    Blocks.HilbertFamily.Frame Int c.lanes :=
  ⟨decodeBus c pair.1.word, decodeBus c pair.2.word⟩

def hilbertInput (c : Config) (even odd : Nat → ReorderFamily.Output) (t : Nat) :
    Option (Blocks.HilbertFamily.Frame Int c.lanes) :=
  (joined c even odd t).map (decodePair c)

structure Output (lanes : Nat) where
  data : Option (Blocks.HilbertFamily.Outputs Int lanes)
  pol13 : Option ReorderFamily.Word
  pol24 : Option ReorderFamily.Word
  syncOut : Option Bool
  dvalid : Option Bool
  origins : Option (Option (Bool × Nat) × Option (Bool × Nat))

def originPair (pair : BusEvent × BusEvent) : Option (Bool × Nat) × Option (Bool × Nat) :=
  (pair.1.origin.map (fun s => (pair.1.oddStream, s)),
   pair.2.origin.map (fun s => (pair.2.oddStream, s)))

def packWord (c : Config) (lanes : Fin c.lanes → Blocks.HilbertFamily.Complex Int) :
    ReorderFamily.Word :=
  ⟨packComplex c.width (List.ofFn lanes), 2*c.lanes*c.width, false, 0⟩

def parentData (c : Config) (even odd : Nat → ReorderFamily.Output) (t : Nat) :
    Option (Blocks.HilbertFamily.Outputs Int c.lanes) :=
  Blocks.HilbertFamily.Graph.fixedHistory (hilbertConfig c) (hilbertInput c even odd) t

def parentRun (c : Config) (even odd : Nat → ReorderFamily.Output) (t : Nat) : Output c.lanes :=
  { data := parentData c even odd t,
    pol13 := (parentData c even odd t).map (fun out => packWord c out.even),
    pol24 := (parentData c even odd t).map (fun out => packWord c out.odd),
    syncOut := Blocks.HilbertFamily.pipeline (latency c)
      (fun k => some (counterReset c even k)) t,
    dvalid := if c.async then Blocks.HilbertFamily.pipeline (latency c)
      (fun k => some (even k).valid) t else none,
    origins := (Blocks.HilbertFamily.pipeline (c.addLatency+c.convLatency)
      (joined c even odd) t).map originPair }

/-- Public executable entry point. Initial memories are explicit environmental
values, never a premise that the children return a desired result. -/
def run (c : Config) (x : Nat → Input)
    (evenInitial oddInitial : Nat → ReorderFamily.Word) (t : Nat) : Output c.lanes :=
  parentRun c (evenOutput c x evenInitial) (oddOutput c x oddInitial) t

theorem decoded_component_in_range (c : Config) (word : ReorderFamily.Word)
    (i : Fin c.lanes) (imag : Bool) :
    Blocks.HilbertFamily.SignedRange (Blocks.HilbertFamily.halfRange (c.width-1))
      (component c word i imag) := by
  have hh := Blocks.HilbertFamily.halfRange_positive (c.width-1)
  unfold component
  dsimp only
  have hp : 0 < 2 * Blocks.HilbertFamily.halfRange (c.width-1) := by omega
  have hlo := Int.emod_nonneg (b := 2 * Blocks.HilbertFamily.halfRange (c.width-1))
    (Int.ofNat (word.bits / 2 ^ (c.width * (2*c.lanes - 1 - (2*i.val + if imag then 1 else 0)))) )
    (by omega)
  have hhi := Int.emod_lt_of_pos
    (Int.ofNat (word.bits / 2 ^ (c.width * (2*c.lanes - 1 - (2*i.val + if imag then 1 else 0)))) ) hp
  unfold Blocks.HilbertFamily.decodeSigned Blocks.HilbertFamily.SignedRange
  cases imag <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at * <;>
    split <;> constructor <;> omega

theorem decoded_frame_legal (c : Config) (pair : BusEvent × BusEvent) :
    Blocks.HilbertFamily.FrameLegal (Blocks.HilbertFamily.halfRange (c.width-1))
      (decodePair c pair) := by
  intro i
  exact ⟨decoded_component_in_range c pair.1.word i false,
    decoded_component_in_range c pair.1.word i true,
    decoded_component_in_range c pair.2.word i false,
    decoded_component_in_range c pair.2.word i true⟩

theorem hilbert_input_legal (c : Config) (even odd : Nat → ReorderFamily.Output) :
    ∀ t frame, hilbertInput c even odd t = some frame →
      Blocks.HilbertFamily.FrameLegal (Blocks.HilbertFamily.halfRange (c.width-1)) frame := by
  intro t frame h
  unfold hilbertInput at h
  cases hp : joined c even odd t with
  | none => simp [hp] at h
  | some pair =>
    simp only [hp, Option.map_some, Option.some.injEq] at h
    cases h
    exact decoded_frame_legal c pair

theorem child_models_discharged (c : Config) (x : Nat → Input)
    (ei oi : Nat → ReorderFamily.Word) :
    ReorderFamily.TraceContract c.even (childInput c x false) (childInitial ei)
      (ReorderFamily.executionWires c.even (childInput c x false) (childInitial ei)) ∧
    ReorderFamily.TraceContract c.odd (childInput c x true) (childInitial oi)
      (ReorderFamily.executionWires c.odd (childInput c x true) (childInitial oi)) :=
  ⟨ReorderFamily.circuit_refines_source _ _ _, ReorderFamily.circuit_refines_source _ _ _⟩

theorem counter_bound (c : Config) (even : Nat → ReorderFamily.Output) (t : Nat) :
    count c even t < period c :=
  counter_bounded _ (period_positive c) _ _ _

end Casper.BiRealUnscr2x
