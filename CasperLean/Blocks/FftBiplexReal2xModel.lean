import CasperLean.Blocks.FftBiplexReal2xConfig
import CasperLean.Blocks.BiplexCoreFamilyContract
import CasperLean.Blocks.BiRealUnscr2xContract
import CasperLean.Blocks.RiToCComplete
import CasperLean.Blocks.BusCreateComplete
import CasperLean.Blocks.BusExpandCompleteFields

/-!
Source-shaped execution of `casper_library_ffts/fft_biplex_real_2x`.
The two stateful children execute their accepted interpreters. Stateless
packing is the accepted primitive specialization, bridged to the existing
Netlist runners in the contract module. Absence at a total child input is
explicitly zero/false-filled, as in the accepted core; it is not a hardware
validity assertion. There is no additional parent state or retiming.
-/
namespace Casper.FftBiplexReal2x
open Casper.HW Casper.Blocks

structure Graph where
  nodes : List Node
  wires : List Wire
  inputs : List (Node × Nat)
  outputs : List (Node × Nat)

/-- Port-numbered inventory for the proposed parent drawing. -/
def generatedGraph (p : Parameters) : Graph :=
  ⟨sourceNodes p, sourceWires p, inputPorts p, outputPorts p⟩

structure Input where
  real : Nat → Nat
  sync : Bool := false
  shift : Nat := 0
  enable : Bool := true

/-- Zero-based public real port identity, before the two control ports. -/
def inputIndex (lane : Nat) (odd imaginary : Bool) : Nat :=
  4 * lane + (if odd then 2 else 0) + (if imaginary then 1 else 0)

def realWord (p : Parameters) (x : Input) (index : Nat) : TV :=
  ⟨{ w := p.inputBitWidth.toNat, arith := .signed, bp := effectiveBinPt p }, x.real index⟩

def pairWord (p : Parameters) (x : Input) (lane : Nat) (odd : Bool) : TV :=
  ⟨{ w := p.inputBitWidth.toNat + p.inputBitWidth.toNat },
    (x.real (inputIndex lane odd false)) * 2 ^ p.inputBitWidth.toNat +
      x.real (inputIndex lane odd true)⟩

def pairWords (p : Parameters) (x : Input) (odd : Bool) : List TV :=
  (List.range p.nInputs.toNat).map (fun lane => pairWord p x lane odd)

def packFields (words : List TV) : TV :=
  ⟨{ w := (words.map (·.ty.w)).sum },
    Casper.concat (words.map (fun word => (word.bits, word.ty.w)))⟩

def packedInput (p : Parameters) (x : Input) (odd : Bool) : TV :=
  packFields (pairWords p x odd)

/-- Payloads of inherited public inports whose physical driving wires already
have exactly `inputBitWidth` bits. The caller supplies that width and, for real
sample interpretation, signed fixed point at `effectiveBinPt p`. The magnitude
test bounds codes within this external interface. -/
def LegalInput (p : Parameters) (x : Nat → Input) : Prop :=
  ∀ t index, index < 4 * p.nInputs.toNat →
    (x t).real index < 2 ^ p.inputBitWidth.toNat

/-- Every drawn stage Slice needs its bit to exist. Dynamic control also
requires the low bits of the wire to encode the modeled shift at that clock. -/
def ShiftDriverFits (p : Parameters) (x : Nat → Input) (wire : Nat → TV) : Prop :=
  ∀ t, p.fftSize.toNat ≤ (wire t).ty.w ∧
    (p.hardcodeShifts = false →
      (wire t).bits % 2 ^ p.fftSize.toNat = (x t).shift % 2 ^ p.fftSize.toNat)

def coreInput (p : Parameters) (x : Nat → Input) (t : Nat) : BiplexCoreFamily.Input :=
  { sync := (x t).sync, shift := (x t).shift,
    pol1 := (packedInput p (x t) false).bits,
    pol2 := (packedInput p (x t) true).bits,
    enable := (x t).enable }

def coreTrace (c : Config) (environment : BiplexCoreFamily.Environment c.core.stages)
    (x : Nat → Input) : BiplexCoreFamily.Trace :=
  BiplexCoreFamily.execute c.core environment (coreInput c.source x)

def coreWord (c : Config) (word : Option BiplexCoreFamily.PackedWord) : ReorderFamily.Word :=
  match word with
  | none => BiRealUnscr2x.zeroBus c.unscr
  | some value => ⟨value.bits, value.width, false, 0⟩

def unscrInput (c : Config) (core : BiplexCoreFamily.Trace) (t : Nat) : BiRealUnscr2x.Input :=
  { sync := (core.values t).sync.getD false,
    en := if c.source.async then ((core.values t).valid.getD none).getD false else true,
    even := coreWord c (core.values t).plus,
    odd := coreWord c (core.values t).minus }

def wordToTV (word : ReorderFamily.Word) : TV :=
  ⟨{ w := word.width, arith := if word.signed then .signed else .unsigned,
      bp := word.binaryPoint }, word.bits⟩

def outputLane (p : Parameters) : BusExpandMixedLane :=
  { width := 2 * (outputWidth p).toNat, bp := 0, kind := .unsigned }

def outputLanes (p : Parameters) : List BusExpandMixedLane :=
  List.replicate p.nInputs.toNat (outputLane p)

def expandLane (p : Parameters) (word : Option ReorderFamily.Word) (lane : Nat) : Option TV :=
  if lane < p.nInputs.toNat then
    busExpandMixedCycle (outputLanes p) lane (word.map wordToTV)
  else none

inductive Lineage where
  | input (clock realIndex imaginaryIndex : Nat)
  | startup
  | absentCore (clock : Nat) (odd : Bool)
  | arithmetic (stage : Int) (odd : Bool) (twiddleClock : Nat)
      (a bReal bImag : Lineage)
  deriving DecidableEq

/-- A ghost tree expands each core bus event into the two original real ports
of this lane. Equal payloads cannot erase port or clock identity. -/
def publicLineage (lane : Nat) : BiplexCoreFamily.Lineage → Lineage
  | .input clock odd => .input clock (inputIndex lane odd false) (inputIndex lane odd true)
  | .startup => .startup
  | .absentWire clock odd => .absentCore clock odd
  | .arithmetic stage odd clock a bReal bImag =>
    .arithmetic stage odd clock (publicLineage lane a)
      (publicLineage lane bReal) (publicLineage lane bImag)

def originLineage (core : BiplexCoreFamily.Trace) (lane : Nat) : Option (Bool × Nat) → Lineage
  | none => .startup
  | some (odd, clock) =>
    if (BiplexCoreFamily.selectedWord (core.values clock) odd).isSome then
      publicLineage lane (core.lineage clock odd)
    else .absentCore clock odd

structure Output where
  pols : Bool → Nat → Option TV
  syncOut : Option Bool
  overflow : Option BiplexCoreFamily.PackedWord
  dvalid : Option Bool
  origins : Nat → Option (Lineage × Lineage)

def observe (p : Parameters) (core : BiplexCoreFamily.Trace)
    (out : BiRealUnscr2x.Output lanes) (t : Nat) : Output :=
  { pols := fun odd lane => expandLane p (if odd then out.pol24 else out.pol13) lane,
    syncOut := out.syncOut, overflow := (core.values t).overflow,
    dvalid := out.dvalid,
    origins := fun lane => if lane < p.nInputs.toNat then
      out.origins.map (fun pair => (originLineage core lane pair.1, originLineage core lane pair.2))
      else none }

def execution (c : Config) (environment : BiplexCoreFamily.Environment c.core.stages)
    (x : Nat → Input) (evenInitial oddInitial : Nat → ReorderFamily.Word) : Nat → Output :=
  let core := coreTrace c environment x
  let child := BiRealUnscr2x.run c.unscr (unscrInput c core) evenInitial oddInitial
  fun t => observe c.source core (child t) t

def run (c : Config) (environment : BiplexCoreFamily.Environment c.core.stages)
    (x : Nat → Input) (evenInitial oddInitial : Nat → ReorderFamily.Word)
    (length : Nat) : List Output :=
  (List.range length).map (execution c environment x evenInitial oddInitial)

theorem run_length (c : Config) (environment : BiplexCoreFamily.Environment c.core.stages)
    (x : Nat → Input) (ei oi : Nat → ReorderFamily.Word) (length : Nat) :
    (run c environment x ei oi length).length = length := by simp [run]

theorem run_prefix (c : Config) (environment : BiplexCoreFamily.Environment c.core.stages)
    (x : Nat → Input) (ei oi : Nat → ReorderFamily.Word) (length : Nat) :
    run c environment x ei oi (length + 1) = run c environment x ei oi length ++
      [execution c environment x ei oi length] := by
  simp [run, List.range_succ, List.map_append]

theorem overflow_bypasses_unscrambler (c : Config)
    (environment : BiplexCoreFamily.Environment c.core.stages) (x : Nat → Input)
    (ei oi : Nat → ReorderFamily.Word) (t : Nat) :
    (execution c environment x ei oi t).overflow = ((coreTrace c environment x).values t).overflow := rfl

end Casper.FftBiplexReal2x
