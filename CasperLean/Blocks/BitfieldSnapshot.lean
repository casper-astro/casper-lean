import CasperLean.Blocks.BitfieldSnapshotConfig
import CasperLean.Blocks.SnapshotFamilyContract

/-!
Executable regenerated bitfield_snapshot wrapper. Words are finite bit patterns;
the source Assert checks their format and does not quantize them. The bus_create
interpreter below folds unsigned, binary-point-zero concatenations from the left.
The pipeline interpreter clocks a cascade of initially zero registers. All child
registers are executed by the accepted SnapshotFamily expression interpreter.
This execution entry point is `run`, not Netlist.run. Vendor port insertion and
regenerated Register initialization remain explicit correspondence boundaries.
-/
namespace Casper.Blocks.BitfieldSnapshot

structure Chunk where
  width : Nat
  bits : Fin (2 ^ width)

def chunk (width value : Nat) : Chunk :=
  ⟨width, ⟨value % 2 ^ width, Nat.mod_lt _ (Nat.two_pow_pos _)⟩⟩

def widths (xs : List Chunk) : List Nat := xs.map Chunk.width

def totalWidth : List Chunk → Nat
  | [] => 0
  | x :: xs => x.width + totalWidth xs

def concatenate : Nat → List Chunk → Nat
  | acc, [] => acc
  | acc, x :: xs => concatenate (acc * 2 ^ x.width + x.bits.val) xs

def pack (xs : List Chunk) : Nat := concatenate 0 xs

/-- A register cascade, with simultaneous old-value transfers at each clock. -/
def pipeline {α : Type} (initial : α) (input : Nat → α) : Nat → Nat → α
  | 0, t => input t
  | _ + 1, 0 => initial
  | d + 1, t + 1 => pipeline initial input d t

structure Inputs where
  data : List Chunk := []
  extra : List Chunk := []
  write : Bool := false
  trigger : Bool := false
  stop : Bool := false
  arm : Bool := false
  circular : Bool := false
  control : Nat := 0
  triggerOffset : Nat := 0
  dramReady : Bool := false

structure Payload where
  data : Nat := 0
  dataWidth : Nat := 0
  extra : Nat := 0
  write : Bool := false
  trigger : Bool := false
  stop : Bool := false
  deriving DecidableEq, Repr

def packPayload (i : Inputs) : Payload where
  data := pack i.data
  dataWidth := totalWidth i.data
  extra := pack i.extra
  write := i.write
  trigger := i.trigger
  stop := i.stop

def zeroPayload : Payload := {}

structure CircuitConfig where
  raw : RawConfig
  comparator : SnapshotFamily.CompareMode := .equal

/-- Assert-typed wire shapes must agree with the successfully resolved mask.
Widths alone describe finite codes; arithmetic and binary points remain the
resolved Fields metadata and are checked by vendorIssue for Boolean signals. -/
def fieldsFit (f : Fields) (xs : List Chunk) : Prop :=
  xs.map (fun x => Int.ofNat x.width) = f.widths

/-- Useful source instances exclude library no-op/error/undriven cases and keep
the same wire formats throughout an unbounded history. This is an input/config
typing assumption, not any desired execution or output property. -/
def SourceTyped (c : CircuitConfig) (u : Nat → Inputs) : Prop :=
  ∃ p e, sourceResolution c.raw = .resolved p e ∧ vendorIssue p = none ∧
    SnapshotFamily.dimensionIssue (childRaw c.raw) = none ∧
    (∀ t, fieldsFit p (u t).data) ∧
    (match e with
     | none => True
     | some f => vendorIssue f = none ∧ ∀ t, fieldsFit f (u t).extra)

/-- Exact signed code and binary-point metadata for recovering field meaning.
The represented fixed-point number is signedCode / 2^bp, including negative bp;
packing itself changes neither this field's code nor its declared metadata. -/
def signedCode (x : Chunk) : Int :=
  if x.width = 0 then 0
  else if x.bits.val < 2 ^ (x.width - 1) then Int.ofNat x.bits.val
  else Int.ofNat x.bits.val - Int.ofNat (2 ^ x.width)

structure DecodedField where
  code : Int
  binaryPoint : Int
  deriving DecidableEq, Repr

def decodeField (signed : Bool) (bp : Int) (x : Chunk) : DecodedField :=
  ⟨if signed then signedCode x else Int.ofNat x.bits.val, bp⟩

def childConfig (c : CircuitConfig) : SnapshotFamily.CircuitConfig :=
  ⟨childRaw c.raw, c.comparator⟩

def delayedPayload (c : CircuitConfig) (u : Nat → Inputs) (t : Nat) : Payload :=
  pipeline zeroPayload (fun k => packPayload (u k)) (effectiveDelay c.raw) t

/-- The extra Convert is explicitly zero-latency in bitsnap_init.m:250.
Arm/circ and processor gateways are deliberately outside the data pipeline. -/
def route (c : CircuitConfig) (i : Inputs) (p : Payload) : SnapshotFamily.Inputs where
  data := p.data
  dataWidth := p.dataWidth
  dataSigned := false
  dataBinaryPoint := 0
  value := if c.raw.snapshot.value then p.extra % 2 ^ 32 else 0
  write := p.write
  trigger := p.trigger
  stop := if (childRaw c.raw).circap then p.stop else false
  arm := if (childRaw c.raw).extArm then i.arm else false
  circular := if (childRaw c.raw).extCirc then i.circular else false
  control := i.control
  triggerOffset := i.triggerOffset
  dramReady := i.dramReady

def routedInput (c : CircuitConfig) (u : Nat → Inputs) (t : Nat) : SnapshotFamily.Inputs :=
  route c (u t) (delayedPayload c u t)

def run (c : CircuitConfig) (u : Nat → Inputs) (t : Nat) : SnapshotFamily.MachineState :=
  SnapshotFamily.machineRun (childConfig c) (routedInput c u) t

def observation (c : CircuitConfig) (u : Nat → Inputs) (t : Nat) : SnapshotFamily.Observation :=
  SnapshotFamily.outputTrace (childConfig c) (routedInput c u) t

/-- The wrapper queries the named child arm_out port, then exports that signal. -/
def armOut (c : CircuitConfig) (u : Nat → Inputs) (t : Nat) : Bool :=
  SnapshotFamily.truth (SnapshotFamily.eval (run c u t).bank
    (SnapshotFamily.inputSignal t (routedInput c u t))
    (SnapshotFamily.armSignal (childConfig c)))

/-- Diagnostic internal signals. Regenerated public output selects namedArm;
DRAM ready remains available only in the latent controller model. -/
inductive FirstOutputBinding where
  | namedArm
  | dramReady
  deriving DecidableEq, Repr

def resolvedFirstOutput (binding : FirstOutputBinding) (c : CircuitConfig)
    (u : Nat → Inputs) (t : Nat) : Option Bool :=
  match binding with
  | .namedArm => some (armOut c u t)
  | .dramReady => (observation c u t).ready

/-- Fixed named-port lookup binds the public output to arm in every configuration. -/
def generatedArmOutput (c : CircuitConfig) (u : Nat → Inputs) (t : Nat) : Option Bool :=
  resolvedFirstOutput .namedArm c u t

/-- Convert the child controller's input-clock labels to wrapper input clocks.
none marks a pipeline initialization value, not a physical validity signal. -/
def externalOrigin (delay childClock : Nat) : Option Nat :=
  if childClock < delay then none else some (childClock - delay)

def storageOrigins (c : CircuitConfig) (u : Nat → Inputs) (t : Nat) : List (Option Nat) :=
  (observation c u t).data.origins.map (externalOrigin (effectiveDelay c.raw))

theorem pipeline_zero {α : Type} (z : α) (u : Nat → α) (t : Nat) :
    pipeline z u 0 t = u t := rfl

theorem pipeline_clock {α : Type} (z : α) (u : Nat → α) (d t : Nat) :
    pipeline z u (d + 1) (t + 1) = pipeline z u d t := rfl

theorem pack_empty : pack [] = 0 := rfl

theorem singleton_reinterpret (x : Chunk) : pack [x] = x.bits.val := by
  simp [pack, concatenate]

end Casper.Blocks.BitfieldSnapshot
