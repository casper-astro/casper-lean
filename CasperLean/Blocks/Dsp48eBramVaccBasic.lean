import Std

/-! Resolved scalar parameters and primitive arithmetic for the pinned
`casper_library_accumulators/dsp48e_bram_vacc` family.  This module does not
model MATLAB evaluation or invoke the repository's optional-value interpreter. -/
namespace Casper.Dsp48eBramVacc

inductive Arithmetic where
  | unsigned
  | signed
  deriving DecidableEq, Repr

structure RawConfig where
  vecLen : Int
  arithmetic : Arithmetic
  binaryPoint : Int
  outputWidth : Int
  deriving DecidableEq, Repr

inductive InitError where
  | vectorTooShort
  | negativeBinaryPoint
  | binaryPointExceedsWidth
  | nonpositiveWidth
  | widthExceeds32
  deriving DecidableEq, Repr

/-- The initializer's ordered numerical checks, with negative integers retained. -/
def validate (r : RawConfig) : Option InitError :=
  if r.vecLen < 6 then some .vectorTooShort
  else if r.binaryPoint < 0 then some .negativeBinaryPoint
  else if r.binaryPoint > r.outputWidth then some .binaryPointExceedsWidth
  else if r.outputWidth < 1 then some .nonpositiveWidth
  else if r.outputWidth > 32 then some .widthExceeds32
  else none

def libraryDefault : RawConfig := ⟨8, .signed, 0, 32⟩
def initializerDefault : RawConfig := ⟨8, .unsigned, 0, 32⟩

/-- All supported resolved integer configurations, with no upper bound on L. -/
structure Config where
  length : Nat
  width : Nat
  binaryPoint : Nat
  arithmetic : Arithmetic
  length_ge : 6 ≤ length
  width_pos : 0 < width
  width_le : width ≤ 32
  point_le : binaryPoint ≤ width

def Config.raw (c : Config) : RawConfig :=
  ⟨c.length, c.arithmetic, c.binaryPoint, c.width⟩

def Config.ramPeriod (c : Config) : Nat := c.length - 4

def trunc (width value : Nat) : Nat := value % 2 ^ width

/-- `Reinterpret_C` removes the binary point, then signed48 Convert wraps.
The integer is the exact decoded numerator of the inherited input format. -/
def ingress (numerator : Int) : Nat := (numerator % (2 ^ 48 : Int)).toNat

def signedNumerator (width value : Nat) : Int :=
  if 2 ^ (width - 1) ≤ trunc width value then
    (trunc width value : Int) - (2 ^ width : Nat)
  else trunc width value

structure FixedOutput where
  bits : Nat
  width : Nat
  arithmetic : Arithmetic
  binaryPoint : Nat
  numerator : Int
  denominator : Nat
  deriving DecidableEq, Repr

def decode (c : Config) (value : Nat) : FixedOutput :=
  { bits := trunc c.width value
    width := c.width
    arithmetic := c.arithmetic
    binaryPoint := c.binaryPoint
    numerator := match c.arithmetic with
      | .unsigned => trunc c.width value
      | .signed => signedNumerator c.width value
    denominator := 2 ^ c.binaryPoint }

structure Input where
  newAcc : Bool
  numerator : Int
  deriving DecidableEq, Repr

structure PulseState where
  previous : Bool
  armed : Bool
  count : Nat
  deriving DecidableEq, Repr

def pulseInitial : PulseState := ⟨false, false, 0⟩

def extenderValid (length : Nat) (s : PulseState) : Bool :=
  s.armed && s.count != length

def pulseValid (c : Config) (s : PulseState) : Bool := extenderValid c.length s

/-- The internal extender can be considered separately at the RST example length. -/
def extenderStep (length : Nat) (s : PulseState) (newAcc : Bool) : PulseState :=
  let edge := newAcc && !s.previous
  { previous := newAcc
    armed := if edge then true else s.armed
    count := if edge then 0 else if extenderValid length s then s.count + 1 else s.count }

def pulseStep (c : Config) (s : PulseState) (newAcc : Bool) : PulseState :=
  extenderStep c.length s newAcc

/-- Concat(5-bit 3, !valid, !valid), with zero ALUMODE/carry signals. -/
def opmode (valid : Bool) : Nat := 12 + if valid then 0 else 3

structure DspRegisters where
  ab : Nat
  c : Nat
  op : Nat
  deriving DecidableEq, Repr

def dspInitial : DspRegisters := ⟨0, 0, 0⟩

/-- Resolved ONE48 datapath for the only reachable OPMODEs (and init zero).
The inactive multiplier, cascade and flag ports are not in this interface. -/
def dspAlu (s : DspRegisters) : Nat :=
  if s.op = 12 then trunc 48 s.c
  else if s.op = 15 then trunc 48 (s.ab + s.c)
  else 0

/-- Split at bit 18 and rejoin the source's A30:B18 input ports. -/
def splitJoinAB (value : Nat) : Nat :=
  trunc 30 (trunc 48 value / 2 ^ 18) * 2 ^ 18 + trunc 18 value

def dspLoad (c : Config) (feedback : Nat) (valid : Bool) (x : Input) : DspRegisters :=
  { ab := splitJoinAB (trunc c.width feedback)
    c := ingress x.numerator
    op := opmode valid }

theorem validation_coverage (r : RawConfig) :
    validate r = none ↔
      6 ≤ r.vecLen ∧ 0 ≤ r.binaryPoint ∧ r.binaryPoint ≤ r.outputWidth ∧
      1 ≤ r.outputWidth ∧ r.outputWidth ≤ 32 := by
  simp only [validate]
  split <;> rename_i h1
  · simp; omega
  · split <;> rename_i h2
    · simp; omega
    · split <;> rename_i h3
      · simp; omega
      · split <;> rename_i h4
        · simp; omega
        · split <;> rename_i h5
          · simp; omega
          · simp; omega

theorem supported_configuration (c : Config) : validate c.raw = none := by
  apply (validation_coverage _).2
  simp only [Config.raw]
  have := c.length_ge
  have := c.width_pos
  have := c.width_le
  have := c.point_le
  omega

theorem default_difference :
    libraryDefault.arithmetic = .signed ∧ initializerDefault.arithmetic = .unsigned ∧
    validate libraryDefault = none ∧ validate initializerDefault = none := by decide

theorem validation_priority :
    validate ⟨0, .signed, -1, -1⟩ = some .vectorTooShort ∧
    validate ⟨6, .signed, -1, -1⟩ = some .negativeBinaryPoint ∧
    validate ⟨6, .signed, 0, -1⟩ = some .binaryPointExceedsWidth ∧
    validate ⟨6, .signed, 0, 0⟩ = some .nonpositiveWidth ∧
    validate ⟨6, .signed, 0, 33⟩ = some .widthExceeds32 := by decide

theorem ram_period_positive (c : Config) : 2 ≤ c.ramPeriod := by
  have := c.length_ge
  simp only [Config.ramPeriod]
  omega

theorem feedback_latency (c : Config) : c.ramPeriod + 4 = c.length := by
  have := c.length_ge
  simp only [Config.ramPeriod]
  omega

theorem pulse_initial_quiet (c : Config) : pulseValid c pulseInitial = false := rfl

theorem opmode_cases : opmode true = 12 ∧ opmode false = 15 := by decide

end Casper.Dsp48eBramVacc
