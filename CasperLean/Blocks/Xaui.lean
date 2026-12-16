import Std

/-! Resolved interface and primitive arithmetic for `xps_library/IO/xaui`.
The source is a simulation wrapper, with no linked FIFO or physical XAUI core.
Finite rational samples include every finite binary fixed-point value. -/
namespace CasperLean.Blocks.Xaui

inductive Demux where
  | one | two
  deriving DecidableEq

def demuxValue : Demux → Nat
  | .one => 1
  | .two => 2

/-- This is the literal popup decoder, not a claim that MATLAB validates edited
mask expressions. Out-of-menu raw values remain outside the resolved family. -/
def decodeDemux (raw : Int) : Option Demux :=
  if raw = 1 then some .one else if raw = 2 then some .two else none

structure Config where
  demux : Demux
  port : Fin 4
  openPhy : Bool
  showParam : Bool
  preEmph : Fin 4
  swing : Fin 5
  deriving DecidableEq

def libraryDefaults : Config := ⟨.one, 0, true, false, 3, 4⟩

def swingMillivolts (c : Config) : Nat := 400 + 100 * c.swing.val

def dataBits (c : Config) : Nat := 64 / demuxValue c.demux
def outOfBandBits (c : Config) : Nat := 8 / demuxValue c.demux

/-- The checkbox callback changes visibility, not the stored signal graph. -/
def maskVisibility (visible : Bool) : List Bool :=
  [true, true, true, true, visible, visible]

inductive InputPort where
  | rxGet | rxReset | txData | txOutOfBand | txValid
  deriving DecidableEq

inductive OutputPort where
  | rxData | rxOutOfBand | rxEmpty | rxValid | rxLinkdown | txFull | rxAlmostFull
  deriving DecidableEq

def inputs : List InputPort := [.rxGet, .rxReset, .txData, .txOutOfBand, .txValid]
def outputs : List OutputPort :=
  [.rxData, .rxOutOfBand, .rxEmpty, .rxValid, .rxLinkdown, .txFull, .rxAlmostFull]

def inputNumber : InputPort → Nat
  | .rxGet => 1 | .rxReset => 2 | .txData => 3 | .txOutOfBand => 4 | .txValid => 5

def outputNumber : OutputPort → Nat
  | .rxData => 1 | .rxOutOfBand => 2 | .rxEmpty => 3 | .rxValid => 4
  | .rxLinkdown => 5 | .txFull => 6 | .rxAlmostFull => 7

def inputName : InputPort → String
  | .rxGet => "rx_get" | .rxReset => "rx_reset" | .txData => "tx_data"
  | .txOutOfBand => "tx_outofband" | .txValid => "tx_valid"

def outputName : OutputPort → String
  | .rxData => "rx_data" | .rxOutOfBand => "rx_outofband" | .rxEmpty => "rx_empty"
  | .rxValid => "rx_valid" | .rxLinkdown => "rx_linkdown" | .txFull => "tx_full"
  | .rxAlmostFull => "rx_almost_full"

inductive Format where
  | boolean
  | unsigned (width : Nat)
  deriving DecidableEq

def inputFormat (c : Config) : InputPort → Format
  | .txData => .unsigned (dataBits c)
  | .txOutOfBand => .unsigned (outOfBandBits c)
  | _ => .boolean

def outputFormat (c : Config) : OutputPort → Format
  | .rxData => .unsigned (dataBits c)
  | .rxOutOfBand => .unsigned (outOfBandBits c)
  | _ => .boolean

/-- The stored Boolean rx_get converter has an inactive n_bits=64 field. -/
def storedConverterBits (c : Config) : InputPort → Nat
  | .rxGet => 64
  | .rxReset => 1
  | .txData => dataBits c
  | .txOutOfBand => outOfBandBits c
  | .txValid => 1

def effectiveBits : Format → Nat
  | .boolean => 1
  | .unsigned width => width

/-- `numerator / (denominatorMinusOne + 1)`. The positive denominator is
structural; there is no nonvacuous-operation hypothesis hidden in this type. -/
structure Sample where
  numerator : Int
  denominatorMinusOne : Nat
  deriving DecidableEq

def integerSample (value : Int) : Sample := ⟨value, 0⟩

/-- Arithmetic primitive: fixed-point Truncate to binary point zero is floor. -/
def truncateSample (sample : Sample) : Int :=
  sample.numerator / (sample.denominatorMinusOne + 1 : Nat)

/-- Arithmetic primitive: unsigned Wrap uses Euclidean remainder. Boolean
conversion is a model convention: the stored Truncate/Wrap fields applied at the
one-bit effective width, so floor then parity. No vendor Boolean rule is assumed. -/
def convertSample (format : Format) (sample : Sample) : Int :=
  match format with
  | .boolean => truncateSample sample % 2
  | .unsigned width => truncateSample sample % (2 : Int) ^ width

/-- Missing values denote absent/unresolved model samples, never HDL X or a
hardware validity bit. They propagate only down their own transmit path. -/
abbrev Inputs := InputPort → Option Sample

def zeroInputs : Inputs := fun _ => some (integerSample 0)

theorem configuration_widths (c : Config) :
    (c.demux = .one ∧ dataBits c = 64 ∧ outOfBandBits c = 8) ∨
    (c.demux = .two ∧ dataBits c = 32 ∧ outOfBandBits c = 4) := by
  cases h : c.demux <;> simp [dataBits, outOfBandBits, demuxValue, h]

theorem configuration_coverage (c : Config) :
    (demuxValue c.demux = 1 ∨ demuxValue c.demux = 2) ∧
    c.port.val < 4 ∧ c.preEmph.val < 4 ∧
    (swingMillivolts c = 400 ∨ swingMillivolts c = 500 ∨
      swingMillivolts c = 600 ∨ swingMillivolts c = 700 ∨ swingMillivolts c = 800) := by
  refine ⟨?_, c.port.isLt, c.preEmph.isLt, ?_⟩
  · cases c.demux <;> simp [demuxValue]
  · have h := c.swing.isLt
    simp only [swingMillivolts]
    omega

theorem decodeDemux_exact (raw : Int) :
    (decodeDemux raw = some .one ↔ raw = 1) ∧
    (decodeDemux raw = some .two ↔ raw = 2) ∧
    (decodeDemux raw = none ↔ raw ≠ 1 ∧ raw ≠ 2) := by
  by_cases h1 : raw = 1 <;> by_cases h2 : raw = 2 <;>
    simp [decodeDemux, h1, h2] at *

theorem negative_zero_demux (raw : Int) (h : raw ≤ 0) : decodeDemux raw = none := by
  have h1 : raw ≠ 1 := by omega
  have h2 : raw ≠ 2 := by omega
  simp [decodeDemux, h1, h2]

theorem input_inventory_complete (port : InputPort) : port ∈ inputs := by
  cases port <;> simp [inputs]

theorem output_inventory_complete (port : OutputPort) : port ∈ outputs := by
  cases port <;> simp [outputs]

theorem public_port_numbers :
    inputs.map inputNumber = [1, 2, 3, 4, 5] ∧
    outputs.map outputNumber = [1, 2, 3, 4, 5, 6, 7] := by decide

theorem visibility_callback (visible : Bool) :
    (maskVisibility visible).take 4 = [true, true, true, true] ∧
    (maskVisibility visible).drop 4 = [visible, visible] := by
  cases visible <;> decide

theorem zero_converts (format : Format) :
    convertSample format (integerSample 0) = 0 := by
  cases format <;> simp [convertSample, truncateSample, integerSample]

/-- Boolean conversion is floor then one-bit wrap, and is always 0 or 1. -/
theorem boolean_truncate_wrap (sample : Sample) :
    convertSample .boolean sample = truncateSample sample % 2 ∧
    (convertSample .boolean sample = 0 ∨ convertSample .boolean sample = 1) := by
  refine ⟨rfl, ?_⟩
  simp only [convertSample]
  omega

theorem boolean_range (sample : Sample) :
    0 ≤ convertSample .boolean sample ∧ convertSample .boolean sample < (2 : Int) ^ 1 := by
  have two : (2 : Int) ^ 1 = 2 := by decide
  rw [two]
  simp only [convertSample]
  constructor <;> omega

theorem source_boolean_width :
    storedConverterBits libraryDefaults .rxGet = 64 ∧
    effectiveBits (inputFormat libraryDefaults .rxGet) = 1 := by decide

end CasperLean.Blocks.Xaui
