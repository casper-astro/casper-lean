import Std

namespace Casper.DatatypeConvCos

/-
The pinned SLX has no initialization callback. The following drawing is the
resolved fixed-point model of its saved primitive instances. Full-precision
vendor type inference and raw MATLAB expressions are separate boundaries.
-/

structure Config where
  thetaBits : Nat
  fftBits : Nat
  commonWidth : Nat
  commonBinaryPoint : Nat
  deriving DecidableEq, Repr

structure RawConfig where
  thetaBits : Int
  fftBits : Int
  commonWidth : Int
  commonBinaryPoint : Int
  deriving DecidableEq, Repr

inductive ResolveError where
  | nonpositiveTheta
  | nonpositiveFFT
  | insufficientFractionalPrecision
  | insufficientCommonHeadroom
  | sliceOutsideInput
  deriving DecidableEq, Repr

/-- This classifier describes model admissibility, not an upstream callback. -/
def resolved (r : RawConfig) : Config :=
  ⟨r.thetaBits.toNat, r.fftBits.toNat, r.commonWidth.toNat,
    r.commonBinaryPoint.toNat⟩

def RawLegal (r : RawConfig) : Prop :=
  0 < r.thetaBits ∧ 0 < r.fftBits ∧ 17 ≤ r.commonBinaryPoint ∧
    r.commonBinaryPoint + 3 ≤ r.commonWidth ∧ r.thetaBits ≤ r.commonWidth

instance (r : RawConfig) : Decidable (RawLegal r) := inferInstanceAs
  (Decidable (0 < r.thetaBits ∧ 0 < r.fftBits ∧ 17 ≤ r.commonBinaryPoint ∧
    r.commonBinaryPoint + 3 ≤ r.commonWidth ∧ r.thetaBits ≤ r.commonWidth))

def resolve (r : RawConfig) : Except ResolveError Config :=
  if r.thetaBits ≤ 0 then .error .nonpositiveTheta
  else if r.fftBits ≤ 0 then .error .nonpositiveFFT
  else if r.commonBinaryPoint < 17 then .error .insufficientFractionalPrecision
  else if r.commonWidth < r.commonBinaryPoint + 3 then .error .insufficientCommonHeadroom
  else if r.commonWidth < r.thetaBits then .error .sliceOutsideInput
  else .ok (resolved r)

/-- Conditions for all represented fixed-point slices and constants. -/
def Admissible (c : Config) : Prop :=
  0 < c.thetaBits ∧ 0 < c.fftBits ∧ 17 ≤ c.commonBinaryPoint ∧
    c.commonBinaryPoint + 3 ≤ c.commonWidth ∧ c.thetaBits ≤ c.commonWidth

instance (c : Config) : Decidable (Admissible c) := inferInstanceAs
  (Decidable (0 < c.thetaBits ∧ 0 < c.fftBits ∧ 17 ≤ c.commonBinaryPoint ∧
    c.commonBinaryPoint + 3 ≤ c.commonWidth ∧ c.thetaBits ≤ c.commonWidth))

def defaultConfig : Config := ⟨17, 18, 20, 17⟩

/-- A nonempty resolved configuration for every positive pair of mask widths. -/
def witnessConfig (theta fft fractional : Nat) : Config :=
  ⟨theta, fft, max (max 17 fractional + 3) theta, max 17 fractional⟩

/-- Inherited scalar fixed-point type before lossless full-precision promotion. -/
structure InputFormat where
  width : Nat
  binaryPoint : Int
  signed : Bool
  deriving DecidableEq, Repr

def InputCompatible (c : Config) (f : InputFormat) : Prop :=
  0 < f.width ∧ f.binaryPoint ≤ (c.commonBinaryPoint : Int) ∧
    (f.width : Int) + (c.commonBinaryPoint : Int) - f.binaryPoint +
      (if f.signed then 0 else 1) ≤ (c.commonWidth : Int)

/-- Natural modulo gives the canonical code of an unsigned fixed-width word. -/
def unsignedCode (width raw : Nat) : Nat := raw % 2 ^ width

/-- Two's-complement interpretation, including the exact signed wrap boundary. -/
def signedInteger (width code : Nat) : Int :=
  if code < 2 ^ (width - 1) then (code : Int) else (code : Int) - (2 ^ width : Nat)

def inputInteger (f : InputFormat) (raw : Nat) : Int :=
  if f.signed then signedInteger f.width (unsignedCode f.width raw)
  else (unsignedCode f.width raw : Int)

/-- No rounding is introduced by a compatible promotion; its shift is nonnegative. -/
def promote (c : Config) (f : InputFormat) (raw : Nat) : Int :=
  inputInteger f raw * (2 ^ (((c.commonBinaryPoint : Int) - f.binaryPoint).toNat) : Nat)

structure Word where
  width : Nat
  binaryPoint : Int
  signed : Bool
  code : Nat
  deriving DecidableEq, Repr

/-- Exact dyadic value is integerNumerator times two to minus binaryPoint. -/
def Word.integerNumerator (w : Word) : Int :=
  if w.signed then signedInteger w.width w.code else (w.code : Int)

def scale (c : Config) : Int := (2 ^ c.commonBinaryPoint : Nat)

def gtOne (c : Config) (x : Int) : Bool := decide (scale c < x)

def ltMinusOne (c : Config) (x : Int) : Bool := decide (x < -scale c)

/-- Concat11: greater flag is the high bit; less flag is the low bit. -/
def concat11 (above below : Bool) : Nat :=
  (if above then 2 else 0) + (if below then 1 else 0)

/-- Mux9: selector 0 is data, 1 is negative one, 2 is positive one. -/
def mux9 (c : Config) (selector : Nat) (data : Int) : Int :=
  if selector = 0 then data
  else if selector = 1 then -scale c
  else if selector = 2 then scale c
  else 0

/-- The common signed bit pattern after Mux9. -/
def commonCode (c : Config) (x : Int) : Nat :=
  (x % (2 ^ c.commonWidth : Nat)).toNat

/-- Source Slice32: the top bit of the common-width word. -/
def slice32 (c : Config) (code : Nat) : Nat :=
  code / 2 ^ (c.commonWidth - 1) % 2

/-- Source Slice34: the top three bits, independently of the binary point. -/
def slice34 (c : Config) (code : Nat) : Nat :=
  code / 2 ^ (c.commonWidth - 3) % 8

/-- Source Slice37: the low theta bits. -/
def slice37 (c : Config) (code : Nat) : Nat := code % 2 ^ c.thetaBits

def relational18 (c : Config) (code : Nat) : Bool := decide (slice34 c code = 1)

def mux10 (c : Config) (code : Nat) : Nat :=
  if relational18 c code then 2 ^ c.thetaBits - 1 else slice37 c code

/-- Concat10 is unsigned with binary point zero, even when its high bit is one. -/
def concat10 (c : Config) (code : Nat) : Nat :=
  slice32 c code * 2 ^ c.thetaBits + mux10 c code

/-- Convert6 has integer input and output binary points: truncation loses no fraction. -/
def convert6 (c : Config) (code : Nat) : Word :=
  ⟨c.fftBits, 0, true, code % 2 ^ c.fftBits⟩

/-- Reinterpret10 preserves signedness and bits and forces binary point fftBits-1. -/
def reinterpret10 (c : Config) (word : Word) : Word :=
  { word with binaryPoint := (c.fftBits : Int) - 1 }

/-- Combinational suffix evaluated after the three one-cycle registers. -/
def finish (c : Config) (above below : Bool) (delayed : Int) : Word :=
  reinterpret10 c (convert6 c (concat10 c
    (commonCode c (mux9 c (concat11 above below) delayed))))

/-- A fully aligned sample through the source comparator and conversion circuit. -/
def circuit (c : Config) (x : Int) : Word :=
  finish c (gtOne c x) (ltMinusOne c x) x

/-- Independent public arithmetic clamp, with no reference to any circuit stage. -/
def clampSpec (c : Config) (x : Int) : Int := max (-scale c) (min (scale c) x)

/-- Independent closed arithmetic formula: integer residues, quotients, and one test. -/
def specBits (c : Config) (x : Int) : Nat :=
  let u := ((clampSpec c x) % (2 ^ c.commonWidth : Nat)).toNat
  ((u / 2 ^ (c.commonWidth - 1) % 2) * 2 ^ c.thetaBits +
    (if u / 2 ^ (c.commonWidth - 3) % 8 = 1 then 2 ^ c.thetaBits - 1
      else u % 2 ^ c.thetaBits)) % 2 ^ c.fftBits

def numericSpec (c : Config) (x : Int) : Word :=
  ⟨c.fftBits, (c.fftBits : Int) - 1, true, specBits c x⟩

/-- The mask has no callback, validation script, or alternate control mode. -/
def sourceMask : List (String × String) :=
  [("theta_binary_bits", "17"), ("fft_bits", "18")]

def sourcePorts : List (Nat × String × Nat) :=
  [(2, "In1", 1), (26, "out0", 1)]

def sourceNodes : List (Nat × String × String) :=
  [
    (2, "In1", "Inport"),
    (3, "Concat10", "Reference"),
    (4, "Concat11", "Reference"),
    (5, "Constant26", "Reference"),
    (6, "Constant27", "Reference"),
    (7, "Constant28", "Reference"),
    (8, "Constant29", "Reference"),
    (9, "Convert6", "Reference"),
    (10, "Delay7", "Reference"),
    (11, "Mux10", "Reference"),
    (12, "Mux9", "Reference"),
    (13, "Reinterpret10", "Reference"),
    (14, "Relational17", "Reference"),
    (15, "Relational18", "Reference"),
    (16, "Relational19", "Reference"),
    (17, "Scope19", "Scope"),
    (18, "Scope20", "Scope"),
    (19, "Slice32", "Reference"),
    (20, "Slice33", "Reference"),
    (21, "Slice34", "Reference"),
    (22, "Slice35", "Reference"),
    (23, "Slice36", "Reference"),
    (24, "Slice37", "Reference"),
    (25, "Slice38", "Reference"),
    (26, "out0", "Outport")
  ]

def sourceWires : List (Nat × Nat × Nat × Nat) :=
  [
    (2, 1, 16, 1),
    (2, 1, 10, 1),
    (2, 1, 14, 1),
    (2, 1, 17, 3),
    (20, 1, 18, 4),
    (25, 1, 18, 3),
    (23, 1, 18, 2),
    (22, 1, 18, 1),
    (13, 1, 17, 2),
    (13, 1, 26, 1),
    (9, 1, 13, 1),
    (3, 1, 9, 1),
    (6, 1, 11, 3),
    (24, 1, 11, 2),
    (11, 1, 3, 2),
    (15, 1, 11, 1),
    (5, 1, 15, 2),
    (21, 1, 15, 1),
    (19, 1, 3, 1),
    (12, 1, 19, 1),
    (12, 1, 21, 1),
    (12, 1, 24, 1),
    (12, 1, 17, 1),
    (12, 1, 23, 1),
    (12, 1, 22, 1),
    (12, 1, 25, 1),
    (12, 1, 20, 1),
    (12, 1, 18, 5),
    (7, 1, 16, 2),
    (7, 1, 12, 4),
    (10, 1, 12, 2),
    (4, 1, 12, 1),
    (16, 1, 4, 1),
    (14, 1, 4, 2),
    (8, 1, 14, 2),
    (8, 1, 12, 3)
  ]

def sourceParameters : List (Nat × String × String) :=
  [
    (3, "Ports", "[2, 1]"),
    (3, "SourceBlock", "xbsIndex_r4/Concat"),
    (3, "num_inputs", "2"),
    (3, "dbl_ovrd", "off"),
    (3, "has_advanced_control", "0"),
    (3, "block_type", "concat"),
    (3, "block_version", "10.1.3"),
    (4, "Ports", "[2, 1]"),
    (4, "SourceBlock", "xbsIndex_r4/Concat"),
    (4, "num_inputs", "2"),
    (4, "dbl_ovrd", "off"),
    (4, "has_advanced_control", "0"),
    (4, "block_type", "concat"),
    (4, "block_version", "10.1.3"),
    (5, "Ports", "[0, 1]"),
    (5, "SourceBlock", "xbsIndex_r4/Constant"),
    (5, "const", "1"),
    (5, "gui_display_data_type", "Fixed-point"),
    (5, "arith_type", "Unsigned"),
    (5, "n_bits", "3"),
    (5, "bin_pt", "0"),
    (5, "preci_type", "Single"),
    (5, "exp_width", "8"),
    (5, "frac_width", "24"),
    (5, "explicit_period", "off"),
    (5, "period", "1"),
    (5, "equ", "P=C"),
    (5, "opselect", "C"),
    (5, "inp2", "PCIN>>17"),
    (5, "opr", "+"),
    (5, "inp1", "P"),
    (5, "carry", "CIN"),
    (5, "dbl_ovrd", "off"),
    (5, "has_advanced_control", "0"),
    (5, "block_type", "constant"),
    (5, "block_version", "10.1.3"),
    (6, "Ports", "[0, 1]"),
    (6, "SourceBlock", "xbsIndex_r4/Constant"),
    (6, "const", "2^(theta_binary_bits)-1"),
    (6, "gui_display_data_type", "Fixed-point"),
    (6, "arith_type", "Unsigned"),
    (6, "n_bits", "theta_binary_bits"),
    (6, "bin_pt", "0"),
    (6, "preci_type", "Single"),
    (6, "exp_width", "8"),
    (6, "frac_width", "24"),
    (6, "explicit_period", "off"),
    (6, "period", "1"),
    (6, "equ", "P=C"),
    (6, "opselect", "C"),
    (6, "inp2", "PCIN>>17"),
    (6, "opr", "+"),
    (6, "inp1", "P"),
    (6, "carry", "CIN"),
    (6, "dbl_ovrd", "off"),
    (6, "has_advanced_control", "0"),
    (6, "block_type", "constant"),
    (6, "block_version", "10.1.3"),
    (7, "Ports", "[0, 1]"),
    (7, "SourceBlock", "xbsIndex_r4/Constant"),
    (7, "const", "1"),
    (7, "gui_display_data_type", "Fixed-point"),
    (7, "arith_type", "Signed (2's comp)"),
    (7, "n_bits", "20"),
    (7, "bin_pt", "17"),
    (7, "preci_type", "Single"),
    (7, "exp_width", "8"),
    (7, "frac_width", "24"),
    (7, "explicit_period", "off"),
    (7, "period", "1"),
    (7, "equ", "P=C"),
    (7, "opselect", "C"),
    (7, "inp2", "PCIN>>17"),
    (7, "opr", "+"),
    (7, "inp1", "P"),
    (7, "carry", "CIN"),
    (7, "dbl_ovrd", "off"),
    (7, "has_advanced_control", "0"),
    (7, "block_type", "constant"),
    (7, "block_version", "10.1.3"),
    (8, "Ports", "[0, 1]"),
    (8, "SourceBlock", "xbsIndex_r4/Constant"),
    (8, "const", "-1"),
    (8, "gui_display_data_type", "Fixed-point"),
    (8, "arith_type", "Signed (2's comp)"),
    (8, "n_bits", "20"),
    (8, "bin_pt", "17"),
    (8, "preci_type", "Single"),
    (8, "exp_width", "8"),
    (8, "frac_width", "24"),
    (8, "explicit_period", "off"),
    (8, "period", "1"),
    (8, "equ", "P=C"),
    (8, "opselect", "C"),
    (8, "inp2", "PCIN>>17"),
    (8, "opr", "+"),
    (8, "inp1", "P"),
    (8, "carry", "CIN"),
    (8, "dbl_ovrd", "off"),
    (8, "has_advanced_control", "0"),
    (8, "block_type", "constant"),
    (8, "block_version", "10.1.3"),
    (9, "Ports", "[1, 1]"),
    (9, "SourceBlock", "xbsIndex_r4/Convert"),
    (9, "gui_display_data_type", "Fixed-point"),
    (9, "arith_type", "Signed  (2's comp)"),
    (9, "n_bits", "fft_bits"),
    (9, "bin_pt", "0"),
    (9, "float_type", "Single"),
    (9, "exp_bits", "8"),
    (9, "fraction_bits", "24"),
    (9, "quantization", "Truncate"),
    (9, "overflow", "Wrap"),
    (9, "en", "off"),
    (9, "latency", "0"),
    (9, "pipeline", "off"),
    (9, "dbl_ovrd", "off"),
    (9, "xl_use_area", "off"),
    (9, "has_advanced_control", "0"),
    (9, "block_type", "convert"),
    (9, "block_version", "10.1.3"),
    (10, "Ports", "[1, 1]"),
    (10, "SourceBlock", "xbsIndex_r4/Delay"),
    (10, "rst", "off"),
    (10, "en", "off"),
    (10, "latency", "1"),
    (10, "reg_retiming", "off"),
    (10, "dbl_ovrd", "off"),
    (10, "xl_use_area", "off"),
    (10, "has_advanced_control", "0"),
    (10, "block_type", "delay"),
    (10, "block_version", "10.1.3"),
    (11, "Ports", "[3, 1]"),
    (11, "SourceBlock", "xbsIndex_r4/Mux"),
    (11, "inputs", "2"),
    (11, "en", "off"),
    (11, "latency", "0"),
    (11, "precision", "Full"),
    (11, "arith_type", "Unsigned"),
    (11, "n_bits", "16"),
    (11, "bin_pt", "14"),
    (11, "quantization", "Truncate"),
    (11, "overflow", "Wrap"),
    (11, "dbl_ovrd", "off"),
    (11, "xl_use_area", "off"),
    (11, "has_advanced_control", "0"),
    (11, "block_type", "mux"),
    (11, "block_version", "10.1.3"),
    (12, "Ports", "[4, 1]"),
    (12, "SourceBlock", "xbsIndex_r4/Mux"),
    (12, "inputs", "3"),
    (12, "en", "off"),
    (12, "latency", "0"),
    (12, "precision", "Full"),
    (12, "arith_type", "Unsigned"),
    (12, "n_bits", "16"),
    (12, "bin_pt", "14"),
    (12, "quantization", "Truncate"),
    (12, "overflow", "Wrap"),
    (12, "dbl_ovrd", "off"),
    (12, "xl_use_area", "off"),
    (12, "has_advanced_control", "0"),
    (12, "block_type", "mux"),
    (12, "block_version", "10.1.3"),
    (13, "Ports", "[1, 1]"),
    (13, "SourceBlock", "xbsIndex_r4/Reinterpret"),
    (13, "force_arith_type", "off"),
    (13, "arith_type", "Unsigned"),
    (13, "force_bin_pt", "on"),
    (13, "bin_pt", "fft_bits-1"),
    (13, "has_advanced_control", "0"),
    (13, "block_type", "reinterpret"),
    (13, "block_version", "10.1.3"),
    (14, "Ports", "[2, 1]"),
    (14, "SourceBlock", "xbsIndex_r4/Relational"),
    (14, "mode", "a<b"),
    (14, "op_type", "Bool"),
    (14, "en", "off"),
    (14, "latency", "1"),
    (14, "dbl_ovrd", "off"),
    (14, "xl_use_area", "off"),
    (14, "has_advanced_control", "0"),
    (14, "block_type", "relational"),
    (14, "block_version", "10.1.3"),
    (15, "Ports", "[2, 1]"),
    (15, "SourceBlock", "xbsIndex_r4/Relational"),
    (15, "mode", "a=b"),
    (15, "op_type", "Bool"),
    (15, "en", "off"),
    (15, "latency", "0"),
    (15, "dbl_ovrd", "off"),
    (15, "xl_use_area", "off"),
    (15, "has_advanced_control", "0"),
    (15, "block_type", "relational"),
    (15, "block_version", "10.1.3"),
    (16, "Ports", "[2, 1]"),
    (16, "SourceBlock", "xbsIndex_r4/Relational"),
    (16, "mode", "a>b"),
    (16, "op_type", "Bool"),
    (16, "en", "off"),
    (16, "latency", "1"),
    (16, "dbl_ovrd", "off"),
    (16, "xl_use_area", "off"),
    (16, "has_advanced_control", "0"),
    (16, "block_type", "relational"),
    (16, "block_version", "10.1.3"),
    (17, "Ports", "[3]"),
    (17, "NumInputPorts", "3"),
    (17, "Floating", "off"),
    (18, "Ports", "[5]"),
    (18, "NumInputPorts", "5"),
    (18, "Floating", "off"),
    (19, "Ports", "[1, 1]"),
    (19, "SourceBlock", "xbsIndex_r4/Slice"),
    (19, "nbits", "1"),
    (19, "boolean_output", "off"),
    (19, "mode", "Upper Bit Location + Width"),
    (19, "bit1", "0"),
    (19, "base1", "MSB of Input"),
    (19, "bit0", "0"),
    (19, "base0", "LSB of Input"),
    (19, "dbl_ovrd", "off"),
    (19, "has_advanced_control", "0"),
    (19, "block_type", "slice"),
    (19, "block_version", "10.1.3"),
    (20, "Ports", "[1, 1]"),
    (20, "SourceBlock", "xbsIndex_r4/Slice"),
    (20, "nbits", "3"),
    (20, "boolean_output", "off"),
    (20, "mode", "Upper Bit Location + Width"),
    (20, "bit1", "0"),
    (20, "base1", "MSB of Input"),
    (20, "bit0", "0"),
    (20, "base0", "LSB of Input"),
    (20, "dbl_ovrd", "off"),
    (20, "has_advanced_control", "0"),
    (20, "block_type", "slice"),
    (20, "block_version", "10.1.3"),
    (21, "Ports", "[1, 1]"),
    (21, "SourceBlock", "xbsIndex_r4/Slice"),
    (21, "nbits", "3"),
    (21, "boolean_output", "off"),
    (21, "mode", "Upper Bit Location + Width"),
    (21, "bit1", "0"),
    (21, "base1", "MSB of Input"),
    (21, "bit0", "0"),
    (21, "base0", "LSB of Input"),
    (21, "dbl_ovrd", "off"),
    (21, "has_advanced_control", "0"),
    (21, "block_type", "slice"),
    (21, "block_version", "10.1.3"),
    (22, "Ports", "[1, 1]"),
    (22, "SourceBlock", "xbsIndex_r4/Slice"),
    (22, "nbits", "1"),
    (22, "boolean_output", "off"),
    (22, "mode", "Upper Bit Location + Width"),
    (22, "bit1", "0"),
    (22, "base1", "MSB of Input"),
    (22, "bit0", "0"),
    (22, "base0", "LSB of Input"),
    (22, "dbl_ovrd", "off"),
    (22, "has_advanced_control", "0"),
    (22, "block_type", "slice"),
    (22, "block_version", "10.1.3"),
    (23, "Ports", "[1, 1]"),
    (23, "SourceBlock", "xbsIndex_r4/Slice"),
    (23, "nbits", "1"),
    (23, "boolean_output", "off"),
    (23, "mode", "Upper Bit Location + Width"),
    (23, "bit1", "-1"),
    (23, "base1", "MSB of Input"),
    (23, "bit0", "0"),
    (23, "base0", "LSB of Input"),
    (23, "dbl_ovrd", "off"),
    (23, "has_advanced_control", "0"),
    (23, "block_type", "slice"),
    (23, "block_version", "10.1.3"),
    (24, "Ports", "[1, 1]"),
    (24, "SourceBlock", "xbsIndex_r4/Slice"),
    (24, "nbits", "theta_binary_bits"),
    (24, "boolean_output", "off"),
    (24, "mode", "Lower Bit Location + Width"),
    (24, "bit1", "0"),
    (24, "base1", "MSB of Input"),
    (24, "bit0", "0"),
    (24, "base0", "LSB of Input"),
    (24, "dbl_ovrd", "off"),
    (24, "has_advanced_control", "0"),
    (24, "block_type", "slice"),
    (24, "block_version", "10.1.3"),
    (25, "Ports", "[1, 1]"),
    (25, "SourceBlock", "xbsIndex_r4/Slice"),
    (25, "nbits", "1"),
    (25, "boolean_output", "off"),
    (25, "mode", "Upper Bit Location + Width"),
    (25, "bit1", "-2"),
    (25, "base1", "MSB of Input"),
    (25, "bit0", "0"),
    (25, "base0", "LSB of Input"),
    (25, "dbl_ovrd", "off"),
    (25, "has_advanced_control", "0"),
    (25, "block_type", "slice"),
    (25, "block_version", "10.1.3"),
    (26, "VectorParamsAs1DForOutWhenUnconnected", "off")
  ]

end Casper.DatatypeConvCos
