import Std

/-!
# Resolved configuration of `casper_library_pfbs/first_tap`

The saved library mask, its initializer, and the reachable children are pinned
to mlib_devel `6989d899ee09873333fdad1b6c182869bcfa027f`. These integers are
resolved scalar values. `resolve` checks the domain of this Lean model: it does
not claim to execute MATLAB, reproduce vendor diagnostics, or impose a MATLAB
validation order. In particular, physical input widths are independent of mask
metadata, and `TotalTaps`, the window name and fwidth spelling remain unrestricted.
-/

namespace Casper.FirstTap

/-- All numeric mask values remain signed until the complete domain check.
`dataWidth` and `coeffWidth` are actual incoming port widths, not mask parameters.
The fwidth field is retained as opaque metadata because this leaf never uses it
in its datapath. Both multiplier implementation flags are independent. -/
structure RawConfig where
  pfbSize : Int
  nInputs : Int
  bitWidthIn : Int
  coeffBitWidth : Int
  dataWidth : Int
  coeffWidth : Int
  multLatency : Int
  bramLatency : Int
  totalTaps : Int
  windowType : String
  fwidth : String
  useHDL : Bool
  useEmbedded : Bool
  deriving DecidableEq, Repr

/-- The complete supported resolved scalar domain. The BRAM validator requires
positive latency and a depth no greater than flintmax.
Slice1 has active bounds MSB through bit C, so neither K=C*TotalTaps nor
TotalTaps>1 is imposed. Top/bottom input slices allow overlapping or extra bits. -/
def RawConfig.Legal (r : RawConfig) : Prop :=
  0 < r.bitWidthIn ∧ 0 < r.coeffBitWidth ∧
  r.bitWidthIn ≤ r.dataWidth ∧ r.coeffBitWidth < r.coeffWidth ∧
  0 ≤ r.multLatency ∧ 0 < r.bramLatency ∧ r.pfbSize - r.nInputs ≤ 53 ∧
  0 ≤ r.pfbSize - r.nInputs ∧
  r.bramLatency + 1 < ((2 ^ (r.pfbSize - r.nInputs).toNat : Nat) : Int)

instance (r : RawConfig) : Decidable r.Legal :=
  inferInstanceAs (Decidable (
    0 < r.bitWidthIn ∧ 0 < r.coeffBitWidth ∧
    r.bitWidthIn ≤ r.dataWidth ∧ r.coeffBitWidth < r.coeffWidth ∧
    0 ≤ r.multLatency ∧ 0 < r.bramLatency ∧ r.pfbSize - r.nInputs ≤ 53 ∧
    0 ≤ r.pfbSize - r.nInputs ∧
    r.bramLatency + 1 < ((2 ^ (r.pfbSize - r.nInputs).toNat : Nat) : Int)))

/-- Supported configuration and its complete, satisfiable domain evidence. -/
structure Config where
  raw : RawConfig
  legal : raw.Legal

/-- Total formal-domain adapter. No failing signed parameter is converted into
a successful clamped natural-number configuration. -/
def resolve (r : RawConfig) : Option Config :=
  if h : r.Legal then some ⟨r, h⟩ else none

theorem resolve_isSome_iff (r : RawConfig) :
    (resolve r).isSome = true ↔ r.Legal := by
  by_cases h : r.Legal <;> simp [resolve, h]

theorem resolve_none_iff (r : RawConfig) :
    resolve r = none ↔ ¬ r.Legal := by
  by_cases h : r.Legal <;> simp [resolve, h]

theorem resolve_config (c : Config) : resolve c.raw = some c := by
  cases c with
  | mk raw legal => simp [resolve, legal]

theorem resolve_some_raw {r : RawConfig} {c : Config}
    (h : resolve r = some c) : c.raw = r := by
  by_cases hr : r.Legal
  · simp only [resolve, hr, ↓reduceDIte, Option.some.injEq] at h
    cases h
    rfl
  · simp [resolve, hr] at h

theorem resolve_some_legal {r : RawConfig} {c : Config}
    (h : resolve r = some c) : r.Legal := by
  rw [← resolve_some_raw h]
  exact c.legal

/-- Exhaustive partition of every signed input record, including all metadata
values. This describes the adapter, not a frontend exception ordering. -/
theorem configuration_coverage (r : RawConfig) :
    (r.Legal ∧ ∃ c, resolve r = some c) ∨ (¬ r.Legal ∧ resolve r = none) := by
  by_cases h : r.Legal
  · exact Or.inl ⟨h, ⟨⟨r, h⟩, by simp [resolve, h]⟩⟩
  · exact Or.inr ⟨h, by simp [resolve, h]⟩

/-- Every omitted formal-domain case has an explicit signed reason. -/
theorem outside_domain_iff (r : RawConfig) :
    ¬ r.Legal ↔
      r.bitWidthIn ≤ 0 ∨ r.coeffBitWidth ≤ 0 ∨
      r.dataWidth < r.bitWidthIn ∨ r.coeffWidth ≤ r.coeffBitWidth ∨
      r.multLatency < 0 ∨ r.bramLatency ≤ 0 ∨ 53 < r.pfbSize - r.nInputs ∨
      r.pfbSize < r.nInputs ∨
      ((2 ^ (r.pfbSize - r.nInputs).toNat : Nat) : Int) ≤ r.bramLatency + 1 := by
  unfold RawConfig.Legal
  omega

/-- Rejection by the delegated validator for an exact power of two and
integral latency. Negative exponents give nonintegral positive depth. -/
def sourceReject (r : RawConfig) : Prop :=
  r.pfbSize < r.nInputs ∨ 53 < r.pfbSize - r.nInputs ∨ r.bramLatency ≤ 0 ∨
    ((2 ^ (r.pfbSize - r.nInputs).toNat : Nat) : Int) ≤ r.bramLatency + 1

instance (r : RawConfig) : Decidable (sourceReject r) := by
  unfold sourceReject
  infer_instance

theorem sourceReject_integral_iff (r : RawConfig)
    (he : 0 ≤ r.pfbSize - r.nInputs) :
    sourceReject r ↔
      53 < r.pfbSize - r.nInputs ∨ r.bramLatency ≤ 0 ∨
      ((2 ^ (r.pfbSize - r.nInputs).toNat : Nat) : Int) ≤ r.bramLatency + 1 := by
  simp [sourceReject, show ¬ r.pfbSize < r.nInputs by omega]

theorem sourceReject_negative_exponent (r : RawConfig)
    (he : r.pfbSize < r.nInputs) : sourceReject r := Or.inl he

theorem legal_not_sourceReject (r : RawConfig) (h : r.Legal) : ¬ sourceReject r := by
  have hlegal := h
  unfold RawConfig.Legal at hlegal
  rw [sourceReject_integral_iff r (by omega)]
  omega

theorem source_rejection_resolves_none (r : RawConfig) (h : sourceReject r) :
    resolve r = none := by
  apply (resolve_none_iff r).2
  intro hlegal
  exact legal_not_sourceReject r hlegal h

theorem nonpositive_data_component_rejected (r : RawConfig) (h : r.bitWidthIn ≤ 0) :
    resolve r = none := by
  apply (resolve_none_iff r).2
  intro hl
  unfold RawConfig.Legal at hl
  omega

theorem nonpositive_coefficient_rejected (r : RawConfig) (h : r.coeffBitWidth ≤ 0) :
    resolve r = none := by
  apply (resolve_none_iff r).2
  intro hl
  unfold RawConfig.Legal at hl
  omega

theorem insufficient_data_width_rejected (r : RawConfig) (h : r.dataWidth < r.bitWidthIn) :
    resolve r = none := by
  apply (resolve_none_iff r).2
  intro hl
  unfold RawConfig.Legal at hl
  omega

theorem empty_coefficient_tail_rejected (r : RawConfig) (h : r.coeffWidth ≤ r.coeffBitWidth) :
    resolve r = none := by
  apply (resolve_none_iff r).2
  intro hl
  unfold RawConfig.Legal at hl
  omega

theorem negative_multiplier_latency_rejected (r : RawConfig) (h : r.multLatency < 0) :
    resolve r = none := by
  apply (resolve_none_iff r).2
  intro hl
  unfold RawConfig.Legal at hl
  omega

theorem negative_ram_latency_rejected (r : RawConfig) (h : r.bramLatency < 0) :
    resolve r = none := by
  apply (resolve_none_iff r).2
  intro hl
  unfold RawConfig.Legal at hl
  omega

theorem negative_exponent_rejected (r : RawConfig) (h : r.pfbSize < r.nInputs) :
    resolve r = none := by
  apply (resolve_none_iff r).2
  intro hl
  unfold RawConfig.Legal at hl
  omega

theorem one_cycle_delay_rejected (r : RawConfig)
    (he : r.pfbSize = r.nInputs) (_hL : 0 ≤ r.bramLatency) : resolve r = none := by
  apply source_rejection_resolves_none
  simp [sourceReject, he]
  omega

theorem source_boundary_rejected (r : RawConfig)
    (he : 0 ≤ r.pfbSize - r.nInputs)
    (h : ((2 ^ (r.pfbSize - r.nInputs).toNat : Nat) : Int) = r.bramLatency + 1) :
    resolve r = none := by
  apply source_rejection_resolves_none
  rw [sourceReject_integral_iff r he]
  omega

/-- Window selection, fwidth, tap-count metadata and implementation choices do
not remove a configuration or alter its numerical domain. -/
theorem legal_metadata_choices (r : RawConfig) (t : Int) (window fwidth : String)
    (hdl embedded : Bool) :
    ({ r with totalTaps := t, windowType := window, fwidth := fwidth,
              useHDL := hdl, useEmbedded := embedded }).Legal ↔ r.Legal := Iff.rfl

theorem legal_implementation_choices (r : RawConfig) (hdl embedded : Bool) :
    ({ r with useHDL := hdl, useEmbedded := embedded }).Legal ↔ r.Legal := Iff.rfl

/-- The two exponent parameters themselves may be negative: only their
resolved difference controls the delay. -/
theorem legal_common_exponent_shift (r : RawConfig) (z : Int) :
    ({ r with pfbSize := r.pfbSize + z, nInputs := r.nInputs + z }).Legal ↔ r.Legal := by
  have h : (r.pfbSize + z) - (r.nInputs + z) = r.pfbSize - r.nInputs := by omega
  simp only [RawConfig.Legal, h]

namespace Config

def B (c : Config) : Nat := c.raw.bitWidthIn.toNat
def C (c : Config) : Nat := c.raw.coeffBitWidth.toNat
def N (c : Config) : Nat := c.raw.dataWidth.toNat
def K (c : Config) : Nat := c.raw.coeffWidth.toNat
def M (c : Config) : Nat := c.raw.multLatency.toNat
def L (c : Config) : Nat := c.raw.bramLatency.toNat
def exponent (c : Config) : Nat := (c.raw.pfbSize - c.raw.nInputs).toNat
def D (c : Config) : Nat := 2 ^ c.exponent
def dataBinPt (c : Config) : Nat := c.B - 1
def coeffBinPt (c : Config) : Nat := c.C - 1
def productWidth (c : Config) : Nat := c.B + c.C
def productBinPt (c : Config) : Nat := c.B + c.C - 2
def coeffTailWidth (c : Config) : Nat := c.K - c.C
def tapWidth (c : Config) : Nat := 2 * (c.B + c.C)

theorem B_pos (c : Config) : 0 < c.B := by
  have h := c.legal
  simp only [RawConfig.Legal, B] at *
  omega

theorem C_pos (c : Config) : 0 < c.C := by
  have h := c.legal
  simp only [RawConfig.Legal, C] at *
  omega

theorem B_le_N (c : Config) : c.B ≤ c.N := by
  have h := c.legal
  simp only [RawConfig.Legal, B, N] at *
  omega

theorem C_lt_K (c : Config) : c.C < c.K := by
  have h := c.legal
  simp only [RawConfig.Legal, C, K] at *
  omega

theorem N_pos (c : Config) : 0 < c.N := by
  have hb := c.B_pos
  have hn := c.B_le_N
  omega

theorem K_pos (c : Config) : 0 < c.K := by
  have hc := c.C_pos
  have hk := c.C_lt_K
  omega

theorem B_eq_raw (c : Config) : (c.B : Int) = c.raw.bitWidthIn := by
  have h := c.legal
  simp only [RawConfig.Legal, B] at *
  omega

theorem C_eq_raw (c : Config) : (c.C : Int) = c.raw.coeffBitWidth := by
  have h := c.legal
  simp only [RawConfig.Legal, C] at *
  omega

theorem N_eq_raw (c : Config) : (c.N : Int) = c.raw.dataWidth := by
  have h := c.legal
  simp only [RawConfig.Legal, N] at *
  omega

theorem K_eq_raw (c : Config) : (c.K : Int) = c.raw.coeffWidth := by
  have h := c.legal
  simp only [RawConfig.Legal, K] at *
  omega

theorem M_eq_raw (c : Config) : (c.M : Int) = c.raw.multLatency := by
  have h := c.legal
  simp only [RawConfig.Legal, M] at *
  omega

theorem L_eq_raw (c : Config) : (c.L : Int) = c.raw.bramLatency := by
  have h := c.legal
  simp only [RawConfig.Legal, L] at *
  omega

theorem exponent_eq_raw (c : Config) : (c.exponent : Int) = c.raw.pfbSize - c.raw.nInputs := by
  have h := c.legal
  simp only [RawConfig.Legal, exponent] at *
  omega

theorem delay_gt_latency (c : Config) : c.L + 1 < c.D := by
  have h := c.legal
  simp only [RawConfig.Legal, L, D, exponent] at *
  omega

theorem L_pos (c : Config) : 0 < c.L := by
  have h := c.legal
  unfold RawConfig.Legal at h
  unfold L
  omega

theorem D_bounded (c : Config) : c.D ≤ 2^53 := by
  have h := c.legal
  unfold RawConfig.Legal at h
  apply Nat.pow_le_pow_right Nat.zero_lt_two
  unfold exponent
  omega

theorem D_pos (c : Config) : 0 < c.D := by
  have h := c.delay_gt_latency
  omega

theorem D_ge_two (c : Config) : 2 ≤ c.D := by
  have h := c.delay_gt_latency
  omega

theorem no_zero_delay (c : Config) : c.D ≠ 0 := by
  have h := c.D_pos
  omega

theorem no_one_delay (c : Config) : c.D ≠ 1 := by
  have h := c.D_ge_two
  omega

theorem dataBinPt_eq_raw (c : Config) : (c.dataBinPt : Int) = c.raw.bitWidthIn - 1 := by
  have hB := c.B_pos
  have hcast := c.B_eq_raw
  simp only [dataBinPt]
  omega

theorem coeffBinPt_eq_raw (c : Config) : (c.coeffBinPt : Int) = c.raw.coeffBitWidth - 1 := by
  have hC := c.C_pos
  have hcast := c.C_eq_raw
  simp only [coeffBinPt]
  omega

theorem productBinPt_sum (c : Config) : c.productBinPt = c.dataBinPt + c.coeffBinPt := by
  have hB := c.B_pos
  have hC := c.C_pos
  simp only [productBinPt, dataBinPt, coeffBinPt]
  omega

theorem productBinPt_eq_raw (c : Config) :
    (c.productBinPt : Int) = c.raw.bitWidthIn + c.raw.coeffBitWidth - 2 := by
  have hB := c.B_pos
  have hC := c.C_pos
  have hBc := c.B_eq_raw
  have hCc := c.C_eq_raw
  simp only [productBinPt]
  omega

theorem coeffTailWidth_pos (c : Config) : 0 < c.coeffTailWidth := by
  have h := c.C_lt_K
  simp only [coeffTailWidth]
  omega

theorem coeffTailWidth_eq_raw (c : Config) :
    (c.coeffTailWidth : Int) = c.raw.coeffWidth - c.raw.coeffBitWidth := by
  have h := c.C_lt_K
  have hC := c.C_eq_raw
  have hK := c.K_eq_raw
  simp only [coeffTailWidth]
  omega

end Config

/-- Literal saved library-mask values, with conventional 2B and C*T input
widths supplied as interface defaults. These are not initializer fallbacks. -/
def maskDefaults : RawConfig :=
  ⟨6, 2, 8, 8, 16, 32, 1, 1, 4, "hamming", "1", false, true⟩

/-- The first_tap initializer has `defaults = {}`. -/
def initializerFallbacks : List (String × String) := []

theorem initializer_fallbacks_empty : initializerFallbacks = [] := rfl

theorem maskDefaults_legal : maskDefaults.Legal := by decide

def defaultConfig : Config := ⟨maskDefaults, maskDefaults_legal⟩

theorem mask_defaults_exact : maskDefaults =
    ⟨6, 2, 8, 8, 16, 32, 1, 1, 4, "hamming", "1", false, true⟩ := rfl

theorem defaults_resolve : resolve maskDefaults = some defaultConfig :=
  resolve_config defaultConfig

theorem default_parameters :
    defaultConfig.B = 8 ∧ defaultConfig.C = 8 ∧ defaultConfig.N = 16 ∧
    defaultConfig.K = 32 ∧ defaultConfig.M = 1 ∧ defaultConfig.L = 1 ∧
    defaultConfig.D = 16 ∧ defaultConfig.productWidth = 16 ∧
    defaultConfig.productBinPt = 14 ∧ defaultConfig.coeffTailWidth = 24 := by decide

theorem totalTaps_unrestricted (t : Int) :
    ({ maskDefaults with totalTaps := t }).Legal := maskDefaults_legal

theorem metadata_unrestricted (t : Int) (window fwidth : String) (hdl embedded : Bool) :
    ({ maskDefaults with totalTaps := t, windowType := window, fwidth := fwidth,
                         useHDL := hdl, useEmbedded := embedded }).Legal := maskDefaults_legal

theorem pow_two_pos (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [Nat.pow_succ]
    omega

theorem pow_two_successor_ge_two (n : Nat) : 2 ≤ 2 ^ (n + 1) := by
  have h := pow_two_pos n
  simp only [Nat.pow_succ]
  omega

/-- Productive parameter family: independent positive component widths,
arbitrary admissible actual bus widths, arbitrary multiplier latency, every
metadata value and implementation choice. L=1 and exponent e+2 witness every
productive size class up to flintmax. -/
def productiveRawConfig (b c n k m e : Nat) (t : Int) (window fwidth : String)
    (hdl embedded : Bool) : RawConfig :=
  ⟨(e : Int) + 2, 0, (b : Int) + 1, (c : Int) + 1, n, k, m, 1,
    t, window, fwidth, hdl, embedded⟩

theorem productiveRawConfig_legal (b c n k m e : Nat) (t : Int)
    (window fwidth : String) (hdl embedded : Bool)
    (heMax : e ≤ 51) (hn : b + 1 ≤ n) (hk : c + 1 < k) :
    (productiveRawConfig b c n k m e t window fwidth hdl embedded).Legal := by
  have hpow := pow_two_successor_ge_two e
  have he : (((e : Int) + 2) - 0).toNat = e + 2 := by omega
  have hpow2 : 2 ^ (e + 2) = 2 ^ (e + 1) * 2 := Nat.pow_succ _ _
  simp only [productiveRawConfig, RawConfig.Legal, he]
  omega

def productiveConfig (b c n k m e : Nat) (t : Int) (window fwidth : String)
    (hdl embedded : Bool) (heMax : e ≤ 51) (hn : b + 1 ≤ n) (hk : c + 1 < k) : Config :=
  ⟨productiveRawConfig b c n k m e t window fwidth hdl embedded,
    productiveRawConfig_legal b c n k m e t window fwidth hdl embedded heMax hn hk⟩

theorem productiveConfig_parameters (b c n k m e : Nat) (t : Int)
    (window fwidth : String) (hdl embedded : Bool)
    (heMax : e ≤ 51) (hn : b + 1 ≤ n) (hk : c + 1 < k) :
    let p := productiveConfig b c n k m e t window fwidth hdl embedded heMax hn hk
    p.B = b + 1 ∧ p.C = c + 1 ∧ p.N = n ∧ p.K = k ∧
    p.M = m ∧ p.L = 1 ∧ p.D = 2 ^ (e + 2) := by
  have hb : ((b : Int) + 1).toNat = b + 1 := by omega
  have hc : ((c : Int) + 1).toNat = c + 1 := by omega
  have he : ((e : Int) + 2).toNat = e + 2 := by omega
  simp [productiveConfig, productiveRawConfig, Config.B, Config.C, Config.N,
    Config.K, Config.M, Config.L, Config.D, Config.exponent, hb, hc, he]

/-- Conventional disjoint complex packing and two coefficients are one useful
specialization; neither conventional width relation restricts the full family. -/
def standardConfig (b c m e : Nat) (hdl embedded : Bool) (heMax : e ≤ 51) : Config :=
  productiveConfig b c (2 * (b + 1)) (2 * (c + 1)) m e 2 "hamming" "1"
    hdl embedded heMax (by omega) (by omega)

theorem signed_exponent_parameters_witness :
    ({ maskDefaults with pfbSize := -2, nInputs := -6 }).Legal := by decide

theorem overlap_width_witness :
    ({ maskDefaults with dataWidth := 12 }).Legal ∧ (8 : Int) ≤ 12 ∧ 12 < 2 * (8 : Int) := by
  decide

theorem extra_middle_width_witness :
    ({ maskDefaults with dataWidth := 20 }).Legal ∧ 2 * (8 : Int) < 20 := by decide

theorem one_bit_component_witness :
    ({ maskDefaults with bitWidthIn := 1, coeffBitWidth := 1,
                         dataWidth := 1, coeffWidth := 2, multLatency := 0 }).Legal := by decide

theorem coefficient_width_independent_witness :
    ({ maskDefaults with totalTaps := 0, coeffWidth := 9 }).Legal ∧
    ({ maskDefaults with totalTaps := -3, coeffWidth := 9 }).Legal ∧
    ({ maskDefaults with totalTaps := 1, coeffWidth := 9 }).Legal := by decide

theorem rejection_and_boundary_witnesses :
    resolve { maskDefaults with bitWidthIn := 0 } = none ∧
    resolve { maskDefaults with coeffBitWidth := -1 } = none ∧
    resolve { maskDefaults with coeffWidth := 8 } = none ∧
    resolve { maskDefaults with multLatency := -1 } = none ∧
    resolve { maskDefaults with bramLatency := -1 } = none ∧
    resolve { maskDefaults with pfbSize := 2 } = none ∧
    resolve { maskDefaults with pfbSize := 1 } = none ∧
    resolve { maskDefaults with bramLatency := 15 } = none := by
  simp [resolve, RawConfig.Legal, maskDefaults]

theorem source_and_adapter_distinct_witness :
    ¬ sourceReject { maskDefaults with multLatency := -1 } ∧
    resolve { maskDefaults with multLatency := -1 } = none ∧
    sourceReject { maskDefaults with pfbSize := 1, bramLatency := -1 } ∧
    sourceReject { maskDefaults with bramLatency := 0 } ∧
    sourceReject { maskDefaults with pfbSize := 56 } ∧
    ({ maskDefaults with pfbSize := 55 }).Legal := by
  simp [sourceReject, resolve, RawConfig.Legal, maskDefaults]

end Casper.FirstTap

namespace Casper.FirstTap.Mask

/- Evaluated MATLAB values. Finite values are exact rationals after class
rounding. Shape is MATLAB size, data are in column-major order. Complex
storage affects isreal but a zero imaginary part does not change equality. -/
inductive Class where
  | double | single | int8 | uint8 | int16 | uint16 | int32 | uint32
  | int64 | uint64 | logical | char
  deriving DecidableEq, Repr

def className : Class → String
  | .double => "double"
  | .single => "single"
  | .int8 => "int8"
  | .uint8 => "uint8"
  | .int16 => "int16"
  | .uint16 => "uint16"
  | .int32 => "int32"
  | .uint32 => "uint32"
  | .int64 => "int64"
  | .uint64 => "uint64"
  | .logical => "logical"
  | .char => "char"

inductive Part where
  | finite (q : Rat)
  | nan | posInf | negInf
  deriving DecidableEq, Repr

structure Number where
  re : Part
  im : Part := .finite 0
  deriving DecidableEq, Repr

inductive Value where
  | array (cls : Class) (shape : List Nat) (complexStorage : Bool) (data : List Number)
  | cell (shape : List Nat) (data : List Value)
  deriving Repr

def units (c : Char) : List Nat :=
  let n := c.toNat
  if n < 65536 then [n]
  else [0xd800 + (n - 65536) / 1024, 0xdc00 + (n - 65536) % 1024]

def integer (i : Int) : Number := ⟨.finite i, .finite 0⟩
def scalar (c : Class) (i : Int) := Value.array c [1,1] false [integer i]
def num (i : Int) := scalar .double i
def flag (b : Bool) := scalar .logical (if b then 1 else 0)
def text (s : String) : Value :=
  let u := s.toList.flatMap units
  .array .char (if u.isEmpty then [0,0] else [1,u.length]) false
    (u.map fun (n : Nat) => integer n)
def row (vs : List Value) : Value := .cell [1,vs.length] vs
def emptyDefaults : Value := .cell [0,0] []
def missing : Value := .array .double [1,1] false [⟨.nan, .finite 0⟩]

/-- Prefix traversal with explicit cell arities. Class erasure is allowed
only for ordinary MATLAB comparisons. Each shape survives even at numel 0. -/
inductive Token where
  | leaf (cls : Option Class) (shape : List Nat) (data : List Number)
  | frame (shape : List Nat) (arity : Nat)
  deriving DecidableEq, Repr

def tokens (strict : Bool) : Value → List Token
  | .array c dims _ xs => [.leaf (if strict then some c else none) dims xs]
  | .cell dims xs => .frame dims xs.length :: xs.flatMap (tokens strict)

def noNaN : Token → Bool
  | .frame .. => true
  | .leaf _ _ xs => xs.all fun x => decide (x.re ≠ .nan ∧ x.im ≠ .nan)

def isequaln (a b : Value) := decide (tokens false a = tokens false b)
def isequal (a b : Value) := isequaln a b && (tokens false a).all noNaN
def sameValues (a b : Value) := decide (tokens true a = tokens true b)

theorem numeric_equality (a b : Class) (s t : List Nat) (x y : List Number) (r i : Bool) :
    isequaln (.array a s r x) (.array b t i y) = true ↔ s = t ∧ x = y := by
  simp [isequaln, tokens]

theorem typed_equality (a b : Class) (s t : List Nat) (x y : List Number) (r i : Bool) :
    sameValues (.array a s r x) (.array b t i y) = true ↔ a = b ∧ s = t ∧ x = y := by
  simp [sameValues, tokens]

theorem cell_comparison (s t : List Nat) (x y : List Value) :
    sameValues (.cell s x) (.cell t y) = true ↔
      s = t ∧ x.length = y.length ∧ x.flatMap (tokens true) = y.flatMap (tokens true) := by
  simp [sameValues, tokens, and_assoc]

theorem nested_class_miss (a b : Class) (h : a ≠ b) (n : Int) (tail : List Value) :
    sameValues (row [row (scalar a n :: tail)]) (row [row (scalar b n :: tail)]) = false := by
  simp [row, scalar, sameValues, tokens, h]

theorem same_empty_shape (a b : Class) (s t : List Nat) :
    isequal (.array a s false []) (.array b t false []) = true ↔ s = t := by
  simp [isequal, isequaln, tokens, noNaN]

theorem class_names :
    [Class.double,.single,.int8,.uint8,.int16,.uint16,.int32,.uint32,.int64,.uint64,.logical,.char].map
      className = ["double","single","int8","uint8","int16","uint16","int32","uint32",
        "int64","uint64","logical","char"] := rfl

theorem code_unit_rule (c : Char) :
    units c = if c.toNat < 65536 then [c.toNat]
      else [55296 + (c.toNat - 65536) / 1024, 56320 + (c.toNat - 65536) % 1024] := rfl

theorem ordinary_equality (a b : Class) (s t : List Nat) (x y : List Number) (r i : Bool) :
    isequal (.array a s r x) (.array b t i y) = true ↔
    s = t ∧ x = y ∧ ∀ v ∈ x, v.re ≠ .nan ∧ v.im ≠ .nan := by
  simp [isequal, isequaln, tokens, noNaN, and_assoc]

theorem char_units (s : String) :
    text s = .array .char
      (if (s.toList.flatMap units).isEmpty then [0,0] else [1,(s.toList.flatMap units).length])
      false ((s.toList.flatMap units).map fun (n : Nat) => integer n) := rfl

theorem utf16_and_shapes :
    isequal (text "𝄞") (.array .uint16 [1,2] false [integer 55348, integer 56606]) = true ∧
    isequal (text "A") (scalar .uint8 65) = true ∧
    isequal (flag true) (num 1) = true ∧
    sameValues (num 1) (.array .double [1,1] true [integer 1]) = true ∧
    isequal (num 1) (.array .double [1,1] true [⟨.finite 1,.finite 1⟩]) = false ∧
    isequal (text "") (.array .double [0,2] false []) = false ∧
    sameValues (.cell [0,2] []) (.cell [2,0] []) = false ∧
    isequaln missing missing = true ∧ isequal (row [missing]) (row [missing]) = false := by
  simp only [isequal, isequaln, sameValues, text, row, num, scalar, flag, missing, tokens, List.flatMap_cons, List.flatMap_nil]
  decide

/- Name/value lists. A defaults node is itself a key. An explicit match
anywhere at this level takes precedence over the first nested defaults. -/
inductive Arg where
  | pair (name : String) (value : Value)
  | defaults (entries : List Arg)
  deriving Repr

def pairs : List Arg → List (String × Value)
  | [] => []
  | .pair k v :: rest => (k,v) :: pairs rest
  | .defaults xs :: rest =>
    let inner := (pairs xs).flatMap fun (k,v) => [text k,v]
    ("defaults", if inner.isEmpty then emptyDefaults else row inner) :: pairs rest

def flatArgs (args : List Arg) := row ((pairs args).flatMap fun (k,v) => [text k,v])

/-- Raw cell-valued defaults can also arrive as ordinary evaluated
arguments. Keep the first explicit name and the first fallback separately.
Names are compared as character arrays, never by numeric coercion. -/
def scanCells (name : String) : List Value → Option Value × Option Value
  | k :: v :: rest =>
    let later := scanCells name rest
    let direct := if sameValues k (text name) then some v else later.1
    let nested := if sameValues k (text "defaults") then
        match v with
        | .cell _ xs =>
          let sub := scanCells name xs
          some (sub.1.getD (sub.2.getD missing))
        | _ => some missing
      else later.2
    (direct, nested)
  | _ => (none, none)

def rawDefaults (name : String) : Value → Value
  | .cell _ xs =>
    let found := scanCells name xs
    found.1.getD (found.2.getD missing)
  | _ => missing

def fallback (name : String) : List Arg → Value
  | [] => missing
  | .pair k v :: rest => if k = "defaults" then rawDefaults name v else fallback name rest
  | .defaults xs :: _ => ((pairs xs).lookup name).getD (fallback name xs)

def getVar (name : String) (args : List Arg) : Value :=
  ((pairs args).lookup name).getD (fallback name args)

theorem first_key (k : String) (v : Value) (tail : List Arg) :
    getVar k (.pair k v :: tail) = v := by simp [getVar, pairs]

theorem skip_value (k n : String) (v : Value) (tail : List Arg)
    (h : k ≠ n) (hd : k ≠ "defaults") :
    getVar n (.pair k v :: tail) = getVar n tail := by
  simp [getVar, pairs, List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm h), fallback, hd]

theorem recurse_defaults (n : String) (xs rest : List Arg) (hn : n ≠ "defaults") :
    getVar n (.defaults xs :: rest) =
      ((pairs rest).lookup n).getD (getVar n xs) := by
  simp [getVar, pairs, List.lookup_cons, fallback, beq_eq_false_iff_ne.mpr hn]

theorem raw_defaults_lookup (n : String) (v : Value) (tail : List Arg)
    (h : n ≠ "defaults") :
    getVar n (.pair "defaults" v :: tail) =
      ((pairs tail).lookup n).getD (rawDefaults n v) := by
  simp [getVar, pairs, List.lookup_cons, beq_eq_false_iff_ne.mpr h, fallback]

theorem scan_all (n : String) (k v : Value) (tail : List Value)
    (h : sameValues k (text n) = false) (hd : sameValues k (text "defaults") = false) :
    scanCells n (k :: v :: tail) = scanCells n tail := by
  cases v <;> simp [scanCells, h, hd]

theorem lookup_order :
    isequal (getVar "k" [.pair "x" (text "k"), .defaults [.pair "k" (num 0)],
      .pair "k" (num 7), .pair "k" (num 9)]) (num 7) = true ∧
    isequal (getVar "k" [.pair "x" (text "defaults"),
      .defaults [.pair "y" (num 0), .defaults [.pair "k" (num 2)]],
      .defaults [.pair "k" (num 3)]]) (num 2) = true ∧
    isequaln (getVar "absent" [.defaults []]) missing = true := by
  simp [getVar, pairs, fallback, List.lookup_cons, num, missing, scalar, isequal, isequaln, tokens, noNaN, integer]

end Casper.FirstTap.Mask

namespace Casper.FirstTap.Mask

def windowOptions : List String :=
  ["bartlett", "barthannwin", "blackman", "blackmanharris", "bohamwin",
   "chebwin", "flattopwin", "gausswin", "hamming", "hann", "kaiser",
   "nuttallwin", "parzenwin", "rectwin", "tukeywin", "triang"]

inductive WindowCall where
  | ramp
  | matlab (name : String) (samples : Nat)
  | python (name : String) (samples : Nat)
  | rethrow
  deriving DecidableEq, Repr

inductive WindowStatus where
  | available | undefinedFunction | otherError
  deriving DecidableEq, Repr

/-- Dispatch in the separate coefficient producer, including the int32
conversion of a nonnegative sample count in the Python fallback. -/
def coefficientCall (w : String) (count : Nat) (debug : Bool) (status : WindowStatus) :=
  if debug then WindowCall.ramp else
    let name := if w = "bohamwin" then "bohmanwin" else w
    match status with
    | .available => .matlab name count
    | .undefinedFunction => .python name (min count 2147483647)
    | .otherError => .rethrow

theorem popup_contract : windowOptions =
    ["bartlett","barthannwin","blackman","blackmanharris","bohamwin","chebwin",
     "flattopwin","gausswin","hamming","hann","kaiser","nuttallwin","parzenwin",
     "rectwin","tukeywin","triang"] := rfl

theorem bohman_dispatch (count : Nat) :
    windowOptions[4]? = some "bohamwin" ∧
    coefficientCall "bohamwin" count false .available = .matlab "bohmanwin" count ∧
    coefficientCall "bohamwin" count false .undefinedFunction =
      .python "bohmanwin" (min count 2147483647) := by exact ⟨rfl, rfl, rfl⟩

theorem other_windows (w : String) (n : Nat) (h : w ≠ "bohamwin") :
    coefficientCall w n false .available = .matlab w n ∧
    coefficientCall w n false .undefinedFunction = .python w (min n 2147483647) := by
  simp [coefficientCall, h]

theorem debug_bypasses_window (w : String) (n : Nat) (s : WindowStatus) :
    coefficientCall w n true s = .ramp ∧ coefficientCall w n false .otherError = .rethrow :=
  ⟨rfl, rfl⟩

def onOff (b : Bool) : String := if b then "on" else "off"

/-- Callback arguments for the resolved double adapter. fwidth is supplied
as an evaluated value separately from the display spelling. -/
def parentArgs (r : RawConfig) (fw : Value) : List Arg :=
  [.pair "PFBSize" (num r.pfbSize), .pair "CoeffBitWidth" (num r.coeffBitWidth),
   .pair "TotalTaps" (num r.totalTaps), .pair "BitWidthIn" (num r.bitWidthIn),
   .pair "WindowType" (text r.windowType), .pair "mult_latency" (num r.multLatency),
   .pair "bram_latency" (num r.bramLatency), .pair "n_inputs" (num r.nInputs),
   .pair "fwidth" fw, .pair "use_hdl" (text (onOff r.useHDL)),
   .pair "use_embedded" (text (onOff r.useEmbedded))]

theorem parent_callback (r : RawConfig) (fw : Value) :
    parentArgs r fw =
    [.pair "PFBSize" (num r.pfbSize), .pair "CoeffBitWidth" (num r.coeffBitWidth),
     .pair "TotalTaps" (num r.totalTaps), .pair "BitWidthIn" (num r.bitWidthIn),
     .pair "WindowType" (text r.windowType), .pair "mult_latency" (num r.multLatency),
     .pair "bram_latency" (num r.bramLatency), .pair "n_inputs" (num r.nInputs),
     .pair "fwidth" fw, .pair "use_hdl" (text (if r.useHDL then "on" else "off")),
     .pair "use_embedded" (text (if r.useEmbedded then "on" else "off"))] := rfl

theorem saved_callback : parentArgs maskDefaults (num 1) =
    [.pair "PFBSize" (num 6), .pair "CoeffBitWidth" (num 8),
     .pair "TotalTaps" (num 4), .pair "BitWidthIn" (num 8),
     .pair "WindowType" (text "hamming"), .pair "mult_latency" (num 1),
     .pair "bram_latency" (num 1), .pair "n_inputs" (num 2),
     .pair "fwidth" (num 1), .pair "use_hdl" (text "off"), .pair "use_embedded" (text "on")] := rfl

def hdlCallback (hdl embedded : Bool) :=
  (if hdl then false else embedded, List.replicate 10 true ++ [!hdl])

theorem hdl_callback (e : Bool) :
    hdlCallback true e = (false, [true,true,true,true,true,true,true,true,true,true,false]) ∧
    hdlCallback false e = (e, List.replicate 11 true) := ⟨rfl,rfl⟩

structure Cache where
  version : Option Value := none
  state : Option Nat := none
  snapshot : Option Value := none
  parameters : List (String × Value) := []

/-- The legacy hash is an arbitrary input. Missing, empty and unreadable
fields are represented as none. Only the snapshot can disambiguate a hit. -/
def sameState (cache : Cache) (hash : Nat) (key : Value) : Bool :=
  cache.version.any (fun v => isequal v (num 3)) &&
    cache.state == some hash && cache.snapshot.any (fun v => sameValues v key)

theorem hit_iff (cache : Cache) (hash : Nat) (key : Value) :
    sameState cache hash key = true ↔
      (∃ v, cache.version = some v ∧ isequal v (num 3) = true) ∧
      cache.state = some hash ∧
      ∃ v, cache.snapshot = some v ∧ tokens true v = tokens true key := by
  rcases cache with ⟨_ | v, s, _ | x, p⟩ <;> simp [sameState, sameValues, and_assoc]

theorem collision_miss (v : Option Value) (h : Nat) (old new : Value)
    (p : List (String × Value)) (diff : tokens true old ≠ tokens true new) :
    sameState ⟨v, some h, some old, p⟩ h new = false := by
  simp [sameState, sameValues, diff]

theorem version_three (c : Class) (s : List Nat) (z : Bool) (xs : List Number) :
    isequal (.array c s z xs) (num 3) = true ↔ s = [1,1] ∧ xs = [integer 3] := by
  rw [num,scalar,ordinary_equality]
  simp [integer]
  intro _ eq
  subst xs
  simp

theorem old_cache_miss (s : Option Nat) (key : Value) (h : Nat)
    (p : List (String × Value)) : sameState ⟨none,s,none,p⟩ h key = false := rfl

/-- setfield updates the previous binding. The first occurrence in the
reversed list is the last assignment to that field. -/
def savedFields (args : List Arg) := (pairs args).reverse

def saveState (library : Bool) (hash : Nat) (key : Value) (params : List Arg) : Cache :=
  if library then { parameters := savedFields params }
  else ⟨some (num 3), some hash, some key, savedFields params⟩

theorem save_contract (h : Nat) (key : Value) (p : List Arg) :
    saveState false h key p = ⟨some (num 3),some h,some key,(pairs p).reverse⟩ ∧
    saveState true h key p = ⟨none,none,none,(pairs p).reverse⟩ ∧
    sameState (saveState false h key p) h key = true ∧
    sameState (saveState true h key p) h key = false := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  have hv : isequal (num 3) (num 3) = true := by
    simp [isequal, isequaln, num, scalar, tokens, noNaN, integer]
  simp [sameState, saveState, sameValues, hv]

/-- Same-state's preflight consumes the host evaluation outcome only for
empty evaluated parameters whose expression is nonempty. -/
def isEmptyValue : Value → Bool
  | .array _ s _ _ | .cell s _ => s.contains 0

inductive Evaluation where
  | skipped | empty | nonempty | failed (message : String)

def evalError : Evaluation → Option String
  | .skipped | .empty => none
  | .nonempty => some "casper:emptyMaskParamError"
  | .failed error => some error

def preflight (evaluation : String → Evaluation) (args : List Arg) :=
  (pairs args).findSome? fun (name,v) => if isEmptyValue v then evalError (evaluation name) else none

theorem empty_before_hash (n : String) (s : List Nat) (xs : List Arg)
    (h : 0 ∈ s) (ev : String → Evaluation) (bad : ev n = .nonempty) :
    preflight ev (.pair n (.cell s []) :: xs) = some "casper:emptyMaskParamError" := by
  simp [preflight, pairs, isEmptyValue, h, bad, evalError]

structure Host where
  library : Bool
  maskOK : Bool
  cache : Cache
  hash : Value → Nat
  evaluation : String → Evaluation

inductive ParentResult where
  | failure (reason : String)
  | retained
  | update (writes : List (String × String × Value)) (annotation : String × Value) (saved : Cache)

def parentInit (host : Host) (args : List Arg) : ParentResult :=
  let state := Arg.defaults [] :: args
  let key := flatArgs state
  match preflight host.evaluation state with
  | some err => .failure err
  | none =>
    if sameState host.cache (host.hash key) key then .retained
    else if !host.maskOK then .failure "casper:MaskTypeMismatch"
    else
      let taps := getVar "TotalTaps" state
      let hdl := getVar "use_hdl" state
      let emb := getVar "use_embedded" state
      .update [("Mult","use_embedded",emb), ("Mult","use_behavioral_HDL",hdl),
               ("Mult1","use_embedded",emb), ("Mult1","use_behavioral_HDL",hdl)]
        ("taps=%d",taps) (saveState host.library (host.hash key) key state)

theorem parent_hit (host : Host) (args : List Arg)
    (ok : preflight host.evaluation (.defaults [] :: args) = none)
    (hit : sameState host.cache (host.hash (flatArgs (.defaults [] :: args)))
      (flatArgs (.defaults [] :: args)) = true) :
    parentInit host args = .retained := by simp [parentInit, ok, hit]

theorem parent_update (host : Host) (args : List Arg)
    (ok : preflight host.evaluation (.defaults [] :: args) = none)
    (miss : sameState host.cache (host.hash (flatArgs (.defaults [] :: args)))
      (flatArgs (.defaults [] :: args)) = false) (mask : host.maskOK = true) :
    let state := Arg.defaults [] :: args
    let key := flatArgs state
    parentInit host args = .update
      [("Mult","use_embedded",getVar "use_embedded" state),
       ("Mult","use_behavioral_HDL",getVar "use_hdl" state),
       ("Mult1","use_embedded",getVar "use_embedded" state),
       ("Mult1","use_behavioral_HDL",getVar "use_hdl" state)]
      ("taps=%d",getVar "TotalTaps" state) (saveState host.library (host.hash key) key state) := by
  simp [parentInit, ok, miss, mask]

end Casper.FirstTap.Mask

namespace Casper.FirstTap.Mask

def topClass : Value → Option Class
  | .array c .. => some c
  | .cell .. => none

/-- Field equality ignores order but preserves each final assignment.
The separate-key fast path additionally checks top-level parameter classes. -/
def parametersMatch (old fresh : List (String × Value)) : Bool :=
  let names := ((old ++ fresh).map Prod.fst).eraseDups
  names.all fun k =>
    match old.lookup k, fresh.lookup k with
    | some a, some b => isequaln a b && decide (topClass a = topClass b)
    | _, _ => false

inductive Save where
  | odd | unchanged | write (cache : Cache)

/-- Ordinary calls always write. Optional key callers may skip a redundant
persistent write. The previous record here has just the save_state fields. -/
def saveRequest (host : Host) (separate : Option Value) (params : List Arg)
    (odd persistentFlag : Bool) : Save :=
  if odd then .odd else
  let key := separate.getD (flatArgs params)
  let h := host.hash key
  let next := saveState host.library h key params
  if separate.isSome && persistentFlag && !host.library &&
      sameState host.cache h key && parametersMatch host.cache.parameters next.parameters then
    .unchanged
  else .write next

theorem separate_save (host : Host) (key : Value) (params : List Arg) (persistentFlag : Bool) :
    saveRequest host (some key) params false persistentFlag =
      if persistentFlag = true ∧ host.library = false ∧
          sameState host.cache (host.hash key) key = true ∧
          parametersMatch host.cache.parameters (pairs params).reverse = true
      then .unchanged else .write (saveState host.library (host.hash key) key params) := by
  cases h : host.library <;> simp [saveRequest, saveState, h, savedFields, and_assoc]

theorem ordinary_save (host : Host) (params : List Arg) (p : Bool) (opt : Option Value) :
    saveRequest host none params false p =
      .write (saveState host.library (host.hash (flatArgs params)) (flatArgs params) params) ∧
    saveRequest host opt params true p = .odd := ⟨rfl, rfl⟩

theorem parent_preflight (host : Host) (args : List Arg) (e : String)
    (err : preflight host.evaluation (.defaults [] :: args) = some e) :
    parentInit host args = .failure e := by simp [parentInit, err]

theorem versionless_parent (host : Host) (args : List Arg)
    (legacy : host.cache.version = none) : parentInit host args ≠ .retained := by
  simp only [parentInit, sameState, legacy, Option.any_none, Bool.false_and]
  split <;> simp <;> split <;> simp

end Casper.FirstTap.Mask
