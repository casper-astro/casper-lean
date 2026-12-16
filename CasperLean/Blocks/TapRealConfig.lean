import Std

/-!
# Complete resolved configuration and mask semantics of `casper_library_pfbs/tap_real`

Pinned source: `xzackli/mlib_devel` branch `m2025a` at
`6989d899ee09873333fdad1b6c182869bcfa027f`, PFBS subsystem SID 39.
This parent is static. Its only inline callback reads `use_hdl` and
`use_embedded`, sets `LinkStatus` to `inactive`, and writes `Mult`'s
`use_embedded` before `use_behavioral_HDL`; there is no parent `.m` initializer.

The six evaluated numeric mask fields and actual port widths remain signed
integers until the domain adapter has checked them. `dataWidth` sets only the
data binary point minus one; it does not constrain `dataPortWidth`. Coefficient
fractional width is arbitrary signed metadata, independent of coefficient bits.

At `6989d899e`, `delay_bram_init.m` validates `DelayLen` and `bram_latency`
through `validate_delay_bram.m` and `delay_bram_address_count.m` ahead of cache
lookup and redraw:
* `delay = 0` skips `bram_latency` validation and, because `tap_real` has
  `MaskType = 'pfb_tap_real'` (`tap_child = true`), draws a 0-cycle direct wire
  bypass `din/1 -> dout/1` (fixing CASPER-204) in parallel with `sync_delay`'s
  combinational `UseCounter = 0` bypass.
* `delay > 0` requires `delay ≤ 2^53`, `0 < bram_latency ≤ 2^53`, and
  `bram_latency + 1 < delay` with the exact formatted diagnostic (fixing
  CASPER-336).

`Casper.TapReal.Mask` additionally formalizes MATLAB `isequal`/`isequaln`
(UTF-16 code units, all 11 numeric/logical classes plus `char`, `±∞`,
imaginary-NaN handling, arbitrary empty shapes), scalar-cell `strcmp`,
`get_var`, snapshot-v3 `same_state`/`save_state`, and `validate_delay_bram`.
-/

namespace Casper.TapReal

structure RawConfig where
  delay : Int
  multLatency : Int
  coeffWidth : Int
  coeffFracWidth : Int
  dataWidth : Int
  bramLatency : Int
  dataPortWidth : Int
  coefficientPortWidth : Int
  useHDL : Bool
  useEmbedded : Bool
  deriving DecidableEq, Repr

namespace RawConfig

def PrimitiveLegal (r : RawConfig) : Prop :=
  0 < r.dataPortWidth ∧ 0 < r.coeffWidth ∧
  r.coeffWidth < r.coefficientPortWidth ∧
  0 ≤ r.multLatency

/-- Exact resolved integer domain of `validate_delay_bram.m` for `tap_real`:
zero delay bypasses BRAM and skips `bram_latency`; positive delay requires
positive `bram_latency`, ring length at least two, and `delay ≤ flintmax`. -/
def DataLegal (r : RawConfig) : Prop :=
  r.delay = 0 ∨ (0 < r.bramLatency ∧ r.bramLatency + 1 < r.delay ∧ r.delay ≤ 2 ^ 53)

def Legal (r : RawConfig) : Prop :=
  r.PrimitiveLegal ∧ r.DataLegal

instance (r : RawConfig) : Decidable r.PrimitiveLegal :=
  inferInstanceAs (Decidable (0 < r.dataPortWidth ∧ 0 < r.coeffWidth ∧
    r.coeffWidth < r.coefficientPortWidth ∧ 0 ≤ r.multLatency))

instance (r : RawConfig) : Decidable r.DataLegal :=
  inferInstanceAs (Decidable (r.delay = 0 ∨
    (0 < r.bramLatency ∧ r.bramLatency + 1 < r.delay ∧ r.delay ≤ 2 ^ 53)))

instance (r : RawConfig) : Decidable r.Legal :=
  inferInstanceAs (Decidable (r.PrimitiveLegal ∧ r.DataLegal))

end RawConfig

structure Config where
  raw : RawConfig
  legal : raw.Legal

/-- The adapter checks signed inputs before converting widths or clocks to Nat. -/
def resolve (r : RawConfig) : Option Config :=
  if h : r.Legal then some ⟨r, h⟩ else none

inductive ResolutionOutcome where
  | sourceLengthError
  | primitiveDomainError
  | productive
  deriving DecidableEq, Repr

/-- Resolved-child classification: `validate_delay_bram` runs before primitive
domain checks; zero delay is productive (0-cycle tap bypass, CASPER-204). -/
def classify (r : RawConfig) : ResolutionOutcome :=
  if ¬ r.DataLegal then .sourceLengthError
  else if r.PrimitiveLegal then .productive else .primitiveDomainError

theorem classify_source_error_iff (r : RawConfig) :
    classify r = .sourceLengthError ↔
      r.delay ≠ 0 ∧ (r.bramLatency ≤ 0 ∨ r.delay ≤ r.bramLatency + 1 ∨ 2 ^ 53 < r.delay) := by
  unfold classify RawConfig.DataLegal
  by_cases h : r.delay = 0 ∨ (0 < r.bramLatency ∧ r.bramLatency + 1 < r.delay ∧ r.delay ≤ 2 ^ 53)
  · by_cases hp : r.PrimitiveLegal <;> simp [hp] <;> omega
  · simp only [h, not_false_eq_true, ↓reduceIte, true_iff]
    omega

theorem classify_primitive_error_iff (r : RawConfig) :
    classify r = .primitiveDomainError ↔ r.DataLegal ∧ ¬ r.PrimitiveLegal := by
  unfold classify
  by_cases hd : r.DataLegal <;> by_cases hp : r.PrimitiveLegal <;> simp [hd, hp]

theorem classify_productive_iff (r : RawConfig) :
    classify r = .productive ↔ r.Legal := by
  unfold classify RawConfig.Legal
  by_cases hd : r.DataLegal <;> by_cases hp : r.PrimitiveLegal <;> simp [hd, hp]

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

theorem configuration_coverage (r : RawConfig) :
    (r.Legal ∧ ∃ c, resolve r = some c) ∨ (¬ r.Legal ∧ resolve r = none) := by
  by_cases h : r.Legal
  · exact Or.inl ⟨h, ⟨⟨r, h⟩, by simp [resolve, h]⟩⟩
  · exact Or.inr ⟨h, by simp [resolve, h]⟩

/-- Every nonproductive signed input has a stated source-validation or primitive reason. -/
theorem outside_domain_iff (r : RawConfig) :
    ¬ r.Legal ↔ r.dataPortWidth ≤ 0 ∨ r.coeffWidth ≤ 0 ∨
      r.coefficientPortWidth ≤ r.coeffWidth ∨ r.multLatency < 0 ∨
      (r.delay ≠ 0 ∧ (r.bramLatency ≤ 0 ∨ r.delay ≤ r.bramLatency + 1 ∨ 2 ^ 53 < r.delay)) := by
  simp only [RawConfig.Legal, RawConfig.PrimitiveLegal, RawConfig.DataLegal]
  omega

theorem classification_resolve (r : RawConfig) :
    classify r = .productive ↔ (resolve r).isSome = true :=
  (classify_productive_iff r).trans (resolve_isSome_iff r).symm

theorem source_error_not_productive (r : RawConfig)
    (h : classify r = .sourceLengthError) : resolve r = none := by
  apply (resolve_none_iff r).2
  intro hl
  have he := (classify_source_error_iff r).1 h
  have ha := hl.2
  simp only [RawConfig.DataLegal] at ha
  omega

/-- Neither binary point nor implementation choice invents a domain restriction. -/
theorem legal_metadata_choices (r : RawConfig) (dataWidth coeffFracWidth : Int)
    (hdl embedded : Bool) :
    ({ r with dataWidth := dataWidth, coeffFracWidth := coeffFracWidth, useHDL := hdl, useEmbedded := embedded }).Legal ↔ r.Legal := Iff.rfl

namespace Config

def N (c : Config) : Nat := c.raw.dataPortWidth.toNat
def C (c : Config) : Nat := c.raw.coeffWidth.toNat
def K (c : Config) : Nat := c.raw.coefficientPortWidth.toNat
def M (c : Config) : Nat := c.raw.multLatency.toNat
def L (c : Config) : Nat := c.raw.bramLatency.toNat
def D (c : Config) : Nat := c.raw.delay.toNat
def R (c : Config) : Nat := if c.D = 0 then 0 else c.D - c.L
def ramL (c : Config) : Nat := if c.D = 0 then 0 else c.L
def inputBP (c : Config) : Int := c.raw.dataWidth - 1
def coeffBP (c : Config) : Int := c.raw.coeffFracWidth
def productBP (c : Config) : Int := c.inputBP + c.coeffBP

theorem N_pos (c : Config) : 0 < c.N := by
  have h := c.legal.1
  simp only [RawConfig.PrimitiveLegal, N] at *
  omega

theorem C_pos (c : Config) : 0 < c.C := by
  have h := c.legal.1
  simp only [RawConfig.PrimitiveLegal, C] at *
  omega

theorem C_lt_K (c : Config) : c.C < c.K := by
  have h := c.legal.1
  simp only [RawConfig.PrimitiveLegal, C, K] at *
  omega

theorem delay_exact (c : Config) : (c.D : Int) = c.raw.delay := by
  have h := c.legal.2
  simp only [RawConfig.DataLegal, D] at *
  omega

theorem D_bounded (c : Config) : c.D ≤ 2 ^ 53 := by
  have h := c.legal.2
  simp only [RawConfig.DataLegal, D] at *
  omega

theorem L_pos (c : Config) (hd : 0 < c.D) : 0 < c.L := by
  have h := c.legal.2
  have he := c.delay_exact
  simp only [RawConfig.DataLegal, L] at *
  omega

theorem delay_gt_latency (c : Config) (hd : 0 < c.D) : c.L + 1 < c.D := by
  have h := c.legal.2
  have he := c.delay_exact
  simp only [RawConfig.DataLegal, L, D] at *
  omega

theorem D_eq_zero_or_ge_three (c : Config) : c.D = 0 ∨ 3 ≤ c.D := by
  by_cases h : c.D = 0
  · exact Or.inl h
  · have hl := c.L_pos (by omega)
    have hd := c.delay_gt_latency (by omega)
    exact Or.inr (by omega)

theorem R_add_ramL (c : Config) : c.R + c.ramL = c.D := by
  by_cases h : c.D = 0
  · simp [R, ramL, h]
  · have hd := c.delay_gt_latency (by omega)
    simp only [R, ramL, h, ↓reduceIte]
    omega

theorem R_ge_two (c : Config) (hd : 0 < c.D) : 2 ≤ c.R := by
  have hgt := c.delay_gt_latency hd
  simp only [R, Nat.ne_of_gt hd, ↓reduceIte]
  omega

theorem widths_exact (c : Config) :
    (c.N : Int) = c.raw.dataPortWidth ∧ (c.C : Int) = c.raw.coeffWidth ∧
    (c.K : Int) = c.raw.coefficientPortWidth := by
  have h := c.legal.1
  simp only [RawConfig.PrimitiveLegal, N, C, K] at *
  omega

theorem multLatency_exact (c : Config) : (c.M : Int) = c.raw.multLatency := by
  have h := c.legal.1
  simp only [RawConfig.PrimitiveLegal, M] at *
  omega

theorem latencies_exact (c : Config) (hd : 0 < c.D) :
    (c.M : Int) = c.raw.multLatency ∧ (c.L : Int) = c.raw.bramLatency := by
  have hm := c.multLatency_exact
  have h := c.legal.2
  have he := c.delay_exact
  simp only [RawConfig.DataLegal, L] at *
  exact ⟨hm, by omega⟩

end Config

/-- Exact parent mask defaults. The actual input widths 8 and 24 are a chosen
typed-port witness, not additional source defaults or a width restriction. -/
def defaultRaw : RawConfig where
  delay := 4
  multLatency := 2
  coeffWidth := 12
  coeffFracWidth := 3
  dataWidth := 8
  bramLatency := 1
  dataPortWidth := 8
  coefficientPortWidth := 24
  useHDL := true
  useEmbedded := false

def defaultConfig : Config := ⟨defaultRaw, by decide⟩

theorem default_parameters :
    defaultConfig.N = 8 ∧ defaultConfig.C = 12 ∧ defaultConfig.K = 24 ∧
    defaultConfig.M = 2 ∧ defaultConfig.L = 1 ∧ defaultConfig.D = 4 ∧
    defaultConfig.inputBP = 7 ∧ defaultConfig.coeffBP = 3 ∧
    defaultConfig.productBP = 10 := by decide

theorem default_resolves : resolve defaultRaw = some defaultConfig :=
  resolve_config defaultConfig

/-- Every positive input, coefficient and tail width; every positive BRAM
latency `L = ramLatencyPred + 1`, nonnegative multiplier latency, and delay
`D = L + extra + 2 ≤ 2^53`; every binary point; all four flag pairs. -/
def standardRaw (dataPred coeffPred tailPred ramLatencyPred multLatency extra : Nat)
    (dataWidth coeffFracWidth : Int) (hdl embedded : Bool) : RawConfig where
  delay := ((ramLatencyPred + extra + 3 : Nat) : Int)
  multLatency := multLatency
  coeffWidth := ((coeffPred + 1 : Nat) : Int)
  coeffFracWidth := coeffFracWidth
  dataWidth := dataWidth
  bramLatency := ((ramLatencyPred + 1 : Nat) : Int)
  dataPortWidth := ((dataPred + 1 : Nat) : Int)
  coefficientPortWidth := ((coeffPred + tailPred + 2 : Nat) : Int)
  useHDL := hdl
  useEmbedded := embedded

def standardConfig (dataPred coeffPred tailPred ramLatencyPred multLatency extra : Nat)
    (dataWidth coeffFracWidth : Int) (hdl embedded : Bool)
    (hbound : ramLatencyPred + extra + 3 ≤ 2 ^ 53) : Config :=
  ⟨standardRaw dataPred coeffPred tailPred ramLatencyPred multLatency extra
     dataWidth coeffFracWidth hdl embedded,
   by simp only [RawConfig.Legal, RawConfig.PrimitiveLegal, RawConfig.DataLegal, standardRaw]; omega⟩

theorem standard_parameters (n c k l m d : Nat) (bp cbp : Int) (hdl embedded : Bool)
    (hbound : l + d + 3 ≤ 2 ^ 53) :
    (standardConfig n c k l m d bp cbp hdl embedded hbound).N = n + 1 ∧
    (standardConfig n c k l m d bp cbp hdl embedded hbound).C = c + 1 ∧
    (standardConfig n c k l m d bp cbp hdl embedded hbound).K = c + k + 2 ∧
    (standardConfig n c k l m d bp cbp hdl embedded hbound).L = l + 1 ∧
    (standardConfig n c k l m d bp cbp hdl embedded hbound).M = m ∧
    (standardConfig n c k l m d bp cbp hdl embedded hbound).D = l + d + 3 ∧
    (standardConfig n c k l m d bp cbp hdl embedded hbound).inputBP = bp - 1 ∧
    (standardConfig n c k l m d bp cbp hdl embedded hbound).coeffBP = cbp := by
  simp only [standardConfig, standardRaw, Config.N, Config.C, Config.K, Config.M,
    Config.L, Config.D, Config.inputBP, Config.coeffBP]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, trivial, trivial⟩

/-- Every 0-delay bypass configuration (CASPER-204 fix): `delay = 0` is
productive for every positive input/coefficient/tail width, nonnegative
multiplier latency, arbitrary signed `bramLatency` (ignored at `delay = 0`),
arbitrary binary points, and all four flag pairs. -/
def bypassRaw (dataPred coeffPred tailPred multLatency : Nat)
    (bramLatency dataWidth coeffFracWidth : Int) (hdl embedded : Bool) : RawConfig where
  delay := 0
  multLatency := multLatency
  coeffWidth := ((coeffPred + 1 : Nat) : Int)
  coeffFracWidth := coeffFracWidth
  dataWidth := dataWidth
  bramLatency := bramLatency
  dataPortWidth := ((dataPred + 1 : Nat) : Int)
  coefficientPortWidth := ((coeffPred + tailPred + 2 : Nat) : Int)
  useHDL := hdl
  useEmbedded := embedded

def bypassConfig (dataPred coeffPred tailPred multLatency : Nat)
    (bramLatency dataWidth coeffFracWidth : Int) (hdl embedded : Bool) : Config :=
  ⟨bypassRaw dataPred coeffPred tailPred multLatency bramLatency dataWidth coeffFracWidth hdl embedded,
   ⟨by simp only [RawConfig.PrimitiveLegal, bypassRaw]; omega, Or.inl rfl⟩⟩

theorem bypass_parameters (n c k m : Nat) (l bp cbp : Int) (hdl embedded : Bool) :
    (bypassConfig n c k m l bp cbp hdl embedded).N = n + 1 ∧
    (bypassConfig n c k m l bp cbp hdl embedded).C = c + 1 ∧
    (bypassConfig n c k m l bp cbp hdl embedded).K = c + k + 2 ∧
    (bypassConfig n c k m l bp cbp hdl embedded).M = m ∧
    (bypassConfig n c k m l bp cbp hdl embedded).D = 0 ∧
    (bypassConfig n c k m l bp cbp hdl embedded).R = 0 ∧
    (bypassConfig n c k m l bp cbp hdl embedded).ramL = 0 ∧
    (bypassConfig n c k m l bp cbp hdl embedded).inputBP = bp - 1 ∧
    (bypassConfig n c k m l bp cbp hdl embedded).coeffBP = cbp := by
  simp only [bypassConfig, bypassRaw, Config.N, Config.C, Config.K, Config.M,
    Config.D, Config.R, Config.ramL, Config.inputBP, Config.coeffBP]
  refine ⟨by omega, by omega, by omega, by omega, rfl, rfl, rfl, trivial, trivial⟩

/-- CASPER-204 positive witness: zero delay is now productive and skips `bramLatency`. -/
theorem zero_delay_bypass_witness :
    classify { defaultRaw with delay := 0, bramLatency := -7 } = .productive ∧
    (resolve { defaultRaw with delay := 0, bramLatency := -7 }).isSome = true := by decide

/-- Even with `delay = 0`, invalid primitive widths still fail `PrimitiveLegal`. -/
theorem zero_delay_bad_primitive_witness :
    classify { defaultRaw with delay := 0, bramLatency := -7, coeffWidth := -3 } =
      .primitiveDomainError := by decide

theorem negative_delay_witness :
    classify { defaultRaw with delay := -1 } = .sourceLengthError := by decide

theorem one_delay_witness :
    classify { defaultRaw with delay := 1, bramLatency := 0 } = .sourceLengthError := by decide

theorem source_boundary_witness :
    classify { defaultRaw with delay := 2 } = .sourceLengthError := by decide

theorem negative_latency_witness :
    classify { defaultRaw with multLatency := -1 } = .primitiveDomainError := by decide

/-- CASPER-336 witness: negative and zero `bram_latency` at positive delay are
now rejected by `validate_delay_bram` (source validation, not primitive domain). -/
theorem negative_bram_latency_witness :
    classify { defaultRaw with bramLatency := -1 } = .sourceLengthError := by decide

theorem zero_bram_latency_witness :
    classify { defaultRaw with bramLatency := 0 } = .sourceLengthError ∧
    classify { defaultRaw with delay := 2, bramLatency := 0 } = .sourceLengthError := by decide

theorem flintmax_delay_witness :
    classify { defaultRaw with delay := 2 ^ 53 + 1 } = .sourceLengthError ∧
    classify { defaultRaw with delay := 2 ^ 53 } = .productive := by decide

theorem empty_tail_witness :
    classify { defaultRaw with coefficientPortWidth := 12 } = .primitiveDomainError := by decide

theorem zero_width_witness :
    classify { defaultRaw with dataPortWidth := 0 } = .primitiveDomainError ∧
    classify { defaultRaw with coeffWidth := 0 } = .primitiveDomainError := by decide

/-- Width-one data/coefficient/tail, zero multiplier latency, minimal positive
BRAM latency `L=1`, `D=3`, negative metadata and equal flags remain productive. -/
theorem small_productive_witness :
    classify (standardRaw 0 0 0 0 0 0 (-2) (-3) true true) = .productive := by decide

theorem small_bypass_witness :
    classify (bypassRaw 0 0 0 0 (-7) (-2) (-3) true true) = .productive := by decide

/-- A 13-bit coefficient bus with 12-bit coefficients is a supported one-bit tail. -/
theorem nonmultiple_bus_witness :
    classify { defaultRaw with coefficientPortWidth := 13 } = .productive := by decide

/-- The mask parameter does not constrain inherited data width or signedness. -/
theorem arbitrary_binary_points_witness :
    classify { defaultRaw with dataWidth := -7, coeffFracWidth := 99, dataPortWidth := 1 } =
      .productive := by decide

namespace Mask

/-!
## Evaluated MATLAB values, `isequal`/`isequaln`, `strcmp`, `get_var`, cache & validation

Models exact MATLAB value equality (UTF-16 code units, all 11 numeric/logical
classes plus `char`, distinct `±∞`, imaginary-NaN handling, arbitrary empty
shapes `[0,0]`/`[0,2]`/`[2,0]`), scalar-cell `strcmp`, `get_var.m`, snapshot-v3
`same_state.m`/`save_state.m`, `validate_delay_bram.m`, and `delay_bram_address_count.m`.
-/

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

def isNumericOrLogical : Class → Bool
  | .char => false
  | _ => true

def numericLogicalClasses : List Class :=
  [.double, .single, .int8, .uint8, .int16, .uint16, .int32, .uint32, .int64, .uint64, .logical]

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

/-- Exact UTF-16 code units matching MATLAB `char` storage. -/
def units (c : Char) : List Nat :=
  let n := c.toNat
  if n < 65536 then [n]
  else [0xd800 + (n - 65536) / 1024, 0xdc00 + (n - 65536) % 1024]

def integer (i : Int) : Number := ⟨.finite i, .finite 0⟩
def scalar (c : Class) (i : Int) : Value := Value.array c [1, 1] false [integer i]
def num (i : Int) : Value := scalar .double i
def flag (b : Bool) : Value := scalar .logical (if b then 1 else 0)
def text (s : String) : Value :=
  let u := s.toList.flatMap units
  .array .char (if u.isEmpty then [0, 0] else [1, u.length]) false
    (u.map fun (n : Nat) => integer n)
def row (vs : List Value) : Value := .cell [1, vs.length] vs
def emptyDefaults : Value := .cell [0, 0] []
def missing : Value := .array .double [1, 1] false [⟨.nan, .finite 0⟩]
def posInfVal : Value := .array .double [1, 1] false [⟨.posInf, .finite 0⟩]
def negInfVal : Value := .array .double [1, 1] false [⟨.negInf, .finite 0⟩]
def imagNaNVal (r : Int) : Value := .array .double [1, 1] true [⟨.finite r, .nan⟩]

/-- Prefix traversal with explicit cell arities. Class erasure is allowed
only for ordinary MATLAB comparisons. Each shape survives even at `numel = 0`. -/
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

def isequaln (a b : Value) : Bool := decide (tokens false a = tokens false b)
def isequal (a b : Value) : Bool := isequaln a b && (tokens false a).all noNaN
def sameValues (a b : Value) : Bool := decide (tokens true a = tokens true b)

/-- Scalar MATLAB `strcmp(v, target)` used in `delay_bram_init.m` (`strcmp(async, 'off')`):
matches a `char` array OR a 1x1 cell whose single element is a `char` array. -/
def matlabStrcmp (v : Value) (target : String) : Bool :=
  match v with
  | .array .char _ _ _ => sameValues v (text target)
  | .cell [1, 1] [inner] =>
    match inner with
    | .array .char _ _ _ => sameValues inner (text target)
    | _ => false
  | _ => false

theorem class_names :
    [Class.double, .single, .int8, .uint8, .int16, .uint16, .int32, .uint32,
     .int64, .uint64, .logical, .char].map className =
      ["double", "single", "int8", "uint8", "int16", "uint16", "int32", "uint32",
       "int64", "uint64", "logical", "char"] := rfl

theorem eleven_numeric_logical_classes :
    numericLogicalClasses.length = 11 ∧
    numericLogicalClasses.all isNumericOrLogical = true ∧
    isNumericOrLogical .char = false := by decide

theorem numeric_equality (a b : Class) (s t : List Nat) (x y : List Number) (r i : Bool) :
    isequaln (.array a s r x) (.array b t i y) = true ↔ s = t ∧ x = y := by
  simp [isequaln, tokens]

theorem typed_equality (a b : Class) (s t : List Nat) (x y : List Number) (r i : Bool) :
    sameValues (.array a s r x) (.array b t i y) = true ↔ a = b ∧ s = t ∧ x = y := by
  simp [sameValues, tokens]

theorem ordinary_equality (a b : Class) (s t : List Nat) (x y : List Number) (r i : Bool) :
    isequal (.array a s r x) (.array b t i y) = true ↔
    s = t ∧ x = y ∧ ∀ v ∈ x, v.re ≠ .nan ∧ v.im ≠ .nan := by
  simp [isequal, isequaln, tokens, noNaN, and_assoc]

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

theorem empty_shapes_distinct :
    isequal (.array .double [0, 0] false []) (.array .double [0, 2] false []) = false ∧
    isequal (.array .double [0, 2] false []) (.array .double [2, 0] false []) = false ∧
    isequal (.array .double [0, 0] false []) (.array .single [0, 0] false []) = true ∧
    sameValues (.array .double [0, 0] false []) (.array .single [0, 0] false []) = false ∧
    sameValues (.cell [0, 0] []) (.cell [0, 2] []) = false ∧
    sameValues (.cell [0, 2] []) (.cell [2, 0] []) = false := by
  simp only [isequal, isequaln, sameValues, tokens, List.flatMap_nil]
  decide

theorem inf_distinct :
    isequal posInfVal posInfVal = true ∧
    isequal negInfVal negInfVal = true ∧
    isequal posInfVal negInfVal = false ∧
    isequaln posInfVal negInfVal = false := by
  simp only [isequal, isequaln, posInfVal, negInfVal, tokens]
  decide

theorem imag_nan_handling :
    isequal (imagNaNVal 1) (imagNaNVal 1) = false ∧
    isequaln (imagNaNVal 1) (imagNaNVal 1) = true ∧
    isequaln (imagNaNVal 1) (imagNaNVal 2) = false ∧
    isequaln missing (imagNaNVal 0) = false := by
  simp only [isequal, isequaln, imagNaNVal, missing, tokens]
  decide

theorem code_unit_rule (c : Char) :
    units c = if c.toNat < 65536 then [c.toNat]
      else [55296 + (c.toNat - 65536) / 1024, 56320 + (c.toNat - 65536) % 1024] := rfl

theorem char_units (s : String) :
    text s = .array .char
      (if (s.toList.flatMap units).isEmpty then [0, 0] else [1, (s.toList.flatMap units).length])
      false ((s.toList.flatMap units).map fun (n : Nat) => integer n) := rfl

theorem utf16_and_shapes :
    isequal (text "𝄞") (.array .uint16 [1, 2] false [integer 55348, integer 56606]) = true ∧
    isequal (text "A") (scalar .uint8 65) = true ∧
    isequal (flag true) (num 1) = true ∧
    sameValues (num 1) (.array .double [1, 1] true [integer 1]) = true ∧
    isequal (num 1) (.array .double [1, 1] true [⟨.finite 1, .finite 1⟩]) = false ∧
    isequal (text "") (.array .double [0, 2] false []) = false ∧
    isequaln missing missing = true ∧
    isequal (row [missing]) (row [missing]) = false := by
  simp only [isequal, isequaln, sameValues, text, row, num, scalar, flag, missing,
    tokens, List.flatMap_cons, List.flatMap_nil]
  decide

theorem strcmp_char_and_scalar_cell :
    matlabStrcmp (text "off") "off" = true ∧
    matlabStrcmp (row [text "off"]) "off" = true ∧
    matlabStrcmp (row [row [text "off"]]) "off" = false ∧
    matlabStrcmp (row [text "off", text "off"]) "off" = false ∧
    matlabStrcmp (.array .uint8 [1, 3] false [integer 111, integer 102, integer 102]) "off" = false := by
  simp only [matlabStrcmp, sameValues, text, row, List.length_cons, List.length_nil, tokens]
  decide

/-! ### `get_var.m` lookup semantics -/

inductive Arg where
  | pair (name : String) (value : Value)
  | defaults (entries : List Arg)
  deriving Repr

def pairs : List Arg → List (String × Value)
  | [] => []
  | .pair k v :: rest => (k, v) :: pairs rest
  | .defaults xs :: rest =>
    let inner := (pairs xs).flatMap fun (k, v) => [text k, v]
    ("defaults", if inner.isEmpty then emptyDefaults else row inner) :: pairs rest

def flatArgs (args : List Arg) : Value :=
  row ((pairs args).flatMap fun (k, v) => [text k, v])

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
  simp [getVar, pairs, fallback, List.lookup_cons, num, missing, scalar,
    isequal, isequaln, tokens, noNaN, integer]

theorem raw_cell_precedence (n : String) (k : Value) (xs rest : List Value)
    (hk : sameValues k (text n) = false) (hd : sameValues k (text "defaults") = true)
    (dims nested : List Nat) :
    rawDefaults n (.cell dims (k :: .cell nested xs :: rest)) =
      (scanCells n rest).1.getD (rawDefaults n (.cell nested xs)) := by
  simp [rawDefaults, scanCells, hk, hd]

theorem raw_cell_first_match (n : String) (k v : Value) (rest : List Value)
    (hk : sameValues k (text n) = true) (dims : List Nat) :
    rawDefaults n (.cell dims (k :: v :: rest)) = v := by
  cases v <;> simp [rawDefaults, scanCells, hk]

/-! ### `validate_delay_bram.m` and `delay_bram_address_count.m` -/

inductive Attribute where
  | numeric | scalar | real | finite | integer | nonnegative | positive | flintmax
  deriving DecidableEq, Repr

inductive Diagnostic where
  | invalid (caller field : String) (failure : Attribute)
  | geometry (message : String)
  deriving DecidableEq, Repr

inductive Validation where
  | reject (reason : Diagnostic)
  | bypass
  | draw (depth latency : Nat)
  deriving DecidableEq, Repr

/-- `islogical` inputs undergo `double` conversion before `validateattributes`;
all 11 numeric/logical classes pass the `'numeric'` check while `char` and
`cell` fail. Original classes remain available to `exact_bram_timing`. -/
def checkScalar : Value → Except Attribute Nat
  | .cell .. => .error .numeric
  | .array c dims z xs =>
    if !isNumericOrLogical c then .error .numeric
    else if dims ≠ [1, 1] then .error .scalar
    else if z then .error .real
    else match xs with
    | [⟨.finite q, _⟩] =>
      if q.den ≠ 1 then .error .integer
      else if q.num < 0 then .error .nonnegative
      else .ok q.num.toNat
    | [_] => .error .finite
    | _ => .error .scalar

def diagnostic (d l : Nat) : String :=
  "delay_bram_init: delay value (" ++ toString d ++ ") must exceed BRAM latency (" ++
  toString l ++ ") by at least two clocks."

def addressCount (d l : Nat) : Nat := if l < 1 ∨ d - l < 2 then 0 else d - l

def validateDelay (depth latency : Value) : Validation :=
  match checkScalar depth with
  | .error e => .reject (.invalid "delay_bram_init" "DelayLen" e)
  | .ok d =>
    if d > 2 ^ 53 then .reject (.invalid "delay_bram_init" "DelayLen" .flintmax)
    else if d = 0 then .bypass
    else match checkScalar latency with
    | .error e => .reject (.invalid "delay_bram_address_count" "bram_latency" e)
    | .ok l =>
      let count := addressCount d l
      if l = 0 then .reject (.invalid "delay_bram_init" "bram_latency" .positive)
      else if l > 2 ^ 53 then .reject (.invalid "delay_bram_init" "bram_latency" .flintmax)
      else if count = 0 then .reject (.geometry (diagnostic d l))
      else .draw d l

theorem scalar_checks (c : Class) (s : List Nat) (z : Bool) (xs : List Number) :
    checkScalar (.array c s z xs) =
      if !isNumericOrLogical c then .error .numeric
      else if s ≠ [1, 1] then .error .scalar
      else if z then .error .real
      else match xs with
      | [⟨.finite q, _⟩] =>
        if q.den ≠ 1 then .error .integer
        else if q.num < 0 then .error .nonnegative
        else .ok q.num.toNat
      | [_] => .error .finite
      | _ => .error .scalar := rfl

theorem scalar_nat (n : Nat) : checkScalar (num n) = .ok n := by
  simp only [num, scalar, integer, checkScalar, isNumericOrLogical]
  change (if (1 : Nat) ≠ 1 then Except.error Attribute.integer else
    if (n : Int) < 0 then .error .nonnegative else .ok (n : Int).toNat) = _
  simp

theorem cell_not_numeric (s : List Nat) (xs : List Value) :
    checkScalar (.cell s xs) = .error .numeric := rfl

theorem invalid_depth_first (depth latency : Value) (e : Attribute)
    (h : checkScalar depth = .error e) :
    validateDelay depth latency = .reject (.invalid "delay_bram_init" "DelayLen" e) := by
  rw [validateDelay, h]

theorem zero_skips_latency (latency : Value) : validateDelay (num 0) latency = .bypass := rfl

theorem invalid_latency_caller (d : Nat) (hd : 0 < d) (hb : d ≤ 2 ^ 53)
    (latency : Value) (e : Attribute) (h : checkScalar latency = .error e) :
    validateDelay (num d) latency =
      .reject (.invalid "delay_bram_address_count" "bram_latency" e) := by
  simp [validateDelay, scalar_nat, Nat.not_lt.mpr hb, Nat.ne_of_gt hd, h]

theorem validation_partition (d l : Nat) :
    validateDelay (num d) (num l) =
      if 2 ^ 53 < d then .reject (.invalid "delay_bram_init" "DelayLen" .flintmax)
      else if d = 0 then .bypass
      else if l = 0 then .reject (.invalid "delay_bram_init" "bram_latency" .positive)
      else if 2 ^ 53 < l then .reject (.invalid "delay_bram_init" "bram_latency" .flintmax)
      else if d ≤ l + 1 then .reject (.geometry
        ("delay_bram_init: delay value (" ++ toString d ++ ") must exceed BRAM latency (" ++
          toString l ++ ") by at least two clocks."))
      else .draw d l := by
  simp only [validateDelay, scalar_nat, addressCount, diagnostic, gt_iff_lt]
  repeat' first | rfl | split | omega

theorem validated_config (c : Config) :
    validateDelay (num c.raw.delay) (num c.raw.bramLatency) =
      if c.D = 0 then .bypass else .draw c.D c.L := by
  by_cases hz : c.D = 0
  · have hraw : c.raw.delay = 0 := by have := c.delay_exact; omega
    simp [hz, hraw, zero_skips_latency]
  · have hpos : 0 < c.D := by omega
    have hD := c.delay_exact
    have hL := (c.latencies_exact hpos).2
    have hLpos := c.L_pos hpos
    have hgt := c.delay_gt_latency hpos
    have hbd := c.D_bounded
    rw [← hD, ← hL, validation_partition]
    simp only [hz, ↓reduceIte]
    repeat' first | rfl | split | omega

theorem typed_geometry (x y : Value) (d l : Nat)
    (depth : checkScalar x = .ok d) (latency : checkScalar y = .ok l) :
    validateDelay x y =
      if 2 ^ 53 < d then .reject (.invalid "delay_bram_init" "DelayLen" .flintmax)
      else if d = 0 then .bypass
      else if l = 0 then .reject (.invalid "delay_bram_init" "bram_latency" .positive)
      else if 2 ^ 53 < l then .reject (.invalid "delay_bram_init" "bram_latency" .flintmax)
      else if d ≤ l + 1 then .reject (.geometry
        ("delay_bram_init: delay value (" ++ toString d ++ ") must exceed BRAM latency (" ++
          toString l ++ ") by at least two clocks."))
      else .draw d l := by
  rw [← validation_partition]
  simp only [validateDelay, depth, latency, scalar_nat]

theorem depth_dominates (x y : Value) (d : Nat) (depth : checkScalar x = .ok d) :
    (d = 0 → validateDelay x y = .bypass) ∧
    (2 ^ 53 < d → validateDelay x y = .reject (.invalid "delay_bram_init" "DelayLen" .flintmax)) := by
  constructor
  · intro hz
    subst d
    rw [validateDelay, depth]
    rfl
  · intro h
    simp [validateDelay, depth, h]

theorem address_count_contract (d l : Nat) :
    addressCount d l = if 0 < l ∧ l + 2 ≤ d then d - l else 0 := by
  unfold addressCount
  split <;> split <;> first | rfl | omega

theorem positive_ring_iff (d l : Nat) :
    validateDelay (num d) (num l) = .draw d l ↔ d ≤ 2 ^ 53 ∧ 0 < l ∧ l + 2 ≤ d := by
  rw [validation_partition]
  repeat' first | split | (constructor <;> intro h <;> first | contradiction | rfl | omega)

theorem dataLegal_iff_validateDelay (r : RawConfig) :
    r.DataLegal ↔
      validateDelay (num r.delay) (num r.bramLatency) = .bypass ∨
      ∃ d l, validateDelay (num r.delay) (num r.bramLatency) = .draw d l := by
  by_cases hdn : r.delay < 0
  · have hchk : checkScalar (num r.delay) = .error .nonnegative := by
      simp only [num, scalar, integer, checkScalar, isNumericOrLogical]
      change (if (1 : Nat) ≠ 1 then Except.error Attribute.integer else
        if r.delay < 0 then .error .nonnegative else .ok r.delay.toNat) = _
      simp [hdn]
    rw [invalid_depth_first _ _ _ hchk]
    simp [RawConfig.DataLegal]
    omega
  · have hd0 : (r.delay.toNat : Int) = r.delay := by omega
    by_cases hdz : r.delay = 0
    · simp [RawConfig.DataLegal, hdz, zero_skips_latency]
    · by_cases hln : r.bramLatency < 0
      · have hchk : checkScalar (num r.bramLatency) = .error .nonnegative := by
          simp only [num, scalar, integer, checkScalar, isNumericOrLogical]
          change (if (1 : Nat) ≠ 1 then Except.error Attribute.integer else
            if r.bramLatency < 0 then .error .nonnegative else .ok r.bramLatency.toNat) = _
          simp [hln]
        by_cases hcap : r.delay.toNat ≤ 2 ^ 53
        · rw [← hd0, invalid_latency_caller _ (by omega) hcap _ _ hchk]
          simp [RawConfig.DataLegal]
          omega
        · rw [← hd0, validateDelay, scalar_nat]
          have hgt : r.delay.toNat > 2 ^ 53 := by omega
          simp [hgt, RawConfig.DataLegal]
          omega
      · have hl0 : (r.bramLatency.toNat : Int) = r.bramLatency := by omega
        rw [← hd0, ← hl0, validation_partition]
        simp only [RawConfig.DataLegal]
        repeat' first | split | (constructor <;> intro h <;> first | omega | (rcases h with h | ⟨_, _, h⟩ <;> first | contradiction | omega) | exact Or.inr ⟨_, _, rfl⟩)

theorem all_eleven_classes_validated :
    (∀ c ∈ numericLogicalClasses, checkScalar (scalar c 1) = .ok 1) ∧
    (∀ c ∈ numericLogicalClasses, validateDelay (scalar c 4) (scalar c 1) = .draw 4 1) ∧
    checkScalar (text "1") = .error .numeric := by
  refine ⟨?_, ?_, rfl⟩
  · intro c hc
    simp only [numericLogicalClasses, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro c hc
    simp only [numericLogicalClasses, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem typed_failures :
    validateDelay (text "1") missing = .reject (.invalid "delay_bram_init" "DelayLen" .numeric) ∧
    validateDelay (.cell [1, 1] [num 4]) missing = .reject (.invalid "delay_bram_init" "DelayLen" .numeric) ∧
    validateDelay (.array .double [0, 2] false []) missing =
      .reject (.invalid "delay_bram_init" "DelayLen" .scalar) ∧
    validateDelay (.array .double [1, 1] true [integer 1]) missing =
      .reject (.invalid "delay_bram_init" "DelayLen" .real) ∧
    validateDelay posInfVal missing = .reject (.invalid "delay_bram_init" "DelayLen" .finite) ∧
    validateDelay negInfVal missing = .reject (.invalid "delay_bram_init" "DelayLen" .finite) ∧
    validateDelay (imagNaNVal 4) missing = .reject (.invalid "delay_bram_init" "DelayLen" .real) ∧
    validateDelay (flag true) missing =
      .reject (.invalid "delay_bram_address_count" "bram_latency" .finite) ∧
    validateDelay (.array .single [1, 1] false [⟨.finite (1 / 2), .finite 0⟩]) missing =
      .reject (.invalid "delay_bram_init" "DelayLen" .integer) ∧
    validateDelay (num 4) (num (-1)) =
      .reject (.invalid "delay_bram_address_count" "bram_latency" .nonnegative) ∧
    validateDelay (num 2) (flag true) = .reject (.geometry
      "delay_bram_init: delay value (2) must exceed BRAM latency (1) by at least two clocks.") ∧
    validateDelay (num 4) (flag false) =
      .reject (.invalid "delay_bram_init" "bram_latency" .positive) ∧
    validateDelay (num 4) (flag true) = .draw 4 1 ∧
    validateDelay (flag false) missing = .bypass := by decide +kernel

/-! ### Parent `tap_real` mask defaults and inline callback order -/

def onOff (b : Bool) : String := if b then "on" else "off"

/-- Exact `tap_real` mask parameter defaults (PFBS SLX SID 39, lines 1853-1884). -/
def parentMaskDefaults : List (String × String × String × String) :=
  [("mult_latency", "edit", "on", "2"),
   ("coeff_width", "edit", "on", "12"),
   ("coeff_frac_width", "edit", "on", "3"),
   ("delay", "edit", "on", "4"),
   ("data_width", "edit", "on", "8"),
   ("bram_latency", "edit", "on", "1"),
   ("use_hdl", "checkbox", "off", "on"),
   ("use_embedded", "checkbox", "off", "off")]

/-- There is no parent `tap_real_init.m` fallback default list. -/
def parentFallbackDefaults : List (String × String) := []

inductive ParentStep where
  | readParam (name : String)
  | setLinkInactive
  | setMultParam (param value : String)
  deriving DecidableEq, Repr

/-- Exact statement order of `tap_real`'s inline mask initialization callback. -/
def parentCallbackSteps (hdl embedded : Bool) : List ParentStep :=
  [.readParam "use_hdl",
   .readParam "use_embedded",
   .setLinkInactive,
   .setMultParam "use_embedded" (onOff embedded),
   .setMultParam "use_behavioral_HDL" (onOff hdl)]

theorem parent_mask_defaults :
    parentMaskDefaults =
      [("mult_latency", "edit", "on", "2"),
       ("coeff_width", "edit", "on", "12"),
       ("coeff_frac_width", "edit", "on", "3"),
       ("delay", "edit", "on", "4"),
       ("data_width", "edit", "on", "8"),
       ("bram_latency", "edit", "on", "1"),
       ("use_hdl", "checkbox", "off", "on"),
       ("use_embedded", "checkbox", "off", "off")] := rfl

theorem parent_no_initializer_fallbacks : parentFallbackDefaults = [] := rfl

theorem parent_callback_order (hdl embedded : Bool) :
    parentCallbackSteps hdl embedded =
      [.readParam "use_hdl",
       .readParam "use_embedded",
       .setLinkInactive,
       .setMultParam "use_embedded" (if embedded then "on" else "off"),
       .setMultParam "use_behavioral_HDL" (if hdl then "on" else "off")] := rfl

/-! ### `same_state.m` and `save_state.m` snapshot-v3 cache semantics -/

structure Cache where
  version : Option Value := none
  state : Option Nat := none
  snapshot : Option Value := none
  parameters : List (String × Value) := []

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
    isequal (.array c s z xs) (num 3) = true ↔ s = [1, 1] ∧ xs = [integer 3] := by
  rw [num, scalar, ordinary_equality]
  simp [integer]
  intro _ eq
  subst xs
  simp

theorem old_cache_miss (s : Option Nat) (key : Value) (h : Nat)
    (p : List (String × Value)) : sameState ⟨none, s, none, p⟩ h key = false := rfl

def savedFields (args : List Arg) : List (String × Value) := (pairs args).reverse

def saveState (library : Bool) (hash : Nat) (key : Value) (params : List Arg) : Cache :=
  if library then { parameters := savedFields params }
  else ⟨some (num 3), some hash, some key, savedFields params⟩

theorem save_contract (h : Nat) (key : Value) (p : List Arg) :
    saveState false h key p = ⟨some (num 3), some h, some key, (pairs p).reverse⟩ ∧
    saveState true h key p = ⟨none, none, none, (pairs p).reverse⟩ ∧
    sameState (saveState false h key p) h key = true ∧
    sameState (saveState true h key p) h key = false := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  have hv : isequal (num 3) (num 3) = true := by
    simp [isequal, isequaln, num, scalar, tokens, noNaN, integer]
  simp [sameState, saveState, sameValues, hv]

def isEmptyValue : Value → Bool
  | .array _ s _ _ | .cell s _ => s.contains 0

inductive Evaluation where
  | skipped | empty | nonempty | failed (message : String)

def evalError : Evaluation → Option String
  | .skipped | .empty => none
  | .nonempty => some "casper:emptyMaskParamError"
  | .failed error => some error

def preflight (evaluation : String → Evaluation) (args : List Arg) : Option String :=
  (pairs args).findSome? fun (name, v) => if isEmptyValue v then evalError (evaluation name) else none

theorem empty_before_hash (n : String) (s : List Nat) (xs : List Arg)
    (h : 0 ∈ s) (ev : String → Evaluation) (bad : ev n = .nonempty) :
    preflight ev (.pair n (.cell s []) :: xs) = some "casper:emptyMaskParamError" := by
  simp [preflight, pairs, isEmptyValue, h, bad, evalError]

theorem empty_shapes_trigger_preflight :
    isEmptyValue (.array .double [0, 0] false []) = true ∧
    isEmptyValue (.array .double [0, 2] false []) = true ∧
    isEmptyValue (.array .double [2, 0] false []) = true ∧
    isEmptyValue (.cell [0, 2] []) = true ∧
    isEmptyValue (.cell [2, 0] []) = true ∧
    isEmptyValue (num 4) = false := by decide

structure Host where
  library : Bool
  maskOK : Bool
  cache : Cache
  hash : Value → Nat
  evaluation : String → Evaluation

def topClass : Value → Option Class
  | .array c .. => some c
  | .cell .. => none

def parametersMatch (old fresh : List (String × Value)) : Bool :=
  let names := ((old ++ fresh).map Prod.fst).eraseDups
  names.all fun k =>
    match old.lookup k, fresh.lookup k with
    | some a, some b => isequaln a b && decide (topClass a = topClass b)
    | _, _ => false

inductive Save where
  | odd | unchanged | write (cache : Cache)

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

theorem typed_class_collision (h : Nat) (p : List (String × Value)) (a b : Class) (ne : a ≠ b) :
    sameState ⟨some (num 3), some h, some (row [scalar a 4]), p⟩ h (row [scalar b 4]) = false :=
  collision_miss (some (num 3)) h (row [scalar a 4]) (row [scalar b 4]) p (by simp [row, scalar, tokens, ne])

end Mask

end Casper.TapReal
