import Std

/-!
# Arithmetic and resolved configuration of `casper_library_pfbs/last_tap_real`

Source: mlib_devel `a56efef5066d816749dc5829c07173ad4dae4bdf`,
`casper_library/casper_library_pfbs.slx`, subsystem SID 5.

The raw integers below are *resolved numeric values*, not MATLAB expressions.
The validator describes the formal primitive domain; the MATLAB initializer
contains no numeric validator and no corresponding rejection ordering is claimed.
Physical input word widths are distinct from the two mask values: Reinterpret
changes signedness and binary point, but never changes the incoming bits/width.
The two implementation flags are independent, including programmatic on/on.
-/

namespace CasperLean.LastTapReal

/-- Numeric mask values and actual incoming port widths, before domain checking. -/
structure RawConfig where
  dataWidth : Int
  coeffWidth : Int
  bitWidthIn : Int
  coeffBitWidth : Int
  latency : Int
  useHDL : Bool
  useEmbedded : Bool
  deriving DecidableEq, Repr

/--
Resolved scalar fixed-point domain. In particular a mask value one greater than
its physical width is legal: the resulting binary point equals that width.
This is not a claim about MATLAB exception text or validation order.
-/
def RawConfig.Legal (r : RawConfig) : Prop :=
  0 < r.dataWidth ∧ 0 < r.coeffWidth ∧
  1 ≤ r.bitWidthIn ∧ r.bitWidthIn ≤ r.dataWidth + 1 ∧
  1 ≤ r.coeffBitWidth ∧ r.coeffBitWidth ≤ r.coeffWidth + 1 ∧
  0 ≤ r.latency

instance (r : RawConfig) : Decidable r.Legal :=
  inferInstanceAs (Decidable (0 < r.dataWidth ∧ 0 < r.coeffWidth ∧
    1 ≤ r.bitWidthIn ∧ r.bitWidthIn ≤ r.dataWidth + 1 ∧
    1 ≤ r.coeffBitWidth ∧ r.coeffBitWidth ≤ r.coeffWidth + 1 ∧
    0 ≤ r.latency))

/-- A supported resolved configuration, with the complete domain evidence. -/
structure Config where
  raw : RawConfig
  legal : raw.Legal

/-- Total validator: no negative integer is silently coerced to a natural. -/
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
  have hr := resolve_some_raw h
  rw [← hr]
  exact c.legal

theorem legal_implementation_choices (r : RawConfig) (hdl embedded : Bool) :
    ({ r with useHDL := hdl, useEmbedded := embedded }).Legal ↔ r.Legal :=
  Iff.rfl

namespace Config

def dataWidth (c : Config) : Nat := c.raw.dataWidth.toNat
def coeffWidth (c : Config) : Nat := c.raw.coeffWidth.toNat
def dataBinPt (c : Config) : Nat := (c.raw.bitWidthIn - 1).toNat
def coeffBinPt (c : Config) : Nat := (c.raw.coeffBitWidth - 1).toNat
def latency (c : Config) : Nat := c.raw.latency.toNat
def useHDL (c : Config) : Bool := c.raw.useHDL
def useEmbedded (c : Config) : Bool := c.raw.useEmbedded

def outputWidth (c : Config) : Nat := c.dataWidth + c.coeffWidth
def outputBinPt (c : Config) : Nat := c.dataBinPt + c.coeffBinPt

theorem dataWidth_pos (c : Config) : 0 < c.dataWidth := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  simp only [dataWidth]
  omega

theorem coeffWidth_pos (c : Config) : 0 < c.coeffWidth := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  simp only [coeffWidth]
  omega

theorem dataBinPt_le (c : Config) : c.dataBinPt ≤ c.dataWidth := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  simp only [dataBinPt, dataWidth]
  omega

theorem coeffBinPt_le (c : Config) : c.coeffBinPt ≤ c.coeffWidth := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  simp only [coeffBinPt, coeffWidth]
  omega

theorem dataWidth_eq_raw (c : Config) : (c.dataWidth : Int) = c.raw.dataWidth := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  simp only [dataWidth]
  omega

theorem coeffWidth_eq_raw (c : Config) : (c.coeffWidth : Int) = c.raw.coeffWidth := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  simp only [coeffWidth]
  omega

theorem dataBinPt_eq_raw (c : Config) : (c.dataBinPt : Int) = c.raw.bitWidthIn - 1 := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  simp only [dataBinPt]
  omega

theorem coeffBinPt_eq_raw (c : Config) :
    (c.coeffBinPt : Int) = c.raw.coeffBitWidth - 1 := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  simp only [coeffBinPt]
  omega

theorem latency_eq_raw (c : Config) : (c.latency : Int) = c.raw.latency := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  simp only [latency]
  omega

theorem outputWidth_pos (c : Config) : 0 < c.outputWidth := by
  have h := c.dataWidth_pos
  simp only [outputWidth]
  omega

theorem outputBinPt_le (c : Config) : c.outputBinPt ≤ c.outputWidth := by
  have h₁ := c.dataBinPt_le
  have h₂ := c.coeffBinPt_le
  simp only [outputBinPt, outputWidth]
  omega

theorem outputBinPt_eq_masks (c : Config) :
    (c.outputBinPt : Int) = c.raw.bitWidthIn + c.raw.coeffBitWidth - 2 := by
  have h₁ := c.dataBinPt_eq_raw
  have h₂ := c.coeffBinPt_eq_raw
  simp only [outputBinPt, Int.natCast_add]
  omega

/-- Change only vendor implementation choices, with identical mathematical domain. -/
def withImplementation (c : Config) (hdl embedded : Bool) : Config :=
  ⟨{ c.raw with useHDL := hdl, useEmbedded := embedded }, c.legal⟩

@[simp] theorem withImplementation_dataWidth (c : Config) (h e : Bool) :
    (c.withImplementation h e).dataWidth = c.dataWidth := rfl
@[simp] theorem withImplementation_coeffWidth (c : Config) (h e : Bool) :
    (c.withImplementation h e).coeffWidth = c.coeffWidth := rfl
@[simp] theorem withImplementation_dataBinPt (c : Config) (h e : Bool) :
    (c.withImplementation h e).dataBinPt = c.dataBinPt := rfl
@[simp] theorem withImplementation_coeffBinPt (c : Config) (h e : Bool) :
    (c.withImplementation h e).coeffBinPt = c.coeffBinPt := rfl
@[simp] theorem withImplementation_latency (c : Config) (h e : Bool) :
    (c.withImplementation h e).latency = c.latency := rfl
@[simp] theorem withImplementation_outputWidth (c : Config) (h e : Bool) :
    (c.withImplementation h e).outputWidth = c.outputWidth := rfl
@[simp] theorem withImplementation_outputBinPt (c : Config) (h e : Bool) :
    (c.withImplementation h e).outputBinPt = c.outputBinPt := rfl
@[simp] theorem withImplementation_bitWidthIn (c : Config) (h e : Bool) :
    (c.withImplementation h e).raw.bitWidthIn = c.raw.bitWidthIn := rfl
@[simp] theorem withImplementation_coeffBitWidth (c : Config) (h e : Bool) :
    (c.withImplementation h e).raw.coeffBitWidth = c.raw.coeffBitWidth := rfl

theorem withImplementation_flags (c : Config) (h e : Bool) :
    (c.withImplementation h e).useHDL = h ∧
    (c.withImplementation h e).useEmbedded = e := ⟨rfl, rfl⟩

end Config

/-- Upstream word metadata can be arbitrary; reinterpretation keeps only its bits. -/
structure TaggedWord (width : Nat) where
  bits : BitVec width
  signed : Bool
  binaryPoint : Int
  deriving DecidableEq, Repr

/-- Executable semantics of the represented signed Reinterpret primitive. -/
def reinterpret (binaryPoint : Nat) (word : TaggedWord width) : TaggedWord width :=
  { bits := word.bits, signed := true, binaryPoint := binaryPoint }

theorem reinterpret_preserves_bits (bp : Nat) (word : TaggedWord width) :
    (reinterpret bp word).bits = word.bits := rfl

theorem reinterpret_metadata (bp : Nat) (word : TaggedWord width) :
    (reinterpret bp word).signed = true ∧
    (reinterpret bp word).binaryPoint = (bp : Int) := ⟨rfl, rfl⟩

theorem reinterpret_ignores_input_metadata (bp : Nat) (bits : BitVec width)
    (s₁ s₂ : Bool) (b₁ b₂ : Int) :
    reinterpret bp ⟨bits, s₁, b₁⟩ = reinterpret bp ⟨bits, s₂, b₂⟩ := rfl

/-- Full-precision primitive: its output carries the sum of the actual input widths. -/
def fullProduct (din : BitVec wd) (coeff : BitVec wc) : BitVec (wd + wc) :=
  BitVec.ofInt (wd + wc) (din.toInt * coeff.toInt)

/-- A generic closed interval multiplication bound, proved using integer order. -/
private theorem product_box {a b x y : Int} (hb : 0 ≤ b)
    (hxlo : -a ≤ x) (hxhi : x ≤ a) (hylo : -b ≤ y) (hyhi : y ≤ b) :
    -(a * b) ≤ x * y ∧ x * y ≤ a * b := by
  by_cases hx : 0 ≤ x
  · have hlo := Int.mul_le_mul_of_nonneg_left hylo hx
    have hhi := Int.mul_le_mul_of_nonneg_left hyhi hx
    have hab := Int.mul_le_mul_of_nonneg_right hxhi hb
    simp only [Int.mul_neg] at hlo
    constructor <;> omega
  · have hx' : x ≤ 0 := by omega
    have hlo := Int.mul_le_mul_of_nonpos_left hx' hyhi
    have hhi := Int.mul_le_mul_of_nonpos_left hx' hylo
    have hab := Int.mul_le_mul_of_nonneg_right hxlo hb
    simp only [Int.mul_neg] at hhi
    simp only [Int.neg_mul] at hab
    constructor <;> omega

/-- The signed mathematical product fits the complete output word without wrapping. -/
theorem signed_product_bounds (hd : 0 < wd) (hc : 0 < wc)
    (din : BitVec wd) (coeff : BitVec wc) :
    -(2 : Int) ^ (wd + wc - 1) ≤ din.toInt * coeff.toInt ∧
    din.toInt * coeff.toInt < (2 : Int) ^ (wd + wc - 1) := by
  have ha : 0 < (2 : Int) ^ (wd - 1) := Int.pow_pos (by decide)
  have hb : 0 < (2 : Int) ^ (wc - 1) := Int.pow_pos (by decide)
  have hbox := product_box (by omega : 0 ≤ (2 : Int) ^ (wc - 1))
    (BitVec.le_toInt din) (Int.le_of_lt (BitVec.toInt_lt (x := din)))
    (BitVec.le_toInt coeff) (Int.le_of_lt (BitVec.toInt_lt (x := coeff)))
  have hprod : 0 < (2 : Int) ^ (wd - 1) * (2 : Int) ^ (wc - 1) :=
    Int.mul_pos ha hb
  have hpow : (2 : Int) ^ (wd + wc - 1) =
      ((2 : Int) ^ (wd - 1) * (2 : Int) ^ (wc - 1)) * 2 := by
    rw [show wd + wc - 1 = ((wd - 1) + (wc - 1)) + 1 by omega,
      Int.pow_succ, Int.pow_add]
  rw [hpow]
  constructor <;> omega

/-- Exact decoding theorem for every supported positive-width pair. -/
theorem fullProduct_toInt_of_pos (hd : 0 < wd) (hc : 0 < wc)
    (din : BitVec wd) (coeff : BitVec wc) :
    (fullProduct din coeff).toInt = din.toInt * coeff.toInt := by
  have h := signed_product_bounds hd hc din coeff
  exact BitVec.toInt_ofInt_eq_self (by omega) h.1 h.2

/--
The arithmetic helper also handles zero-width internal words; public configurations
exclude them explicitly. They decode to zero, so the same arithmetic equality holds.
-/
theorem fullProduct_toInt (din : BitVec wd) (coeff : BitVec wc) :
    (fullProduct din coeff).toInt = din.toInt * coeff.toInt := by
  by_cases hd : wd = 0
  · subst wd
    simp [fullProduct, BitVec.toInt_zero_length]
  by_cases hc : wc = 0
  · subst wc
    simp [fullProduct, BitVec.toInt_zero_length]
  exact fullProduct_toInt_of_pos (by omega) (by omega) din coeff

/-- The resolved multiplier entry point used by the family graph. -/
def multiply (c : Config) (din : BitVec c.dataWidth) (coeff : BitVec c.coeffWidth) :
    BitVec c.outputWidth := fullProduct din coeff

theorem multiply_toInt (c : Config) (din : BitVec c.dataWidth)
    (coeff : BitVec c.coeffWidth) :
    (multiply c din coeff).toInt = din.toInt * coeff.toInt :=
  fullProduct_toInt din coeff

theorem multiply_implementation_invariant (c : Config) (h e : Bool)
    (din : BitVec c.dataWidth) (coeff : BitVec c.coeffWidth) :
    multiply (c.withImplementation h e) din coeff = multiply c din coeff := rfl

/-- Exact dyadic representation: the numerical value is numerator / 2^fractionalBits. -/
structure Dyadic where
  numerator : Int
  fractionalBits : Nat
  deriving DecidableEq, Repr

def Dyadic.mul (x y : Dyadic) : Dyadic :=
  ⟨x.numerator * y.numerator, x.fractionalBits + y.fractionalBits⟩

/-- A positive denominator; the exact value is this fraction with `numerator`. -/
def Dyadic.denominator (x : Dyadic) : Nat := 2 ^ x.fractionalBits

theorem Dyadic.denominator_pos (x : Dyadic) : 0 < x.denominator :=
  Nat.two_pow_pos _

/-- The symbolic dyadic operation is exactly multiplication of fractions. -/
theorem Dyadic.mul_fraction (x y : Dyadic) :
    ((x.mul y).numerator, (x.mul y).denominator) =
      (x.numerator * y.numerator, x.denominator * y.denominator) := by
  simp [Dyadic.mul, Dyadic.denominator, Nat.pow_add]

def asDyadic (bp : Nat) (bits : BitVec width) : Dyadic := ⟨bits.toInt, bp⟩

/-- No rounding, truncation, saturation or wrap changes the exact dyadic product. -/
theorem multiply_dyadic (c : Config) (din : BitVec c.dataWidth)
    (coeff : BitVec c.coeffWidth) :
    asDyadic c.outputBinPt (multiply c din coeff) =
      (asDyadic c.dataBinPt din).mul (asDyadic c.coeffBinPt coeff) := by
  simp only [asDyadic, Dyadic.mul, multiply_toInt, Config.outputBinPt]

/-- Saved library defaults; initializer defaults are separately empty. -/
def defaultRaw : RawConfig := ⟨8, 8, 8, 8, 2, true, false⟩
def defaultConfig : Config := ⟨defaultRaw, by decide⟩

theorem default_resolves : resolve defaultRaw = some defaultConfig :=
  resolve_config defaultConfig

/-- A productive supported configuration for every positive width and every latency/flag pair. -/
def standardConfig (dataPred coeffPred delay : Nat) (hdl embedded : Bool) : Config :=
  { raw := ⟨(dataPred : Int) + 1, (coeffPred : Int) + 1,
      (dataPred : Int) + 1, (coeffPred : Int) + 1, delay, hdl, embedded⟩
    legal := by simp only [RawConfig.Legal]; omega }

theorem standard_resolves (a b delay : Nat) (h e : Bool) :
    resolve (standardConfig a b delay h e).raw =
      some (standardConfig a b delay h e) := resolve_config _

/-- Every positive-width pair admits a nonzero signed product, including one-bit words. -/
theorem productive_product (wd wc : Nat) (hd : 0 < wd) (hc : 0 < wc) :
    ∃ din : BitVec wd, ∃ coeff : BitVec wc, (fullProduct din coeff).toInt = 1 := by
  refine ⟨BitVec.allOnes wd, BitVec.allOnes wc, ?_⟩
  rw [fullProduct_toInt, BitVec.toInt_allOnes, BitVec.toInt_allOnes]
  simp [hd, hc]

/-- One-bit signed `1` denotes -1; its two-bit full product is +1. -/
theorem one_bit_min_times_min :
    (fullProduct (1#1) (1#1)).toInt = 1 := by decide

theorem negative_product_witness :
    (fullProduct (BitVec.ofInt 8 (-2)) (3#8)).toInt = -6 := by decide

/-- The most-negative pair distinguishes full precision from the dormant eight-bit setting. -/
theorem min_times_min_witness :
    (fullProduct (128#8) (128#8)).toInt = 16384 := by decide

theorem signed_not_unsigned_witness :
    (fullProduct (255#8) (2#8)).toInt = -2 ∧
    (255#8).toNat * (2#8).toNat = 510 := by decide

/-- Mismatched mask/physical widths and the all-fractional boundary are supported. -/
def mismatchedRaw : RawConfig := ⟨8, 4, 3, 5, 0, true, true⟩
def mismatchedConfig : Config := ⟨mismatchedRaw, by decide⟩

theorem mismatched_metadata_witness :
    mismatchedConfig.dataWidth = 8 ∧ mismatchedConfig.dataBinPt = 2 ∧
    mismatchedConfig.coeffWidth = 4 ∧ mismatchedConfig.coeffBinPt = 4 ∧
    mismatchedConfig.outputWidth = 12 ∧ mismatchedConfig.outputBinPt = 6 ∧
    mismatchedConfig.latency = 0 := by decide

theorem independent_flags_witness :
    mismatchedConfig.useHDL = true ∧ mismatchedConfig.useEmbedded = true := by decide

theorem zero_width_rejected :
    resolve { defaultRaw with dataWidth := 0 } = none := by
  apply (resolve_none_iff _).mpr
  decide

theorem negative_width_rejected :
    resolve { defaultRaw with coeffWidth := -1 } = none := by
  apply (resolve_none_iff _).mpr
  decide

theorem negative_binary_point_rejected :
    resolve { defaultRaw with bitWidthIn := 0 } = none := by
  apply (resolve_none_iff _).mpr
  decide

theorem excessive_binary_point_rejected :
    resolve { defaultRaw with coeffBitWidth := 10 } = none := by
  apply (resolve_none_iff _).mpr
  decide

theorem negative_latency_rejected :
    resolve { defaultRaw with latency := -1 } = none := by
  apply (resolve_none_iff _).mpr
  decide

end CasperLean.LastTapReal
