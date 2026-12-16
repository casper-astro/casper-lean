import CasperLean.Blocks.LastTapArithmetic
import CasperLean.Blocks.LastTapTree

/-!
# Resolved configurations of the complex `last_tap` family

The mask has nine public parameters and no initializer fallback defaults.
Physical input widths are separate: the source slices the ends of din, preserves
the coefficient width, and consumes the high fixed-width prefix of the combined
product/taps bus. Negative integers and unknown mode strings are checked before
conversion. `resolve` checks this Lean model's domain, not MATLAB exception order.
-/

namespace CasperLean.LastTap

def parseQuantization : String → Option Quantization
  | "Truncate" => some .truncate
  | "Round  (unbiased: +/- Inf)" => some .nearestAway
  | "Round  (unbiased: Even Values)" => some .convergent
  | _ => none

def quantizationName : Quantization → String
  | .truncate => "Truncate"
  | .nearestAway => "Round  (unbiased: +/- Inf)"
  | .convergent => "Round  (unbiased: Even Values)"

theorem parse_quantizationName (q : Quantization) :
    parseQuantization (quantizationName q) = some q := by cases q <;> rfl

/-- Integer mask values plus actual widths at the three public data ports. -/
structure RawConfig where
  totalTaps : Int
  bitWidthIn : Int
  bitWidthOut : Int
  coeffBitWidth : Int
  addLatency : Int
  multLatency : Int
  quantization : String
  useHDL : Bool
  useEmbedded : Bool
  dinWidth : Int
  coeffWidth : Int
  tapsWidth : Int
  deriving DecidableEq, Repr

/--
The complete represented scalar fixed-point domain. `C ≤ K+1` permits a forced
coefficient binary point equal to its physical width. Slices can overlap at din
and can straddle product/taps boundaries; they must not run outside the bus.
The mandatory taps port can have zero modeled bits (not a port deletion).
-/
def RawConfig.Legal (r : RawConfig) : Prop :=
  0 < r.totalTaps ∧ 0 < r.bitWidthIn ∧ 0 < r.bitWidthOut ∧
  0 < r.coeffBitWidth ∧ 0 ≤ r.addLatency ∧ 0 ≤ r.multLatency ∧
  r.bitWidthIn ≤ r.dinWidth ∧ 0 < r.coeffWidth ∧
  r.coeffBitWidth ≤ r.coeffWidth + 1 ∧ 0 ≤ r.tapsWidth ∧
  2 * r.totalTaps.toNat * (r.bitWidthIn.toNat + r.coeffBitWidth.toNat) ≤
    2 * (r.bitWidthIn.toNat + r.coeffWidth.toNat) + r.tapsWidth.toNat ∧
  (parseQuantization r.quantization).isSome = true

instance (r : RawConfig) : Decidable r.Legal := inferInstanceAs (Decidable
  (0 < r.totalTaps ∧ 0 < r.bitWidthIn ∧ 0 < r.bitWidthOut ∧
  0 < r.coeffBitWidth ∧ 0 ≤ r.addLatency ∧ 0 ≤ r.multLatency ∧
  r.bitWidthIn ≤ r.dinWidth ∧ 0 < r.coeffWidth ∧
  r.coeffBitWidth ≤ r.coeffWidth + 1 ∧ 0 ≤ r.tapsWidth ∧
  2 * r.totalTaps.toNat * (r.bitWidthIn.toNat + r.coeffBitWidth.toNat) ≤
    2 * (r.bitWidthIn.toNat + r.coeffWidth.toNat) + r.tapsWidth.toNat ∧
  (parseQuantization r.quantization).isSome = true))

structure Config where
  raw : RawConfig
  legal : raw.Legal

def resolve (r : RawConfig) : Option Config :=
  if h : r.Legal then some ⟨r, h⟩ else none

theorem resolve_isSome_iff (r : RawConfig) :
    (resolve r).isSome = true ↔ r.Legal := by
  by_cases h : r.Legal <;> simp [resolve, h]

theorem resolve_none_iff (r : RawConfig) : resolve r = none ↔ ¬ r.Legal := by
  by_cases h : r.Legal <;> simp [resolve, h]

theorem resolve_config (c : Config) : resolve c.raw = some c := by
  cases c with | mk r h => simp [resolve, h]

theorem resolve_some_raw {r : RawConfig} {c : Config} (h : resolve r = some c) :
    c.raw = r := by
  by_cases hr : r.Legal
  · simp only [resolve, hr, ↓reduceDIte, Option.some.injEq] at h
    cases h
    rfl
  · simp [resolve, hr] at h

namespace Config

def n (c : Config) : Nat := c.raw.totalTaps.toNat
def i (c : Config) : Nat := c.raw.bitWidthIn.toNat
def o (c : Config) : Nat := c.raw.bitWidthOut.toNat
def coefficientMask (c : Config) : Nat := c.raw.coeffBitWidth.toNat
def a (c : Config) : Nat := c.raw.addLatency.toNat
def m (c : Config) : Nat := c.raw.multLatency.toNat
def dinWidth (c : Config) : Nat := c.raw.dinWidth.toNat
def k (c : Config) : Nat := c.raw.coeffWidth.toNat
def tapsWidth (c : Config) : Nat := c.raw.tapsWidth.toNat
def w (c : Config) : Nat := c.i + c.coefficientMask
def productWidth (c : Config) : Nat := c.i + c.k
def combinedWidth (c : Config) : Nat := c.productWidth + c.productWidth + c.tapsWidth
def depth (c : Config) : Nat := Tree.ceilDepth c.n
def treeLatency (c : Config) : Nat := c.depth * c.a
def tailLatency (c : Config) : Nat := c.treeLatency + c.a
def latency (c : Config) : Nat := c.m + c.tailLatency
def shift (c : Config) : Int := (c.w : Int) + (c.depth : Int) - (c.o : Int)
def quantization (c : Config) : Quantization :=
  (parseQuantization c.raw.quantization).getD .truncate

theorem positive (c : Config) :
    0 < c.n ∧ 0 < c.i ∧ 0 < c.o ∧ 0 < c.coefficientMask ∧ 0 < c.k := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  simp only [n, i, o, coefficientMask, k]
  omega

theorem din_slice_legal (c : Config) : c.i ≤ c.dinWidth := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  simp only [i, dinWidth]
  omega

theorem bus_slices_legal (c : Config) : 2 * c.n * c.w ≤ c.combinedWidth := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  simpa [n, w, i, coefficientMask, combinedWidth, productWidth, k, tapsWidth,
    Nat.two_mul] using h.2.2.2.2.2.2.2.2.2.2.1

theorem quantization_resolved (c : Config) :
    parseQuantization c.raw.quantization = some c.quantization := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  have hs := h.2.2.2.2.2.2.2.2.2.2.2
  cases he : parseQuantization c.raw.quantization with
  | none => simp [he] at hs
  | some q => simp [quantization, he]

theorem tailLatency_eq (c : Config) : c.tailLatency = (c.depth + 1) * c.a := by
  simp [tailLatency, treeLatency, Nat.add_mul]

theorem raw_roundtrip (c : Config) :
    (c.n : Int) = c.raw.totalTaps ∧ (c.i : Int) = c.raw.bitWidthIn ∧
    (c.o : Int) = c.raw.bitWidthOut ∧
    (c.coefficientMask : Int) = c.raw.coeffBitWidth ∧
    (c.a : Int) = c.raw.addLatency ∧ (c.m : Int) = c.raw.multLatency ∧
    (c.dinWidth : Int) = c.raw.dinWidth ∧ (c.k : Int) = c.raw.coeffWidth ∧
    (c.tapsWidth : Int) = c.raw.tapsWidth := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  simp only [n, i, o, coefficientMask, a, m, dinWidth, k, tapsWidth]
  omega

/-- Conventional width agreement is a useful subfamily, not the whole domain. -/
def Aligned (c : Config) : Prop :=
  c.dinWidth = c.i + c.i ∧ c.k = c.coefficientMask ∧
  c.tapsWidth = 2 * c.w * (c.n - 1)

def withImplementation (c : Config) (hdl embedded : Bool) : Config :=
  ⟨{ c.raw with useHDL := hdl, useEmbedded := embedded }, c.legal⟩

theorem implementation_domain (r : RawConfig) (hdl embedded : Bool) :
    ({r with useHDL := hdl, useEmbedded := embedded}).Legal ↔ r.Legal := Iff.rfl

end Config

def defaultRaw : RawConfig :=
  ⟨4, 8, 18, 8, 1, 2, "Truncate", false, true, 16, 8, 96⟩
def defaultConfig : Config := ⟨defaultRaw, by decide⟩

theorem default_resolves : resolve defaultRaw = some defaultConfig := resolve_config defaultConfig

/-- A legal aligned instance for every positive tap count/width and every latency/mode. -/
def standardConfig (np ip cp op a m : Nat) (q : Quantization) (hdl embedded : Bool) : Config :=
  { raw := ⟨(np : Int) + 1, (ip : Int) + 1, (op : Int) + 1, (cp : Int) + 1,
      a, m, quantizationName q, hdl, embedded, 2 * ((ip : Int) + 1),
      (cp : Int) + 1, (2 * (ip + cp + 2) * np : Nat)⟩
    legal := by
      simp only [RawConfig.Legal, parse_quantizationName, Option.isSome_some]
      have hi : ((ip : Int) + 1).toNat = ip + 1 := by omega
      have hc : ((cp : Int) + 1).toNat = cp + 1 := by omega
      have hn : ((np : Int) + 1).toNat = np + 1 := by omega
      simp only [hi, hc, hn, Int.toNat_natCast]
      have he : 2 * (np + 1) * (ip + 1 + (cp + 1)) =
          2 * (ip + 1 + (cp + 1)) + 2 * (ip + cp + 2) * np := by
        simp [Nat.add_mul, Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc,
          Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
      have hp : (0 : Int) ≤ ((2 * (ip + cp + 2) * np : Nat) : Int) :=
        Int.natCast_nonneg _
      exact ⟨by omega, by omega, by omega, by omega,
        Int.natCast_nonneg a, Int.natCast_nonneg m, by omega, by omega,
        by omega, hp, Nat.le_of_eq he, by decide⟩ }

theorem standard_resolves (np ip cp op a m : Nat) (q : Quantization) (h e : Bool) :
    resolve (standardConfig np ip cp op a m q h e).raw =
      some (standardConfig np ip cp op a m q h e) := resolve_config _

theorem negative_latency_rejected :
    resolve { defaultRaw with multLatency := -1 } = none := by decide

theorem zero_taps_rejected : resolve { defaultRaw with totalTaps := 0 } = none := by decide

theorem short_bus_rejected : resolve { defaultRaw with tapsWidth := 1 } = none := by decide

theorem unknown_quantizer_rejected :
    resolve { defaultRaw with quantization := "round" } = none := by decide

/-- Overlapping din slices and surplus/misaligned buses are intentionally retained. -/
def mismatchedRaw : RawConfig :=
  ⟨2, 4, 7, 3, 0, 2, "Round  (unbiased: Even Values)", true, true, 5, 5, 13⟩
def mismatchedConfig : Config := ⟨mismatchedRaw, by decide⟩

theorem mismatched_resolves : resolve mismatchedRaw = some mismatchedConfig := resolve_config mismatchedConfig

end CasperLean.LastTap
