import CasperLean.Blocks.LastTapArithmetic
import CasperLean.Blocks.LastTapTree

/-! Resolved signed configuration and source-level legality partition of `pfb_fir`
at `xzackli/mlib_devel@6989d899ee09873333fdad1b6c182869bcfa027f`.
All raw integers survive until classification. Window evaluation and vendor ROM
conversion remain explicit resolved inputs; typed MATLAB mask, cache, validation,
and callback semantics are modeled separately in `Casper.PfbFir.Mask`. -/
namespace Casper.PfbFir

abbrev Quantization := CasperLean.LastTap.Quantization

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

/-- Exact rational multiplier selector, MATLAB NaN, or signed infinity.
`finite n d` denotes MATLAB's `n/d`: `finite 0 0` is MATLAB NaN (`0/0`), while
`finite n 0` with `n ≠ 0` is signed infinity (`±Inf`). Under fixed
`multiplier_specification.m` (`~ismember(spec_array, [0, 1, 2])`), every value
not numerically equal to `0`, `1`, or `2` is rejected with
`casper:InvalidMultiplierSpecification`. -/
inductive MultValue where
  | finite (numerator : Int) (denominator : Nat)
  | nan
  | positiveInfinity
  | negativeInfinity
  deriving DecidableEq, Repr

inductive MultImplementation where
  | core | embedded | hdl
  deriving DecidableEq, Repr

/-- Fixed source membership test `~ismember(x, [0, 1, 2])`. Fractions, NaN
(including `0/0`), signed infinities (including `±n/0`), and out-of-range
integers are all rejected. -/
def MultValue.invalid : MultValue → Bool
  | .finite n d => decide (d = 0 ∨ (n ≠ 0 ∧ n ≠ (d : Int) ∧ n ≠ 2 * (d : Int)))
  | .nan | .positiveInfinity | .negativeInfinity => true

def MultValue.implementation : MultValue → MultImplementation
  | .finite n d => if d = 0 then .hdl else
      if n = 0 then .core else if n = (d : Int) then .embedded else .hdl
  | _ => .hdl

def normalizeMultipliers (taps : Nat) (xs : List MultValue) : List MultValue :=
  match xs with
  | [x] => List.replicate taps x
  | _ => (xs ++ List.replicate taps (MultValue.finite 2 1)).take taps

/-- First 1-based stage index failing `~ismember(spec_array, [0, 1, 2])`, matching
`invalid_stage = find(~ismember(spec_array, [0, 1, 2]), 1)`. -/
def firstInvalidStageAux (index : Nat) : List MultValue → Option Nat
  | [] => none
  | x :: xs => if x.invalid then some index else firstInvalidStageAux (index + 1) xs

def firstInvalidStage (xs : List MultValue) : Option Nat :=
  firstInvalidStageAux 1 xs

/-- Fixed `multiplier_specification.m` returns a `1 × desired_size` row struct
array (`repmat(temp, 1, desired_size)`), never a `desired_size × desired_size`
square matrix (CASPER-338). -/
def multiplierArrayShape (taps : Nat) : List Nat := [1, taps]

theorem multiplier_shape_row (taps : Nat) :
    multiplierArrayShape taps = [1, taps] ∧
    (2 ≤ taps → taps < taps * taps) := by
  refine ⟨rfl, ?_⟩
  intro h
  have h1 : 1 * taps < taps * taps := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  simpa using h1

/-- Result of fixed `multiplier_specification.m`: either `.invalidStage k`
naming the first offending 1-based stage (`casper:InvalidMultiplierSpecification`,
CASPER-339) or `.ok stages` with the `1 × T` row of implementations. -/
inductive MultSelection where
  | ok (stages : List MultImplementation)
  | invalidStage (stage : Nat)
  deriving DecidableEq, Repr

def MultSelection.isOk : MultSelection → Bool
  | .ok _ => true
  | .invalidStage _ => false

def selectMultipliers (xs : List MultValue) : MultSelection :=
  match firstInvalidStage xs with
  | some stage => .invalidStage stage
  | none => .ok (xs.map MultValue.implementation)

private theorem firstInvalidStageAux_none_iff (index : Nat) (xs : List MultValue) :
    firstInvalidStageAux index xs = none ↔ ∀ x ∈ xs, x.invalid = false := by
  induction xs generalizing index with
  | nil => simp [firstInvalidStageAux]
  | cons x xs ih =>
    simp only [firstInvalidStageAux, List.mem_cons]
    cases hx : x.invalid with
    | true =>
      simp only [↓reduceIte, reduceCtorEq, false_iff]
      intro hall
      have hbad := hall x (Or.inl rfl)
      simp [hx] at hbad
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ih (index + 1)]
      constructor
      · intro h y hy
        rcases hy with rfl | hy
        · exact hx
        · exact h y hy
      · intro h y hy
        exact h y (Or.inr hy)

private theorem firstInvalidStageAux_some_bounds (index stage : Nat) (xs : List MultValue)
    (h : firstInvalidStageAux index xs = some stage) :
    index ≤ stage ∧ stage < index + xs.length := by
  induction xs generalizing index with
  | nil => simp [firstInvalidStageAux] at h
  | cons x xs ih =>
    simp only [firstInvalidStageAux] at h
    cases hx : x.invalid with
    | true =>
      simp only [hx, ↓reduceIte, Option.some.injEq] at h
      subst stage
      simp
    | false =>
      simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
      have hb := ih (index + 1) h
      simp only [List.length_cons]
      omega

theorem firstInvalidStage_none_iff (xs : List MultValue) :
    firstInvalidStage xs = none ↔ ∀ x ∈ xs, x.invalid = false :=
  firstInvalidStageAux_none_iff 1 xs

theorem firstInvalidStage_bounds (xs : List MultValue) (stage : Nat)
    (h : firstInvalidStage xs = some stage) :
    1 ≤ stage ∧ stage ≤ xs.length := by
  have hb := firstInvalidStageAux_some_bounds 1 stage xs h
  omega

theorem selectMultipliers_ok_iff (xs : List MultValue) (ys : List MultImplementation) :
    selectMultipliers xs = .ok ys ↔
      (∀ x ∈ xs, x.invalid = false) ∧ ys = xs.map MultValue.implementation := by
  unfold selectMultipliers
  cases hf : firstInvalidStage xs with
  | none =>
    have hall := (firstInvalidStage_none_iff xs).1 hf
    constructor
    · intro h
      cases h
      exact ⟨hall, rfl⟩
    · rintro ⟨_, rfl⟩
      rfl
  | some stage =>
    constructor
    · intro h; cases h
    · rintro ⟨hall, _⟩
      have hnone := (firstInvalidStage_none_iff xs).2 hall
      rw [hnone] at hf
      cases hf

theorem selectMultipliers_error_iff (xs : List MultValue) (stage : Nat) :
    selectMultipliers xs = .invalidStage stage ↔ firstInvalidStage xs = some stage := by
  unfold selectMultipliers
  cases firstInvalidStage xs <;> simp

theorem selectMultipliers_length (xs : List MultValue) (ys : List MultImplementation)
    (h : selectMultipliers xs = .ok ys) : ys.length = xs.length := by
  have ⟨_, heq⟩ := (selectMultipliers_ok_iff xs ys).1 h
  simp [heq]

theorem normalizeMultipliers_length (taps : Nat) (xs : List MultValue) :
    (normalizeMultipliers taps xs).length = taps := by
  cases xs with
  | nil => simp [normalizeMultipliers]
  | cons x xs =>
    cases xs with
    | nil => simp [normalizeMultipliers]
    | cons y ys =>
      simp only [normalizeMultipliers, List.length_take, List.length_append,
        List.length_cons, List.length_replicate]
      omega

/-- Every valid selector `0`, `1`, `2` (for any positive denominator) is accepted
with its exact implementation; fractions, NaN, `±Inf`, and out-of-range integers
all fail `ismember(spec_array, [0, 1, 2])`. -/
theorem multValue_valid_iff (n : Int) (d : Nat) :
    (MultValue.finite n d).invalid = false ↔
      0 < d ∧ (n = 0 ∨ n = (d : Int) ∨ n = 2 * (d : Int)) := by
  simp only [MultValue.invalid, decide_eq_false_iff_not]
  omega

theorem selectMultipliers_rejects_invalid_stages :
    selectMultipliers [.finite 0 1, .finite 3 1, .finite 1 1] = .invalidStage 2 ∧
    selectMultipliers [.finite 1 2, .nan, .finite 1 1] = .invalidStage 1 ∧
    selectMultipliers [.finite 0 1, .nan, .finite 1 1] = .invalidStage 2 ∧
    selectMultipliers [.finite 0 1, .finite 1 1, .positiveInfinity] = .invalidStage 3 ∧
    selectMultipliers [.negativeInfinity, .finite 0 1] = .invalidStage 1 ∧
    selectMultipliers [.finite (-1) 1, .finite 2 1] = .invalidStage 1 ∧
    selectMultipliers [.finite 0 1, .finite 1 1, .finite 2 1] =
      .ok [.core, .embedded, .hdl] := by decide

/-- MATLAB `n/0`: `0/0` is NaN and `±n/0` is signed infinity; under fixed
`multiplier_specification.m` (`~ismember(spec_array, [0, 1, 2])`), every
zero-denominator value is rejected as invalid regardless of `n`. -/
theorem zero_denominator_matlab (n : Int) :
    (MultValue.finite n 0).invalid = true ∧
    selectMultipliers [.finite n 0] = .invalidStage 1 := by
  simp [MultValue.invalid, selectMultipliers, firstInvalidStage, firstInvalidStageAux]

/-- Truncation to `desired_size` precedes `ismember` validation, so trailing
invalid entries beyond `TotalTaps` remain ignored, while short lists pad with 2. -/
theorem ignored_trailing_multiplier :
    selectMultipliers (normalizeMultipliers 2 [.finite 0 1, .finite 1 1, .finite 99 1]) =
      .ok [.core, .embedded] ∧
    selectMultipliers (normalizeMultipliers 3 [.finite 0 1, .finite 1 1]) =
      .ok [.core, .embedded, .hdl] ∧
    selectMultipliers (normalizeMultipliers 2 []) = .ok [.hdl, .hdl] := by decide

structure RawConfig where
  pfbSize : Int
  nInputs : Int
  taps : Int
  bitWidthIn : Int
  bitWidthOut : Int
  coeffBitWidth : Int
  addLatency : Int
  multLatency : Int
  bramLatency : Int
  fanLatency : Option Int
  makeBiplex : String
  coeffsShare : String
  coeffDistMem : String
  windowType : String
  fwidth : String
  quantization : String
  multSpec : List MultValue
  coeffsFold : String
  deriving DecidableEq, Repr

def maskDefaults : RawConfig :=
  ⟨5, 1, 2, 8, 18, 18, 1, 2, 2, some 1, "off", "on", "off", "hamming", "1",
   "Round  (unbiased: Even Values)", [.finite 2 1], "off"⟩

/-- Fixed `pfb_fir_init.m` lines 52–59 now include `'fan_latency', 1` (and
`'block_version', 4`), and `BitWidthOut = 0` now resolves cleanly (CASPER-281). -/
def fallbackDefaults : RawConfig :=
  { maskDefaults with
    bitWidthOut := 0
    fanLatency := some 1
    coeffsShare := "off"
    quantization := "Round  (unbiased: +/- Inf)"
    multSpec := [.finite 2 1, .finite 2 1] }

/-- Represented typed domain of connected `pfb_fir` circuits at `6989d899e`:
- `1 ≤ r.taps`: includes both connected 1-tap singleton (`CASPER-220`) and
  multi-tap (`T ≥ 2`) chains (`T = 0` is the separate empty cleanup branch);
- `0 ≤ r.bitWidthOut`: includes automatic full-precision width `0` (`CASPER-281`);
- `r.nInputs < r.pfbSize`: positive coefficient-counter width `PFBSize - n_inputs ≥ 1`;
- for `2 ≤ r.taps`: `validate_delay_bram` (`CASPER-336`) requires `0 < r.bramLatency`,
  `r.pfbSize - r.nInputs ≤ 53` (`2^e ≤ flintmax`), and `r.bramLatency + 1 < 2^e`;
- normalized `multSpec` passes `multiplier_specification` (`CASPER-339`). -/
def RawConfig.Legal (r : RawConfig) : Prop :=
  0 ≤ r.nInputs ∧ r.nInputs < r.pfbSize ∧ 1 ≤ r.taps ∧
  0 < r.bitWidthIn ∧ 0 ≤ r.bitWidthOut ∧ 0 < r.coeffBitWidth ∧
  0 ≤ r.addLatency ∧ 0 ≤ r.multLatency ∧ 0 ≤ r.bramLatency ∧
  (∃ f, r.fanLatency = some f ∧ 0 ≤ f) ∧
  (2 ≤ r.taps →
    0 < r.bramLatency ∧ r.pfbSize - r.nInputs ≤ 53 ∧
    r.bramLatency + 1 < ((2 ^ (r.pfbSize - r.nInputs).toNat : Nat) : Int)) ∧
  (parseQuantization r.quantization).isSome = true ∧
  (selectMultipliers (normalizeMultipliers r.taps.toNat r.multSpec)).isOk = true

instance (r : RawConfig) : Decidable r.Legal := by
  unfold RawConfig.Legal
  letI : Decidable (∃ f, r.fanLatency = some f ∧ 0 ≤ f) := by
    cases h : r.fanLatency with
    | none => exact isFalse (by simp)
    | some f =>
      by_cases hf : 0 ≤ f
      · exact isTrue ⟨f, rfl, hf⟩
      · exact isFalse (by simp [hf])
  infer_instance

structure Config where
  raw : RawConfig
  legal : raw.Legal

def resolve (r : RawConfig) : Option Config :=
  if h : r.Legal then some ⟨r, h⟩ else none

theorem resolve_isSome_iff (r : RawConfig) : (resolve r).isSome = true ↔ r.Legal := by
  by_cases h : r.Legal <;> simp [resolve, h]

theorem resolve_none_iff (r : RawConfig) : resolve r = none ↔ ¬ r.Legal := by
  by_cases h : r.Legal <;> simp [resolve, h]

theorem resolve_config (c : Config) : resolve c.raw = some c := by
  cases c with | mk r h => simp [resolve, h]

theorem configuration_coverage (r : RawConfig) :
    (r.Legal ∧ ∃ c, resolve r = some c) ∨ (¬ r.Legal ∧ resolve r = none) := by
  by_cases h : r.Legal
  · exact Or.inl ⟨h, ⟨⟨r,h⟩, by simp [resolve,h]⟩⟩
  · exact Or.inr ⟨h, by simp [resolve,h]⟩

namespace Config

def lanes (c : Config) : Nat := 2 ^ c.raw.nInputs.toNat
def phases (c : Config) : Nat := 2 ^ (c.raw.pfbSize - c.raw.nInputs).toNat
def samples (c : Config) : Nat := 2 ^ c.raw.pfbSize.toNat
def taps (c : Config) : Nat := c.raw.taps.toNat
def inputBits (c : Config) : Nat := c.raw.bitWidthIn.toNat
/-- Raw requested output width (`0` selects automatic full-precision width). -/
def outputBits (c : Config) : Nat := c.raw.bitWidthOut.toNat
def coeffBits (c : Config) : Nat := c.raw.coeffBitWidth.toNat
def add (c : Config) : Nat := c.raw.addLatency.toNat
def mult (c : Config) : Nat := c.raw.multLatency.toNat
def bram (c : Config) : Nat := c.raw.bramLatency.toNat
def fan (c : Config) : Nat := (c.raw.fanLatency.getD 0).toNat
def front (c : Config) : Nat := c.bram + 1 + c.fan
def pols (c : Config) : Nat := if c.raw.makeBiplex = "on" then 2 else 1
def shared (c : Config) : Bool := c.raw.makeBiplex == "on" && c.raw.coeffsShare == "on"
def depth (c : Config) : Nat := CasperLean.LastTap.Tree.ceilDepth c.taps
def tail (c : Config) : Nat := c.depth * c.add + c.add
def arithmeticLatency (c : Config) : Nat := c.mult + c.tail
def latency (c : Config) : Nat := c.front + (c.taps - 1) * c.phases + c.arithmeticLatency
def productBP (c : Config) : Nat := c.inputBits + c.coeffBits - 2
def quantization (c : Config) : Quantization :=
  (parseQuantization c.raw.quantization).getD .truncate

/-- Resolved output width after `if BitWidthOut == 0, BitWidthOut = adder_n_bits_out; end`
(CASPER-281). Always strictly positive. -/
def effectiveOutputBits (c : Config) (growth : Nat) : Nat :=
  if c.raw.bitWidthOut = 0 then growth + 1 + c.productBP else c.raw.bitWidthOut.toNat

theorem positive (c : Config) :
    1 ≤ c.taps ∧ 0 < c.inputBits ∧ 0 < c.coeffBits := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  simp only [taps, inputBits, coeffBits]
  omega

theorem effectiveOutputBits_pos (c : Config) (growth : Nat) :
    0 < c.effectiveOutputBits growth := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  unfold effectiveOutputBits
  split <;> omega

theorem effectiveOutputBits_auto (c : Config) (growth : Nat)
    (h : c.raw.bitWidthOut = 0) :
    c.effectiveOutputBits growth = growth + 1 + c.productBP := by
  simp [effectiveOutputBits, h]

theorem effectiveOutputBits_explicit (c : Config) (growth : Nat)
    (h : 0 < c.raw.bitWidthOut) :
    c.effectiveOutputBits growth = c.outputBits := by
  simp [effectiveOutputBits, outputBits, show c.raw.bitWidthOut ≠ 0 by omega]

theorem phases_positive (c : Config) : 0 < c.phases := Nat.two_pow_pos _
theorem lanes_positive (c : Config) : 0 < c.lanes := Nat.two_pow_pos _
theorem pols_cases (c : Config) : c.pols = 1 ∨ c.pols = 2 := by
  unfold pols
  split <;> simp

theorem phase_at_least_two (c : Config) : 2 ≤ c.phases := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  have hexp : 1 ≤ (c.raw.pfbSize - c.raw.nInputs).toNat := by omega
  have hpow : 2 ^ 1 ≤ 2 ^ (c.raw.pfbSize - c.raw.nInputs).toNat :=
    Nat.pow_le_pow_right (by decide) hexp
  simpa [phases] using hpow

theorem memory_domain (c : Config) (hmulti : 2 ≤ c.taps) : c.bram + 1 < c.phases := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  have ht : 2 ≤ c.raw.taps := by simp only [taps] at hmulti; omega
  have hbram := h.2.2.2.2.2.2.2.2.2.2.1 ht
  simp only [bram, phases]
  omega

theorem bram_pos (c : Config) (hmulti : 2 ≤ c.taps) : 0 < c.bram := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  have ht : 2 ≤ c.raw.taps := by simp only [taps] at hmulti; omega
  have hbram := h.2.2.2.2.2.2.2.2.2.2.1 ht
  simp only [bram]
  omega

theorem phases_bounded (c : Config) (hmulti : 2 ≤ c.taps) : c.phases ≤ 2 ^ 53 := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  have ht : 2 ≤ c.raw.taps := by simp only [taps] at hmulti; omega
  have hbram := h.2.2.2.2.2.2.2.2.2.2.1 ht
  apply Nat.pow_le_pow_right (by decide)
  omega

theorem samples_partition (c : Config) : c.samples = c.phases * c.lanes := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  have e : c.raw.pfbSize.toNat =
      (c.raw.pfbSize - c.raw.nInputs).toNat + c.raw.nInputs.toNat := by omega
  simp only [samples, phases, lanes, e, Nat.pow_add]

theorem multipliers_valid (c : Config) :
    ∃ ys, selectMultipliers (normalizeMultipliers c.taps c.raw.multSpec) = .ok ys ∧
      ys.length = c.taps := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  have hok := h.2.2.2.2.2.2.2.2.2.2.2.2
  cases hm : selectMultipliers (normalizeMultipliers c.taps c.raw.multSpec) with
  | invalidStage e =>
    unfold Config.taps at hm
    rw [hm] at hok
    cases hok
  | ok ys =>
    exact ⟨ys, rfl, (selectMultipliers_length _ _ hm).trans (normalizeMultipliers_length _ _)⟩

end Config

def defaultConfig : Config := ⟨maskDefaults, by decide⟩
def fallbackConfig : Config := ⟨fallbackDefaults, by decide⟩

theorem mask_defaults_resolve : resolve maskDefaults = some defaultConfig :=
  resolve_config defaultConfig

theorem fallback_fan_default : fallbackDefaults.fanLatency = some 1 := rfl

theorem fallback_defaults_resolve : resolve fallbackDefaults = some fallbackConfig :=
  resolve_config fallbackConfig

/-- Fixed output-width propagation (CASPER-281): `pfb_fir_init` resolves `0` to
`adder_n_bits_out`, keeps raw `0` in its own `save_state`, and forwards the
resolved width in both explicit `reuse_block` and `last_tap_args`. -/
def outputWidthFlow (rawWidth : Int) (computedWidth : Nat) : Int × Int :=
  let resolved := if rawWidth = 0 then (computedWidth : Int) else rawWidth
  (resolved, resolved)

theorem auto_output_width_resolved (computedWidth : Nat) :
    outputWidthFlow 0 computedWidth = ((computedWidth : Int), (computedWidth : Int)) := rfl

theorem auto_output_width_in_domain :
    ({ maskDefaults with bitWidthOut := 0 }).Legal ∧
    (resolve { maskDefaults with bitWidthOut := 0 }).isSome = true := by decide

theorem zero_bram_latency_rejected_multi_tap (r : RawConfig)
    (ht : 2 ≤ r.taps) (hr : r.bramLatency ≤ 0) :
    resolve r = none := by
  apply (resolve_none_iff r).2
  intro hl
  have hbram := hl.2.2.2.2.2.2.2.2.2.2.1 ht
  omega

theorem flintmax_exponent_rejected_multi_tap (r : RawConfig)
    (ht : 2 ≤ r.taps) (he : 53 < r.pfbSize - r.nInputs) :
    resolve r = none := by
  apply (resolve_none_iff r).2
  intro hl
  have hbram := hl.2.2.2.2.2.2.2.2.2.2.1 ht
  omega

theorem invalid_multiplier_rejected (r : RawConfig) (stage : Nat)
    (h : selectMultipliers (normalizeMultipliers r.taps.toNat r.multSpec) = .invalidStage stage) :
    resolve r = none := by
  apply (resolve_none_iff r).2
  intro hl
  have hok := hl.2.2.2.2.2.2.2.2.2.2.2.2
  simp [h, MultSelection.isOk] at hok

/-- Fixed tap topology (CASPER-220): `T = 1` builds a connected singleton
datapath (`c_to_ri -> Mult -> Scale -> Convert -> ri_to_c` plus `singleton_sync`),
while `T ≥ 2` builds `first_tap`, `T - 2` intermediate `tap`s, and `last_tap`. -/
inductive TapKind where
  | singleton | first | middle | last
  deriving DecidableEq, Repr

def tapKind (taps index : Nat) : TapKind :=
  if taps = 1 then .singleton
  else if index = 0 then .first
  else if index + 1 = taps then .last
  else .middle

def hasPublicOutput (taps : Nat) : Bool :=
  decide (1 ≤ taps)

theorem one_tap_singleton_topology :
    (List.range 1).map (tapKind 1) = [.singleton] ∧
    hasPublicOutput 1 = true ∧
    ({ maskDefaults with taps := 1 }).Legal := by decide

theorem zero_tap_obstruction : hasPublicOutput 0 = false := by decide
theorem two_tap_topology : (List.range 2).map (tapKind 2) = [.first, .last] := by decide

theorem useful_last_tap (c : Config) (hmulti : 2 ≤ c.taps) :
    tapKind c.taps (c.taps - 1) = .last := by
  simp [tapKind, show c.taps ≠ 1 by omega, show c.taps - 1 ≠ 0 by omega,
    show c.taps - 1 + 1 = c.taps by omega]

theorem singleton_tap_kind (c : Config) (hone : c.taps = 1) :
    tapKind c.taps 0 = .singleton := by
  simp [tapKind, hone]

end Casper.PfbFir
