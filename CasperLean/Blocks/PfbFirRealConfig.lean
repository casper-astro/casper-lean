import CasperLean.Blocks.PfbFirConfig

/-!
# Resolved configuration of the real PFB FIR parent

Resolved signed configuration and source-level legality partition of `pfb_fir_real`
at `xzackli/mlib_devel@6989d899ee09873333fdad1b6c182869bcfa027f`.
The signed adapter below classifies the represented circuit domain (`1 ≤ taps`,
including both `T = 1` singleton and `T ≥ 2` multi-tap topologies). It is not a
claim about the order of MATLAB exceptions. Physical input word widths are
independent of `bitWidthIn`: the real tap's Reinterpret changes binary-point
metadata and signedness without slicing data. `growth` is the resolved callback
result, kept separate from ROM words and exact ideal coefficients. Typed MATLAB
mask, `n_pol_blocks` recovery (`CASPER-108`), cache, validation, and callback
semantics are modeled separately in `Casper.PfbFirReal.Mask`.
-/
namespace Casper.PfbFirReal

abbrev Quantization := Casper.PfbFir.Quantization
abbrev MultValue := Casper.PfbFir.MultValue
abbrev MultImplementation := Casper.PfbFir.MultImplementation
abbrev MultSelection := Casper.PfbFir.MultSelection
abbrev parseQuantization := Casper.PfbFir.parseQuantization
abbrev quantizationName := Casper.PfbFir.quantizationName
abbrev normalizeMultipliers := Casper.PfbFir.normalizeMultipliers
abbrev selectMultipliers := Casper.PfbFir.selectMultipliers
abbrev multiplierArrayShape := Casper.PfbFir.multiplierArrayShape

/-- Exact MATLAB `flintmax = 2^53` used by `validate_delay_bram` (`CASPER-336`)
and `adder_tree_init`. -/
def flintmax : Int := 2 ^ 53

structure RawConfig where
  pfbSize : Int
  nInputs : Int
  taps : Int
  nPolBlocks : Int
  bitWidthIn : Int
  bitWidthOut : Int
  coeffBitWidth : Int
  addLatency : Int
  multLatency : Int
  bramLatency : Int
  fanLatency : Option Int
  convLatency : Int
  makeBiplex : String
  coeffsShare : String
  coeffDistMem : String
  windowType : String
  fwidth : String
  quantization : String
  multSpec : List MultValue
  adderFolding : String
  adderImp : String
  coeffsFold : String
  deriving DecidableEq, Repr

def maskDefaults : RawConfig where
  pfbSize := 5
  nInputs := 1
  taps := 2
  nPolBlocks := 1
  bitWidthIn := 8
  bitWidthOut := 18
  coeffBitWidth := 18
  addLatency := 1
  multLatency := 2
  bramLatency := 2
  fanLatency := some 1
  convLatency := 1
  makeBiplex := "off"
  coeffsShare := "off"
  coeffDistMem := "off"
  windowType := "hamming"
  fwidth := "1"
  quantization := "Round  (unbiased: Even Values)"
  multSpec := [.finite 2 1]
  adderFolding := "on"
  adderImp := "Fabric"
  coeffsFold := "off"

/-- Fixed `pfb_fir_real_init.m` lines 55–64 now include `'fan_latency', 1`
(and `'block_version', 3`) (`CASPER-366`). -/
def fallbackDefaults : RawConfig :=
  { maskDefaults with
    bitWidthOut := 0
    fanLatency := some 1
    quantization := "Round  (unbiased: +/- Inf)"
    multSpec := [.finite 2 1, .finite 2 1] }

def rawPhases (r : RawConfig) : Nat := 2 ^ (r.pfbSize - r.nInputs).toNat
def rawSpacing (r : RawConfig) : Nat := rawPhases r * r.nPolBlocks.toNat
def rawProductBP (r : RawConfig) : Int := r.bitWidthIn + r.coeffBitWidth - 2
def rawAdderBits (r : RawConfig) (growth : Nat) : Int :=
  (growth : Int) + 1 + rawProductBP r
def rawOutputBits (r : RawConfig) (growth : Nat) : Int :=
  if r.bitWidthOut = 0 then rawAdderBits r growth else r.bitWidthOut

/-- Fixed parent branch (`pfb_fir_real_init.m:184-187`, `CASPER-065`):
`if BitWidthOut - 1 >= adder_bin_pt_out + bit_growth, conv_quant = 'Truncate'; end`.
Equivalently `rawAdderBits r growth ≤ rawOutputBits r growth` (`outputShift ≤ 0`),
on which branch even an unknown raw rounding string is overwritten by `'Truncate'`. -/
def roundingRepresented (r : RawConfig) (growth : Nat) : Prop :=
  rawAdderBits r growth ≤ rawOutputBits r growth ∨
    (parseQuantization r.quantization).isSome = true

/-- Represented typed domain of connected `pfb_fir_real` circuits at `6989d899e`:
- `1 ≤ r.taps`: covers both connected 1-tap singleton (`CASPER-220`) and
  multi-tap (`T ≥ 2`) chains (`T = 0` is the separate empty cleanup branch);
- `0 < r.nPolBlocks`: positive serial polarization count, recovered from the
  mask when omitted from `varargin` (`CASPER-108`);
- for `2 ≤ r.taps`: `validate_delay_bram` (`CASPER-336`) requires `0 < r.bramLatency`,
  `r.pfbSize - r.nInputs ≤ 53`, `(rawSpacing r : Int) ≤ flintmax`, and
  `r.bramLatency + 1 < (rawSpacing r : Int)`;
- normalized `multSpec` passes `multiplier_specification` (`CASPER-339`). -/
def RawConfig.Legal (r : RawConfig) (growth : Nat) : Prop :=
  0 ≤ r.nInputs ∧ r.nInputs ≤ r.pfbSize ∧ 1 ≤ r.taps ∧
  0 < r.coeffBitWidth ∧ 0 ≤ r.bitWidthOut ∧ 0 < r.nPolBlocks ∧
  0 ≤ r.addLatency ∧ 0 ≤ r.multLatency ∧ 0 ≤ r.bramLatency ∧
  0 ≤ r.convLatency ∧
  (∃ fan, r.fanLatency = some fan ∧ 0 ≤ fan) ∧
  (2 ≤ r.taps →
    0 < r.bramLatency ∧
    r.pfbSize - r.nInputs ≤ 53 ∧
    (rawSpacing r : Int) ≤ flintmax ∧
    r.bramLatency + 1 < (rawSpacing r : Int)) ∧
  0 < rawAdderBits r growth ∧ 0 < rawOutputBits r growth ∧
  roundingRepresented r growth ∧
  (selectMultipliers (normalizeMultipliers r.taps.toNat r.multSpec)).isOk = true

instance (r : RawConfig) (growth : Nat) : Decidable (r.Legal growth) := by
  unfold RawConfig.Legal roundingRepresented
  letI : Decidable (∃ fan, r.fanLatency = some fan ∧ 0 ≤ fan) := by
    cases h : r.fanLatency with
    | none => exact isFalse (by simp)
    | some fan =>
      by_cases hf : 0 ≤ fan
      · exact isTrue ⟨fan, rfl, hf⟩
      · exact isFalse (by simp [hf])
  infer_instance

structure Config where
  raw : RawConfig
  growth : Nat
  legal : raw.Legal growth

def resolve (r : RawConfig) (growth : Nat) : Option Config :=
  if h : r.Legal growth then some ⟨r, growth, h⟩ else none

theorem resolve_isSome_iff (r : RawConfig) (growth : Nat) :
    (resolve r growth).isSome = true ↔ r.Legal growth := by
  by_cases h : r.Legal growth <;> simp [resolve, h]

theorem resolve_none_iff (r : RawConfig) (growth : Nat) :
    resolve r growth = none ↔ ¬ r.Legal growth := by
  by_cases h : r.Legal growth <;> simp [resolve, h]

theorem resolve_config (c : Config) : resolve c.raw c.growth = some c := by
  cases c with | mk r growth h => simp [resolve, h]

theorem configuration_coverage (r : RawConfig) (growth : Nat) :
    (r.Legal growth ∧ ∃ c, resolve r growth = some c) ∨
      (¬ r.Legal growth ∧ resolve r growth = none) := by
  by_cases h : r.Legal growth
  · exact Or.inl ⟨h, ⟨⟨r, growth, h⟩, by simp [resolve, h]⟩⟩
  · exact Or.inr ⟨h, by simp [resolve, h]⟩

namespace Config

def lanes (c : Config) : Nat := 2 ^ c.raw.nInputs.toNat
def phases (c : Config) : Nat := rawPhases c.raw
def spacing (c : Config) : Nat := rawSpacing c.raw
def samples (c : Config) : Nat := 2 ^ c.raw.pfbSize.toNat
def taps (c : Config) : Nat := c.raw.taps.toNat
def coeffBits (c : Config) : Nat := c.raw.coeffBitWidth.toNat
def inputBP (c : Config) : Int := c.raw.bitWidthIn - 1
def coefficientBP (c : Config) : Int := c.raw.coeffBitWidth - 1
def productBP (c : Config) : Int := rawProductBP c.raw
def adderBits (c : Config) : Nat := (rawAdderBits c.raw c.growth).toNat
def outputBits (c : Config) : Nat := (rawOutputBits c.raw c.growth).toNat
def outputBP (c : Config) : Int := (c.outputBits : Int) - 1
def outputShift (c : Config) : Int := (c.adderBits : Int) - (c.outputBits : Int)
def add (c : Config) : Nat := c.raw.addLatency.toNat
def mult (c : Config) : Nat := c.raw.multLatency.toNat
def bram (c : Config) : Nat := c.raw.bramLatency.toNat
def fan (c : Config) : Nat := (c.raw.fanLatency.getD 0).toNat
def conv (c : Config) : Nat := c.raw.convLatency.toNat
def front (c : Config) : Nat := c.bram + c.fan + 1
def pols (c : Config) : Nat := if c.raw.makeBiplex = "on" then 2 else 1
def sharing (c : Config) : Bool := c.raw.makeBiplex == "on" && c.raw.coeffsShare == "on"
def shared (c : Config) : Bool := c.sharing
def depth (c : Config) : Nat := CasperLean.LastTap.Tree.ceilDepth c.taps
def tail (c : Config) : Nat := c.depth * c.add + c.conv
def arithmeticLatency (c : Config) : Nat := c.mult + c.tail
def latency (c : Config) : Nat := c.front + (c.taps - 1) * c.spacing + c.mult + c.tail

/-- Fixed parent rounding selection (`pfb_fir_real_init.m:184-187`, `CASPER-065`):
forces `.truncate` iff `c.outputShift ≤ 0` (i.e. `BitWidthOut - 1 >= adder_bin_pt_out + bit_growth`,
when no fractional bits are discarded). -/
def quantization (c : Config) : Quantization :=
  if c.outputShift ≤ 0 then .truncate
  else (parseQuantization c.raw.quantization).getD .truncate

theorem taps_pos (c : Config) : 1 ≤ c.taps := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  simp only [taps]
  omega

theorem coeff_positive (c : Config) : 0 < c.coeffBits := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  simp only [coeffBits]
  omega

theorem adder_positive (c : Config) : 0 < c.adderBits := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  simp only [adderBits]
  omega

theorem output_positive (c : Config) : 0 < c.outputBits := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  simp only [outputBits]
  omega

theorem coeffBits_int (c : Config) : (c.coeffBits : Int) = c.raw.coeffBitWidth := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  simp only [coeffBits]
  omega

theorem adderBits_int (c : Config) :
    (c.adderBits : Int) = (c.growth : Int) + 1 + c.productBP := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  simp only [adderBits, productBP]
  have hr : 0 < rawAdderBits c.raw c.growth := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold rawAdderBits at hr ⊢
  omega

theorem outputBits_int (c : Config) :
    (c.outputBits : Int) = rawOutputBits c.raw c.growth := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  simp only [outputBits]
  omega

theorem output_shift_metadata (c : Config) :
    c.outputShift = c.productBP + (c.growth : Int) - c.outputBP := by
  unfold outputShift outputBP
  rw [adderBits_int]
  omega

theorem quantization_matlab_iff (c : Config) :
    c.outputShift ≤ 0 ↔ c.productBP + (c.growth : Int) ≤ (c.outputBits : Int) - 1 := by
  rw [output_shift_metadata]
  unfold outputBP
  omega

theorem memory_domain (c : Config) (hmulti : 2 ≤ c.taps) : c.bram + 1 < c.spacing := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  have ht : 2 ≤ c.raw.taps := by simp only [taps] at hmulti; omega
  have hbram := h.2.2.2.2.2.2.2.2.2.2.2.1 ht
  simp only [bram, spacing]
  omega

theorem bram_pos (c : Config) (hmulti : 2 ≤ c.taps) : 0 < c.bram := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  have ht : 2 ≤ c.raw.taps := by simp only [taps] at hmulti; omega
  have hbram := h.2.2.2.2.2.2.2.2.2.2.2.1 ht
  simp only [bram]
  omega

theorem spacing_bounded (c : Config) (hmulti : 2 ≤ c.taps) : c.spacing ≤ 2 ^ 53 := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  have ht : 2 ≤ c.raw.taps := by simp only [taps] at hmulti; omega
  have hbram := h.2.2.2.2.2.2.2.2.2.2.2.1 ht
  have hsp : (c.spacing : Int) ≤ flintmax := hbram.2.2.1
  simp only [flintmax] at hsp
  omega

theorem phases_positive (c : Config) : 0 < c.phases := Nat.two_pow_pos _
theorem lanes_positive (c : Config) : 0 < c.lanes := Nat.two_pow_pos _

theorem serial_blocks_positive (c : Config) : 0 < c.raw.nPolBlocks.toNat := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  omega

theorem spacing_eq (c : Config) : c.spacing = c.phases * c.raw.nPolBlocks.toNat := rfl

theorem spacing_positive (c : Config) : 0 < c.spacing :=
  Nat.mul_pos c.phases_positive c.serial_blocks_positive

theorem spacing_at_least_two (c : Config) (hmulti : 2 ≤ c.taps) : 2 ≤ c.spacing := by
  have h := c.memory_domain hmulti
  omega

theorem samples_partition (c : Config) : c.samples = c.phases * c.lanes := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  have e : c.raw.pfbSize.toNat =
      (c.raw.pfbSize - c.raw.nInputs).toNat + c.raw.nInputs.toNat := by omega
  simp only [samples, phases, rawPhases, lanes, e, Nat.pow_add]

theorem pols_cases (c : Config) : c.pols = 1 ∨ c.pols = 2 := by
  unfold pols
  split <;> simp

theorem pols_positive (c : Config) : 0 < c.pols := by
  have h := c.pols_cases
  omega

theorem automatic_output_width (c : Config) (h : c.raw.bitWidthOut = 0) :
    c.outputBits = c.adderBits := by
  simp [outputBits, adderBits, rawOutputBits, h]

theorem forced_truncation (c : Config) (h : c.outputShift ≤ 0) :
    c.quantization = .truncate := by
  simp [quantization, h]

theorem selected_rounding (c : Config) (h : 0 < c.outputShift) :
    parseQuantization c.raw.quantization = some c.quantization := by
  have hl := c.legal
  simp only [RawConfig.Legal] at hl
  have hr : roundingRepresented c.raw c.growth := hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ha := c.adderBits_int
  have ho := c.outputBits_int
  have hshift : (c.adderBits : Int) - (c.outputBits : Int) > 0 := h
  have hn : ¬ rawAdderBits c.raw c.growth ≤ rawOutputBits c.raw c.growth := by
    unfold rawAdderBits
    unfold productBP at ha
    omega
  have hp : (parseQuantization c.raw.quantization).isSome = true := by
    simpa [roundingRepresented, hn] using hr
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hp
  simp [quantization, show ¬ c.outputShift ≤ 0 by omega, hq]

theorem quantization_preserves_rounding (c : Config) (h : 0 < c.outputShift)
    (q : Quantization) (hq : parseQuantization c.raw.quantization = some q) :
    c.quantization = q := by
  have hs := c.selected_rounding h
  rw [hq] at hs
  exact (Option.some.inj hs).symm

theorem automatic_width_forces_truncation (c : Config) (h : c.raw.bitWidthOut = 0) :
    c.quantization = .truncate := by
  apply c.forced_truncation
  simp [outputShift, c.automatic_output_width h]

theorem multipliers_valid (c : Config) :
    ∃ ys, selectMultipliers (normalizeMultipliers c.taps c.raw.multSpec) = .ok ys ∧
      ys.length = c.taps := by
  have h := c.legal
  simp only [RawConfig.Legal] at h
  have hok := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  cases hm : selectMultipliers (normalizeMultipliers c.taps c.raw.multSpec) with
  | invalidStage e =>
    unfold Config.taps at hm
    rw [hm] at hok
    cases hok
  | ok ys =>
    exact ⟨ys, rfl, (Casper.PfbFir.selectMultipliers_length _ _ hm).trans
      (Casper.PfbFir.normalizeMultipliers_length _ _)⟩

end Config

def usesSharedDelay (c : Config) (polarization : Nat) : Bool :=
  c.sharing && polarization == 1

def coefficientOwner (c : Config) (polarization : Nat) : Nat :=
  if usesSharedDelay c polarization then 0 else polarization

def multiplierHints (c : Config) : List MultImplementation :=
  match selectMultipliers (normalizeMultipliers c.taps c.raw.multSpec) with
  | .ok ys => ys
  | .invalidStage _ => []

theorem multiplier_hints_length (c : Config) : (multiplierHints c).length = c.taps := by
  obtain ⟨ys, hok, hlen⟩ := c.multipliers_valid
  simp [multiplierHints, hok, hlen]

/-- Re-exported positive `CASPER-338` shape contract (`repmat(temp, 1, desired_size)`). -/
theorem multiplier_shape_row (taps : Nat) :
    multiplierArrayShape taps = [1, taps] ∧
    (2 ≤ taps → taps < taps * taps) :=
  Casper.PfbFir.multiplier_shape_row taps

/-- Re-exported positive `CASPER-339` selector validation contracts. -/
theorem selectMultipliers_rejects_invalid_stages :
    selectMultipliers [.finite 0 1, .finite 3 1, .finite 1 1] = .invalidStage 2 ∧
    selectMultipliers [.finite 1 2, .nan, .finite 1 1] = .invalidStage 1 ∧
    selectMultipliers [.finite 0 1, .nan, .finite 1 1] = .invalidStage 2 ∧
    selectMultipliers [.finite 0 1, .finite 1 1, .positiveInfinity] = .invalidStage 3 ∧
    selectMultipliers [.negativeInfinity, .finite 0 1] = .invalidStage 1 ∧
    selectMultipliers [.finite (-1) 1, .finite 2 1] = .invalidStage 1 ∧
    selectMultipliers [.finite 0 1, .finite 1 1, .finite 2 1] =
      .ok [.core, .embedded, .hdl] :=
  Casper.PfbFir.selectMultipliers_rejects_invalid_stages

theorem ignored_trailing_multiplier :
    selectMultipliers (normalizeMultipliers 2 [.finite 0 1, .finite 1 1, .finite 99 1]) =
      .ok [.core, .embedded] ∧
    selectMultipliers (normalizeMultipliers 3 [.finite 0 1, .finite 1 1]) =
      .ok [.core, .embedded, .hdl] ∧
    selectMultipliers (normalizeMultipliers 2 []) = .ok [.hdl, .hdl] :=
  Casper.PfbFir.ignored_trailing_multiplier

def defaultConfig : Config := ⟨maskDefaults, 1, by decide⟩
def fallbackConfig : Config := ⟨fallbackDefaults, 1, by decide⟩

theorem mask_defaults_resolve : resolve maskDefaults 1 = some defaultConfig :=
  resolve_config defaultConfig

theorem fallback_fan_default : fallbackDefaults.fanLatency = some 1 := rfl

theorem fallback_defaults_resolve : resolve fallbackDefaults 1 = some fallbackConfig :=
  resolve_config fallbackConfig

theorem missing_fan_outside_domain (r : RawConfig) (growth : Nat)
    (h : r.fanLatency = none) : resolve r growth = none := by
  apply (resolve_none_iff r growth).2
  simp [RawConfig.Legal, h]

theorem zero_tap_outside_domain (r : RawConfig) (growth : Nat) (h : r.taps ≤ 0) :
    resolve r growth = none := by
  apply (resolve_none_iff r growth).2
  intro hl
  simp only [RawConfig.Legal] at hl
  omega

theorem one_tap_singleton_topology :
    (List.range 1).map (Casper.PfbFir.tapKind 1) = [.singleton] ∧
    Casper.PfbFir.hasPublicOutput 1 = true ∧
    ({ maskDefaults with taps := 1 }).Legal 1 ∧
    (resolve { maskDefaults with taps := 1 } 1).isSome = true := by decide

theorem negative_output_outside_domain (r : RawConfig) (growth : Nat)
    (h : r.bitWidthOut < 0) : resolve r growth = none := by
  apply (resolve_none_iff r growth).2
  intro hl
  simp only [RawConfig.Legal] at hl
  omega

theorem zero_serial_blocks_outside_domain (r : RawConfig) (growth : Nat)
    (h : r.nPolBlocks ≤ 0) : resolve r growth = none := by
  apply (resolve_none_iff r growth).2
  intro hl
  simp only [RawConfig.Legal] at hl
  omega

theorem zero_bram_latency_rejected_multi_tap (r : RawConfig) (growth : Nat)
    (ht : 2 ≤ r.taps) (hr : r.bramLatency ≤ 0) : resolve r growth = none := by
  apply (resolve_none_iff r growth).2
  intro hl
  have hbram := hl.2.2.2.2.2.2.2.2.2.2.2.1 ht
  omega

theorem flintmax_spacing_rejected_multi_tap (r : RawConfig) (growth : Nat)
    (ht : 2 ≤ r.taps) (hsp : flintmax < (rawSpacing r : Int)) : resolve r growth = none := by
  apply (resolve_none_iff r growth).2
  intro hl
  have hbram := hl.2.2.2.2.2.2.2.2.2.2.2.1 ht
  omega

theorem invalid_multiplier_rejected (r : RawConfig) (growth : Nat) (stage : Nat)
    (h : selectMultipliers (normalizeMultipliers r.taps.toNat r.multSpec) = .invalidStage stage) :
    resolve r growth = none := by
  apply (resolve_none_iff r growth).2
  intro hl
  have hok := hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  simp [h, Casper.PfbFir.MultSelection.isOk] at hok

/-- These are adapter classifications, not an asserted MATLAB validation order. -/
theorem invalid_signed_parameters (r : RawConfig) (growth : Nat)
    (h : r.nInputs < 0 ∨ r.pfbSize < r.nInputs ∨ r.coeffBitWidth ≤ 0 ∨
      r.addLatency < 0 ∨ r.multLatency < 0 ∨ r.bramLatency < 0 ∨ r.convLatency < 0) :
    resolve r growth = none := by
  apply (resolve_none_iff r growth).2
  intro hl
  simp only [RawConfig.Legal] at hl
  omega

def automaticWidthWitness : RawConfig := { maskDefaults with bitWidthOut := 0 }
def automaticWidthConfig : Config := ⟨automaticWidthWitness, 1, by decide⟩

theorem automatic_width_productive_domain :
    resolve automaticWidthWitness 1 = some automaticWidthConfig ∧
    automaticWidthConfig.outputBits = 26 ∧ automaticWidthConfig.quantization = .truncate := by
  exact ⟨resolve_config automaticWidthConfig, by decide, by decide⟩

def overwrittenRoundingWitness : RawConfig :=
  { maskDefaults with bitWidthOut := 0, quantization := "overwritten" }

theorem unknown_rounding_overwritten :
    (resolve overwrittenRoundingWitness 1).isSome = true := by decide

def signedMetadataWitness : RawConfig :=
  { maskDefaults with bitWidthIn := -3, coeffBitWidth := 1, bitWidthOut := 1 }

theorem signed_metadata_retained :
    (resolve signedMetadataWitness 4).isSome = true ∧
    rawProductBP signedMetadataWitness = -4 := by decide

def serialPhaseOneWitness : RawConfig :=
  { maskDefaults with pfbSize := 0, nInputs := 0, nPolBlocks := 4 }

/-- A one-entry ROM with serial blocks `n_pol_blocks = 4` (now recovered from the
mask by `CASPER-108`) is retained in the typed model; vendor acceptance of a
zero-width address Counter is a separate boundary. -/
theorem one_phase_serial_domain :
    (resolve serialPhaseOneWitness 1).isSome = true ∧
    rawPhases serialPhaseOneWitness = 1 ∧ rawSpacing serialPhaseOneWitness = 4 := by decide

/-- Positive `CASPER-108` domain witness: distinct positive `n_pol_blocks` values
produce distinct resolved tap spacings `2^(PFBSize - n_inputs) * n_pol_blocks`. -/
theorem serial_polarizations_preserved :
    let r1 := { maskDefaults with nPolBlocks := 1 }
    let r4 := { maskDefaults with nPolBlocks := 4 }
    (resolve r1 1).isSome = true ∧ (resolve r4 1).isSome = true ∧
    rawSpacing r1 = 16 ∧ rawSpacing r4 = 64 := by decide

end Casper.PfbFirReal
