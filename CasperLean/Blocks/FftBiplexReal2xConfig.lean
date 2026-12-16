import CasperLean.Blocks.BiplexCoreFamilyConfig
import CasperLean.Blocks.BiRealUnscr2xConfig

/-!
The signed, resolved scalar initializer for SID17, fft_biplex_real_2x, at
6989d899ee09873333fdad1b6c182869bcfa027f. Checkbox values are resolved Booleans;
MATLAB expression evaluation and malformed switch text remain external.
Fresh linked children inherit the pinned library defaults. Cached editor
drawings are classified separately and are not silently regenerated.
-/
namespace Casper.FftBiplexReal2x

/-- All 23 public mask arguments, plus the two explicit editor decisions. -/
structure Parameters where
  nInputs : Int := 1
  fftSize : Int := 2
  inputBitWidth : Int := 18
  binPt : Int := 17
  coeffBitWidth : Int := 18
  async : Bool := false
  addLatency : Int := 1
  multLatency : Int := 2
  bramLatency : Int := 2
  convLatency : Int := 1
  quantization : String := "Round  (unbiased: +/- Inf)"
  overflow : String := "Saturate"
  delaysBitLimit : Int := 8
  coeffsBitLimit : Int := 8
  coeffSharing : Bool := true
  coeffDecimation : Bool := true
  maxFanout : Int := 4
  multSpec : List Int := [2]
  bitgrowth : Bool := false
  maxBits : Int := 19
  hardcodeShifts : Bool := false
  shiftSchedule : List Int := [1, 1]
  dsp48Adders : Bool := false
  cached : Bool := false
  maskMatches : Bool := true
  deriving DecidableEq

def initializerDefaults : Parameters := {}
def libraryDefaults : Parameters := { nInputs := 0, binPt := -1 }
def maskDefaults : Parameters := libraryDefaults

def publicMaskParameters : List String :=
  ["n_inputs", "FFTSize", "input_bit_width", "bin_pt", "coeff_bit_width",
   "async", "add_latency", "mult_latency", "bram_latency", "conv_latency",
   "quantization", "overflow", "delays_bit_limit", "coeffs_bit_limit",
   "coeff_sharing", "coeff_decimation", "max_fanout", "mult_spec", "bitgrowth",
   "max_bits", "hardcode_shifts", "shift_schedule", "dsp48_adders"]

def maskQuantizationOptions : List String :=
  ["Truncate", "Round  (unbiased: +/- Inf)", "Round  (unbiased: Even Values)"]

def maskOverflowOptions : List String := ["Wrap", "Saturate", "Error"]

def effectiveBinPt (p : Parameters) : Int :=
  if p.binPt = -1 then p.inputBitWidth - 1 else p.binPt

/-- Candidate selector rows. Only validated rows reach the core. -/
def normalizedMultSpec (p : Parameters) : List Int :=
  Casper.Blocks.BiplexCoreFamily.normalizeMultiplierSpec p.fftSize.toNat p.multSpec

def bramMap (p : Parameters) : Bool := decide (p.coeffsBitLimit < p.fftSize)

def outputWidth (p : Parameters) : Int :=
  if p.bitgrowth then min (p.inputBitWidth + p.fftSize) p.maxBits
  else p.inputBitWidth

/-- Domain on which the fixed first stage takes the full public component width. -/
abbrev StageOneFits (p : Parameters) : Prop :=
  p.bitgrowth = false ∨ p.inputBitWidth ≤ p.maxBits

def switchText (value : Bool) : String := if value then "on" else "off"

/-- Exactly the 23 explicit core arguments override a fresh linked library
instance. Floating controls and interface pipelines retain library defaults. -/
def coreParameters (p : Parameters) : Casper.Blocks.BiplexCoreFamily.Parameters :=
  { Casper.Blocks.BiplexCoreFamily.libraryDefaults with
    nInputs := p.nInputs, fftSize := p.fftSize,
    inputBitWidth := p.inputBitWidth, binPtIn := effectiveBinPt p,
    coeffBitWidth := p.coeffBitWidth, async := p.async,
    addLatency := p.addLatency, multLatency := p.multLatency,
    bramLatency := p.bramLatency, convLatency := p.convLatency,
    quantization := p.quantization, overflow := p.overflow,
    delaysBitLimit := p.delaysBitLimit, coeffsBitLimit := p.coeffsBitLimit,
    coeffSharing := p.coeffSharing, coeffDecimation := p.coeffDecimation,
    maxFanout := p.maxFanout, multSpec := normalizedMultSpec p,
    bitgrowth := p.bitgrowth, maxBits := p.maxBits,
    hardcodeShifts := p.hardcodeShifts, shiftSchedule := p.shiftSchedule,
    dsp48Adders := p.dsp48Adders }

/-- The source does not forward quantization or overflow to the unscrambler.
Its Hilbert child remains the accepted fixed nearest-even/saturate interpretation. -/
def unscrParameters (p : Parameters) : Casper.BiRealUnscr2x.Parameters :=
  { Casper.BiRealUnscr2x.maskDefaults with
    nInputs := p.nInputs, fftSize := p.fftSize,
    nBits := outputWidth p, binaryPoint := effectiveBinPt p,
    async := switchText p.async, addLatency := p.addLatency,
    convLatency := p.convLatency, bramLatency := p.bramLatency,
    bramMap := switchText (bramMap p), dsp48Adders := switchText p.dsp48Adders }

def firstInvalid (p : Parameters) : Option Nat :=
  Casper.Blocks.BiplexCoreFamily.multiplierStopIndex (normalizedMultSpec p)

def totalBits (p : Parameters) : Int := p.nInputs * (2 * outputWidth p)

/-- These guards describe the successful source prefix before child resolution.
They contain no claims about circuit execution or desired outputs. -/
structure DrawingGuards (p : Parameters) : Prop where
  notCached : p.cached = false
  maskMatches : p.maskMatches = true
  fftPositive : 0 < p.fftSize
  lanesPositive : 0 < p.nInputs
  outputPositive : 0 < outputWidth p
  multiplierValid : firstInvalid p = none
  offsetsExact : totalBits p ≤ 9007199254740992

structure Config where
  source : Parameters
  drawing : DrawingGuards source
  core : Casper.Blocks.BiplexCoreFamily.Config
  unscr : Casper.BiRealUnscr2x.Config
  coreResolved : Casper.Blocks.BiplexCoreFamily.resolve (coreParameters source) = .ready core
  unscrResolved : Casper.BiRealUnscr2x.resolve (unscrParameters source) = .circuit unscr

inductive ExpandError
  | outputWidth | totalWidth
  deriving DecidableEq

def expandErrorText : ExpandError → String
  | .outputWidth => "outputWidth must be a positive integer"
  | .totalWidth => "Total bus width exceeds the exact integer range for Slice offsets"

inductive Resolution
  | unchanged
  | maskError
  | empty
  | multiplierDimensionBoundary (size : Int)
  | invalidMultiplier (stage : Nat)
  | busCreateCountError
  | busExpandError (reason : ExpandError)
  | coreResult (result : Casper.Blocks.BiplexCoreFamily.Resolution)
  | unscrResult (result : Casper.BiRealUnscr2x.Resolution)
  | ready (config : Config)

def resolveChildren (p : Parameters) (g : DrawingGuards p) : Resolution :=
  match hc : Casper.Blocks.BiplexCoreFamily.resolve (coreParameters p) with
  | .ready core =>
      match hu : Casper.BiRealUnscr2x.resolve (unscrParameters p) with
      | .circuit unscr =>
          .ready
            { source := p
              drawing := g
              core := core
              unscr := unscr
              coreResolved := hc
              unscrResolved := hu }
      | other => .unscrResult other
  | other => .coreResult other

/-- Source order: cached return, mask check, successful empty cleanup, then the
multiplier helper and both output bus expansions, before core/unscrambler.
Negative FFT size is an explicit helper-dimension correspondence boundary;
it is not assigned an invented MATLAB diagnostic. -/
def resolve (p : Parameters) : Resolution :=
  if hc : p.cached = true then .unchanged
  else if hm : p.maskMatches = false then .maskError
  else if he : p.fftSize = 0 ∨ p.nInputs = 0 then .empty
  else if hf : p.fftSize < 0 then .multiplierDimensionBoundary p.fftSize
  else if hi : firstInvalid p ≠ none then .invalidMultiplier ((firstInvalid p).getD 0 + 1)
  else if hn : p.nInputs ≤ 0 then .busCreateCountError
  else if hw : outputWidth p ≤ 0 then .busExpandError .outputWidth
  else if hb : 9007199254740992 < totalBits p then .busExpandError .totalWidth
  else resolveChildren p
    { notCached := by cases h : p.cached <;> simp_all
      maskMatches := by cases h : p.maskMatches <;> simp_all
      fftPositive := by omega
      lanesPositive := by omega
      outputPositive := by omega
      multiplierValid := by simpa using hi
      offsetsExact := by omega }

theorem public_mask_inventory_complete : publicMaskParameters.length = 23 := by decide

theorem initializer_library_default_differences :
    initializerDefaults.nInputs = 1 ∧ libraryDefaults.nInputs = 0 ∧
    initializerDefaults.binPt = 17 ∧ libraryDefaults.binPt = -1 ∧
    initializerDefaults.fftSize = 2 ∧ libraryDefaults.fftSize = 2 ∧
    initializerDefaults.multSpec = [2] ∧ libraryDefaults.multSpec = [2] ∧
    initializerDefaults.bitgrowth = false ∧ libraryDefaults.bitgrowth = false := by decide

theorem core_inherited_defaults (p : Parameters) :
    (coreParameters p).floating = false ∧
    (coreParameters p).floatSelection = 2 ∧
    (coreParameters p).expWidth = 8 ∧ (coreParameters p).fracWidth = 24 ∧
    (coreParameters p).addPipeLatency = 0 ∧
    (coreParameters p).multPipeLatency = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem core_parameter_forwarding (p : Parameters) :
    (coreParameters p).nInputs = p.nInputs ∧
    (coreParameters p).fftSize = p.fftSize ∧
    (coreParameters p).inputBitWidth = p.inputBitWidth ∧
    (coreParameters p).binPtIn = effectiveBinPt p ∧
    (coreParameters p).coeffBitWidth = p.coeffBitWidth ∧
    (coreParameters p).async = p.async ∧
    (coreParameters p).addLatency = p.addLatency ∧
    (coreParameters p).multLatency = p.multLatency ∧
    (coreParameters p).bramLatency = p.bramLatency ∧
    (coreParameters p).convLatency = p.convLatency ∧
    (coreParameters p).quantization = p.quantization ∧
    (coreParameters p).overflow = p.overflow := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem core_planner_forwarding (p : Parameters) :
    (coreParameters p).delaysBitLimit = p.delaysBitLimit ∧
    (coreParameters p).coeffsBitLimit = p.coeffsBitLimit ∧
    (coreParameters p).coeffSharing = p.coeffSharing ∧
    (coreParameters p).coeffDecimation = p.coeffDecimation ∧
    (coreParameters p).maxFanout = p.maxFanout ∧
    (coreParameters p).multSpec = normalizedMultSpec p ∧
    (coreParameters p).bitgrowth = p.bitgrowth ∧
    (coreParameters p).maxBits = p.maxBits ∧
    (coreParameters p).hardcodeShifts = p.hardcodeShifts ∧
    (coreParameters p).shiftSchedule = p.shiftSchedule ∧
    (coreParameters p).dsp48Adders = p.dsp48Adders := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem unscr_parameter_forwarding (p : Parameters) :
    (unscrParameters p).nInputs = p.nInputs ∧
    (unscrParameters p).fftSize = p.fftSize ∧
    (unscrParameters p).nBits = outputWidth p ∧
    (unscrParameters p).binaryPoint = effectiveBinPt p ∧
    (unscrParameters p).async = switchText p.async ∧
    (unscrParameters p).addLatency = p.addLatency ∧
    (unscrParameters p).convLatency = p.convLatency ∧
    (unscrParameters p).bramLatency = p.bramLatency ∧
    (unscrParameters p).bramMap = switchText (bramMap p) ∧
    (unscrParameters p).dsp48Adders = switchText p.dsp48Adders ∧
    (unscrParameters p).regRetiming = "on" ∧
    (unscrParameters p).cached = false ∧ (unscrParameters p).maskMatches = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem quantization_overflow_only_core (p : Parameters) (quant over : String) :
    unscrParameters { p with quantization := quant, overflow := over } =
      unscrParameters p := rfl

theorem source_binary_point_repair (p : Parameters) :
    effectiveBinPt { p with binPt := -1 } = p.inputBitWidth - 1 := by
  simp [effectiveBinPt]

theorem output_width_partition (p : Parameters) :
    outputWidth p = if p.bitgrowth then min (p.inputBitWidth + p.fftSize) p.maxBits
      else p.inputBitWidth := rfl

theorem normalized_multiplier_length (p : Parameters) :
    (normalizedMultSpec p).length = p.fftSize.toNat :=
  Casper.Blocks.BiplexCoreFamily.normalizeMultiplierSpec_length _ _

theorem candidate_rows_before_validation :
    normalizedMultSpec { fftSize := 2, multSpec := [1, 7, 0] } = [1, 7] := by decide

theorem bram_map_threshold (p : Parameters) :
    bramMap p = true ↔ p.coeffsBitLimit < p.fftSize := by simp [bramMap]

theorem configuration_partition (p : Parameters) :
    resolve p = .unchanged ∨ resolve p = .maskError ∨ resolve p = .empty ∨
    (∃ size, resolve p = .multiplierDimensionBoundary size) ∨
    (∃ stage, resolve p = .invalidMultiplier stage) ∨
    resolve p = .busCreateCountError ∨ (∃ reason, resolve p = .busExpandError reason) ∨
    (∃ result, resolve p = .coreResult result) ∨
    (∃ result, resolve p = .unscrResult result) ∨
    (∃ c, resolve p = .ready c) := by
  cases h : resolve p <;> simp

theorem illegal_code_before_drawing (p : Parameters) (hc : p.cached = false)
    (hm : p.maskMatches = true) (hs : 0 < p.fftSize) (hn : p.nInputs ≠ 0)
    (i : Nat) (hi : firstInvalid p = some i) :
    resolve p = .invalidMultiplier (i+1) := by
  simp [resolve, hc, hm, Int.ne_of_gt hs, hn, Int.not_lt.mpr (Int.le_of_lt hs), hi]

theorem multiplier_and_expander_boundaries :
    resolve { nInputs := -1, multSpec := [0,3] } = .invalidMultiplier 2 ∧
    resolve { multSpec := [1,1,7], inputBitWidth := 0 } = .busExpandError .outputWidth ∧
    resolve { nInputs := 2, inputBitWidth := 2251799813685249 } =
      .busExpandError .totalWidth := by
  exact ⟨rfl,rfl,rfl⟩

theorem cached_priority (p : Parameters) (h : p.cached = true) :
    resolve p = .unchanged := by simp [resolve, h]

theorem mask_priority (p : Parameters) (hc : p.cached = false)
    (hm : p.maskMatches = false) : resolve p = .maskError := by
  simp [resolve, hc, hm]

theorem empty_priority (p : Parameters) (hc : p.cached = false)
    (hm : p.maskMatches = true) (he : p.fftSize = 0 ∨ p.nInputs = 0) :
    resolve p = .empty := by simp [resolve, hc, hm, he]

theorem library_default_empty : resolve libraryDefaults = .empty := by rfl

theorem negative_fft_before_bus_expansion :
    resolve { fftSize := -1, nInputs := -1, inputBitWidth := -1 } =
      .multiplierDimensionBoundary (-1) := by rfl

theorem empty_before_negative_fft :
    resolve { fftSize := -1, nInputs := 0 } = .empty := by rfl

theorem negative_lanes_before_width :
    resolve { nInputs := -1, inputBitWidth := 0 } = .busCreateCountError := by rfl

theorem output_width_before_core_small_fft :
    resolve { fftSize := 1, inputBitWidth := 0 } = .busExpandError .outputWidth := by rfl

theorem positive_width_one_stage_reaches_core :
    resolve { fftSize := 1 } = .coreResult (.fftTooSmall 1) := by rfl

theorem cache_miss_active (p : Parameters) (miss : p.cached = false) :
    resolve p ≠ .unchanged := by
  unfold resolve
  simp only [miss, Bool.false_eq_true, ↓reduceDIte]
  split <;> try simp
  split <;> try simp
  split <;> try simp
  split <;> try simp
  split <;> try simp
  split <;> try simp
  split <;> try simp
  unfold resolveChildren
  split <;> try simp
  split <;> simp

open Casper.Blocks in
theorem wrapper_cap_refusal (p : Parameters) (g : DrawingGuards p)
    (hs : 2 ≤ p.fftSize) (hg : p.bitgrowth = true) (hw : p.maxBits < p.inputBitWidth) :
    resolve p = .coreResult (.sourceFailure 0 .maxBitsBelowInput) := by
  have hn := g.lanesPositive
  have head : resolve p = resolveChildren p g := by
    have nonempty : ¬ (p.fftSize = 0 ∨ p.nInputs = 0) := by omega
    have size : ¬ p.fftSize < 0 := by omega
    simp [resolve, g.notCached, g.maskMatches, nonempty, size, Int.not_le.mpr hn,
      Int.not_le.mpr g.outputPositive, g.multiplierValid, Int.not_lt.mpr g.offsetsExact]
  have fail : BiplexCoreFamily.resolve (coreParameters p) =
      .sourceFailure 0 .maxBitsBelowInput :=
    BiplexCoreFamily.fixed_cap_rejected _ (by change ¬ (p.nInputs = 0 ∨ p.fftSize = 0); omega)
      hs rfl hg hw
  rw [head]
  unfold resolveChildren
  split <;> simp_all

theorem one_stage_core_error (p : Parameters) (g : DrawingGuards p) (one : p.fftSize = 1) :
    resolve p = .coreResult (.fftTooSmall 1) := by
  have lanes := g.lanesPositive
  have nonzero : p.nInputs ≠ 0 := by omega
  have width := g.outputPositive
  have core : Casper.Blocks.BiplexCoreFamily.resolve (coreParameters p) = .fftTooSmall 1 := by
    simp [Casper.Blocks.BiplexCoreFamily.resolve, coreParameters, one, nonzero]
  have prefixEq : resolve p = resolveChildren p g := by
    have nonempty : ¬ (p.fftSize = 0 ∨ p.nInputs = 0) := by omega
    have size : ¬ p.fftSize < 0 := by omega
    simp [resolve, g.notCached, g.maskMatches, nonempty, size, Int.not_le.mpr lanes,
      Int.not_le.mpr width, g.multiplierValid, Int.not_lt.mpr g.offsetsExact]
  rw [prefixEq]
  unfold resolveChildren
  split <;> simp_all

theorem capped_nonpositive_width_is_rejected :
    resolve { bitgrowth := true, maxBits := 0 } = .busExpandError .outputWidth := by rfl

theorem resolveChildren_source (p : Parameters) (g : DrawingGuards p)
    (c : Config) (h : resolveChildren p g = .ready c) : c.source = p := by
  unfold resolveChildren at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  rfl

theorem resolve_source (p : Parameters) (c : Config) (h : resolve p = .ready c) :
    c.source = p := by
  unfold resolve at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  exact resolveChildren_source p _ c h

theorem ready_of_children (p : Parameters) (g : DrawingGuards p)
    (core : Casper.Blocks.BiplexCoreFamily.Config) (unscr : Casper.BiRealUnscr2x.Config)
    (hc : Casper.Blocks.BiplexCoreFamily.resolve (coreParameters p) = .ready core)
    (hu : Casper.BiRealUnscr2x.resolve (unscrParameters p) = .circuit unscr) :
    ∃ c, resolve p = .ready c ∧ c.source = p ∧ c.core = core ∧ c.unscr = unscr := by
  have hf : ¬ p.fftSize < 0 := by have := g.fftPositive; omega
  have hn : ¬ p.nInputs ≤ 0 := by have := g.lanesPositive; omega
  have hw : ¬ outputWidth p ≤ 0 := by have := g.outputPositive; omega
  have he : ¬ (p.fftSize = 0 ∨ p.nInputs = 0) := by
    have := g.fftPositive
    have := g.lanesPositive
    omega
  refine ⟨
    { source := p
      drawing := g
      core := core
      unscr := unscr
      coreResolved := hc
      unscrResolved := hu }, ?_, rfl, rfl, rfl⟩
  simp [resolve, g.notCached, g.maskMatches, he, hf, hn, hw, g.multiplierValid, Int.not_lt.mpr g.offsetsExact]
  unfold resolveChildren
  split <;> try simp_all
  rename_i actualCore hcore
  have coreEq : actualCore = core :=
    Casper.Blocks.BiplexCoreFamily.Resolution.ready.inj (hcore.symm.trans hc)
  subst actualCore
  split <;> try simp_all
  rename_i actualUnscr hunscr
  have unscrEq : actualUnscr = unscr :=
    Casper.BiRealUnscr2x.Resolution.circuit.inj (hunscr.symm.trans hu)
  subst actualUnscr
  rfl

theorem Config.core_source (c : Config) :
    c.core.source = coreParameters c.source :=
  Casper.Blocks.BiplexCoreFamily.resolve_source _ _ c.coreResolved

theorem stage_one_width_preserved (p : Parameters) (fits : StageOneFits p) :
    Casper.Blocks.BiplexCoreFamily.stageWidth (coreParameters p) 0 = p.inputBitWidth := by
  rcases fits with off | cap
  · simp [Casper.Blocks.BiplexCoreFamily.stageWidth, coreParameters,
    show Casper.Blocks.BiplexCoreFamily.libraryDefaults.floating = false from rfl, off]
  · simp [Casper.Blocks.BiplexCoreFamily.stageWidth, coreParameters,
    show Casper.Blocks.BiplexCoreFamily.libraryDefaults.floating = false from rfl, Int.min_eq_right cap]

theorem capped_stage_one_width (p : Parameters) (capped : ¬ StageOneFits p) :
    Casper.Blocks.BiplexCoreFamily.stageWidth (coreParameters p) 0 = p.maxBits ∧
    p.maxBits < p.inputBitWidth := by
  have cap : p.maxBits < p.inputBitWidth := by
    apply Int.lt_of_not_ge
    exact fun h => capped (Or.inr h)
  have growth : p.bitgrowth = true := by
    cases h : p.bitgrowth
    · exact False.elim (capped (Or.inl h))
    · rfl
  exact ⟨by simp [Casper.Blocks.BiplexCoreFamily.stageWidth, coreParameters,
    show Casper.Blocks.BiplexCoreFamily.libraryDefaults.floating = false from rfl, growth,
    Int.min_eq_left (Int.le_of_lt cap)], cap⟩

theorem Config.stage_one_fits (c : Config) : StageOneFits c.source := by
  apply Decidable.byContradiction
  intro h
  obtain ⟨width, narrow⟩ := capped_stage_one_width _ h
  have hw := c.core.first_width
  rw [c.core_source, width] at hw
  change c.source.maxBits = c.source.inputBitWidth at hw
  omega

theorem no_ready_narrow_cap (p : Parameters) (h : ¬ StageOneFits p) (c : Config) :
    resolve p ≠ .ready c := by
  intro ready
  apply h
  rw [← resolve_source p c ready]
  exact c.stage_one_fits

theorem Config.unscr_fields (c : Config) :
    Casper.BiRealUnscr2x.CircuitFields (unscrParameters c.source) c.unscr :=
  (Casper.BiRealUnscr2x.successful_conditions _ _ c.unscrResolved).2

theorem Config.unscr_lanes (c : Config) :
    c.unscr.lanes = c.source.nInputs.toNat := c.unscr_fields.lanes

theorem Config.unscr_width (c : Config) :
    c.unscr.width = (outputWidth c.source).toNat := c.unscr_fields.width

theorem Config.unscr_binary_point (c : Config) :
    c.unscr.binaryPoint = effectiveBinPt c.source := c.unscr_fields.binaryPoint

theorem Config.unscr_async (c : Config) :
    c.unscr.async = c.source.async := by
  have h := c.unscr_fields.async
  cases ha : c.source.async <;> simpa [unscrParameters, switchText, ha] using h

theorem Config.core_async (c : Config) :
    c.core.source.async = c.source.async := by rw [c.core_source]; rfl

theorem Config.core_lanes (c : Config) :
    c.core.source.nInputs = c.source.nInputs := by rw [c.core_source]; rfl

theorem Config.core_fft_size (c : Config) :
    c.core.source.fftSize = c.source.fftSize := by rw [c.core_source]; rfl

theorem Config.stage_count (c : Config) :
    c.core.stages.length = c.source.fftSize.toNat := by
  rw [c.core.stage_count, c.core_fft_size]

theorem Config.fft_at_least_two (c : Config) : 2 ≤ c.source.fftSize := by
  rw [← c.core_fft_size]
  exact c.core.sizeLowerBound

theorem Config.lanes_positive (c : Config) : 0 < c.unscr.lanes := by
  rw [c.unscr_lanes]
  have h := c.drawing.lanesPositive
  omega

theorem Config.width_positive (c : Config) : 0 < c.unscr.width := by
  rw [c.unscr_width]
  have h := c.drawing.outputPositive
  omega

theorem planned_index {p : Casper.Blocks.BiplexCoreFamily.Parameters} {indices children}
    (h : Casper.Blocks.BiplexCoreFamily.Planned p indices children) :
    ∀ index ∈ indices, ∃ child ∈ children, Casper.Blocks.BiplexCoreFamily.ReadyAt p index child := by
  induction h with
  | nil => intro index hi; simp at hi
  | cons hfirst hrest ih =>
      intro index hi
      simp only [List.mem_cons] at hi
      rcases hi with rfl | hi
      · exact ⟨_, by simp, hfirst⟩
      · obtain ⟨child, hc, hr⟩ := ih index hi
        exact ⟨child, by simp [hc], hr⟩

/-- Input width positivity is derived from the actual first accepted stage,
rather than asserted as an extra parent validation or behavioral premise. -/
theorem Config.input_width_positive (c : Config) : 0 < c.source.inputBitWidth := by
  have hz : 0 ∈ List.range c.core.source.fftSize.toNat := by
    simp only [List.mem_range]
    have h := c.core.sizeLowerBound
    omega
  obtain ⟨stage, _, hr⟩ := planned_index c.core.planning 0 hz
  have hp := stage.positiveWidth
  have mapping := hr.source_mapping.2.2.2.2.1
  obtain ⟨_,_,_,_,ready⟩ := hr
  have fixed : stage.source.floating = false := by
    rw [Casper.Blocks.FftStageNFamily.resolve_source _ _ ready, c.core_source]
    rfl
  rw [Casper.Blocks.FftStageNFamily.effectiveWidth, if_neg (by simp [fixed]),
    mapping, c.core_source,
    stage_one_width_preserved c.source c.stage_one_fits] at hp
  exact hp

theorem Config.input_width_nat_positive (c : Config) :
    0 < c.source.inputBitWidth.toNat := by
  have h := c.input_width_positive
  omega

theorem Config.resolved_integer_fields (c : Config) :
    (c.unscr.lanes : Int) = c.source.nInputs ∧
    (c.unscr.width : Int) = outputWidth c.source ∧
    c.unscr.binaryPoint = effectiveBinPt c.source := by
  have h := Casper.BiRealUnscr2x.exact_integer_fields _ _ c.unscrResolved
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.2.2⟩

/-- Satisfiability of representable positive parent dimensions before arithmetic children.
All actual child outcomes still remain visible in resolve. -/
def positiveParameters (stages lanes width : Nat) (async : Bool) : Parameters :=
  { nInputs := (lanes + 1 : Nat), fftSize := (stages + 2 : Nat),
    inputBitWidth := (width + 1 : Nat), binPt := 0, coeffBitWidth := 3,
    async := async, delaysBitLimit := (stages + 2 : Nat),
    quantization := "Truncate", overflow := "Wrap" }

theorem positive_prefix (stages lanes width : Nat) (async : Bool)
    (h : totalBits (positiveParameters stages lanes width async) ≤ 9007199254740992) :
    DrawingGuards (positiveParameters stages lanes width async) := by
  refine ⟨rfl,rfl,?_,?_,?_,?_,h⟩
  · simp [positiveParameters] <;> omega
  · simp [positiveParameters]
  · simp [positiveParameters, outputWidth]
  · apply (Casper.Blocks.BiplexCoreFamily.multiplier_validation_iff _).mpr
    intro x hx
    simp [normalizedMultSpec, positiveParameters,
      Casper.Blocks.BiplexCoreFamily.normalizeMultiplierSpec] at hx
    exact Or.inr (Or.inr hx.2)

theorem positive_unscrambler_resolves (stages lanes width : Nat) (async : Bool) :
    ∃ u, Casper.BiRealUnscr2x.resolve (unscrParameters (positiveParameters stages lanes width async)) =
      .circuit u := by
  let p := unscrParameters (positiveParameters stages lanes width async)
  have g : Casper.BiRealUnscr2x.CircuitGuards p := by
    constructor
    · rfl
    · rfl
    · simp [p, unscrParameters, positiveParameters] <;> omega
    · simp [p, unscrParameters, positiveParameters] <;> omega
    · simp [p, unscrParameters, positiveParameters] <;> omega
    · simp [p, unscrParameters, positiveParameters, outputWidth] <;> omega
    · simp [p, unscrParameters, positiveParameters, outputWidth, effectiveBinPt] <;> omega
    · simp [p, unscrParameters, positiveParameters]
    · simp [p, unscrParameters, positiveParameters]
    · simp [p, unscrParameters, positiveParameters]
    · change ¬ (switchText async ≠ "on" ∧ switchText async ≠ "off")
      cases async <;> decide
    · change ¬ (switchText (bramMap (positiveParameters stages lanes width async)) ≠ "on" ∧
        switchText (bramMap (positiveParameters stages lanes width async)) ≠ "off")
      cases bramMap (positiveParameters stages lanes width async) <;> decide
  exact ⟨_, Casper.BiRealUnscr2x.resolved_of_guards p g (by change (2 : Int) ≤ Casper.ReorderFamily.maxDelay; decide)⟩

/-- Small source-faithful configuration classes exercise both useful FFT sizes,
growth choices, static/dynamic shifts, shift bits, and synchronous/async modes. -/
def smallParameters (three growth hardcode shift async : Bool) : Parameters :=
  { nInputs := 1, fftSize := if three then 3 else 2,
    inputBitWidth := 3, binPt := 0, coeffBitWidth := 3, async := async,
    bramLatency := 1, quantization := "Truncate", overflow := "Wrap",
    bitgrowth := growth, maxBits := 40, hardcodeShifts := hardcode,
    shiftSchedule := List.replicate (if three then 3 else 2) (if shift then 1 else 0) }

def resolvedConfig (p : Parameters) : Option Config :=
  match resolve p with
  | .ready c => some c
  | _ => none

theorem resolvedConfig_exists (p : Parameters)
    (h : (resolvedConfig p).isSome = true) : ∃ c, resolve p = .ready c := by
  unfold resolvedConfig at h
  cases hr : resolve p <;> simp_all

theorem small_configuration_classes_resolve (three growth hardcode shift async : Bool) :
    ∃ c, resolve (smallParameters three growth hardcode shift async) = .ready c := by
  apply resolvedConfig_exists
  cases three <;> cases growth <;> cases hardcode <;> cases shift <;> cases async <;>
    decide +kernel

theorem initializer_defaults_resolve : ∃ c, resolve initializerDefaults = .ready c := by
  apply resolvedConfig_exists
  decide +kernel

def usefulConfig : Config :=
  (resolvedConfig (smallParameters false true false false true)).get (by decide)

theorem useful_config_is_resolved :
    resolve (smallParameters false true false false true) = .ready usefulConfig := by rfl

theorem useful_config_geometry :
    usefulConfig.source.nInputs = 1 ∧ usefulConfig.source.fftSize = 2 ∧
    usefulConfig.source.inputBitWidth = 3 ∧ usefulConfig.unscr.width = 5 ∧
    usefulConfig.unscr.lanes = 1 ∧ usefulConfig.unscr.async = true := by
  decide +kernel


/-- Compact typed node identities. Indices are zero based; actual port numbers
are one based. No large enumeration printer is generated. -/
inductive Node
  | sync | shift
  | realInput (index : Nat)
  | pack (index : Nat)
  | evenBus | oddBus | core | unscr | evenSplit | oddSplit
  | syncOut
  | polOutput (index : Nat)
  | overflow | enable | dvalid
  deriving DecidableEq

def outputPolBase (index : Nat) : Nat := 4 * (index / 2) + index % 2

def nodeName : Node → String
  | .sync => "sync"
  | .shift => "shift"
  | .realInput index => "pol" ++ toString index ++ "_in"
  | .pack index => "ri_to_c" ++ toString index
  | .evenBus => "even_bussify"
  | .oddBus => "odd_bussify"
  | .core => "biplex_core"
  | .unscr => "bi_real_unscr_2x"
  | .evenSplit => "even_pol_debus"
  | .oddSplit => "odd_pol_debus"
  | .syncOut => "sync_out"
  | .polOutput index =>
      "pol" ++ toString (outputPolBase index) ++
        toString (outputPolBase index + 2) ++ "_out"
  | .overflow => "of"
  | .enable => "en"
  | .dvalid => "dvalid"

structure Port where
  node : Node
  number : Nat
  deriving DecidableEq

structure Wire where
  source : Port
  target : Port
  deriving DecidableEq

def busForPair (index : Nat) : Node :=
  if index % 2 = 0 then .evenBus else .oddBus

def splitForPair (index : Nat) : Node :=
  if index % 2 = 0 then .evenSplit else .oddSplit

/-- The four wires added by each odd iteration of the source input loop. -/
def pairWires (index : Nat) : List Wire :=
  [⟨⟨.realInput (2*index), 1⟩, ⟨.pack index, 1⟩⟩,
   ⟨⟨.realInput (2*index+1), 1⟩, ⟨.pack index, 2⟩⟩,
   ⟨⟨.pack index, 1⟩, ⟨busForPair index, index/2+1⟩⟩,
   ⟨⟨splitForPair index, index/2+1⟩, ⟨.polOutput index, 1⟩⟩]

def commonWires : List Wire :=
  [⟨⟨.sync, 1⟩, ⟨.core, 1⟩⟩,
   ⟨⟨.shift, 1⟩, ⟨.core, 2⟩⟩,
   ⟨⟨.evenBus, 1⟩, ⟨.core, 3⟩⟩,
   ⟨⟨.oddBus, 1⟩, ⟨.core, 4⟩⟩,
   ⟨⟨.unscr, 2⟩, ⟨.evenSplit, 1⟩⟩,
   ⟨⟨.unscr, 3⟩, ⟨.oddSplit, 1⟩⟩,
   ⟨⟨.unscr, 1⟩, ⟨.syncOut, 1⟩⟩,
   ⟨⟨.core, 1⟩, ⟨.unscr, 1⟩⟩,
   ⟨⟨.core, 2⟩, ⟨.unscr, 2⟩⟩,
   ⟨⟨.core, 3⟩, ⟨.unscr, 3⟩⟩,
   ⟨⟨.core, 4⟩, ⟨.overflow, 1⟩⟩]

def asyncWires : List Wire :=
  [⟨⟨.enable, 1⟩, ⟨.core, 5⟩⟩,
   ⟨⟨.core, 5⟩, ⟨.unscr, 4⟩⟩,
   ⟨⟨.unscr, 4⟩, ⟨.dvalid, 1⟩⟩]

/-- Proposed drawing inventory. Only successful child resolution realizes the
complete graph. The list order is independent of MATLAB mutation order. -/
def sourceNodes (p : Parameters) : List Node :=
  if p.fftSize = 0 ∨ p.nInputs = 0 then []
  else [.sync, .shift] ++
    (List.range (4*p.nInputs.toNat)).map Node.realInput ++
    (List.range (2*p.nInputs.toNat)).map Node.pack ++
    [.evenBus, .oddBus, .core, .unscr, .evenSplit, .oddSplit, .syncOut] ++
    (List.range (2*p.nInputs.toNat)).map Node.polOutput ++
    [.overflow] ++ if p.async then [.enable, .dvalid] else []

def sourceWires (p : Parameters) : List Wire :=
  if p.fftSize = 0 ∨ p.nInputs = 0 then []
  else (List.range (2*p.nInputs.toNat)).flatMap pairWires ++
    commonWires ++ if p.async then asyncWires else []

def inputPorts (p : Parameters) : List (Node × Nat) :=
  if p.fftSize = 0 ∨ p.nInputs = 0 then []
  else [(.sync, 1), (.shift, 2)] ++
    (List.range (4*p.nInputs.toNat)).map (fun i => (.realInput i, 3+i)) ++
    if p.async then [(.enable, 3+4*p.nInputs.toNat)] else []

def outputPorts (p : Parameters) : List (Node × Nat) :=
  if p.fftSize = 0 ∨ p.nInputs = 0 then []
  else [(.syncOut, 1)] ++
    (List.range (2*p.nInputs.toNat)).map (fun i => (.polOutput i, 2+i)) ++
    [(.overflow, 2+2*p.nInputs.toNat)] ++
    if p.async then [(.dvalid, 3+2*p.nInputs.toNat)] else []

theorem Config.nonempty_source (c : Config) :
    ¬ (c.source.fftSize = 0 ∨ c.source.nInputs = 0) := by
  have hfft := c.drawing.fftPositive
  have hlanes := c.drawing.lanesPositive
  omega

theorem empty_has_no_interface_or_graph (p : Parameters)
    (h : p.fftSize = 0 ∨ p.nInputs = 0) :
    inputPorts p = [] ∧ outputPorts p = [] ∧
    sourceNodes p = [] ∧ sourceWires p = [] := by
  simp [inputPorts, outputPorts, sourceNodes, sourceWires, h]

theorem public_port_counts (p : Parameters)
    (h : ¬ (p.fftSize = 0 ∨ p.nInputs = 0)) :
    (inputPorts p).length = 4*p.nInputs.toNat + 2 + (if p.async then 1 else 0) ∧
    (outputPorts p).length = 2*p.nInputs.toNat + 2 + (if p.async then 1 else 0) := by
  cases ha : p.async <;>
    simp [inputPorts, outputPorts, h, ha] <;> omega

theorem source_node_count (p : Parameters)
    (h : ¬ (p.fftSize = 0 ∨ p.nInputs = 0)) :
    (sourceNodes p).length = 8*p.nInputs.toNat + 10 + (if p.async then 2 else 0) := by
  cases ha : p.async <;> simp [sourceNodes, h, ha] <;> omega

theorem pair_wire_count (index : Nat) : (pairWires index).length = 4 := rfl

theorem pair_list_wire_count (indices : List Nat) :
    (indices.flatMap pairWires).length = 4*indices.length := by
  induction indices with
  | nil => rfl
  | cons index rest ih =>
      simp only [List.flatMap_cons, List.length_append, pair_wire_count,
        ih, List.length_cons]
      omega

theorem source_wire_count (p : Parameters)
    (h : ¬ (p.fftSize = 0 ∨ p.nInputs = 0)) :
    (sourceWires p).length = 8*p.nInputs.toNat + 11 + (if p.async then 3 else 0) := by
  simp only [sourceWires, if_neg h, List.length_append, pair_list_wire_count, List.length_range]
  cases ha : p.async <;> simp [ha, commonWires, asyncWires] <;> omega

theorem pair_wires_even (lane : Nat) :
    pairWires (2*lane) =
      [⟨⟨.realInput (4*lane), 1⟩, ⟨.pack (2*lane), 1⟩⟩,
       ⟨⟨.realInput (4*lane+1), 1⟩, ⟨.pack (2*lane), 2⟩⟩,
       ⟨⟨.pack (2*lane), 1⟩, ⟨.evenBus, lane+1⟩⟩,
       ⟨⟨.evenSplit, lane+1⟩, ⟨.polOutput (2*lane), 1⟩⟩] := by
  have hd : 2*lane/2 = lane := by omega
  have hm : 2*lane%2 = 0 := by omega
  have hp : 2*(2*lane) = 4*lane := by omega
  simp [pairWires, busForPair, splitForPair, hd, hm, hp]

theorem pair_wires_odd (lane : Nat) :
    pairWires (2*lane+1) =
      [⟨⟨.realInput (4*lane+2), 1⟩, ⟨.pack (2*lane+1), 1⟩⟩,
       ⟨⟨.realInput (4*lane+3), 1⟩, ⟨.pack (2*lane+1), 2⟩⟩,
       ⟨⟨.pack (2*lane+1), 1⟩, ⟨.oddBus, lane+1⟩⟩,
       ⟨⟨.oddSplit, lane+1⟩, ⟨.polOutput (2*lane+1), 1⟩⟩] := by
  have hd : (2*lane+1)/2 = lane := by omega
  have hm : (2*lane+1)%2 = 1 := by omega
  have hp : 2*(2*lane+1) = 4*lane+2 := by omega
  have hp' : 2*(2*lane+1)+1 = 4*lane+3 := by omega
  simp [pairWires, busForPair, splitForPair, hd, hm, hp, hp', Nat.add_assoc]

theorem output_name_pairing (lane : Nat) :
    nodeName (.polOutput (2*lane)) =
      "pol" ++ toString (4*lane) ++ toString (4*lane+2) ++ "_out" ∧
    nodeName (.polOutput (2*lane+1)) =
      "pol" ++ toString (4*lane+1) ++ toString (4*lane+3) ++ "_out" := by
  have h0 : outputPolBase (2*lane) = 4*lane := by
    unfold outputPolBase
    omega
  have h1 : outputPolBase (2*lane+1) = 4*lane+1 := by
    unfold outputPolBase
    omega
  simp [nodeName, h0, h1, Nat.add_assoc]

theorem pair_wires_in_plan (p : Parameters) (index : Nat)
    (h : ¬ (p.fftSize = 0 ∨ p.nInputs = 0)) (hi : index < 2*p.nInputs.toNat) :
    ∀ w ∈ pairWires index, w ∈ sourceWires p := by
  intro w hw
  simp only [sourceWires, if_neg h, List.mem_append]
  exact Or.inl (Or.inl (List.mem_flatMap.mpr ⟨index, List.mem_range.mpr hi, hw⟩))

theorem core_unscrambler_public_wiring (p : Parameters) (c : Config)
    (resolved : resolve p = .ready c) :
    (⟨⟨.core, 1⟩, ⟨.unscr, 1⟩⟩ : Wire) ∈ sourceWires p ∧
    (⟨⟨.core, 2⟩, ⟨.unscr, 2⟩⟩ : Wire) ∈ sourceWires p ∧
    (⟨⟨.core, 3⟩, ⟨.unscr, 3⟩⟩ : Wire) ∈ sourceWires p ∧
    (⟨⟨.core, 4⟩, ⟨.overflow, 1⟩⟩ : Wire) ∈ sourceWires p ∧
    (⟨⟨.unscr, 1⟩, ⟨.syncOut, 1⟩⟩ : Wire) ∈ sourceWires p := by
  rw [← resolve_source p c resolved]
  simp [sourceWires, c.nonempty_source, commonWires]

theorem asynchronous_valid_wiring (p : Parameters) (c : Config)
    (resolved : resolve p = .ready c) (ha : p.async = true) :
    (⟨⟨.enable, 1⟩, ⟨.core, 5⟩⟩ : Wire) ∈ sourceWires p ∧
    (⟨⟨.core, 5⟩, ⟨.unscr, 4⟩⟩ : Wire) ∈ sourceWires p ∧
    (⟨⟨.unscr, 4⟩, ⟨.dvalid, 1⟩⟩ : Wire) ∈ sourceWires p := by
  have h := c.nonempty_source
  rw [resolve_source p c resolved] at h
  simp [sourceWires, h, ha, asyncWires]

theorem real_input_event_identity (lane other component otherComponent : Nat)
    (hc : component < 4) (ho : otherComponent < 4) :
    Node.realInput (4*lane+component) = Node.realInput (4*other+otherComponent) ↔
      lane = other ∧ component = otherComponent := by
  constructor
  · intro h
    have he := Node.realInput.inj h
    constructor <;> omega
  · rintro ⟨rfl, rfl⟩
    rfl

theorem public_input_port_injective (first second : Nat)
    (h : 3+first = 3+second) : first = second := by omega

theorem public_output_port_injective (first second : Nat)
    (h : 2+first = 2+second) : first = second := by omega

end Casper.FftBiplexReal2x

