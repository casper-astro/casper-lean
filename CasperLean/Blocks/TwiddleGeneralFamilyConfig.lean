import CasperLean.Blocks.CoeffGenFamilyConfig
import CasperLean.Blocks.BusMultFamilyConfig
import CasperLean.Blocks.BusConvertConfiguration

/-!
Source-shaped resolved construction for `casper_library_ffts_twiddle/twiddle_general`.
The selected floating format controls every packed data boundary. Both arithmetic
branches explicitly assign all child mode and pipeline parameters, and a positive
adder-pipeline request adds matched product and misc delays after the multiplier.

The floating singleton `[1]` takes the source's separate bitwise quarter-turn
branch. Its configuration validates its actual slice and delay primitives without
requiring a coefficient generator, multiplier, or converter that it never draws.
Integral mask parameters are represented as signed integers. `AdapterError`
identifies a resolved-domain or primitive boundary, not an invented MATLAB
message. Every successful graph carries its resolved child evidence.
-/

namespace Casper.TwiddleGeneralFamily

structure Parameters where
  nInputs : Int := 1
  fftSize : Int := 2
  coeffs : List Int := [0, 1]
  stepPeriod : Int := 0
  inputBitWidth : Int := 18
  binPtIn : Int := 17
  coeffBitWidth : Int := 18
  addLatency : Int := 1
  multLatency : Int := 2
  convLatency : Int := 1
  bramLatency : Int := 2
  addPipeLatency : Int := 0
  multPipeLatency : Int := 0
  coeffsBitLimit : Int := 9
  coeffSharing : Bool := true
  coeffDecimation : Bool := true
  coeffGeneration : Bool := true
  calBits : Int := 1
  rotationBits : Int := 25
  async : Bool := false
  floating : Bool := false
  floatSelection : Int := 1
  expWidth : Int := 8
  fracWidth : Int := 24
  maxFanout : Int := 4
  useHdl : Bool := false
  useEmbedded : Bool := false
  quantization : String := "Round  (unbiased: +/- Inf)"
  overflow : String := "Wrap"
  deriving DecidableEq, Repr

/-- The direct initializer fallback is the logical value `false`. -/
def initializerDefaults : Parameters := {}

/-- Supported raw scalar forms of the source's evaluated floating control. -/
inductive FloatingControl where
  | logical (value : Bool)
  | numeric (value : Int)
  | text (value : String)
  deriving DecidableEq, Repr

def normalizeFloating : FloatingControl → Bool
  | .logical value => value
  | .numeric value => value == 1
  | .text value => value == "on"

def initializerFloatingFallback : FloatingControl := .logical false

/-- The stored SID 9 subsystem is empty and has distinct converter/core defaults. -/
def libraryDefaults : Parameters :=
  { nInputs := 0, convLatency := 2, useEmbedded := true }

def publicMaskParameters : List String :=
  ["n_inputs", "FFTSize", "Coeffs", "StepPeriod", "coeff_bit_width",
   "input_bit_width", "bin_pt_in", "async", "floating_point", "float_type",
   "exp_width", "frac_width", "add_latency", "mult_latency", "bram_latency",
   "conv_latency", "add_pipe_latency", "mult_pipe_latency", "coeffs_bit_limit",
   "coeff_sharing", "coeff_decimation", "coeff_generation", "cal_bits",
   "n_bits_rotation", "max_fanout", "use_hdl", "use_embedded", "quantization",
   "overflow"]

def parseRounding (s : String) : Option Casper.FeedbackOsc.Rounding :=
  if s = "Truncate" then some .truncate
  else if s = "Round  (unbiased: +/- Inf)" then some .nearestAway
  else if s = "Round  (unbiased: Even Values)" then some .nearestEven
  else none

def roundingCode : Casper.FeedbackOsc.Rounding → Int
  | .truncate => 0
  | .nearestAway => 1
  | .nearestEven => 2

def quantizationCode (s : String) : Option Int :=
  if s = "Truncate" then some 0
  else if s = "Round  (unbiased: +/- Inf)" then some 1
  else if s = "Round  (unbiased: Even Values)" then some 2
  else none

def overflowCode (s : String) : Option Int :=
  if s = "Wrap" then some 0
  else if s = "Saturate" then some 1
  else if s = "Error" ∨ s = "Flag as error" then some 2
  else none

def parseOverflow : String → Option Int := overflowCode

def maskQuantizationOptions : List String :=
  ["Truncate", "Round  (unbiased: +/- Inf)", "Round  (unbiased: Even Values)"]

def maskOverflowOptions : List String := ["Wrap", "Saturate", "Error"]

def selectedExpWidth (p : Parameters) : Int :=
  if p.floatSelection = 2 then p.expWidth else 8

def selectedFracWidth (p : Parameters) : Int :=
  if p.floatSelection = 2 then p.fracWidth else 24

def selectedFloatType (p : Parameters) : Int :=
  if p.floatSelection = 2 then 2 else 1

def multiplierImplementation (p : Parameters) : String :=
  if p.floating then "embedded multiplier core"
  else if p.useHdl then "behavioral HDL"
  else if p.useEmbedded then "embedded multiplier core"
  else "standard core"

def fanLatency (p : Parameters) : Int :=
  if p.floating then (Casper.FeedbackOsc.ceilingLogTwo p.nInputs.toNat : Int) + 1
  else if p.coeffs.length = 1 then 1 else 0

/-- Selected component width, also used by the parent bus splitters. -/
def componentWidth (p : Parameters) : Int :=
  if p.floating then selectedExpWidth p + selectedFracWidth p else p.inputBitWidth

def packedWidth (p : Parameters) : Int := 2 * p.nInputs * componentWidth p

def Parameters.dataWidth (p : Parameters) : Nat := (packedWidth p).toNat

/-- Coefficient misc carries both packed input buses plus the controls. -/
def Parameters.miscWidth (p : Parameters) : Nat :=
  2 * p.dataWidth + 1 + if p.async then 1 else 0

def Parameters.tailWidth (p : Parameters) : Nat :=
  p.dataWidth + 1 + if p.async then 1 else 0

/-- `cmult` instantiates the internal pipeline only for the embedded core. -/
def pipelineMultEnabled (p : Parameters) : Bool :=
  decide (0 < p.multPipeLatency) &&
    (multiplierImplementation p == "embedded multiplier core")

def effectiveMultPipeLatency (p : Parameters) : Int :=
  if pipelineMultEnabled p then p.multPipeLatency else 0

/-- Both post-multiplier pipelines are generated exactly for a positive request. -/
def postPipelineLatency (p : Parameters) : Nat := p.addPipeLatency.toNat

def isQuarterTurn (p : Parameters) : Bool :=
  p.floating && decide (p.coeffs = [1])

/-- Exact delay requested on every path of `draw_float_quarter_turn`. -/
def quarterTurnLatency (p : Parameters) : Int :=
  fanLatency p + p.multLatency + p.addLatency + effectiveMultPipeLatency p +
    max 0 p.addPipeLatency

/-- Exact child mask settings of the general drawing. -/
def coefficientParameters (p : Parameters) (q : Casper.FeedbackOsc.Rounding) :
    Casper.CoeffGenFamily.Parameters :=
  { fftSize := p.fftSize, coeffs := p.coeffs, coeffBitWidth := p.coeffBitWidth,
    stepPeriod := p.stepPeriod, async := p.async, misc := true,
    bramLatency := p.bramLatency, multLatency := p.multLatency,
    addLatency := p.addLatency, convLatency := p.convLatency,
    coeffsBitLimit := p.coeffsBitLimit, coeffSharing := p.coeffSharing,
    coeffDecimation := p.coeffDecimation, coeffGeneration := p.coeffGeneration,
    calBits := p.calBits, floating := p.floating,
    floatSelection := selectedFloatType p,
    expWidth := selectedExpWidth p, fracWidth := selectedFracWidth p,
    rotationBits := p.rotationBits, quantization := q }

/-- Two unsigned fields: packed B, then sync / packed A / optional enable. -/
def preSplit (p : Parameters) : Casper.BusMultFamily.Triplet :=
  { widths := .row [packedWidth p, packedWidth p + 1 + if p.async then 1 else 0],
    points := .row [0, 0], types := .row [0, 0] }

def postSplit (p : Parameters) : Casper.BusMultFamily.Triplet :=
  { widths := .row ([1, packedWidth p] ++ if p.async then [1] else []),
    points := .row ([0, 0] ++ if p.async then [0] else []),
    types := .row ([2, 0] ++ if p.async then [2] else []) }

/-- MSB-first real sign, real payload, imaginary word in every complex lane. -/
def rotationSplit (p : Parameters) : Casper.BusMultFamily.Triplet :=
  { widths := .row ((List.replicate p.nInputs.toNat
        [1, componentWidth p - 1, componentWidth p]).flatten),
    points := .scalar 0, types := .scalar 0 }

/-- Source `reuse_block` assignment, including every previously stale field.
All fields in this resolved child record are passed explicitly by the parent. -/
def redrawMultiplierParameters (previous : Casper.BusMultFamily.Params)
    (p : Parameters) (q : Casper.FeedbackOsc.Rounding) (o : Int) :
    Casper.BusMultFamily.Params :=
  { previous with
    nBitsA := .scalar p.coeffBitWidth, binPtA := .scalar (p.coeffBitWidth - 1),
    typeA := .scalar 1, cmplxA := true,
    nBitsB := .row (List.replicate p.nInputs.toNat (componentWidth p)),
    binPtB := .scalar p.binPtIn, typeB := .scalar 1, cmplxB := true,
    nBitsOut := .scalar (if p.floating then componentWidth p
      else p.inputBitWidth + p.coeffBitWidth + 1),
    binPtOut := .scalar (if p.floating then 0 else p.binPtIn + p.coeffBitWidth - 1),
    typeOut := .scalar (if p.floating then 0 else 1),
    quantization := .scalar (if p.floating then roundingCode q else 0),
    overflow := .scalar (if p.floating then o else 0),
    floatingPoint := p.floating, floatType := selectedFloatType p,
    expWidth := selectedExpWidth p, fracWidth := selectedFracWidth p,
    inputVecA := 1, inputVecB := if p.floating then p.nInputs else 1,
    pipelineCmultEn := pipelineMultEnabled p,
    pipelineLatency := effectiveMultPipeLatency p,
    misc := true, multLatency := p.multLatency, addLatency := p.addLatency,
    convLatency := 0, maxFanout := p.maxFanout, fanLatency := fanLatency p,
    multiplierImplementation := multiplierImplementation p }

def multiplierParameters (p : Parameters) (q : Casper.FeedbackOsc.Rounding) (o : Int) :
    Casper.BusMultFamily.Params :=
  redrawMultiplierParameters Casper.BusMultFamily.maskDefaults p q o

/-- Fixed-only, signed, complex, output growth by one bit; overflow flag disabled. -/
def converterParameters (p : Parameters) (q : Casper.FeedbackOsc.Rounding) (o : Int) :
    Casper.BusConvertFamily.RawConfiguration :=
  { nBitsIn := .row (List.replicate p.nInputs.toNat (p.inputBitWidth + p.coeffBitWidth + 1)),
    binPtIn := .scalar (p.binPtIn + p.coeffBitWidth - 1), typeIn := .scalar 1,
    nBitsOut := .scalar (p.inputBitWidth + 1), binPtOut := .scalar p.binPtIn,
    typeOut := .scalar 1, quantization := .scalar (roundingCode q), overflow := .scalar o,
    latency := p.convLatency, cmplx := "on", misc := "on", of := "off" }

def inputPorts (p : Parameters) : List String :=
  if p.nInputs = 0 ∨ p.fftSize = 0 then []
  else ["ai", "bi", "sync_in"] ++ if p.async then ["en"] else []

def outputPorts (p : Parameters) : List String :=
  if p.nInputs = 0 ∨ p.fftSize = 0 then []
  else ["ao", "bwo", "sync_out"] ++ if p.async then ["dvalid"] else []

def ConverterReady (p : Parameters) (q : Casper.FeedbackOsc.Rounding) (o : Int) :
    Option Casper.BusConvertFamily.Configuration → Prop
  | none => p.floating = true
  | some c => p.floating = false ∧
      (converterParameters p q o).resolve = .ok (.circuit c)

structure Config where
  source : Parameters
  generalRoute : isQuarterTurn source = false
  fftSizeNonzero : source.fftSize ≠ 0
  rounding : Casper.FeedbackOsc.Rounding
  roundingAssigned : parseRounding source.quantization = some rounding
  overflowCode : Int
  overflowAssigned : parseOverflow source.overflow = some overflowCode
  coefficient : Casper.CoeffGenFamily.Config
  coefficientReady : Casper.CoeffGenFamily.resolve (coefficientParameters source rounding) =
    .ready coefficient
  nInputsPositive : 0 < source.nInputs
  preFields : List Casper.BusMultFamily.Field
  preReady : Casper.BusMultFamily.expandFields (preSplit source) "twiddle_pre" = .ok preFields
  multiplier : Casper.BusMultFamily.Resolved
  multiplierReady : Casper.BusMultFamily.resolve (multiplierParameters source rounding overflowCode) =
    .ok (some multiplier)
  converter : Option Casper.BusConvertFamily.Configuration
  converterReady : ConverterReady source rounding overflowCode converter
  postFields : List Casper.BusMultFamily.Field
  postReady : Casper.BusMultFamily.expandFields (postSplit source) "twiddle_post" = .ok postFields
  deriving Repr

structure QuarterTurnConfig where
  source : Parameters
  floating : source.floating = true
  singleton : source.coeffs = [1]
  nInputsPositive : 0 < source.nInputs
  fftSizeNonzero : source.fftSize ≠ 0
  widthGreaterOne : 1 < componentWidth source
  delayNonnegative : 0 ≤ quarterTurnLatency source
  overflowCode : Int
  overflowAssigned : parseOverflow source.overflow = some overflowCode
  splitFields : List Casper.BusMultFamily.Field
  splitReady : Casper.BusMultFamily.expandFields (rotationSplit source) "rotation_split" = .ok splitFields
  deriving Repr

def QuarterTurnConfig.width (c : QuarterTurnConfig) : Nat := (componentWidth c.source).toNat
def QuarterTurnConfig.lanes (c : QuarterTurnConfig) : Nat := c.source.nInputs.toNat
def QuarterTurnConfig.latency (c : QuarterTurnConfig) : Nat := (quarterTurnLatency c.source).toNat

inductive AdapterError where
  | unresolvedCoefficientQuantization (label : String)
  | nonpositiveLaneReplication (count : Int)
  | nonpositiveRotationPayload (componentWidth : Int)
  | negativeQuarterTurnLatency (latency : Int)
  deriving DecidableEq, Repr

inductive Resolution where
  | empty
  | adapterError (reason : AdapterError)
  | overflowError (label : String)
  | coefficientResult (result : Casper.CoeffGenFamily.Resolution)
  | preSplitError (reason : Casper.BusMultFamily.Issue)
  | multiplierError (reason : Casper.BusMultFamily.Issue)
  | multiplierEmpty
  | converterError (reason : Casper.BusConvertFamily.ConfigurationError)
  | converterEmpty
  | postSplitError (reason : Casper.BusMultFamily.Issue)
  | quarterSplitError (reason : Casper.BusMultFamily.Issue)
  | ready (config : Config)
  | quarterTurn (config : QuarterTurnConfig)
  deriving Repr

/-- Final split occurs after the general arithmetic children. -/
def finish (p : Parameters) (hg : isQuarterTurn p = false) (hfft : p.fftSize ≠ 0)
    (q : Casper.FeedbackOsc.Rounding) (hq : parseRounding p.quantization = some q)
    (o : Int) (ho : parseOverflow p.overflow = some o) (cg : Casper.CoeffGenFamily.Config)
    (hcg : Casper.CoeffGenFamily.resolve (coefficientParameters p q) = .ready cg)
    (hn : 0 < p.nInputs) (pre : List Casper.BusMultFamily.Field)
    (hp : Casper.BusMultFamily.expandFields (preSplit p) "twiddle_pre" = .ok pre)
    (bm : Casper.BusMultFamily.Resolved)
    (hm : Casper.BusMultFamily.resolve (multiplierParameters p q o) = .ok (some bm))
    (cv : Option Casper.BusConvertFamily.Configuration) (hc : ConverterReady p q o cv) : Resolution :=
  match hs : Casper.BusMultFamily.expandFields (postSplit p) "twiddle_post" with
  | .error e => .postSplitError e
  | .ok fields => .ready
      { source := p, generalRoute := hg, fftSizeNonzero := hfft,
        rounding := q, roundingAssigned := hq,
        overflowCode := o, overflowAssigned := ho,
        coefficient := cg, coefficientReady := hcg, nInputsPositive := hn,
        preFields := pre, preReady := hp, multiplier := bm, multiplierReady := hm,
        converter := cv, converterReady := hc, postFields := fields, postReady := hs }

/-- The fixed multiplier retains full precision, leaving requested quantization
and overflow to the final converter. -/
theorem fixed_multiplier_ignores_overflow (p : Parameters)
    (q : Casper.FeedbackOsc.Rounding) (a b : Int) (hf : p.floating = false) :
    multiplierParameters p q a = multiplierParameters p q b := by
  simp [multiplierParameters, redrawMultiplierParameters, hf]

def resolveAfterCoefficient (p : Parameters) (hg : isQuarterTurn p = false)
    (hfft : p.fftSize ≠ 0) (q : Casper.FeedbackOsc.Rounding)
    (hq : parseRounding p.quantization = some q) (o : Int)
    (ho : parseOverflow p.overflow = some o) (cg : Casper.CoeffGenFamily.Config)
    (hcg : Casper.CoeffGenFamily.resolve (coefficientParameters p q) = .ready cg) : Resolution :=
  match hp : Casper.BusMultFamily.expandFields (preSplit p) "twiddle_pre" with
  | .error e => .preSplitError e
  | .ok fields =>
      if hn : 0 < p.nInputs then
        match hm : Casper.BusMultFamily.resolve (multiplierParameters p q o) with
        | .error e => .multiplierError e
        | .ok none => .multiplierEmpty
        | .ok (some bm) =>
            if hf : p.floating = true then
              finish p hg hfft q hq o ho cg hcg hn fields hp bm hm none hf
            else
              match hc : (converterParameters p q o).resolve with
              | .error e => .converterError e
              | .ok .empty => .converterEmpty
              | .ok (.circuit cv) =>
                  finish p hg hfft q hq o ho cg hcg hn fields hp bm hm (some cv)
                    ⟨by cases h : p.floating <;> simp_all, hc⟩
      else .adapterError (.nonpositiveLaneReplication p.nInputs)

/-- Singleton timing preflight has no dynamic geometry or arithmetic child.
Its first generated child is the lane splitter; its Delay primitive uses only
the total latency, so unrelated general-path child constraints do not apply. -/
def resolveQuarterTurn (p : Parameters) (hroute : isQuarterTurn p = true)
    (hfft : p.fftSize ≠ 0) (o : Int) (ho : parseOverflow p.overflow = some o) : Resolution :=
  have hr : p.floating = true ∧ p.coeffs = [1] := by simpa [isQuarterTurn] using hroute
  if hn : 0 < p.nInputs then
    if hw : 1 < componentWidth p then
      match hs : Casper.BusMultFamily.expandFields (rotationSplit p) "rotation_split" with
      | .error e => .quarterSplitError e
      | .ok fields =>
          if hd : 0 ≤ quarterTurnLatency p then
            .quarterTurn
              { source := p, floating := hr.1, singleton := hr.2,
                nInputsPositive := hn, fftSizeNonzero := hfft, widthGreaterOne := hw,
                delayNonnegative := hd, overflowCode := o, overflowAssigned := ho,
                splitFields := fields, splitReady := hs }
          else .adapterError (.negativeQuarterTurnLatency (quarterTurnLatency p))
    else .adapterError (.nonpositiveRotationPayload (componentWidth p))
  else .adapterError (.nonpositiveLaneReplication p.nInputs)

/-- Empty templates return first. Nonempty drawings decode overflow before
preflight or child construction. A floating `[1]` takes the independent bitwise
path, which never reads the general multiplier's `quant` variable. -/
def resolve (p : Parameters) : Resolution :=
  if h0 : p.nInputs = 0 ∨ p.fftSize = 0 then .empty
  else
    match ho : parseOverflow p.overflow with
    | none => .overflowError p.overflow
    | some o =>
        have hfft : p.fftSize ≠ 0 := fun h => h0 (Or.inr h)
        if hroute : isQuarterTurn p = true then
          resolveQuarterTurn p hroute hfft o ho
        else
          match hq : parseRounding p.quantization with
          | none => .adapterError (.unresolvedCoefficientQuantization p.quantization)
          | some q =>
              match hcg : Casper.CoeffGenFamily.resolve (coefficientParameters p q) with
              | .ready cg => resolveAfterCoefficient p
                  (by cases h : isQuarterTurn p <;> simp_all) hfft q hq o ho cg hcg
              | other => .coefficientResult other

inductive InvocationResult where
  | cacheHit
  | maskMismatch
  | resolved (result : Resolution)
  deriving Repr

def sourceInvocation (mask : String) (sameState : Bool) (p : Parameters) : InvocationResult :=
  if sameState then .cacheHit
  else if mask ≠ "twiddle_general" then .maskMismatch
  else .resolved (resolve p)

theorem cache_precedes_mask (mask : String) (p : Parameters) :
    sourceInvocation mask true p = .cacheHit := by simp [sourceInvocation]

theorem invocation_resolves (p : Parameters) :
    sourceInvocation "twiddle_general" false p = .resolved (resolve p) := by
  simp [sourceInvocation]

theorem all_mask_parameters : publicMaskParameters.length = 29 := by decide

theorem defaults_distinct :
    libraryDefaults.nInputs = 0 ∧ initializerDefaults.nInputs = 1 ∧
    libraryDefaults.convLatency = 2 ∧ initializerDefaults.convLatency = 1 ∧
    libraryDefaults.useEmbedded = true ∧ initializerDefaults.useEmbedded = false ∧
    initializerDefaults.floating = false := by decide

/-- CASPER-261: the same normalized Boolean selects every parent branch. -/
theorem initializer_floating_fallback_consistent :
    normalizeFloating initializerFloatingFallback = false ∧
    initializerDefaults.floating = false ∧
    normalizeFloating (.text "off") = false := by decide

theorem normalize_floating_exact (value : FloatingControl) :
    normalizeFloating value = true ↔
      value = .logical true ∨ value = .numeric 1 ∨ value = .text "on" := by
  cases value <;> simp [normalizeFloating]

theorem library_empty : resolve libraryDefaults = .empty := by rfl

theorem empty_first (p : Parameters) (h : p.nInputs = 0 ∨ p.fftSize = 0) :
    resolve p = .empty := by simp [resolve, h]

theorem empty_interface (p : Parameters) (h : p.nInputs = 0 ∨ p.fftSize = 0) :
    inputPorts p = [] ∧ outputPorts p = [] := by simp [inputPorts, outputPorts, h]

theorem complete_interface (p : Parameters) (hn : p.nInputs ≠ 0) (hf : p.fftSize ≠ 0) :
    inputPorts p = (if p.async then ["ai", "bi", "sync_in", "en"] else ["ai", "bi", "sync_in"]) ∧
    outputPorts p = (if p.async then ["ao", "bwo", "sync_out", "dvalid"] else ["ao", "bwo", "sync_out"]) := by
  cases h : p.async <;> simp [inputPorts, outputPorts, hn, hf, h]

theorem quantization_decoding (s : String) :
    quantizationCode s = (parseRounding s).map roundingCode := by
  by_cases h0 : s = "Truncate"
  · simp [quantizationCode, parseRounding, roundingCode, h0]
  · by_cases h1 : s = "Round  (unbiased: +/- Inf)"
    · simp [quantizationCode, parseRounding, roundingCode, h0, h1]
    · by_cases h2 : s = "Round  (unbiased: Even Values)"
      · simp [quantizationCode, parseRounding, roundingCode, h0, h1, h2]
      · simp [quantizationCode, parseRounding, h0, h1, h2]

/-- CASPER-178: both the public popup label and legacy alias decode identically. -/
theorem error_overflow_decoded :
    parseOverflow "Error" = some 2 ∧ parseOverflow "Flag as error" = some 2 := by decide

theorem mask_overflow_total (label : String) (h : label ∈ maskOverflowOptions) :
    ∃ code, parseOverflow label = some code := by
  simp [maskOverflowOptions] at h
  rcases h with rfl | rfl | rfl <;> exact ⟨_, rfl⟩

theorem unknown_overflow_before_children (p : Parameters)
    (hn : p.nInputs ≠ 0) (hf : p.fftSize ≠ 0) (ho : parseOverflow p.overflow = none) :
    resolve p = .overflowError p.overflow := by
  unfold resolve
  split
  · rename_i hzero
    exact (hzero.elim hn hf).elim
  · split
    · rfl
    · rename_i o hsome
      rw [ho] at hsome
      contradiction

theorem coefficient_mapping (p : Parameters) (q : Casper.FeedbackOsc.Rounding) :
    (coefficientParameters p q).misc = true ∧
    (coefficientParameters p q).async = p.async ∧
    (coefficientParameters p q).coeffs = p.coeffs ∧
    (coefficientParameters p q).fftSize = p.fftSize ∧
    (coefficientParameters p q).stepPeriod = p.stepPeriod := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- CASPER-011: data and sideband slicing share the selected component width. -/
theorem floating_routing_widths (p : Parameters) (hf : p.floating = true) :
    p.dataWidth = (2 * p.nInputs * (selectedExpWidth p + selectedFracWidth p)).toNat ∧
    (preSplit p).widths = .row
      [2 * p.nInputs * (selectedExpWidth p + selectedFracWidth p),
       2 * p.nInputs * (selectedExpWidth p + selectedFracWidth p) + 1 + if p.async then 1 else 0] ∧
    (postSplit p).widths = .row
      ([1, 2 * p.nInputs * (selectedExpWidth p + selectedFracWidth p)] ++
        if p.async then [1] else []) := by
  simp [Parameters.dataWidth, preSplit, postSplit, packedWidth, componentWidth, hf]

theorem floating_multiplier_widths (p : Parameters) (q : Casper.FeedbackOsc.Rounding)
    (o : Int) (hf : p.floating = true) :
    (multiplierParameters p q o).nBitsB =
      .row (List.replicate p.nInputs.toNat (selectedExpWidth p + selectedFracWidth p)) ∧
    (multiplierParameters p q o).nBitsOut = .scalar (selectedExpWidth p + selectedFracWidth p) := by
  simp [multiplierParameters, redrawMultiplierParameters, componentWidth, hf]

/-- Fixed multiplication uses full precision; the singleton input register and
requested embedded pipeline are forwarded explicitly. -/
theorem fixed_full_precision_mapping (p : Parameters) (q : Casper.FeedbackOsc.Rounding)
    (o : Int) (hf : p.floating = false) :
    (multiplierParameters p q o).nBitsOut = .scalar (p.inputBitWidth + p.coeffBitWidth + 1) ∧
    (multiplierParameters p q o).binPtOut = .scalar (p.binPtIn + p.coeffBitWidth - 1) ∧
    (multiplierParameters p q o).quantization = .scalar 0 ∧
    (multiplierParameters p q o).overflow = .scalar 0 ∧
    (multiplierParameters p q o).convLatency = 0 ∧
    (multiplierParameters p q o).fanLatency = (if p.coeffs.length = 1 then 1 else 0) ∧
    (multiplierParameters p q o).pipelineCmultEn = pipelineMultEnabled p ∧
    (multiplierParameters p q o).pipelineLatency = effectiveMultPipeLatency p := by
  simp [multiplierParameters, redrawMultiplierParameters, fanLatency, hf]

theorem converter_mapping (p : Parameters) (q : Casper.FeedbackOsc.Rounding) (o : Int) :
    (converterParameters p q o).nBitsOut = .scalar (p.inputBitWidth + 1) ∧
    (converterParameters p q o).binPtOut = .scalar p.binPtIn ∧
    (converterParameters p q o).latency = p.convLatency ∧
    (converterParameters p q o).of = "off" ∧
    (converterParameters p q o).misc = "on" := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem floating_forces_embedded (p : Parameters) (hf : p.floating = true) :
    multiplierImplementation p = "embedded multiplier core" := by
  simp [multiplierImplementation, hf]

/-- CASPER-051: every fixed singleton receives the same input-register delay. -/
theorem fixed_singleton_input_register (p : Parameters)
    (hf : p.floating = false) (hs : p.coeffs.length = 1) : fanLatency p = 1 := by
  simp [fanLatency, hf, hs]

/-- CASPER-182: positive post-pipeline requests are retained exactly, with zero
stages for a nonpositive request. The model wires this delay on both paths. -/
theorem post_pipeline_latency_exact (p : Parameters) :
    (postPipelineLatency p : Int) = max 0 p.addPipeLatency := by
  simp only [postPipelineLatency]
  omega

/-- Every fixed or floating embedded implementation receives its positive
internal pipeline request. Other implementations explicitly receive zero. -/
theorem embedded_mult_pipeline_forwarded (p : Parameters) (q : Casper.FeedbackOsc.Rounding)
    (o : Int) (he : multiplierImplementation p = "embedded multiplier core")
    (hl : 0 < p.multPipeLatency) :
    (multiplierParameters p q o).pipelineCmultEn = true ∧
    (multiplierParameters p q o).pipelineLatency = p.multPipeLatency := by
  simp [multiplierParameters, redrawMultiplierParameters, pipelineMultEnabled,
    effectiveMultPipeLatency, he, hl]

theorem inactive_mult_pipeline_cleared (p : Parameters) (q : Casper.FeedbackOsc.Rounding)
    (o : Int) (h : p.multPipeLatency ≤ 0 ∨
      multiplierImplementation p ≠ "embedded multiplier core") :
    (multiplierParameters p q o).pipelineCmultEn = false ∧
    (multiplierParameters p q o).pipelineLatency = 0 := by
  rcases h with hl | he
  · have hn : ¬ 0 < p.multPipeLatency := by omega
    simp [multiplierParameters, redrawMultiplierParameters, pipelineMultEnabled,
      effectiveMultPipeLatency, hn]
  · simp [multiplierParameters, redrawMultiplierParameters, pipelineMultEnabled,
      effectiveMultPipeLatency, he]

/-- CASPER-183: no prior floating, vector, width, or pipeline field survives
redrawing the child. This quantifies over arbitrary existing child parameters. -/
theorem redraw_overwrites_all_child_parameters (previous : Casper.BusMultFamily.Params)
    (p : Parameters) (q : Casper.FeedbackOsc.Rounding) (o : Int) :
    redrawMultiplierParameters previous p q o = multiplierParameters p q o := by rfl

theorem fixed_redraw_resets_floating (previous : Casper.BusMultFamily.Params)
    (p : Parameters) (q : Casper.FeedbackOsc.Rounding) (o : Int) (hf : p.floating = false) :
    (redrawMultiplierParameters previous p q o).floatingPoint = false ∧
    (redrawMultiplierParameters previous p q o).inputVecA = 1 ∧
    (redrawMultiplierParameters previous p q o).inputVecB = 1 ∧
    (redrawMultiplierParameters previous p q o).pipelineCmultEn = pipelineMultEnabled p ∧
    (redrawMultiplierParameters previous p q o).pipelineLatency = effectiveMultPipeLatency p := by
  simp [redrawMultiplierParameters, hf]

/-- CASPER-181: all floating even-rounding requests reach the repaired child
through the actual selector code. The accepted child resolves that code. -/
theorem floating_even_selector_forwarded (p : Parameters) (o : Int)
    (hf : p.floating = true) :
    (multiplierParameters p .nearestEven o).quantization = .scalar 2 := by
  simp [multiplierParameters, redrawMultiplierParameters, roundingCode, hf]

theorem converter_presence (c : Config) : c.converter.isSome = !c.source.floating := by
  cases hc : c.converter with
  | none =>
      have h := c.converterReady
      rw [hc] at h
      simp only [ConverterReady] at h
      simp [hc, h]
  | some cv =>
      have h := c.converterReady
      rw [hc] at h
      simp only [ConverterReady] at h
      simp [hc, h.1]

theorem converter_is_validated (c : Config) (cv : Casper.BusConvertFamily.Configuration)
    (h : c.converter = some cv) :
    (converterParameters c.source c.rounding c.overflowCode).resolve = .ok (.circuit cv) := by
  have hc := c.converterReady
  rw [h] at hc
  exact hc.2

theorem converter_is_valid (c : Config) (cv : Casper.BusConvertFamily.Configuration)
    (h : c.converter = some cv) : Casper.BusConvertFamily.Valid cv :=
  Casper.BusConvertFamily.RawConfiguration.resolve_valid _ _ (converter_is_validated c cv h)

/-- The quarter-turn source chooses no coefficient or arithmetic child and
uses exactly the source's common latency on all public paths. -/
theorem quarter_turn_configuration (c : QuarterTurnConfig) :
    isQuarterTurn c.source = true ∧ 0 < c.lanes ∧ 1 < c.width ∧
    (c.latency : Int) = fanLatency c.source + c.source.multLatency +
      c.source.addLatency + effectiveMultPipeLatency c.source + max 0 c.source.addPipeLatency := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [isQuarterTurn, c.floating, c.singleton]
  · have h := c.nInputsPositive
    simp only [QuarterTurnConfig.lanes]
    omega
  · have h := c.widthGreaterOne
    simp only [QuarterTurnConfig.width]
    omega
  · exact Int.toNat_of_nonneg c.delayNonnegative

/-- Productive witnesses exercise ordinary fixed, selected floating, explicit
pipeline, overflow-error, and bitwise quarter-turn paths. -/
def fixedWitness : Parameters :=
  { coeffs := [0], inputBitWidth := 3, binPtIn := 1, coeffBitWidth := 3 }

theorem fixed_productive_configuration : ∃ c, resolve fixedWitness = .ready c := by
  exact ⟨_, rfl⟩

theorem two_lane_productive_configuration :
    ∃ c, resolve { fixedWitness with nInputs := 2, async := true } = .ready c := by
  exact ⟨_, rfl⟩

theorem floating_productive_configuration :
    ∃ c, resolve { fixedWitness with floating := true, inputBitWidth := 32 } = .ready c ∧
      c.converter = none := by
  exact ⟨_, rfl, rfl⟩

theorem floating_custom_pipeline_configuration :
    ∃ c, resolve { fixedWitness with floating := true, floatSelection := 2, expWidth := 3, fracWidth := 4, inputBitWidth := 7, multPipeLatency := 2 } = .ready c ∧
      c.converter = none := by
  exact ⟨_, rfl, rfl⟩

def rawWidthWitness : Parameters :=
  { fixedWitness with floating := true, floatSelection := 1, expWidth := 3 }

theorem floating_selected_width_forwarding :
    (multiplierParameters rawWidthWitness .nearestAway 0).nBitsOut = .scalar 32 ∧
    (multiplierParameters rawWidthWitness .nearestAway 0).expWidth = 8 ∧
    (multiplierParameters rawWidthWitness .nearestAway 0).fracWidth = 24 := by
  exact ⟨rfl, rfl, rfl⟩

theorem mask_error_productive_configuration :
    ∃ c, resolve { fixedWitness with overflow := "Error" } = .ready c ∧ c.overflowCode = 2 := by
  exact ⟨_, rfl, rfl⟩

theorem floating_even_productive_configuration :
    ∃ c, resolve { fixedWitness with floating := true, quantization := "Round  (unbiased: Even Values)" } = .ready c := by
  exact ⟨_, rfl⟩

theorem error_labels_reach_validated_children :
    parseOverflow "Error" = some 2 ∧
    resolve { fixedWitness with maxFanout := 0, overflow := "Error" } =
      .multiplierError .maxFanout ∧
    resolve { fixedWitness with floating := true, maxFanout := 0, overflow := "Error" } =
      .multiplierError .maxFanout := by exact ⟨rfl, rfl, rfl⟩

theorem empty_overrides_invalid_parameters :
    resolve { fixedWitness with nInputs := 0, maxFanout := -2, quantization := "unknown", overflow := "Error", multLatency := -4 } = .empty := by rfl

theorem negative_fft_static_configuration :
    ∃ c, resolve { fixedWitness with fftSize := -2, coeffs := [-9] } = .ready c := by
  exact ⟨_, rfl⟩

theorem floating_widths_aligned :
    ∃ c, resolve { fixedWitness with floating := true } = .ready c ∧
      c.source.dataWidth = 64 ∧ c.multiplier.fieldsB.map Casper.BusMultFamily.Field.width = [64] := by
  exact ⟨_, rfl, rfl, rfl⟩

theorem fixed_embedded_pipeline_productive :
    ∃ c, resolve { fixedWitness with useEmbedded := true, multPipeLatency := 2 } = .ready c ∧
      c.multiplier.extraDelay = 2 := by
  exact ⟨_, rfl, rfl⟩

theorem quarter_turn_productive_configuration :
    ∃ c, resolve { fixedWitness with floating := true, coeffs := [1], async := true, addPipeLatency := 2, multPipeLatency := 3 } = .quarterTurn c ∧ c.latency = 9 := by
  exact ⟨_, rfl, rfl⟩

theorem quarter_turn_unused_general_controls :
    ∃ c, resolve { fixedWitness with floating := true, coeffs := [1], quantization := "unused", maxFanout := 0, coeffBitWidth := 0 } = .quarterTurn c := by
  exact ⟨_, rfl⟩

/-- Every resolved signed input reaches an explicit source, adapter, child,
empty, general-graph, or bitwise-graph outcome. -/
theorem resolve_exhaustive (p : Parameters) :
    resolve p = .empty ∨
    (∃ e, resolve p = .adapterError e) ∨
    (∃ label, resolve p = .overflowError label) ∨
    (∃ r, resolve p = .coefficientResult r) ∨
    (∃ e, resolve p = .preSplitError e) ∨
    (∃ e, resolve p = .multiplierError e) ∨
    resolve p = .multiplierEmpty ∨
    (∃ e, resolve p = .converterError e) ∨
    resolve p = .converterEmpty ∨
    (∃ e, resolve p = .postSplitError e) ∨
    (∃ e, resolve p = .quarterSplitError e) ∨
    (∃ c, resolve p = .ready c) ∨
    (∃ c, resolve p = .quarterTurn c) := by
  cases h : resolve p <;> simp

end Casper.TwiddleGeneralFamily
