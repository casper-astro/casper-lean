import CasperLean.Blocks.ButterflyDirectFamilyConfig
import CasperLean.Blocks.TwiddleGeneralFamilyConfig
import CasperLean.Blocks.TwiddleStageTwoCompleteConfig
import CasperLean.Blocks.BusAddsubFamilyConfig
import CasperLean.Blocks.BusAddsubFamilyInvariants
import CasperLean.Blocks.BusConvertConfiguration

/-!
Concrete child adapters and source-ordered resolution for butterfly_direct.
Every equality stored in Config is an equation of an executable child resolver,
not an assumed output law. Child empty, rejected and unresolved outcomes remain
explicit. The accepted child domains retain their documented MATLAB/vendor
correspondence boundaries.
-/

namespace Casper.ButterflyDirectFamily

/-- The optimized singleton children both receive this conversion padding.
The extra multiplier bank only exists on embedded multiplication paths. -/
def singletonConversionLatency (p : Parameters) : Int :=
  (if p.floating then (ceilingLogTwo p.nInputs.toNat : Int) else p.convLatency) +
  max 0 p.addPipeLatency +
  if p.floating || (!p.useHdl && p.useEmbedded) then max 0 p.multPipeLatency else 0

def coefficientZeroDelay (p : Parameters) : Int :=
  1 + p.multLatency + effectiveAddLatency p + singletonConversionLatency p

theorem optimized_fixed_latency (p : Parameters) (hf : p.floating = false) :
    coefficientZeroDelay p = 1 + p.multLatency + effectiveAddLatency p + p.convLatency +
      max 0 p.addPipeLatency + (if !p.useHdl && p.useEmbedded then max 0 p.multPipeLatency else 0) := by
  simp [coefficientZeroDelay, singletonConversionLatency, hf, Int.add_assoc]

theorem optimized_floating_latency (p : Parameters) (hf : p.floating = true) :
    coefficientZeroDelay p = 1 + p.multLatency + effectiveAddLatency p +
      (ceilingLogTwo p.nInputs.toNat : Int) + max 0 p.addPipeLatency + max 0 p.multPipeLatency := by
  simp [coefficientZeroDelay, singletonConversionLatency, hf, Int.add_assoc]

/-- Current masks are reused. An inactive legacy CASPER negate is upgraded;
any other incompatible block is replaced before applying all settings. -/
inductive NegateAction
  | create | reuse | upgrade | replace
  deriving DecidableEq, Repr

structure NegateCache where
  existsChild : Bool
  hasFloating : Bool
  hasCspLatency : Bool
  hasLatency : Bool
  inactive : Bool
  casperAncestor : Bool
  deriving DecidableEq, Repr

def negateAction (old : NegateCache) : NegateAction :=
  if !old.existsChild then .create
  else if old.hasFloating && old.hasCspLatency then .reuse
  else if old.hasLatency && old.inactive && old.casperAncestor then .upgrade
  else .replace

structure NegateRequest where
  widths : List Int
  point : Int
  floating : Bool
  overflow : Int
  cspLatency : Int
  deriving DecidableEq, Repr

def negateReal (p : Parameters) : NegateRequest :=
  ⟨List.replicate p.nInputs.toNat p.inputBitWidth, effectiveBinPt p, false, 1,
    coefficientZeroDelay p⟩

def redrawNegate (p : Parameters) (old : NegateCache) : NegateAction × NegateRequest :=
  (negateAction old, negateReal p)

theorem negate_redraw_settings (p : Parameters) (old : NegateCache) :
    (redrawNegate p old).2.floating = false ∧ (redrawNegate p old).2.overflow = 1 ∧
    (redrawNegate p old).2.cspLatency = 1 + p.multLatency + effectiveAddLatency p +
      singletonConversionLatency p ∧
    ((old.existsChild && old.hasFloating && old.hasCspLatency) = true →
        (redrawNegate p old).1 = .reuse) ∧
    ((old.existsChild && old.hasLatency && old.inactive && old.casperAncestor &&
        !old.hasCspLatency) = true → (redrawNegate p old).1 = .upgrade) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · simp only [Bool.and_eq_true]
    rintro ⟨⟨h1,h2⟩,h3⟩
    simp [redrawNegate, negateAction, h1, h2, h3]
  · simp only [Bool.and_eq_true, Bool.not_eq_true']
    rintro ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩
    simp [redrawNegate, negateAction, h1, h2, h3, h4, h5]

def stageTwoParameters (p : Parameters) : Casper.TwiddleStage2.Raw :=
  { nInputs := p.nInputs, fftSize := p.fftSize,
    inputBitWidth := p.inputBitWidth, binPts := [effectiveBinPt p],
    addLatency := effectiveAddLatency p, multLatency := p.multLatency,
    bramLatency := p.bramLatency, convLatency := p.convLatency,
    async := p.async, floating := p.floating, floatType := selectedFloatType p,
    expWidth := selectedExpWidth p, fracWidth := selectedFracWidth p }

/-- Every parameter actually passed in the general branch is represented;
parent-only shift/growth flags intentionally do not become child mask fields. -/
def generalParameters (p : Parameters) : Casper.TwiddleGeneralFamily.Parameters :=
  { nInputs := p.nInputs, fftSize := p.fftSize, coeffs := p.coeffs,
    stepPeriod := p.stepPeriod, inputBitWidth := p.inputBitWidth,
    binPtIn := effectiveBinPt p, coeffBitWidth := p.coeffBitWidth,
    addLatency := effectiveAddLatency p, multLatency := p.multLatency,
    convLatency := p.convLatency, bramLatency := p.bramLatency,
    addPipeLatency := p.addPipeLatency, multPipeLatency := p.multPipeLatency,
    coeffsBitLimit := p.coeffsBitLimit, coeffSharing := p.coeffSharing,
    coeffDecimation := p.coeffDecimation, coeffGeneration := p.coeffGeneration,
    calBits := p.calBits, rotationBits := p.rotationBits,
    async := p.async, floating := p.floating, floatSelection := selectedFloatType p,
    expWidth := selectedExpWidth p, fracWidth := selectedFracWidth p,
    maxFanout := p.maxFanout, useHdl := p.useHdl, useEmbedded := p.useEmbedded,
    quantization := p.quantization, overflow := childOverflow p.overflow }

inductive TwiddleConfig
  | passThrough
  | coeffZero (delay : Nat)
  | coeffOne (delay : Nat)
  | quarterTurn (config : Casper.TwiddleGeneralFamily.QuarterTurnConfig)
  | stageTwo (config : Casper.TwiddleStage2.Config)
  | general (config : Casper.TwiddleGeneralFamily.Config)

def TwiddleReady (p : Parameters) : TwiddleConfig → Prop
  | .passThrough => twiddleKind p = .passThrough
  | .coeffZero delay => twiddleKind p = .coeffZero ∧
      0 ≤ coefficientZeroDelay p ∧ delay = (coefficientZeroDelay p).toNat
  | .coeffOne delay => twiddleKind p = .coeffOne ∧
      0 ≤ (negateReal p).cspLatency ∧ delay = (negateReal p).cspLatency.toNat
  | .quarterTurn c => twiddleKind p = .general ∧
      Casper.TwiddleGeneralFamily.resolve (generalParameters p) = .quarterTurn c
  | .stageTwo c => twiddleKind p = .stageTwo ∧
      Casper.TwiddleStage2.resolve (stageTwoParameters p) = .ready c
  | .general c => twiddleKind p = .general ∧
      Casper.TwiddleGeneralFamily.resolve (generalParameters p) = .ready c

def adderParameters (p : Parameters) (subtract : Bool) : Casper.BusAddsubFamily.Params :=
  { opmode := .mk [if subtract then 1 else 0] .row,
    nBitsA := .mk (List.replicate p.nInputs.toNat p.inputBitWidth) .row,
    binPtA := .mk [effectiveBinPt p] .row, typeA := .mk [1] .row,
    nBitsB := .mk (List.replicate p.nInputs.toNat (twiddleFixedOutputWidth p)) .row,
    binPtB := .mk [effectiveBinPt p] .row, typeB := .mk [1] .row,
    nBitsOut := .mk [addsubFixedOutputWidth p] .row,
    binPtOut := .mk [effectiveBinPt p] .row, typeOut := .mk [1] .row,
    quantization := .mk [0] .row, overflow := .mk [0] .row,
    complex := true, misc := false, async := false,
    floatingPoint := p.floating, floatType := selectedFloatType p,
    exponentWidth := selectedExpWidth p, fractionWidth := selectedFracWidth p,
    implementation := adderImplementation p, latency := effectiveAddLatency p,
    pipelineEnabled := pipelineEnabled p, pipelineLatency := p.addPipeLatency }

def converterRaw (request : ConversionRequest) : Casper.BusConvertFamily.RawConfiguration :=
  { nBitsIn := .row (List.replicate request.complexLanes.toNat request.inputWidth),
    binPtIn := .row (List.replicate request.complexLanes.toNat request.inputBinaryPoint),
    typeIn := .scalar 1, nBitsOut := .scalar request.outputWidth,
    binPtOut := .scalar request.outputBinaryPoint, typeOut := .scalar 1,
    quantization := .scalar request.quantization, overflow := .scalar request.overflow,
    latency := request.latency, cmplx := "on", misc := "off", of := "on" }

def normalizationParameters (p : Parameters) (shifted : Bool) :
    Casper.BusConvertFamily.RawConfiguration :=
  { nBitsIn := .row (List.replicate (2 * p.nInputs).toNat (addsubFixedOutputWidth p)),
    binPtIn := .row (List.replicate (2 * p.nInputs).toNat
      (effectiveBinPt p + if shifted then 1 else 0)),
    typeIn := .scalar 1, nBitsOut := .scalar (addsubFixedOutputWidth p + 1),
    binPtOut := .scalar (effectiveBinPt p + 1), typeOut := .scalar 1,
    quantization := .scalar 0, overflow := .scalar 0, latency := 0,
    cmplx := "on", misc := "off", of := "off" }

def outputSplitParameters (p : Parameters) : Casper.BusMultFamily.Triplet :=
  { widths := .row [outputBusWidth p, outputBusWidth p],
    points := .row [0, 0], types := .row [0, 0] }

def Dynamic (p : Parameters) : Prop :=
  p.floating = false ∧ p.bitgrowth = false ∧ p.hardcodeShifts = false

instance dynamicDecidable (p : Parameters) : Decidable (Dynamic p) := by
  unfold Dynamic
  infer_instance

def ConverterReady (p : Parameters) : Option Casper.BusConvertFamily.Configuration → Prop
  | none => p.floating = true
  | some c => p.floating = false ∧ ∃ request,
      conversionRequest p = .ok request ∧
      (converterRaw request).resolve = .ok (.circuit c)

def NormalizationsReady (p : Parameters) :
    Option Casper.BusConvertFamily.Configuration →
    Option Casper.BusConvertFamily.Configuration → Prop
  | none, none => ¬ Dynamic p
  | some c0, some c1 => Dynamic p ∧
      (normalizationParameters p false).resolve = .ok (.circuit c0) ∧
      (normalizationParameters p true).resolve = .ok (.circuit c1)
  | _, _ => False

def FanReady (p : Parameters) (delay : Nat) : Prop :=
  if Dynamic p then shiftFanRequest p = .resolved delay else delay = 0

/-- The fixed flag munge has two two-bit divisions per lane. The dynamic
two-input mux has four scalar fields per lane and the exact offset bound.
The two specialized rotations additionally split and reassemble their inputs.
Other width, point, pipeline and mode checks belong to the concrete resolvers. -/
def DrawingLimits (p : Parameters) : Prop :=
  (p.floating = false → 2 * p.nInputs ≤ 1024) ∧
  (Dynamic p → 4 * p.nInputs ≤ 1024 ∧
    4 * p.nInputs * convertInputWidth p ≤ 9007199254740992) ∧
  (twiddleKind p = .coeffOne → 2 * p.nInputs ≤ 1024 ∧
    2 * p.nInputs * p.inputBitWidth ≤ 9007199254740992) ∧
  (twiddleKind p = .stageTwo → Casper.TwiddleStage2.packingFits (stageTwoParameters p))

instance drawingLimitsDecidable (p : Parameters) : Decidable (DrawingLimits p) := by
  unfold DrawingLimits
  infer_instance

structure TwiddleBuilt where
  source : Parameters
  sourceNonempty : source.nInputs ≠ 0 ∧ source.fftSize ≠ 0
  bounds : DrawingLimits source
  twiddle : TwiddleConfig
  twiddleReady : TwiddleReady source twiddle

structure CoreConfig extends TwiddleBuilt where
  nInputsPositive : 0 < source.nInputs
  plus : Casper.BusAddsubFamily.Config
  plusReady : Casper.BusAddsubFamily.resolveConfig (adderParameters source false) =
    .generated plus
  minus : Casper.BusAddsubFamily.Config
  minusReady : Casper.BusAddsubFamily.resolveConfig (adderParameters source true) =
    .generated minus

structure Config extends CoreConfig where
  converter : Option Casper.BusConvertFamily.Configuration
  converterReady : ConverterReady source converter
  norm0 : Option Casper.BusConvertFamily.Configuration
  norm1 : Option Casper.BusConvertFamily.Configuration
  normalizationReady : NormalizationsReady source norm0 norm1
  fanLatency : Nat
  fanReady : FanReady source fanLatency
  outputFields : List Casper.BusMultFamily.Field
  outputFieldsReady : Casper.BusMultFamily.expandFields (outputSplitParameters source)
    "butterfly_output" = .ok outputFields
  sideLatencyNonnegative : 0 ≤ tailControlLatency source

inductive Resolution
  | empty
  | constructionFailure (reason : ConstructionFailure)
  | negativeCoefficientZeroDelay (latency : Int)
  | stageTwoResult (result : Casper.TwiddleStage2.Resolution)
  | generalResult (result : Casper.TwiddleGeneralFamily.Resolution)
  | replicationFailure (count : Int)
  | adderResult (subtract : Bool) (result : Casper.BusAddsubFamily.Outcome)
  | conversionModeFailure (reason : ConversionFailure)
  | converterResult (result : Except Casper.BusConvertFamily.ConfigurationError
      Casper.BusConvertFamily.Resolution)
  | fanExpressionBoundary (numerator denominator : Int)
  | normalizationResult (shifted : Bool)
      (result : Except Casper.BusConvertFamily.ConfigurationError Casper.BusConvertFamily.Resolution)
  | outputSplitFailure (reason : Casper.BusMultFamily.Issue)
  | negativeSideLatency (latency : Int)
  | ready (config : Config)

/-- The final data-bus split precedes the sync/dvalid delay requests. -/
def finishInterface (core : CoreConfig)
    (converter : Option Casper.BusConvertFamily.Configuration)
    (hc : ConverterReady core.source converter)
    (norm0 norm1 : Option Casper.BusConvertFamily.Configuration)
    (hn : NormalizationsReady core.source norm0 norm1)
    (fan : Nat) (hf : FanReady core.source fan) : Resolution :=
  match hs : Casper.BusMultFamily.expandFields (outputSplitParameters core.source)
      "butterfly_output" with
  | .error e => .outputSplitFailure e
  | .ok fields =>
      if hd : 0 ≤ tailControlLatency core.source then
        .ready
          { toCoreConfig := core
            converter := converter
            converterReady := hc
            norm0 := norm0
            norm1 := norm1
            normalizationReady := hn
            fanLatency := fan
            fanReady := hf
            outputFields := fields
            outputFieldsReady := hs
            sideLatencyNonnegative := hd }
      else .negativeSideLatency (tailControlLatency core.source)

def resolveNorm1 (core : CoreConfig)
    (converter : Option Casper.BusConvertFamily.Configuration)
    (hc : ConverterReady core.source converter) (hd : Dynamic core.source)
    (fan : Nat) (hf : FanReady core.source fan)
    (norm0 : Casper.BusConvertFamily.Configuration)
    (h0 : (normalizationParameters core.source false).resolve = .ok (.circuit norm0)) : Resolution :=
  match h1 : (normalizationParameters core.source true).resolve with
  | .ok (.circuit norm1) =>
      finishInterface core converter hc (some norm0) (some norm1) ⟨hd, h0, h1⟩ fan hf
  | other => .normalizationResult true other

def resolveNorm0 (core : CoreConfig)
    (converter : Option Casper.BusConvertFamily.Configuration)
    (hc : ConverterReady core.source converter) (hd : Dynamic core.source)
    (fan : Nat) (hf : FanReady core.source fan) : Resolution :=
  match h0 : (normalizationParameters core.source false).resolve with
  | .ok (.circuit norm0) => resolveNorm1 core converter hc hd fan hf norm0 h0
  | other => .normalizationResult false other

/-- Only the dynamic path evaluates the replication cap. The actual fan
latency is clipped to the available select delay in the execution model. -/
def resolveFan (core : CoreConfig)
    (converter : Option Casper.BusConvertFamily.Configuration)
    (hc : ConverterReady core.source converter) : Resolution :=
  if hd : Dynamic core.source then
    match hf : shiftFanRequest core.source with
    | .resolved cycles =>
        resolveNorm0 core converter hc hd cycles (by simp [FanReady, hd, hf])
    | .nonpositiveRatio numerator denominator => .fanExpressionBoundary numerator denominator
  else finishInterface core converter hc none none hd 0 (by simp [FanReady, hd])

def resolveConverter (core : CoreConfig) (hf : core.source.floating = false)
    (request : ConversionRequest) (hr : conversionRequest core.source = .ok request) : Resolution :=
  match hc : (converterRaw request).resolve with
  | .ok (.circuit converter) => resolveFan core (some converter) ⟨hf, request, hr, hc⟩
  | other => .converterResult other

def resolveConversion (core : CoreConfig) : Resolution :=
  if hf : core.source.floating = true then resolveFan core none hf
  else
    match hr : conversionRequest core.source with
    | .error error => .conversionModeFailure error
    | .ok request => resolveConverter core (by cases h : core.source.floating <;> simp_all) request hr

def resolveMinus (twiddle : TwiddleBuilt) (hn : 0 < twiddle.source.nInputs)
    (plus : Casper.BusAddsubFamily.Config)
    (hp : Casper.BusAddsubFamily.resolveConfig (adderParameters twiddle.source false) =
      .generated plus) : Resolution :=
  match hm : Casper.BusAddsubFamily.resolveConfig (adderParameters twiddle.source true) with
  | .generated minus => resolveConversion
      { toTwiddleBuilt := twiddle, nInputsPositive := hn, plus := plus,
        plusReady := hp, minus := minus, minusReady := hm }
  | other => .adderResult true other

/-- Negative lane replication is classified after the chosen twiddle, matching
the first parent repmat call. Zero was handled before all child construction. -/
def resolveAfterTwiddle (twiddle : TwiddleBuilt) : Resolution :=
  if hn : 0 < twiddle.source.nInputs then
    match hp : Casper.BusAddsubFamily.resolveConfig (adderParameters twiddle.source false) with
    | .generated plus => resolveMinus twiddle hn plus hp
    | other => .adderResult false other
  else .replicationFailure twiddle.source.nInputs

def resolve (p : Parameters) : Resolution :=
  if hz : p.nInputs = 0 ∨ p.fftSize = 0 then .empty
  else if ¬PolicyReady p then .constructionFailure (.invalidOverflow p.overflow)
  else if hb : DrawingLimits p then
    match hk : twiddleKind p with
    | .passThrough => resolveAfterTwiddle
        { source := p, sourceNonempty := not_or.mp hz, bounds := hb,
          twiddle := .passThrough, twiddleReady := hk }
    | .coeffZero =>
        if hd : 0 ≤ coefficientZeroDelay p then resolveAfterTwiddle
          { source := p, sourceNonempty := not_or.mp hz, bounds := hb,
            twiddle := .coeffZero (coefficientZeroDelay p).toNat,
            twiddleReady := ⟨hk, hd, rfl⟩ }
        else .negativeCoefficientZeroDelay (coefficientZeroDelay p)
    | .coeffOne =>
        if hd : 0 ≤ (negateReal p).cspLatency then resolveAfterTwiddle
          { source := p, sourceNonempty := not_or.mp hz, bounds := hb,
            twiddle := .coeffOne (negateReal p).cspLatency.toNat,
            twiddleReady := ⟨hk, hd, rfl⟩ }
        else .constructionFailure (.negativeCoefficientOneDelay (negateReal p).cspLatency)
    | .stageTwo =>
        match hs : Casper.TwiddleStage2.resolve (stageTwoParameters p) with
        | .ready stage => resolveAfterTwiddle
            { source := p, sourceNonempty := not_or.mp hz, bounds := hb,
              twiddle := .stageTwo stage, twiddleReady := ⟨hk, hs⟩ }
        | other => .stageTwoResult other
    | .general =>
        match hg : Casper.TwiddleGeneralFamily.resolve (generalParameters p) with
        | .ready general => resolveAfterTwiddle
            { source := p, sourceNonempty := not_or.mp hz, bounds := hb,
              twiddle := .general general, twiddleReady := ⟨hk, hg⟩ }
        | .quarterTurn quarter => resolveAfterTwiddle
            { source := p, sourceNonempty := not_or.mp hz, bounds := hb,
              twiddle := .quarterTurn quarter, twiddleReady := ⟨hk, hg⟩ }
        | other => .generalResult other
  else .constructionFailure .packingBounds

theorem resolve_empty_priority (p : Parameters) (h : p.nInputs = 0 ∨ p.fftSize = 0) :
    resolve p = .empty := by simp [resolve, h]

theorem resolution_checks_packing (p : Parameters) (hn : p.nInputs ≠ 0) (hs : p.fftSize ≠ 0)
    (ho : PolicyReady p) (he : ¬ DrawingLimits p) :
    resolve p = .constructionFailure .packingBounds := by
  simp [resolve, hn, hs, ho, he]

theorem resolution_checks_overflow (p : Parameters) (hn : p.nInputs ≠ 0) (hs : p.fftSize ≠ 0)
    (hf : p.floating = false) (he : overflowCode p.overflow = none) :
    resolve p = .constructionFailure (.invalidOverflow p.overflow) := by
  simp [resolve, hn, hs, PolicyReady, hf, he]

theorem config_packing_bounds (c : Config) :
    (c.source.floating = false → 2 * c.source.nInputs ≤ 1024) ∧
    (Dynamic c.source → 4 * c.source.nInputs ≤ 1024 ∧
      4 * c.source.nInputs * convertInputWidth c.source ≤ 9007199254740992) ∧
    (twiddleKind c.source = .stageTwo →
      Casper.TwiddleStage2.packingFits (stageTwoParameters c.source)) :=
  ⟨c.bounds.1, c.bounds.2.1, c.bounds.2.2.2⟩

theorem coeff_one_parameters (c : Config) (d : Nat) (hc : c.twiddle = .coeffOne d) :
    (twiddleParameterNames (requestedPlan c.source).twiddle).Perm coeffOneMaskParameters ∧
    c.source.floating = false ∧ (negateReal c.source).floating = false ∧
    (negateReal c.source).overflow = 1 ∧ (negateReal c.source).cspLatency = (d : Int) ∧
    d = (1 + c.source.multLatency + effectiveAddLatency c.source +
      singletonConversionLatency c.source).toNat := by
  have hr := c.twiddleReady
  rw [hc] at hr
  refine ⟨coeff_one_declared_mask _ hr.1, ?_, rfl, rfl, ?_, hr.2.2⟩
  · have h := hr.1
    unfold twiddleKind at h
    cases hf : c.source.floating
    · rfl
    · simp only [hf, Bool.true_eq_false, and_false, ite_false] at h
      repeat' first | contradiction | split at h
  · rw [hr.2.2, Int.toNat_of_nonneg hr.2.1]

theorem child_adders_do_not_stall (p : Parameters) (subtract : Bool) :
    (adderParameters p subtract).async = false ∧
    (adderParameters p subtract).misc = false ∧
    (adderParameters p subtract).complex = true := by simp [adderParameters]

theorem general_child_source_mapping (p : Parameters) :
    (generalParameters p).nInputs = p.nInputs ∧
    (generalParameters p).coeffs = p.coeffs ∧
    (generalParameters p).binPtIn = effectiveBinPt p ∧
    (generalParameters p).addLatency = effectiveAddLatency p ∧
    (generalParameters p).async = p.async := by simp [generalParameters]

theorem stage_two_preserves_mask_conversion_latency (p : Parameters) :
    (stageTwoParameters p).convLatency = p.convLatency := by rfl

theorem config_converter_valid (c : Config) (converter : Casper.BusConvertFamily.Configuration)
    (hc : c.converter = some converter) : Casper.BusConvertFamily.Valid converter := by
  have ready := c.converterReady
  rw [hc] at ready
  rcases ready.2 with ⟨request, _, hr⟩
  exact Casper.BusConvertFamily.RawConfiguration.resolve_valid _ _ hr

theorem config_norm0_valid (c : Config) (norm : Casper.BusConvertFamily.Configuration)
    (hc : c.norm0 = some norm) : Casper.BusConvertFamily.Valid norm := by
  have ready := c.normalizationReady
  rw [hc] at ready
  cases hn : c.norm1 with
  | none => simp [NormalizationsReady, hn] at ready
  | some norm1 =>
      simp only [NormalizationsReady, hn] at ready
      exact Casper.BusConvertFamily.RawConfiguration.resolve_valid _ _ ready.2.1

theorem config_norm1_valid (c : Config) (norm : Casper.BusConvertFamily.Configuration)
    (hc : c.norm1 = some norm) : Casper.BusConvertFamily.Valid norm := by
  have ready := c.normalizationReady
  rw [hc] at ready
  cases hn : c.norm0 with
  | none => simp [NormalizationsReady, hn] at ready
  | some norm0 =>
      simp only [NormalizationsReady, hn] at ready
      exact Casper.BusConvertFamily.RawConfiguration.resolve_valid _ _ ready.2.2

theorem converter_none_is_floating (c : Config) (hc : c.converter = none) :
    c.source.floating = true := by
  have ready := c.converterReady
  simpa [hc, ConverterReady] using ready

theorem converter_some_is_fixed (c : Config) (cv : Casper.BusConvertFamily.Configuration)
    (hc : c.converter = some cv) : c.source.floating = false := by
  have ready := c.converterReady
  rw [hc] at ready
  exact ready.1

theorem ready_preserves_positive_lanes (c : Config) : 0 < c.source.nInputs :=
  c.nInputsPositive

open Casper.BusAddsubFamily in
theorem child_generate_metadata (p : Casper.BusAddsubFamily.Params)
    (n : Casper.BusAddsubFamily.Normalized) (c : Casper.BusAddsubFamily.Config)
    (h : Casper.BusAddsubFamily.generate p n = .ok c) :
    c.latency = p.latency.toNat ∧
    c.pipeline = (if p.pipelineEnabled then p.pipelineLatency.toNat else 0) ∧
    c.misc = p.misc ∧ c.async = p.async ∧ c.complex = p.complex ∧
    c.floatingPoint = p.floatingPoint := by
  unfold Casper.BusAddsubFamily.generate at h
  dsimp only at h
  split at h <;> (try simp only [bind, pure, Except.bind, Except.pure] at h) <;> try contradiction
  cases ha : childFields "a" n.aWidths n.aPoints n.aTypes <;>
    simp only [ha] at h <;> try contradiction
  rename_i a
  cases hb : childFields "b" n.bWidths n.bPoints n.bTypes <;>
    simp only [hb] at h <;> try contradiction
  rename_i b
  cases hl : makeLanes p n a b n.count 0 {} <;>
    simp only [hl] at h <;> try contradiction
  simp only [Except.ok.injEq] at h
  subst c
  simp

theorem child_float_setup_metadata (p : Casper.BusAddsubFamily.Params) :
    (Casper.BusAddsubFamily.floatSetup p).latency = p.latency ∧
    (Casper.BusAddsubFamily.floatSetup p).pipelineEnabled = p.pipelineEnabled ∧
    (Casper.BusAddsubFamily.floatSetup p).pipelineLatency = p.pipelineLatency ∧
    (Casper.BusAddsubFamily.floatSetup p).misc = p.misc ∧
    (Casper.BusAddsubFamily.floatSetup p).async = p.async ∧
    (Casper.BusAddsubFamily.floatSetup p).complex = p.complex ∧
    (Casper.BusAddsubFamily.floatSetup p).floatingPoint = p.floatingPoint := by
  cases hf : p.floatingPoint
  · simp [Casper.BusAddsubFamily.floatSetup, hf]
  · simp [Casper.BusAddsubFamily.floatSetup, hf]

theorem child_resolve_metadata (p : Casper.BusAddsubFamily.Params)
    (c : Casper.BusAddsubFamily.Config)
    (h : Casper.BusAddsubFamily.resolveConfig p = .generated c) :
    c.latency = p.latency.toNat ∧
    c.pipeline = (if p.pipelineEnabled then p.pipelineLatency.toNat else 0) ∧
    c.misc = p.misc ∧ c.async = p.async ∧ c.complex = p.complex ∧
    c.floatingPoint = p.floatingPoint := by
  obtain ⟨n, _, hg⟩ := Casper.BusAddsubFamily.resolveConfig_generated p c h
  have result := child_generate_metadata (Casper.BusAddsubFamily.floatSetup p) n c hg
  rcases child_float_setup_metadata p with ⟨hl, he, hp, hm, ha, hc, hf⟩
  simpa only [hl, he, hp, hm, ha, hc, hf] using result

theorem resolved_parent_adder_metadata (p : Parameters) (subtract : Bool)
    (c : Casper.BusAddsubFamily.Config)
    (h : Casper.BusAddsubFamily.resolveConfig (adderParameters p subtract) = .generated c) :
    c.latency = (effectiveAddLatency p).toNat ∧ c.pipeline = (addPipeline p).toNat ∧
    c.misc = false ∧ c.async = false ∧ c.complex = true ∧ c.floatingPoint = p.floating := by
  have result := child_resolve_metadata (adderParameters p subtract) c h
  by_cases hp : 0 < p.addPipeLatency <;>
    simpa [adderParameters, pipelineEnabled, addPipeline, hp] using result

theorem config_plus_metadata (c : Config) :
    c.plus.latency = (effectiveAddLatency c.source).toNat ∧
    c.plus.pipeline = (addPipeline c.source).toNat ∧
    c.plus.misc = false ∧ c.plus.async = false ∧ c.plus.complex = true ∧
    c.plus.floatingPoint = c.source.floating :=
  resolved_parent_adder_metadata c.source false c.plus c.plusReady

theorem config_minus_metadata (c : Config) :
    c.minus.latency = (effectiveAddLatency c.source).toNat ∧
    c.minus.pipeline = (addPipeline c.source).toNat ∧
    c.minus.misc = false ∧ c.minus.async = false ∧ c.minus.complex = true ∧
    c.minus.floatingPoint = c.source.floating :=
  resolved_parent_adder_metadata c.source true c.minus c.minusReady

open Casper.BusAddsubFamily in
theorem generated_adder_implementation (raw : Casper.BusAddsubFamily.Params)
    (c : Casper.BusAddsubFamily.Config)
    (h : Casper.BusAddsubFamily.resolveConfig raw = .generated c) :
    c.implementation = raw.implementation := by
  obtain ⟨n, _, hg⟩ := resolveConfig_generated raw c h
  have hi : (floatSetup raw).implementation = raw.implementation := by
    unfold floatSetup
    split <;> rfl
  rw [← hi]
  generalize floatSetup raw = p at *
  unfold generate at hg
  dsimp only at hg
  split at hg <;> (try simp only [bind, pure, Except.bind, Except.pure] at hg) <;> try contradiction
  cases ha : childFields "a" n.aWidths n.aPoints n.aTypes <;>
    simp only [ha] at hg <;> try contradiction
  rename_i a
  cases hb : childFields "b" n.bWidths n.bPoints n.bTypes <;>
    simp only [hb] at hg <;> try contradiction
  rename_i b
  cases hl : makeLanes p n a b n.count 0 {} <;>
    simp only [hl] at hg <;> try contradiction
  cases hg
  rfl

theorem generated_dsp48_adders (c : Config) (h : c.source.dsp48Adders = true) :
    c.plus.implementation = "DSP48 core" ∧ c.minus.implementation = "DSP48 core" ∧
    c.plus.latency = 2 ∧ c.minus.latency = 2 := by
  rw [generated_adder_implementation _ _ c.plusReady,
      generated_adder_implementation _ _ c.minusReady,
      (config_plus_metadata c).1, (config_minus_metadata c).1]
  simp [adderParameters, adderImplementation, effectiveAddLatency, h]

end Casper.ButterflyDirectFamily
