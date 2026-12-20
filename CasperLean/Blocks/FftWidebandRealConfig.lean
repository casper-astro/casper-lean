import CasperLean.Blocks.BiplexCoreFamilyConfig
import CasperLean.Blocks.BiRealUnscr4xConfig
import CasperLean.Blocks.FftDirectFamilyConfig
import CasperLean.Blocks.FftUnscramblerConfig

/-!
Resolved, signed configuration frontend for `casper_library_ffts/fft_wideband_real`
at 6989d899ee09873333fdad1b6c182869bcfa027f. The parent retains all 36 public
parameters, signed dimensions and latencies, and exact rational multiplier and
shift entries in the Lean model. The pin writes both selectors at 17 significant
digits. Raw MATLAB expression evaluation, nonintegral dimensions,
nonfinite numbers, and GUI callback execution are separate correspondence
boundaries. Configuration arithmetic is exact integer arithmetic. Binary64
correspondence also requires representable inputs and intermediates. Source obstructions are classified, never repaired into a bypass.
-/
namespace Casper.FftWidebandReal

structure Parameters where
  nStreams : Int := 1
  fftSize : Int := 6
  nInputs : Int := 2
  inputBitWidth : Int := 18
  binPtIn : Int := 17
  coeffBitWidth : Int := 18
  floating : Bool := false
  floatSelection : Int := 1
  expWidth : Int := 8
  fracWidth : Int := 24
  async : Bool := false
  unscramble : Bool := true
  addLatency : Int := 1
  multLatency : Int := 2
  bramLatency : Int := 2
  convLatency : Int := 0
  inputLatency : Int := 0
  addPipeLatency : Int := 0
  multPipeLatency : Int := 0
  biplexDirectLatency : Int := 0
  quantization : String := "Round  (unbiased: +/- Inf)"
  overflow : String := "Saturate"
  delaysBitLimit : Int := 8
  coeffsBitLimit : Int := 8
  coeffSharing : Bool := true
  coeffDecimation : Bool := true
  coeffGeneration : Bool := true
  calBits : Int := 1
  rotationBits : Int := 25
  maxFanout : Int := 4
  multSpec : List Rat := [2]
  bitgrowth : Bool := false
  maxBits : Int := 19
  hardcodeShifts : Bool := false
  shiftSchedule : List Rat := [1, 1, 1, 1, 1, 1]
  dsp48Adders : Bool := false
  deriving DecidableEq

def initializerDefaults : Parameters := {}

def libraryDefaults : Parameters :=
  { fftSize := -1, binPtIn := -1, addLatency := 4, convLatency := 1,
    coeffsBitLimit := 9, shiftSchedule := [] }

def publicMaskParameters : List String :=
  ["n_streams", "FFTSize", "n_inputs", "input_bit_width", "bin_pt_in",
   "coeff_bit_width", "unscramble", "async", "floating_point", "float_type",
   "exp_width", "frac_width", "add_latency", "mult_latency", "bram_latency",
   "conv_latency", "input_latency", "biplex_direct_latency", "add_pipe_latency",
   "mult_pipe_latency", "quantization", "overflow", "delays_bit_limit",
   "coeffs_bit_limit", "coeff_sharing", "coeff_decimation", "coeff_generation",
   "cal_bits", "n_bits_rotation", "mult_spec", "max_fanout", "bitgrowth",
   "max_bits", "hardcode_shifts", "shift_schedule", "dsp48_adders"]

def maskQuantizationOptions : List String :=
  ["Truncate", "Round  (unbiased: +/- Inf)", "Round  (unbiased: Even Values)"]

def maskOverflowOptions : List String := ["Wrap", "Saturate", "Error"]

/-- Counts are used only after their signed source-domain classification. -/
def streamCount (p : Parameters) : Nat := p.nStreams.toNat
def stageCount (p : Parameters) : Nat := p.fftSize.toNat
def logLanes (p : Parameters) : Nat := p.nInputs.toNat
def biplexStages (p : Parameters) : Int := p.fftSize - p.nInputs
def lanesPerStream (p : Parameters) : Nat := 2 ^ logLanes p
def outputsPerStream (p : Parameters) : Nat := 2 ^ (logLanes p - 1)
def inputLaneCount (p : Parameters) : Nat := streamCount p * lanesPerStream p
def outputLaneCount (p : Parameters) : Nat := streamCount p * outputsPerStream p
/-- Division handles p=1 and even stream counts without truncated exponents. -/
def groupCount (p : Parameters) : Nat := inputLaneCount p / 4

def inputCycles (p : Parameters) : Nat := p.inputLatency.toNat
def interstageCycles (p : Parameters) : Nat := p.biplexDirectLatency.toNat

/-- Sufficient unit-step domain for the legacy subtraction. Both W and W-1
must be representable, including at the negative endpoint. -/
def Binary64ExactBinaryPoint (p : Parameters) : Prop :=
  p.binPtIn = -1 → -(2 ^ 53 : Int) < p.inputBitWidth ∧ p.inputBitWidth ≤ 2 ^ 53

/-- Exact-integer legacy normalization before floating width selection.
The binary64 subtraction agrees on Binary64ExactBinaryPoint. -/
def effectiveBinaryPoint (p : Parameters) : Int :=
  if p.floating then 0 else if p.binPtIn = -1 then p.inputBitWidth - 1 else p.binPtIn

def selectedFloatType (p : Parameters) : Int :=
  if p.floatSelection = 2 then 2 else 1

def selectedExpWidth (p : Parameters) : Int :=
  if p.floatSelection = 2 then p.expWidth else 8

def selectedFracWidth (p : Parameters) : Int :=
  if p.floatSelection = 2 then p.fracWidth else 24

def effectiveInputWidth (p : Parameters) : Int :=
  if p.floating then selectedExpWidth p + selectedFracWidth p else p.inputBitWidth

/-- The private 4x wrapper repeats the legacy -1 normalization on its own input. -/
def wrapperBinaryPoint (p : Parameters) : Int :=
  if effectiveBinaryPoint p = -1 then effectiveInputWidth p - 1
  else effectiveBinaryPoint p

def effectiveUnscramble (p : Parameters) : Bool :=
  if p.nInputs = 1 then false else p.unscramble

def effectiveGrowth (p : Parameters) : Bool := !p.floating && p.bitgrowth

def biplexWidth (p : Parameters) : Int :=
  if effectiveGrowth p then min p.maxBits (effectiveInputWidth p + biplexStages p)
  else effectiveInputWidth p

def finalWidth (p : Parameters) : Int :=
  if effectiveGrowth p then min p.maxBits (effectiveInputWidth p + p.fftSize)
  else effectiveInputWidth p

def onOff (b : Bool) : String := if b then "on" else "off"

/-- Exact signed-exponent numerator/denominator from the accepted source frontend. -/
def powerNumerator := FftUnscrambler.powerNumerator
def powerDenominator := FftUnscrambler.powerDenominator

/-- Sufficient binary64 lane domain. At most 53 significant bits (or the
exact endpoint 2^53) are scaled by a representable power of two. The highest
product bit must fit even when the power itself is finite. Negative streams
are included for integral products to avoid rounded negative fractional remainders. -/
def Binary64ExactLaneArithmetic (p : Parameters) : Prop :=
  -1074 ≤ p.nInputs ∧ p.nInputs ≤ 1023 ∧ p.nStreams.natAbs ≤ 2 ^ 53 ∧
  (p.nStreams = 0 ∨ (p.nStreams.natAbs.log2 : Int) + p.nInputs ≤ 1023) ∧
  (0 ≤ p.nStreams ∨ 0 ≤ p.nInputs)

def Binary64ExactConfigArithmetic (p : Parameters) : Prop :=
  Binary64ExactLaneArithmetic p ∧ Binary64ExactBinaryPoint p

/-- Zero remainder of the exact dyadic lane product. Comparison with the
binary64 initializer requires Binary64ExactLaneArithmetic. -/
def LaneMultiple (p : Parameters) : Prop :=
  (p.nStreams * (powerNumerator p.nInputs : Int)) %
    (4 * (powerDenominator p.nInputs : Int)) = 0

instance laneMultipleDecidable (p : Parameters) : Decidable (LaneMultiple p) := inferInstanceAs
  (Decidable ((p.nStreams * (powerNumerator p.nInputs : Int)) %
    (4 * (powerDenominator p.nInputs : Int)) = 0))

def normalizedMultipliers (p : Parameters) : List Rat :=
  FftDirectFamily.normalizeMultiplierCodes (stageCount p) p.multSpec

def biplexMultipliers (p : Parameters) : List Rat :=
  (normalizedMultipliers p).take (biplexStages p).toNat

def directMultipliers (p : Parameters) : List Rat :=
  ((normalizedMultipliers p).drop (biplexStages p).toNat).take (logLanes p)

def biplexShifts (p : Parameters) : List Rat :=
  if p.hardcodeShifts then p.shiftSchedule.take (biplexStages p).toNat
  else List.replicate (biplexStages p).toNat 1

def directShifts (p : Parameters) : List Rat :=
  if p.hardcodeShifts then
    (p.shiftSchedule.drop (biplexStages p).toNat).take (logLanes p)
  else List.replicate (logLanes p) 1

/-- A rational selector has one of the three exact codes or is rejected. -/
def coreMultiplierCode (code : Rat) : Int :=
  if code = 0 then 0 else if code = 1 then 1 else if code = 2 then 2 else -1

def coreShiftCode (code : Rat) : Int := if code = 1 then 1 else 0

/-- The adapter models precise transfer of each resolved selector.
The physical 17-digit conversion itself is checked at the source boundary. -/
def ChildMaskComparisonsPreserved (original reparsed : Rat) : Prop :=
  (original = 0 ↔ reparsed = 0) ∧ (original = 1 ↔ reparsed = 1) ∧
  (original = 2 ↔ reparsed = 2)

theorem child_mask_branch_correspondence (original reparsed : Rat)
    (h : ChildMaskComparisonsPreserved original reparsed) :
    coreMultiplierCode original = coreMultiplierCode reparsed ∧
    coreShiftCode original = coreShiftCode reparsed := by
  constructor <;> simp only [coreMultiplierCode, coreShiftCode, h.1, h.2.1, h.2.2]

/-- Source4x threshold before arithmetic child construction; cross multiplication
retains negative threshold exponents instead of silently applying toNat. -/
def realBramDelays (p : Parameters) : Bool :=
  decide (1 ≤ p.bramLatency ∧ (powerNumerator (biplexStages p - 1) : Int) * 2 *
      effectiveInputWidth p * (groupCount p : Int) *
      (powerDenominator p.delaysBitLimit : Int) ≥
      (powerNumerator p.delaysBitLimit : Int) *
      (powerDenominator (biplexStages p - 1) : Int) ∧
    (powerNumerator (biplexStages p - 1) : Int) ≥
      (p.bramLatency + 2) * (powerDenominator (biplexStages p - 1) : Int))

def realBramMap (p : Parameters) : Bool :=
  decide ((powerNumerator (biplexStages p - 1) : Int) * (biplexStages p - 1) *
      (powerDenominator p.coeffsBitLimit : Int) ≥
      (powerNumerator p.coeffsBitLimit : Int) *
      (powerDenominator (biplexStages p - 1) : Int) ∧
    (powerNumerator (biplexStages p - 1) : Int) ≥
      p.bramLatency * (powerDenominator (biplexStages p - 1) : Int))

/-- Exact private 4x-wrapper forwarding to the already accepted core family. -/
def coreParameters (p : Parameters) : Blocks.BiplexCoreFamily.Parameters :=
  { nInputs := groupCount p, fftSize := biplexStages p,
    inputBitWidth := effectiveInputWidth p, binPtIn := wrapperBinaryPoint p,
    coeffBitWidth := p.coeffBitWidth, floating := p.floating,
    floatSelection := selectedFloatType p, expWidth := selectedExpWidth p,
    fracWidth := selectedFracWidth p, async := p.async,
    addLatency := p.addLatency, multLatency := p.multLatency,
    bramLatency := p.bramLatency, convLatency := p.convLatency,
    addPipeLatency := p.addPipeLatency, multPipeLatency := p.multPipeLatency,
    quantization := p.quantization, overflow := p.overflow,
    delaysBitLimit := p.delaysBitLimit, coeffsBitLimit := p.coeffsBitLimit,
    coeffSharing := p.coeffSharing, coeffDecimation := p.coeffDecimation,
    maxFanout := p.maxFanout,
    multSpec := (biplexMultipliers p).map coreMultiplierCode,
    bitgrowth := effectiveGrowth p, maxBits := p.maxBits,
    hardcodeShifts := p.hardcodeShifts,
    shiftSchedule := (biplexShifts p).map coreShiftCode,
    dsp48Adders := p.dsp48Adders }

def realParameters (p : Parameters) : BiRealUnscr4x.RawConfig :=
  { nInputs := groupCount p, fftSize := biplexStages p,
    nBits := biplexWidth p, binPt := wrapperBinaryPoint p,
    floatingPoint := if p.floating then 1 else 0,
    floatType := selectedFloatType p, expWidth := selectedExpWidth p,
    fracWidth := selectedFracWidth p, addLatency := p.addLatency,
    convLatency := p.convLatency, bramLatency := p.bramLatency,
    bramMap := onOff (realBramMap p), bramDelays := onOff (realBramDelays p),
    dsp48Adders := onOff p.dsp48Adders, async := onOff p.async,
    cached := false, maskMatches := true }

def directParameters (p : Parameters) : FftDirectFamily.Parameters :=
  { nStreams := p.nStreams, fftSize := p.nInputs,
    inputBitWidth := biplexWidth p, binPtIn := effectiveBinaryPoint p,
    coeffBitWidth := p.coeffBitWidth, mapTail := true,
    largerFftSize := p.fftSize, startStage := biplexStages p + 1,
    async := p.async, addLatency := p.addLatency, multLatency := p.multLatency,
    bramLatency := p.bramLatency, convLatency := p.convLatency,
    addPipeLatency := p.addPipeLatency, multPipeLatency := p.multPipeLatency,
    quantization := p.quantization, overflow := p.overflow,
    coeffsBitLimit := p.coeffsBitLimit, coeffSharing := p.coeffSharing,
    coeffDecimation := p.coeffDecimation, coeffGeneration := p.coeffGeneration,
    floating := p.floating, floatSelection := selectedFloatType p,
    expWidth := selectedExpWidth p, fracWidth := selectedFracWidth p,
    calBits := p.calBits, rotationBits := p.rotationBits, maxFanout := p.maxFanout,
    multSpec := directMultipliers p, bitgrowth := effectiveGrowth p, maxBits := p.maxBits,
    hardcodeShifts := p.hardcodeShifts, shiftSchedule := directShifts p,
    dsp48Adders := p.dsp48Adders }

def unscramblerParameters (p : Parameters) : FftUnscrambler.Parameters :=
  { fftSize := p.fftSize - 1, logLanes := p.nInputs - 1, streams := p.nStreams,
    bits := finalWidth p, floatingPoint := if p.floating then 1 else 0,
    floatType := selectedFloatType p, exponentWidth := selectedExpWidth p,
    fractionWidth := selectedFracWidth p, bramLatency := p.bramLatency,
    coeffsBitLimit := p.coeffsBitLimit, async := p.async }

/-- The input and output interfaces have different lane counts.
The shared fft_stream_ports algorithm must use their respective strides. -/
def outputPortParameters (p : Parameters) : FftDirectFamily.Parameters :=
  { directParameters p with fftSize := p.nInputs - 1 }

def inputName (p : Parameters) (s n : Nat) : String :=
  FftDirectFamily.portLabel (directParameters p) "in" s n

def outputName (p : Parameters) (s n : Nat) : String :=
  FftDirectFamily.portLabel (outputPortParameters p) "out" s n

def AliasFreeInterface (p : Parameters) : Prop :=
  FftDirectFamily.AliasFreeInterface (directParameters p) ∧
  FftDirectFamily.AliasFreeInterface (outputPortParameters p)

theorem all_names_unique (p : Parameters) : AliasFreeInterface p :=
  ⟨FftDirectFamily.all_ports_injective _, FftDirectFamily.all_ports_injective _⟩

def badUnscrambler (p : Parameters) : Bool :=
  effectiveUnscramble p && decide (p.fftSize - 1 < 2 * (p.nInputs - 1) ∨
    p.fftSize - 3 ≤ p.nInputs - 1)

def badFormat (p : Parameters) : Bool :=
  p.floating && decide (selectedExpWidth p ≤ 0 ∨ selectedFracWidth p ≤ 0)

def badMultiplier (p : Parameters) : Bool :=
  (FftDirectFamily.firstInvalidMultiplier (normalizedMultipliers p)).isSome

def shortSchedule (p : Parameters) : Bool :=
  p.hardcodeShifts && decide (p.shiftSchedule.length < stageCount p)

/-- The wrapper validates geometry before checking the saved drawing.
The child resolvers still report every constructor, format and cap failure. -/
def ReadyForChildren (p : Parameters) : Prop :=
  0 < p.nStreams ∧ 1 ≤ p.nInputs ∧ 2 ≤ biplexStages p ∧ LaneMultiple p ∧
  badUnscrambler p = false ∧ badFormat p = false ∧ badMultiplier p = false ∧
  shortSchedule p = false ∧ 0 ≤ p.inputLatency ∧ 0 ≤ p.biplexDirectLatency ∧
  0 < effectiveInputWidth p ∧ 0 < biplexWidth p

instance readyForChildrenDecidable (p : Parameters) : Decidable (ReadyForChildren p) := by
  unfold ReadyForChildren
  infer_instance

structure InitializationContext where
  inLibrary : Bool := false
  explicitFftSize : Option Int := none
  hasNStreamsParameter : Bool := true
  sameStateError : Bool := false
  sameState : Bool := false
  correctMask : Bool := true
  deriving DecidableEq

def activeContext (p : Parameters) : InitializationContext :=
  { explicitFftSize := some p.fftSize }

inductive PreservedReason
  | library | explicitZero | unchanged
  deriving DecidableEq

inductive SetupFailure
  | obsoleteBlock | sameStateError | wrongMask | laneMultiplicity
  | invalidFFTSize | invalidParallelExponent | invalidStreams | biplexTooSmall
  | unsupportedUnscrambler | invalidFloatWidth | invalidMultiplier
  | hardcodedScheduleIndex | negativeInputPipeline | negativeInterstagePipeline
  deriving DecidableEq

inductive GeometryBoundary
  | nonpositiveInputWidth | nonpositiveBiplexBusWidth
  deriving DecidableEq

structure Plan where
  source : Parameters
  core : Blocks.BiplexCoreFamily.Parameters
  real : BiRealUnscr4x.RawConfig
  direct : FftDirectFamily.Parameters
  outputUnscrambler : Option FftUnscrambler.Parameters
  inputDelay : Int
  betweenDelay : Int
  overflowDelay : Nat
  deriving DecidableEq

def requestedPlan (p : Parameters) : Plan :=
  { source := p, core := coreParameters p, real := realParameters p,
    direct := directParameters p,
    outputUnscrambler := if effectiveUnscramble p then some (unscramblerParameters p) else none,
    inputDelay := p.inputLatency, betweenDelay := p.biplexDirectLatency, overflowDelay := 1 }

inductive RequestOutcome
  | preserved (reason : PreservedReason)
  | failed (reason : SetupFailure)
  | geometryBoundary (reason : GeometryBoundary)
  | planned (plan : Plan)
  deriving DecidableEq

def afterGeometry (p : Parameters) : RequestOutcome :=
  if badFormat p then .failed .invalidFloatWidth
  else if badMultiplier p then .failed .invalidMultiplier
  else if shortSchedule p then .failed .hardcodedScheduleIndex
  else if p.inputLatency < 0 then .failed .negativeInputPipeline
  else if p.biplexDirectLatency < 0 then .failed .negativeInterstagePipeline
  else if effectiveInputWidth p ≤ 0 then .geometryBoundary .nonpositiveInputWidth
  else if biplexWidth p ≤ 0 then .geometryBoundary .nonpositiveBiplexBusWidth
  else .planned (requestedPlan p)

def checkGeometry (p : Parameters) (later : RequestOutcome) : RequestOutcome :=
  if p.fftSize ≤ 0 then .failed .invalidFFTSize
  else if p.nInputs < 1 then .failed .invalidParallelExponent
  else if p.nStreams ≤ 0 then .failed .invalidStreams
  else if biplexStages p < 2 then .failed .biplexTooSmall
  else if !decide (LaneMultiple p) then .failed .laneMultiplicity
  else if badUnscrambler p then .failed .unsupportedUnscrambler
  else later

def buildActiveRequest (p : Parameters) : RequestOutcome := checkGeometry p (afterGeometry p)

def buildRequest (c : InitializationContext) (p : Parameters) : RequestOutcome :=
  if c.inLibrary then .preserved .library
  else if c.explicitFftSize = some 0 then .preserved .explicitZero
  else if !c.hasNStreamsParameter then .failed .obsoleteBlock
  else if !c.correctMask then .failed .wrongMask
  else checkGeometry p (if c.sameStateError then .failed .sameStateError
    else if c.sameState then .preserved .unchanged else afterGeometry p)

/-- Child outcomes are first-class diagnostics. This does not label a raw
request executable when a downstream resolver reports an obstruction. -/
structure ChildRequests where
  core : Blocks.BiplexCoreFamily.Resolution
  real : BiRealUnscr4x.Compilation
  direct : FftDirectFamily.RequestOutcome
  unscrambler : Option FftUnscrambler.Plan

def childRequests (p : Parameters) : ChildRequests :=
  { core := Blocks.BiplexCoreFamily.resolve (coreParameters p),
    real := BiRealUnscr4x.compile (realParameters p),
    direct := FftDirectFamily.buildRequest (FftDirectFamily.activeContext (directParameters p))
      (directParameters p),
    unscrambler := if effectiveUnscramble p then some (FftUnscrambler.plan (unscramblerParameters p)) else none }

/-- A reason applies exactly when its guard holds and all preceding guards fail.
The empty list selects the specified success plan. This relation does not run the initializer. -/
def FirstMatchingOutcome (result fallback : RequestOutcome) :
    List (Prop × RequestOutcome) → Prop
  | [] => fallback = result
  | (guard, reason) :: rest =>
    (guard ∧ reason = result) ∨ (¬guard ∧ FirstMatchingOutcome result fallback rest)

/-- Ordered outcomes of the exact-integer frontend. Source interpretation of the lane
and legacy binary-point operations requires Binary64ExactConfigArithmetic.
The last alternative fixes every child request and wrapper delay. -/
def SourceOutcome (c : InitializationContext) (p : Parameters) (result : RequestOutcome) : Prop :=
  FirstMatchingOutcome result (.planned (requestedPlan p))
    [(c.inLibrary = true, .preserved .library),
     (c.explicitFftSize = some 0, .preserved .explicitZero),
     (c.hasNStreamsParameter = false, .failed .obsoleteBlock),
     (c.correctMask = false, .failed .wrongMask),
     (p.fftSize ≤ 0, .failed .invalidFFTSize),
     (p.nInputs < 1, .failed .invalidParallelExponent),
     (p.nStreams ≤ 0, .failed .invalidStreams),
     (biplexStages p < 2, .failed .biplexTooSmall),
     (¬LaneMultiple p, .failed .laneMultiplicity),
     (badUnscrambler p = true, .failed .unsupportedUnscrambler),
     (c.sameStateError = true, .failed .sameStateError),
     (c.sameState = true, .preserved .unchanged),
     (badFormat p = true, .failed .invalidFloatWidth),
     (badMultiplier p = true, .failed .invalidMultiplier),
     (shortSchedule p = true, .failed .hardcodedScheduleIndex),
     (p.inputLatency < 0, .failed .negativeInputPipeline),
     (p.biplexDirectLatency < 0, .failed .negativeInterstagePipeline),
     (effectiveInputWidth p ≤ 0, .geometryBoundary .nonpositiveInputWidth),
     (biplexWidth p ≤ 0, .geometryBoundary .nonpositiveBiplexBusWidth)]

private theorem conditional_outcome_iff (guard : Prop) [Decidable guard]
    (hit later result : RequestOutcome) :
    (if guard then hit else later) = result ↔
      (guard ∧ hit = result) ∨ (¬guard ∧ later = result) := by
  by_cases h : guard <;> simp [h]

/-- Exhaustive for model inputs, including those outside binary64 correspondence. -/
theorem configurations_exhaustive (context : InitializationContext) (p : Parameters)
    (result : RequestOutcome) : buildRequest context p = result ↔ SourceOutcome context p result := by
  have negated (value : Bool) : ((!value) = true) ↔ value = false := by
    cases value <;> decide
  simp only [buildRequest, checkGeometry, afterGeometry, conditional_outcome_iff, SourceOutcome,
    FirstMatchingOutcome, negated,
    decide_eq_false_iff_not]

theorem all_mask_parameters_represented : publicMaskParameters =
    ["n_streams", "FFTSize", "n_inputs", "input_bit_width", "bin_pt_in",
   "coeff_bit_width", "unscramble", "async", "floating_point", "float_type",
   "exp_width", "frac_width", "add_latency", "mult_latency", "bram_latency",
   "conv_latency", "input_latency", "biplex_direct_latency", "add_pipe_latency",
   "mult_pipe_latency", "quantization", "overflow", "delays_bit_limit",
   "coeffs_bit_limit", "coeff_sharing", "coeff_decimation", "coeff_generation",
   "cal_bits", "n_bits_rotation", "mult_spec", "max_fanout", "bitgrowth",
   "max_bits", "hardcode_shifts", "shift_schedule", "dsp48_adders"] := rfl

theorem mask_and_initializer_defaults_distinct :
    libraryDefaults.fftSize = -1 ∧ initializerDefaults.fftSize = 6 ∧
    libraryDefaults.binPtIn = -1 ∧ initializerDefaults.binPtIn = 17 ∧
    libraryDefaults.addLatency = 4 ∧ initializerDefaults.addLatency = 1 ∧
    libraryDefaults.convLatency = 1 ∧ initializerDefaults.convLatency = 0 ∧
    libraryDefaults.coeffsBitLimit = 9 ∧ initializerDefaults.coeffsBitLimit = 8 ∧
    libraryDefaults.shiftSchedule = [] ∧ initializerDefaults.shiftSchedule.length = 6 := by decide

theorem library_guard_precedes_everything (context : InitializationContext) (p : Parameters) :
    buildRequest { context with inLibrary := true } p = .preserved .library := by
  simp [buildRequest]

theorem explicit_zero_precedes_legacy_check (context : InitializationContext) (p : Parameters) :
    buildRequest { context with
      inLibrary := false, explicitFftSize := some 0,
      hasNStreamsParameter := false } p = .preserved .explicitZero := by simp [buildRequest]

theorem obsolete_precedes_cache (context : InitializationContext) (p : Parameters)
    (h : context.explicitFftSize ≠ some 0) :
    buildRequest { context with
      inLibrary := false, hasNStreamsParameter := false,
      sameState := true } p = .failed .obsoleteBlock := by simp [buildRequest, h]

theorem mask_precedes_cache (context : InitializationContext) (p : Parameters)
    (h : context.explicitFftSize ≠ some 0) :
    buildRequest { context with
      inLibrary := false, hasNStreamsParameter := true,
      sameStateError := false, sameState := true, correctMask := false } p = .failed .wrongMask := by
  simp [buildRequest, h]

theorem single_parallel_exponent_disables_unscrambler (p : Parameters)
    (h : p.nInputs = 1) : effectiveUnscramble p = false := by
  simp [effectiveUnscramble, h]

theorem fixed_input_width (p : Parameters) (h : p.floating = false) :
    effectiveInputWidth p = p.inputBitWidth := by simp [effectiveInputWidth, h]

theorem single_float_input_width (p : Parameters) (h : p.floating = true)
    (single : p.floatSelection ≠ 2) : effectiveInputWidth p = 32 := by
  simp [effectiveInputWidth, selectedExpWidth, selectedFracWidth, h, single]

theorem custom_float_input_width (p : Parameters) (h : p.floating = true)
    (custom : p.floatSelection = 2) : effectiveInputWidth p = p.expWidth + p.fracWidth := by
  simp [effectiveInputWidth, selectedExpWidth, selectedFracWidth, h, custom]

theorem invalid_code_rejected (code : Rat)
    (zero : code ≠ 0) (one : code ≠ 1) (two : code ≠ 2) :
    coreMultiplierCode code = -1 ∧ FftDirectFamily.validMultiplier code = false := by
  simp [coreMultiplierCode, FftDirectFamily.validMultiplier, zero, one, two]

theorem floating_widths (p : Parameters) (h : p.floating = true) :
    effectiveBinaryPoint p = 0 ∧ effectiveGrowth p = false ∧
    biplexWidth p = effectiveInputWidth p ∧ finalWidth p = effectiveInputWidth p := by
  simp [effectiveBinaryPoint, effectiveGrowth, biplexWidth, finalWidth, h]

theorem shift_quotient_exact (code : Rat) : coreShiftCode code = 1 ↔ code = 1 := by
  by_cases h : code = 1 <;> simp [coreShiftCode, h]

/-- Named projections insulate the executable layer from the frontend tuple. -/
theorem ready_input_width_positive (p : Parameters) (h : ReadyForChildren p) :
    0 < effectiveInputWidth p := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, hw, _⟩
  exact hw

theorem ready_biplex_width_positive (p : Parameters) (h : ReadyForChildren p) :
    0 < biplexWidth p := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, hw⟩
  exact hw

theorem ready_interface_alias_free (p : Parameters) (_h : ReadyForChildren p) :
    AliasFreeInterface p := all_names_unique p

theorem ready_streams_positive (p : Parameters) (h : ReadyForChildren p) :
    0 < p.nStreams := h.1

theorem ready_parallel_exponent_positive (p : Parameters) (h : ReadyForChildren p) :
    1 ≤ p.nInputs := h.2.1

theorem ready_biplex_exponent_lower_bound (p : Parameters) (h : ReadyForChildren p) :
    2 ≤ biplexStages p := h.2.2.1

end Casper.FftWidebandReal
