import CasperLean.Blocks.BiplexCoreFamilyConfig
import CasperLean.Blocks.BiplexCplxUnscramblerFamilyConfig
import CasperLean.Blocks.FftDirectFamilyConfig
import CasperLean.Blocks.FftUnscramblerStructure

/-!
Resolved planning for the pinned `casper_library_ffts/fft` initializer and
SID15 mask. Signed integer dimensions and exact rational multiplier/schedule
entries are retained until their individual source or child boundaries.
The initializer recovers max_bits from the workspace, preserves unchanged
drawings and uses the shared collision-aware stream-port helper.
This module specifies fresh child-mask defaults. Reused child properties and
raw MATLAB expression evaluation are separate correspondence boundaries.
-/
namespace Casper.FftFamily

structure Parameters where
  nStreams : Int := 1
  fftSize : Int := 6
  nInputs : Int := 2
  inputBitWidth : Int := 18
  binPtIn : Int := 17
  coeffBitWidth : Int := 18
  async : Bool := false
  unscramble : Bool := true
  addLatency : Int := 1
  multLatency : Int := 2
  bramLatency : Int := 2
  convLatency : Int := 1
  quantization : String := "Round  (unbiased: +/- Inf)"
  overflow : String := "Saturate"
  delaysBitLimit : Int := 8
  coeffsBitLimit : Int := 9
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
  { fftSize := -1, binPtIn := -1, shiftSchedule := [] }

/-- An explicit argument wins over the evaluated workspace value. -/
def maskWidth (explicit workspace : Option Int) : Int :=
  (explicit.orElse fun _ => workspace).getD initializerDefaults.maxBits

def maskInvocation (p : Parameters) : Parameters :=
  { p with maxBits := maskWidth none (some p.maxBits) }

/-- The GUI callback forces latency2 when DSP48 adders are selected. -/
def applyDsp48Callback (p : Parameters) : Parameters :=
  if p.dsp48Adders then { p with addLatency := 2 } else p

def publicMaskParameters : List String :=
  ["n_streams", "FFTSize", "n_inputs", "input_bit_width", "bin_pt_in",
   "coeff_bit_width", "async", "unscramble", "add_latency", "mult_latency",
   "bram_latency", "conv_latency", "quantization", "overflow", "delays_bit_limit",
   "coeffs_bit_limit", "coeff_sharing", "coeff_decimation", "coeff_generation",
   "cal_bits", "n_bits_rotation", "max_fanout", "mult_spec", "bitgrowth", "max_bits",
   "hardcode_shifts", "shift_schedule", "dsp48_adders"]

def maskQuantizationOptions : List String :=
  ["Truncate", "Round  (unbiased: +/- Inf)", "Round  (unbiased: Even Values)"]

def maskOverflowOptions : List String := ["Wrap", "Saturate", "Error"]

def gap (p : Parameters) : Int := p.fftSize - p.nInputs
def lanes (p : Parameters) : Nat := 2 ^ p.nInputs.toNat
def streams (p : Parameters) : Nat := p.nStreams.toNat
def dataPorts (p : Parameters) : Nat := streams p * lanes p
def biplexLanes (p : Parameters) : Nat := streams p * 2 ^ (p.nInputs - 1).toNat

def effectiveBinPt (p : Parameters) : Int :=
  if p.binPtIn = -1 then p.inputBitWidth - 1 else p.binPtIn

def directWidth (p : Parameters) : Int :=
  if p.bitgrowth then min p.maxBits (p.inputBitWidth + gap p) else p.inputBitWidth

def finalWidth (p : Parameters) : Int :=
  if p.bitgrowth then min p.maxBits (p.inputBitWidth + p.fftSize) else p.inputBitWidth

/-- The contiguous binary64 integer range, including both endpoints. -/
def binary64ExactInt (value : Int) : Bool := decide (value.natAbs ≤ 9007199254740992)

/-- Normalize to exactly FFTSize entries before membership testing. -/
def normalizedMultipliers (p : Parameters) : List Rat :=
  FftDirectFamily.normalizeMultiplierCodes p.fftSize.toNat p.multSpec

def biplexMultipliers (p : Parameters) : List Rat :=
  (normalizedMultipliers p).take (gap p).toNat

def directMultipliers (p : Parameters) : List Rat :=
  (normalizedMultipliers p).drop (gap p).toNat

/-- Out-of-domain values have a disjoint representation. They fail the
parent check before reaching the biplex child. -/
def coreMultiplierCode (value : Rat) : Int :=
  if value = 0 then 0 else if value = 1 then 1 else if value = 2 then 2 else -1

def coreShiftCode (value : Rat) : Int := if value = 1 then 1 else 0

def sourceMultiplierChoice (value : Rat) : Blocks.BiplexCoreFamily.Multiplier :=
  if value = 0 then ⟨false, false⟩
  else if value = 1 then ⟨false, true⟩ else ⟨true, false⟩

/-- Evaluated record fields once membership validation has succeeded. -/
def sourceMultiplierChoices (values : List Rat) : List Blocks.BiplexCoreFamily.Multiplier :=
  values.map sourceMultiplierChoice

def biplexShifts (p : Parameters) : List Rat :=
  if p.hardcodeShifts then p.shiftSchedule.take (gap p).toNat
  else List.replicate (gap p).toNat 1

def directShifts (p : Parameters) : List Rat :=
  if p.hardcodeShifts then
    (p.shiftSchedule.drop (gap p).toNat).take p.nInputs.toNat
  else List.replicate p.nInputs.toNat 1

/-- A rejected normalized selector is diagnosed before indexing the shifts.
Shifts remain exact evaluated values across the precision-17 boundary. -/
def invalidSelector (p : Parameters) : Option Nat :=
  FftDirectFamily.firstInvalidMultiplier (normalizedMultipliers p)

def validSelectors (p : Parameters) : Bool := (invalidSelector p).isNone

def coreParameters (p : Parameters) : Blocks.BiplexCoreFamily.Parameters :=
  { nInputs := (biplexLanes p : Int), fftSize := gap p,
    inputBitWidth := p.inputBitWidth, binPtIn := effectiveBinPt p,
    coeffBitWidth := p.coeffBitWidth, floating := false,
    floatSelection := Blocks.BiplexCoreFamily.libraryDefaults.floatSelection,
    expWidth := 8, fracWidth := 24, async := p.async,
    addLatency := p.addLatency, multLatency := p.multLatency,
    bramLatency := p.bramLatency, convLatency := p.convLatency,
    addPipeLatency := 0, multPipeLatency := 0,
    quantization := p.quantization, overflow := p.overflow,
    delaysBitLimit := p.delaysBitLimit, coeffsBitLimit := p.coeffsBitLimit,
    coeffSharing := p.coeffSharing, coeffDecimation := p.coeffDecimation,
    maxFanout := p.maxFanout,
    multSpec := (biplexMultipliers p).map coreMultiplierCode,
    bitgrowth := p.bitgrowth, maxBits := p.maxBits,
    hardcodeShifts := p.hardcodeShifts,
    shiftSchedule := (biplexShifts p).map coreShiftCode,
    dsp48Adders := p.dsp48Adders }

def directParameters (p : Parameters) : FftDirectFamily.Parameters :=
  { nStreams := p.nStreams, fftSize := p.nInputs, inputBitWidth := directWidth p,
    binPtIn := effectiveBinPt p, coeffBitWidth := p.coeffBitWidth,
    mapTail := true, largerFftSize := p.fftSize, startStage := gap p + 1,
    async := p.async, addLatency := p.addLatency, multLatency := p.multLatency,
    bramLatency := p.bramLatency, convLatency := p.convLatency,
    addPipeLatency := 0, multPipeLatency := 0,
    quantization := p.quantization, overflow := p.overflow,
    coeffsBitLimit := p.coeffsBitLimit, coeffSharing := p.coeffSharing,
    coeffDecimation := p.coeffDecimation, coeffGeneration := p.coeffGeneration,
    floating := false, floatSelection := FftDirectFamily.libraryDefaults.floatSelection,
    expWidth := 8, fracWidth := 24,
    calBits := p.calBits, rotationBits := p.rotationBits, maxFanout := p.maxFanout,
    multSpec := directMultipliers p, bitgrowth := p.bitgrowth, maxBits := p.maxBits,
    hardcodeShifts := p.hardcodeShifts, shiftSchedule := directShifts p,
    dsp48Adders := p.dsp48Adders }

def bcuParameters (p : Parameters) : BiplexCplxUnscrambler.RawParameters :=
  { fftSize := gap p, bramLatency := p.bramLatency, coeffsBitLimit := p.coeffsBitLimit,
    asyncText := if p.async then "on" else "off" }

/-- coeffsBitLimit=0 and fixed-point mode come from the fresh SID21 mask;
the fft parent does not override them. The initializer fallback is different. -/
def unscramblerParameters (p : Parameters) : FftUnscrambler.Parameters :=
  { fftSize := p.fftSize, logLanes := p.nInputs, streams := p.nStreams,
    bits := finalWidth p, floatingPoint := 0, floatType := 1,
    exponentWidth := 8, fractionWidth := 24,
    bramLatency := p.bramLatency, coeffsBitLimit := 0, async := p.async }

/-- Within the contiguous binary64 range there are at most sixteen decimal
digits. A sixteen-digit integer survives fifteen-digit formatting exactly
when its units digit is zero. This also covers signed num2str arguments. -/
def serializedScalarExact (value : Int) : Bool :=
  binary64ExactInt value && decide (value.natAbs < 10 ^ 15 ∨ value.natAbs % 10 = 0)

/-- The repaired expanders use integer offsets and decimal width fields.
Enforce the common signed Slice bound for each represented uniform bus. -/
def expanderArithmeticExact (width : Int) (count : Nat) : Bool :=
  decide (0 ≤ width ∧ width.toNat * count ≤ 2147483647)

/-- Sufficient bounds for packed buses and forwarded child scalar fields. -/
def childWidthArithmeticExact (p : Parameters) : Bool :=
  let pairs := biplexLanes p
  let direct := directParameters p
  let stageWidth := max p.inputBitWidth.natAbs (max (directWidth p).natAbs (finalWidth p).natAbs)
  let component := stageWidth + p.coeffBitWidth.natAbs + p.rotationBits.natAbs + 4
  let point := (effectiveBinPt p).natAbs + p.coeffBitWidth.natAbs + 2
  expanderArithmeticExact (2 * p.inputBitWidth) pairs &&
    expanderArithmeticExact (2 * directWidth p) pairs &&
    expanderArithmeticExact (2 * FftDirectFamily.finalComponentWidth direct) (streams p) &&
    (!p.unscramble || expanderArithmeticExact (2 * finalWidth p) (streams p)) &&
    decide (4 * pairs * component + 2 < 10 ^ 15 ∧ point < 10 ^ 15) &&
    expanderArithmeticExact (gap p) (lanes p)

/-- Evaluate reorder_init's two additions in source order. The BCU uses the
fresh one-input reorder with zero fanout and double buffering disabled.
SID21 supplies its own fanout and explicitly requests double_buffer=0. -/
def reorderDelayExact (bram doubleBuffer fanout : Int) : Bool :=
  binary64ExactInt (bram + 2 * doubleBuffer) &&
    serializedScalarExact (bram + 2 * doubleBuffer + fanout) &&
    serializedScalarExact (bram + fanout)

/-- With a non-power-of-two base, independently rounded logarithms can
put a higher integral power just above its exact exponent. The bounded
power search is only needed for loads greater than the base. -/
def fanLogExact (base load : Nat) : Bool :=
  if load ≤ base then true
  else
    let exponent := Blocks.FftStageNFamily.powerCeilingAux base load 53 1
    decide (base ^ exponent ≠ load)

/-- Keep the integer BRAM estimates and fanout numerators far enough from
adjacent log boundaries. Power-of-two bases have exact integral logarithms.
For other bases, check both possible load sources without enumerating lanes. -/
def stageFanoutArithmeticExact (p : Parameters) : Bool :=
  let pairs := biplexLanes p
  let coreWidth := max p.inputBitWidth.natAbs (directWidth p).natAbs
  let base := p.maxFanout.toNat
  let powerBase := decide (2 ^ base.log2 = base)
  let core := coreParameters p
  decide (0 < base ∧ 4 * pairs * max 1 coreWidth ≤ 2 ^ 40) &&
    (powerBase || fanLogExact base pairs) &&
    (List.range (min p.fftSize.toNat (gap p).toNat)).all (fun index =>
      let stage := Blocks.BiplexCoreFamily.stageParameters core index true false
      -- A selected BRAM divides the data width by one of 1, 2, 4, 9, 18, 36.
      (decide (Blocks.BiplexCoreFamily.delayChoice core index ≠ true) ||
        decide (Blocks.FftStageNFamily.dataPathWidth stage % 9 = 0)) &&
      (powerBase || fanLogExact base (Blocks.FftStageNFamily.initialBramCount stage)))

/-- A sufficient bound on every smaller integer delay and its decimal
serialization. The fanout check visits stage parameters without building tables or maps.
Each stage has a buffer, twiddle and butterfly tail. Fanout and mux delays
are bounded by the binary64 exponent limit plus fixed pipeline registers.
Four copies of the latency inputs bound the sums across these paths. The
frame term covers storage depths, map alignment and transposer delays. -/
def childDelayArithmeticExact (p : Parameters) : Bool :=
  let final := FftUnscrambler.reorderParameters (unscramblerParameters p)
  let latency := p.addLatency.natAbs + p.multLatency.natAbs + p.convLatency.natAbs + p.bramLatency.natAbs
  let frame : Nat := 2 ^ p.fftSize.toNat
  let stageBound := frame + 4 * (latency + 64)
  reorderDelayExact p.bramLatency 0 0 &&
    (!p.unscramble || (decide ((2 * finalWidth p * p.nInputs).natAbs ≤ 2 ^ 45) &&
      reorderDelayExact final.bramLatency final.doubleBuffer final.fanoutLatency)) &&
    decide ((p.fftSize.toNat + 2) * stageBound < 10 ^ 15) && stageFanoutArithmeticExact p

/-- On positive root geometry, ports + 3 bounds parent/wrapper port numbers.
220 + 60 * (ports + 2) bounds the varying loop-dependent layout coordinates
and their intermediate products. Fixed coordinates such as x = 755 are
small exact integers. Division of a flattened index by two is exact. -/
def scalarArithmeticExact (p : Parameters) : Bool :=
  if p.fftSize > 53 ∨ p.nInputs > 53 then false
  else
    let ports : Int := dataPorts p
    let add := if p.dsp48Adders then 2 else p.addLatency
    let scalars : List Int :=
      [p.nStreams, p.fftSize, p.nInputs, p.inputBitWidth, p.binPtIn, p.coeffBitWidth,
       p.addLatency, p.multLatency, p.bramLatency, p.convLatency, p.delaysBitLimit,
       p.coeffsBitLimit, p.calBits, p.rotationBits, p.maxFanout, p.maxBits,
       effectiveBinPt p, gap p, gap p + 1, directWidth p, finalWidth p]
    scalars.all serializedScalarExact &&
      decide (-1074 ≤ p.coeffsBitLimit ∧ p.coeffsBitLimit ≤ 1023) &&
      decide (0 ≤ p.inputBitWidth ∧ 0 ≤ directWidth p ∧
        (p.inputBitWidth = 0 → directWidth p = 0)) &&
      -- Wide ROM words are split by the repaired coefficient generator.
      decide (1 ≤ p.coeffBitWidth) &&
      -- The fallback only generates for k + calBits < gap, with k = ceil(log2
      -- (mult + add + conv + 1)). The oscillator also evaluates 2^calBits alone.
      (!p.coeffGeneration || decide (-1074 ≤ p.calBits ∧ p.calBits ≤ 1023 ∧
        0 < p.multLatency + add + p.convLatency + 1 ∧ 0 < p.multLatency + p.convLatency + 5)) &&
      -- A compared BRAM estimate divides by 18432 = 9 * 2^11. Otherwise
      -- bypass the estimate comparisons or bound every lookup volume by the limit.
      (decide (p.coeffBitWidth % 9 = 0) || (!p.coeffSharing && !p.coeffDecimation) ||
        decide (gap p + 1 + (FeedbackOsc.ceilingLogTwo p.coeffBitWidth.toNat : Int) ≤ p.coeffsBitLimit)) &&
      decide (ports + 3 < 10 ^ 15) && binary64ExactInt (220 + 60 * (ports + 2)) &&
      (!p.bitgrowth || (binary64ExactInt (p.inputBitWidth + gap p) &&
        binary64ExactInt (p.inputBitWidth + p.fftSize))) &&
      childWidthArithmeticExact p && childDelayArithmeticExact p

def dataPortName (p : Parameters) (stem : String) (stream lane : Nat) : String :=
  FftDirectFamily.portLabel (directParameters p) stem stream lane

def inputDataPort (p : Parameters) (stream lane : Nat) : Nat :=
  3 + stream * lanes p + lane

def outputDataPort (p : Parameters) (stream lane : Nat) : Nat :=
  2 + stream * lanes p + lane

def AliasFreeInterface (p : Parameters) : Prop :=
  FftDirectFamily.AliasFreeInterface (directParameters p)

theorem all_labels_injective (p : Parameters) : AliasFreeInterface p :=
  FftDirectFamily.all_ports_injective _

instance aliasFreeInterfaceDecidable (p : Parameters) : Decidable (AliasFreeInterface p) :=
  isTrue (all_labels_injective p)

def ScheduleAvailable (p : Parameters) : Prop :=
  p.hardcodeShifts = false ∨ p.fftSize.toNat ≤ p.shiftSchedule.length

instance scheduleAvailableDecidable (p : Parameters) : Decidable (ScheduleAvailable p) :=
  inferInstanceAs (Decidable (p.hardcodeShifts = false ∨
    p.fftSize.toNat ≤ p.shiftSchedule.length))

def badUnscrambler (p : Parameters) : Bool :=
  p.unscramble && decide (p.fftSize < 2 * p.nInputs ∨ p.fftSize - 2 ≤ p.nInputs)

/-- Root construction requirements, including pre-draw biplex stage count and
unscrambler geometry guards hoisted before `delete_lines` in `fft_init.m`. -/
def FreshReady (p : Parameters) : Prop :=
  0 < p.nInputs ∧ p.nInputs < p.fftSize ∧ 0 < p.nStreams ∧
    scalarArithmeticExact p = true ∧ ScheduleAvailable p ∧ AliasFreeInterface p ∧
    validSelectors p = true ∧ 2 ≤ gap p ∧ badUnscrambler p = false

instance freshReadyDecidable (p : Parameters) : Decidable (FreshReady p) :=
  inferInstanceAs (Decidable (0 < p.nInputs ∧ p.nInputs < p.fftSize ∧
    0 < p.nStreams ∧ scalarArithmeticExact p = true ∧ ScheduleAvailable p ∧
    AliasFreeInterface p ∧ validSelectors p = true ∧ 2 ≤ gap p ∧ badUnscrambler p = false))

structure Port where
  number : Nat
  name : String
  deriving DecidableEq

def inputPorts (p : Parameters) : List Port :=
  [⟨1, "sync"⟩, ⟨2, "shift"⟩] ++
    (List.range (streams p)).flatMap (fun s =>
      (List.range (lanes p)).map (fun n => ⟨inputDataPort p s n, dataPortName p "in" s n⟩)) ++
    if p.async then [⟨dataPorts p + 3, "en"⟩] else []

def outputPorts (p : Parameters) : List Port :=
  [⟨1, "sync_out"⟩] ++
    (List.range (streams p)).flatMap (fun s =>
      (List.range (lanes p)).map (fun n => ⟨outputDataPort p s n, dataPortName p "out" s n⟩)) ++
    [⟨dataPorts p + 2, "of"⟩] ++
    if p.async then [⟨dataPorts p + 3, "dvalid"⟩] else []

structure Plan where
  source : Parameters
  inputs : List Port
  outputs : List Port
  core : Blocks.BiplexCoreFamily.Parameters
  direct : FftDirectFamily.Parameters
  bcu : BiplexCplxUnscrambler.RawParameters
  finalUnscrambler : Option FftUnscrambler.Parameters
  shiftBit : Int
  shiftWidth : Int
  overflowLatency : Nat

def requestedPlan (p : Parameters) : Plan :=
  ⟨p, inputPorts p, outputPorts p, coreParameters p, directParameters p,
    bcuParameters p, if p.unscramble then some (unscramblerParameters p) else none,
    gap p, p.nInputs, 1⟩

inductive ParentError
  | useFftDirect
  | useFftBiplex
  | biplexTooSmall
  | unsupportedUnscrambler
  | invalidMultiplier (stage : Nat)
  deriving DecidableEq

inductive Boundary
  | integerGeometry (fftSize laneExponent streams : Int)
  | nonpositiveStreams (streams : Int)
  | scalarArithmetic
  | shortSchedule (required available : Nat)
  deriving DecidableEq

inductive FreshPlan
  | error (reason : ParentError)
  | boundary (reason : Boundary)
  | planned (plan : Plan)

/-- Literal top-level errors precede adapter boundaries. Boundary order does
not claim an otherwise unspecified MATLAB or vendor exception order. -/
def freshPlan (p : Parameters) : FreshPlan :=
  if p.nInputs = p.fftSize then .error .useFftDirect
  else if p.nInputs = 0 then .error .useFftBiplex
  else if p.nInputs < 0 ∨ p.fftSize < p.nInputs then
    .boundary (.integerGeometry p.fftSize p.nInputs p.nStreams)
  else if gap p < 2 then .error .biplexTooSmall
  else if badUnscrambler p then .error .unsupportedUnscrambler
  else if p.nStreams ≤ 0 then .boundary (.nonpositiveStreams p.nStreams)
  else if scalarArithmeticExact p then
    if validSelectors p then
      if ¬ ScheduleAvailable p then .boundary (.shortSchedule p.fftSize.toNat p.shiftSchedule.length)
      else .planned (requestedPlan p)
    else .error (.invalidMultiplier ((invalidSelector p).getD 0 + 1))
  else .boundary .scalarArithmetic

structure InitializationContext where
  inLibrary : Bool := false
  suppliedFFTSize : Option Int := none
  hasStreamsField : Bool := true
  sameStateError : Bool := false
  cacheHit : Bool := false
  maskMatches : Bool := true
  deriving DecidableEq

inductive InitializationOutcome
  | libraryNoop
  | zeroNoop
  | obsoleteBlockError
  | cacheError
  | cacheNoop
  | maskError
  | redraw (plan : FreshPlan)

def callback (ctx : InitializationContext) (p : Parameters) : InitializationOutcome :=
  if ctx.inLibrary then .libraryNoop
  else if ctx.suppliedFFTSize = some 0 then .zeroNoop
  else if !ctx.hasStreamsField then .obsoleteBlockError
  else if ctx.sameStateError then .cacheError
  else if ctx.cacheHit then .cacheNoop
  else if !ctx.maskMatches then .maskError
  else .redraw (freshPlan p)

def activeContext (p : Parameters) : InitializationContext :=
  { suppliedFFTSize := some p.fftSize }

def numberedPort (p : Parameters) (first : Nat) (stem : String) (s n : Nat) : Port :=
  ⟨first + s * lanes p + n, dataPortName p stem s n⟩

/-- The outer loop enumerates streams and the inner loop enumerates lanes. -/
def numberedPorts (p : Parameters) (first : Nat) (stem : String) : List Port :=
  FftUnscrambler.sourceGrid (streams p) (lanes p) (numberedPort p first stem)

def asyncPorts (p : Parameters) (name : String) : List Port :=
  if p.async then [⟨dataPorts p + 3, name⟩] else []

structure PublicPortLayout (p : Parameters) (plan : Plan) : Prop where
  inputs : plan.inputs = ⟨1, "sync"⟩ :: ⟨2, "shift"⟩ ::
    (numberedPorts p 3 "in" ++ asyncPorts p "en")
  outputs : plan.outputs = ⟨1, "sync_out"⟩ ::
    (numberedPorts p 2 "out" ++ (⟨dataPorts p + 2, "of"⟩ :: asyncPorts p "dvalid"))

structure ChildPortWidths (p : Parameters) (plan : Plan) : Prop where
  coreWidth : plan.core.inputBitWidth = p.inputBitWidth
  corePoint : plan.core.binPtIn = effectiveBinPt p
  directWidthEq : plan.direct.inputBitWidth = directWidth p
  directPoint : plan.direct.binPtIn = effectiveBinPt p
  finalBits : plan.finalUnscrambler.map (·.bits) =
    (if p.unscramble then some (finalWidth p) else none)

/-- Independent structural claims use literal arithmetic and source mapping;
they do not define the circuit's runtime output by its execution function. -/
def StructuralContract (p : Parameters) (plan : Plan) : Prop :=
  PublicPortLayout p plan ∧ ChildPortWidths p plan ∧
  plan.source = p ∧
  plan.core.nInputs = (streams p * 2 ^ (p.nInputs - 1).toNat : Nat) ∧
  plan.core.fftSize = p.fftSize - p.nInputs ∧
  plan.direct.nStreams = p.nStreams ∧ plan.direct.fftSize = p.nInputs ∧
  plan.direct.mapTail = true ∧ plan.direct.largerFftSize = p.fftSize ∧
  plan.direct.startStage = p.fftSize - p.nInputs + 1 ∧
  plan.bcu.fftSize = p.fftSize - p.nInputs ∧
  plan.shiftBit = p.fftSize - p.nInputs ∧ plan.shiftWidth = p.nInputs ∧
  plan.overflowLatency = 1 ∧
  plan.finalUnscrambler =
    (if p.unscramble then some (unscramblerParameters p) else none)

theorem all_mask_parameters_represented : publicMaskParameters.length = 28 := by decide

theorem mask_defaults_distinguished :
    libraryDefaults.fftSize = -1 ∧ initializerDefaults.fftSize = 6 ∧
    libraryDefaults.binPtIn = -1 ∧ initializerDefaults.binPtIn = 17 ∧
    libraryDefaults.shiftSchedule = [] ∧
    initializerDefaults.shiftSchedule = [1, 1, 1, 1, 1, 1] := by decide

theorem mask_max_bits_forwarded (p : Parameters) :
    (maskInvocation p).maxBits = p.maxBits ∧
    (coreParameters (maskInvocation p)).maxBits = p.maxBits ∧
    (directParameters (maskInvocation p)).maxBits = p.maxBits := ⟨rfl, rfl, rfl⟩

theorem max_bits_priority (explicit workspace : Int) :
    maskWidth (some explicit) (some workspace) = explicit ∧
    maskWidth none (some workspace) = workspace ∧ maskWidth none none = 19 :=
  ⟨rfl, rfl, rfl⟩

theorem dsp48_callback_forces_two (p : Parameters) :
    (applyDsp48Callback { p with dsp48Adders := true }).addLatency = 2 := by
  simp [applyDsp48Callback]

theorem compatibility_binary_point (p : Parameters) :
    effectiveBinPt { p with binPtIn := -1 } = p.inputBitWidth - 1 := by
  simp [effectiveBinPt]

theorem width_mode_partition (p : Parameters) :
    directWidth { p with bitgrowth := false } = p.inputBitWidth ∧
    finalWidth { p with bitgrowth := false } = p.inputBitWidth ∧
    directWidth { p with bitgrowth := true } =
      min p.maxBits (p.inputBitWidth + (p.fftSize - p.nInputs)) ∧
    finalWidth { p with bitgrowth := true } = min p.maxBits (p.inputBitWidth + p.fftSize) := by
  simp [directWidth, finalWidth, gap]

theorem structural_contract (p : Parameters) : StructuralContract p (requestedPlan p) := by
  refine ⟨⟨?_, ?_⟩, ⟨rfl, rfl, rfl, rfl, ?_⟩, ?_⟩
  · simp [requestedPlan, inputPorts, numberedPorts, FftUnscrambler.sourceGrid,
      inputDataPort, dataPortName, asyncPorts]
    rfl
  · simp [requestedPlan, outputPorts, numberedPorts, FftUnscrambler.sourceGrid,
      outputDataPort, dataPortName, asyncPorts]
    rfl
  · cases enabled : p.unscramble <;> simp [requestedPlan, enabled, unscramblerParameters]
  · simp [requestedPlan, coreParameters, directParameters, bcuParameters, biplexLanes, gap]

theorem numbered_ports_length (p : Parameters) (first : Nat) (stem : String) :
    (numberedPorts p first stem).length = dataPorts p :=
  FftUnscrambler.sourceGrid_length (streams p) (lanes p) (numberedPort p first stem)

theorem public_port_counts (p : Parameters) (plan : Plan) (h : StructuralContract p plan) :
    plan.inputs.length = dataPorts p + 2 + (if p.async then 1 else 0) ∧
    plan.outputs.length = dataPorts p + 2 + (if p.async then 1 else 0) := by
  cases ha : p.async <;>
    simp [h.1.inputs, h.1.outputs, numbered_ports_length, asyncPorts, ha,
      Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] <;> omega

theorem indexed_public_ports (p : Parameters) (plan : Plan) (h : StructuralContract p plan)
    (s n : Nat) (hs : s < streams p) (hn : n < lanes p) :
    plan.inputs[s * lanes p + n + 2]? =
      some ⟨3 + s * lanes p + n, dataPortName p "in" s n⟩ ∧
    plan.outputs[s * lanes p + n + 1]? =
      some ⟨2 + s * lanes p + n, dataPortName p "out" s n⟩ := by
  have bound (first : Nat) (stem : String) :
      s * lanes p + n < (numberedPorts p first stem).length := by
    rw [numbered_ports_length]
    exact FftUnscrambler.grid_offset_lt _ _ _ _ hs hn
  rw [h.1.inputs, h.1.outputs]
  constructor
  · change (numberedPorts p 3 "in" ++ asyncPorts p "en")[s * lanes p + n]? = _
    rw [List.getElem?_append_left (bound 3 "in")]
    exact FftUnscrambler.sourceGrid_get _ _ (numberedPort p 3 "in") s n hs hn
  · change (numberedPorts p 2 "out" ++ (⟨dataPorts p + 2, "of"⟩ :: asyncPorts p "dvalid"))[
      s * lanes p + n]? = _
    rw [List.getElem?_append_left (bound 2 "out")]
    exact FftUnscrambler.sourceGrid_get _ _ (numberedPort p 2 "out") s n hs hn

theorem public_sideband_ports (p : Parameters) (plan : Plan) (h : StructuralContract p plan) :
    plan.outputs[dataPorts p + 1]? = some ⟨dataPorts p + 2, "of"⟩ ∧
    plan.inputs[dataPorts p + 2]? = (if p.async then some ⟨dataPorts p + 3, "en"⟩ else none) ∧
    plan.outputs[dataPorts p + 2]? = (if p.async then some ⟨dataPorts p + 3, "dvalid"⟩ else none) := by
  rw [h.1.inputs, h.1.outputs]
  have suffix (first : Nat) (stem : String) (tail : List Port) (i : Nat) :
      (numberedPorts p first stem ++ tail)[dataPorts p + i]? = tail[i]? := by
    rw [List.getElem?_append_right (by rw [numbered_ports_length]; omega), numbered_ports_length,
      show dataPorts p + i - dataPorts p = i by omega]
  let extra : List Port := ⟨dataPorts p + 2, "of"⟩ :: asyncPorts p "dvalid"
  change (numberedPorts p 2 "out" ++ extra)[dataPorts p + 0]? = _ ∧
    (numberedPorts p 3 "in" ++ asyncPorts p "en")[dataPorts p + 0]? = _ ∧
    (numberedPorts p 2 "out" ++ extra)[dataPorts p + 1]? = _
  rw [suffix 2 "out" extra 0, suffix 3 "in" _ 0, suffix 2 "out" extra 1]
  cases ha : p.async <;> simp [extra, asyncPorts, ha]

theorem planned_child_port_widths (p : Parameters) :
    ChildPortWidths p (requestedPlan p) := (structural_contract p).2.1

theorem child_arithmetic_parameters (p : Parameters) :
    (coreParameters p).inputBitWidth = p.inputBitWidth ∧
    (directParameters p).inputBitWidth = directWidth p ∧
    (coreParameters p).binPtIn = effectiveBinPt p ∧
    (directParameters p).binPtIn = effectiveBinPt p ∧
    (coreParameters p).quantization = p.quantization ∧
    (directParameters p).quantization = p.quantization ∧
    (coreParameters p).overflow = p.overflow ∧
    (directParameters p).overflow = p.overflow := by
  simp [coreParameters, directParameters]

theorem child_controls_and_latencies (p : Parameters) :
    (coreParameters p).async = p.async ∧ (directParameters p).async = p.async ∧
    (unscramblerParameters p).async = p.async ∧
    (coreParameters p).addLatency = p.addLatency ∧
    (directParameters p).addLatency = p.addLatency ∧
    (coreParameters p).multLatency = p.multLatency ∧
    (directParameters p).multLatency = p.multLatency ∧
    (coreParameters p).bramLatency = p.bramLatency ∧
    (directParameters p).bramLatency = p.bramLatency ∧
    (bcuParameters p).bramLatency = p.bramLatency ∧
    (unscramblerParameters p).bramLatency = p.bramLatency ∧
    (coreParameters p).convLatency = p.convLatency ∧
    (directParameters p).convLatency = p.convLatency := by
  simp [coreParameters, directParameters, bcuParameters, unscramblerParameters]

theorem child_implementation_parameters (p : Parameters) :
    (coreParameters p).coeffBitWidth = p.coeffBitWidth ∧
    (directParameters p).coeffBitWidth = p.coeffBitWidth ∧
    (coreParameters p).delaysBitLimit = p.delaysBitLimit ∧
    (coreParameters p).coeffsBitLimit = p.coeffsBitLimit ∧
    (directParameters p).coeffsBitLimit = p.coeffsBitLimit ∧
    (bcuParameters p).coeffsBitLimit = p.coeffsBitLimit ∧
    (coreParameters p).coeffSharing = p.coeffSharing ∧
    (directParameters p).coeffSharing = p.coeffSharing ∧
    (coreParameters p).coeffDecimation = p.coeffDecimation ∧
    (directParameters p).coeffDecimation = p.coeffDecimation ∧
    (coreParameters p).maxFanout = p.maxFanout ∧
    (directParameters p).maxFanout = p.maxFanout := by
  simp [coreParameters, directParameters, bcuParameters]

theorem direct_coefficient_generator_parameters (p : Parameters) :
    (directParameters p).coeffGeneration = p.coeffGeneration ∧
    (directParameters p).calBits = p.calBits ∧
    (directParameters p).rotationBits = p.rotationBits := by simp [directParameters]

theorem child_growth_and_shift_parameters (p : Parameters) :
    (coreParameters p).bitgrowth = p.bitgrowth ∧
    (directParameters p).bitgrowth = p.bitgrowth ∧
    (coreParameters p).maxBits = p.maxBits ∧
    (directParameters p).maxBits = p.maxBits ∧
    (coreParameters p).hardcodeShifts = p.hardcodeShifts ∧
    (directParameters p).hardcodeShifts = p.hardcodeShifts ∧
    (coreParameters p).dsp48Adders = p.dsp48Adders ∧
    (directParameters p).dsp48Adders = p.dsp48Adders ∧
    (coreParameters p).multSpec = (biplexMultipliers p).map coreMultiplierCode ∧
    (directParameters p).multSpec = directMultipliers p ∧
    (coreParameters p).shiftSchedule = (biplexShifts p).map coreShiftCode ∧
    (directParameters p).shiftSchedule = directShifts p := by
  simp [coreParameters, directParameters]

theorem fresh_child_defaults (p : Parameters) :
    (coreParameters p).floating = false ∧
    (directParameters p).floating = false ∧
    (coreParameters p).floatSelection = Blocks.BiplexCoreFamily.libraryDefaults.floatSelection ∧
    (coreParameters p).floatSelection = 2 ∧
    (directParameters p).floatSelection = FftDirectFamily.libraryDefaults.floatSelection ∧
    (directParameters p).floatSelection = 1 ∧
    (coreParameters p).addPipeLatency = 0 ∧
    (directParameters p).addPipeLatency = 0 ∧
    (coreParameters p).multPipeLatency = 0 ∧
    (directParameters p).multPipeLatency = 0 ∧
    (unscramblerParameters p).floatingPoint = 0 ∧
    (unscramblerParameters p).coeffsBitLimit = 0 := by
  simp [coreParameters, directParameters, unscramblerParameters,
    Blocks.BiplexCoreFamily.libraryDefaults, FftDirectFamily.libraryDefaults]

theorem current_shift_slice (p : Parameters) :
    (requestedPlan p).shiftBit = gap p ∧
    (requestedPlan p).shiftWidth = p.nInputs := by simp [requestedPlan]

theorem multiplier_and_schedule_split (p : Parameters) :
    biplexMultipliers p ++ directMultipliers p = normalizedMultipliers p := by
  simp [biplexMultipliers, directMultipliers]

theorem normalized_multipliers_length (p : Parameters) :
    (normalizedMultipliers p).length = p.fftSize.toNat := by
  cases hc : p.multSpec with
  | nil => simp [normalizedMultipliers, hc, FftDirectFamily.normalizeMultiplierCodes]
  | cons value rest =>
      cases rest with
      | nil => simp [normalizedMultipliers, hc, FftDirectFamily.normalizeMultiplierCodes]
      | cons next tail =>
          simp only [normalizedMultipliers, hc, FftDirectFamily.normalizeMultiplierCodes,
            List.length_take, List.length_append, List.length_replicate, List.length_cons]
          omega

theorem multiplier_partition_lengths (p : Parameters) (h : FreshReady p) :
    (biplexMultipliers p).length = (gap p).toNat ∧
    (directMultipliers p).length = p.nInputs.toNat := by
  have hp := h.1
  have hf := h.2.1
  have hg : (gap p).toNat ≤ p.fftSize.toNat := by unfold gap; omega
  have hd : p.fftSize.toNat - (gap p).toNat = p.nInputs.toNat := by unfold gap; omega
  simp [biplexMultipliers, directMultipliers, normalized_multipliers_length,
    Nat.min_eq_left hg, hd]

theorem multiplier_length_cases :
    normalizedMultipliers { initializerDefaults with fftSize := 3, multSpec := [] } = [2, 2, 2] ∧
    normalizedMultipliers { initializerDefaults with fftSize := 3, multSpec := [1] } = [1, 1, 1] ∧
    normalizedMultipliers { initializerDefaults with fftSize := 3, multSpec := [0, 1] } = [0, 1, 2] ∧
    normalizedMultipliers { initializerDefaults with fftSize := 2, multSpec := [0, 1, 2] } = [0, 1] := by decide

theorem selector_accepted_iff (p : Parameters) :
    validSelectors p = true ↔ ∀ x ∈ normalizedMultipliers p, x = 0 ∨ x = 1 ∨ x = 2 := by
  simp [validSelectors, invalidSelector, FftDirectFamily.selector_check_exact]

theorem invalid_core_multiplier_rejected (value : Rat)
    (h0 : value ≠ 0) (h1 : value ≠ 1) (h2 : value ≠ 2) :
    coreMultiplierCode value = -1 := by simp [coreMultiplierCode, h0, h1, h2]

theorem core_multiplier_adapter_preserves_helper (values : List Rat) :
    Blocks.BiplexCoreFamily.multiplierChoices (values.map coreMultiplierCode) =
      sourceMultiplierChoices values := by
  unfold Blocks.BiplexCoreFamily.multiplierChoices sourceMultiplierChoices
  rw [List.map_map]
  apply List.map_congr_left
  intro x _
  by_cases zero : x = 0
  · subst x; rfl
  by_cases one : x = 1
  · subst x; rfl
  by_cases two : x = 2
  · subst x; rfl
  simp [Function.comp, coreMultiplierCode, sourceMultiplierChoice,
    Blocks.BiplexCoreFamily.multiplierValue, Blocks.BiplexCoreFamily.defaultMultiplier, zero, one, two]

theorem core_shift_exactly_one (value : Rat) :
    coreShiftCode value = 1 ↔ value = 1 := by
  by_cases h : value = 1 <;> simp [coreShiftCode, h]

theorem dynamic_schedule_ignored (p : Parameters) :
    biplexShifts { p with hardcodeShifts := false, shiftSchedule := [] } =
      List.replicate (gap p).toNat 1 ∧
    directShifts { p with hardcodeShifts := false, shiftSchedule := [] } =
      List.replicate p.nInputs.toNat 1 := by simp [biplexShifts, directShifts, gap]

theorem fresh_plan_of_ready (p : Parameters) (h : FreshReady p) :
    freshPlan p = .planned (requestedPlan p) := by
  rcases h with ⟨hp, hpf, hs, scalars, hh, _, stable, hgap, hunscr⟩
  have hne : p.nInputs ≠ p.fftSize := by omega
  have hp0 : p.nInputs ≠ 0 := by omega
  have hg : ¬ (p.nInputs < 0 ∨ p.fftSize < p.nInputs) := by omega
  have hgap2 : ¬ gap p < 2 := by omega
  have hs0 : ¬ p.nStreams ≤ 0 := by omega
  simp [freshPlan, hne, hp0, hg, hgap2, hunscr, hs0, scalars, hh, stable]

theorem fresh_plan_ready_iff (p : Parameters) :
    freshPlan p = .planned (requestedPlan p) ↔ FreshReady p := by
  constructor
  · intro h
    unfold freshPlan at h
    split at h
    · contradiction
    · rename_i hne
      split at h
      · contradiction
      · rename_i hz
        split at h
        · contradiction
        · rename_i hg
          split at h
          · contradiction
          · rename_i hgap
            split at h
            · contradiction
            · rename_i hunscr
              split at h
              · contradiction
              · rename_i hs
                split at h
                · rename_i scalars
                  split at h
                  · rename_i valid
                    split at h
                    · contradiction
                    · exact ⟨by omega, by omega, by omega, scalars,
                        Classical.not_not.mp (by assumption), all_labels_injective _, valid,
                        by omega, Bool.eq_false_iff.mpr hunscr⟩
                  · contradiction
                · contradiction
  · exact fresh_plan_of_ready p

theorem fresh_plan_partition (p : Parameters) :
    (∃ e, freshPlan p = .error e) ∨
    (∃ b, freshPlan p = .boundary b) ∨
    (FreshReady p ∧ freshPlan p = .planned (requestedPlan p)) := by
  unfold freshPlan
  split
  · exact .inl ⟨_, rfl⟩
  · rename_i hne
    split
    · exact .inl ⟨_, rfl⟩
    · rename_i hz
      split
      · exact .inr (.inl ⟨_, rfl⟩)
      · rename_i hg
        split
        · exact .inl ⟨_, rfl⟩
        · rename_i hgap
          split
          · exact .inl ⟨_, rfl⟩
          · rename_i hunscr
            split
            · exact .inr (.inl ⟨_, rfl⟩)
            · rename_i hs
              split
              · rename_i scalars
                split
                · rename_i valid
                  split
                  · exact .inr (.inl ⟨_, rfl⟩)
                  · rename_i hh
                    exact .inr (.inr ⟨⟨by omega, by omega, by omega, scalars,
                        Classical.not_not.mp hh, all_labels_injective _, valid,
                        by omega, Bool.eq_false_iff.mpr hunscr⟩, rfl⟩)
                · exact .inl ⟨_, rfl⟩
              · exact .inr (.inl ⟨_, rfl⟩)

theorem source_plan_contract (p : Parameters) (h : FreshReady p) :
    freshPlan p = .planned (requestedPlan p) ∧
    StructuralContract p (requestedPlan p) :=
  ⟨fresh_plan_of_ready p h, structural_contract p⟩

theorem library_guard_first (ctx : InitializationContext) (p : Parameters) :
    callback { ctx with inLibrary := true } p = .libraryNoop := by simp [callback]

theorem zero_precedes_legacy (ctx : InitializationContext) (p : Parameters) :
    callback { ctx with inLibrary := false, suppliedFFTSize := some 0, hasStreamsField := false }
      p = .zeroNoop := by simp [callback]

theorem legacy_precedes_cache (ctx : InitializationContext) (p : Parameters)
    (hz : ctx.suppliedFFTSize ≠ some 0) :
    callback { ctx with inLibrary := false, hasStreamsField := false, cacheHit := true }
      p = .obsoleteBlockError := by simp [callback, hz]

theorem cache_precedes_mask (p : Parameters) :
    callback { cacheHit := true, maskMatches := false } p = .cacheNoop := by
  simp [callback]

theorem active_callback (p : Parameters) (hf : p.fftSize ≠ 0) :
    callback (activeContext p) p = .redraw (freshPlan p) := by
  simp [callback, activeContext, hf]

theorem zero_zero_preserved :
    callback (activeContext { initializerDefaults with fftSize := 0, nInputs := 0 })
      { initializerDefaults with fftSize := 0, nInputs := 0 } = .zeroNoop := rfl

theorem equal_dimensions_error (p : Parameters) (h : p.nInputs = p.fftSize) :
    freshPlan p = .error .useFftDirect := by simp [freshPlan, h]

theorem zero_lane_exponent_error (p : Parameters) (hf : p.fftSize ≠ 0) :
    freshPlan { p with nInputs := 0 } = .error .useFftBiplex := by
  simp [freshPlan, Ne.symm hf]

theorem negative_geometry_witness :
    freshPlan { initializerDefaults with fftSize := -1 } =
      .boundary (.integerGeometry (-1) 2 1) := by rfl

theorem zero_stream_boundary_witness :
    freshPlan { initializerDefaults with nStreams := 0 } =
      .boundary (.nonpositiveStreams 0) := by rfl

theorem fresh_plan_scalar_boundary (p : Parameters) (hp : 0 < p.nInputs)
    (hgap : 2 ≤ gap p) (hunscr : badUnscrambler p = false)
    (hs : 0 < p.nStreams) (outside : scalarArithmeticExact p = false) :
    freshPlan p = .boundary .scalarArithmetic := by
  have hpf : p.nInputs < p.fftSize := by unfold gap at hgap; omega
  have hne : p.nInputs ≠ p.fftSize := by omega
  have hp0 : p.nInputs ≠ 0 := by omega
  have hg : ¬ (p.nInputs < 0 ∨ p.fftSize < p.nInputs) := by omega
  have hgap2 : ¬ gap p < 2 := by omega
  have hs0 : ¬ p.nStreams ≤ 0 := by omega
  simp [freshPlan, hne, hp0, hg, hgap2, hunscr, hs0, outside]

/-- Two compatibility subtractions and a pre-cap growth addition give odd
integer results where the source would round to an adjacent binary64 value. -/
theorem scalar_arithmetic_boundary_witnesses :
    let a : Parameters := { fftSize := 4, nInputs := 1, binPtIn := -1, inputBitWidth := 9007199254740996 }
    let b := { a with inputBitWidth := 18014398509481984 }
    let c : Parameters := { fftSize := 4, nInputs := 1, inputBitWidth := 9007199254740992, bitgrowth := true, maxBits := 9007199254741000 }
    (effectiveBinPt a = 9007199254740995 ∧ freshPlan a = .boundary .scalarArithmetic) ∧
    (effectiveBinPt b = 18014398509481983 ∧ freshPlan b = .boundary .scalarArithmetic) ∧
    (directWidth c = 9007199254740995 ∧ freshPlan c = .boundary .scalarArithmetic) := by
  refine ⟨⟨by decide +kernel, ?_⟩, ⟨by decide +kernel, ?_⟩, ⟨by decide +kernel, ?_⟩⟩
  all_goals apply fresh_plan_scalar_boundary <;> decide +kernel

/-- Even with all inputs in range and both widths capped, the parent
evaluates the full sum before taking the final minimum. -/
theorem capped_scalar_intermediate_witness :
    let p : Parameters := { fftSize := 4, nInputs := 1, inputBitWidth := 9007199254740989, bitgrowth := true }
    p.inputBitWidth + p.fftSize = 9007199254740993 ∧ directWidth p = 19 ∧ finalWidth p = 19 ∧
      scalarArithmeticExact p = false := by decide +kernel

theorem default_hardcode_shifts_ready :
    FreshReady { initializerDefaults with hardcodeShifts := true } := by decide +kernel

theorem short_schedule_witness :
    freshPlan { initializerDefaults with hardcodeShifts := true, shiftSchedule := [1, 1, 1, 1, 1] } =
      .boundary (.shortSchedule 6 5) := by rfl

theorem predraw_biplex_and_unscrambler_guards :
    freshPlan { initializerDefaults with fftSize := 3, nInputs := 2 } =
      .error .biplexTooSmall ∧
    freshPlan { initializerDefaults with fftSize := 4, nInputs := 2 } =
      .error .unsupportedUnscrambler ∧
    freshPlan { initializerDefaults with fftSize := 7, nInputs := 4 } =
      .error .unsupportedUnscrambler := ⟨rfl, rfl, rfl⟩

theorem collision_labels_separated :
    let p := { initializerDefaults with fftSize := 8, nStreams := 12, nInputs := 4 }
    dataPortName p "in" 1 10 = "in1_10" ∧ dataPortName p "in" 11 0 = "in11_0" ∧
    dataPortName p "out" 1 10 = "out1_10" ∧ dataPortName p "out" 11 0 = "out11_0" := by
  decide +kernel

theorem large_interface_planned :
    let p := { initializerDefaults with fftSize := 8, nStreams := 12, nInputs := 4 }
    freshPlan p = .planned (requestedPlan p) :=
  fresh_plan_of_ready _ (by decide +kernel)

theorem child_gap_one_rejected :
    Blocks.BiplexCoreFamily.resolve
      (coreParameters { initializerDefaults with fftSize := 3, nInputs := 2 }) =
      .fftTooSmall 1 := by rfl

theorem unscrambler_gap_two_rejected :
    FftUnscrambler.plan
      (unscramblerParameters { initializerDefaults with fftSize := 4, nInputs := 2 }) =
      .parentError := by rfl

theorem unscrambler_empty_map_rejected :
    FftUnscrambler.plan
      (unscramblerParameters { initializerDefaults with fftSize := 7, nInputs := 4 }) =
      .parentError := by rfl

/-- The successor of binary64 one is distinguished by precision 17. -/
def binary64AfterOne : Rat := 4503599627370497 / 4503599627370496

theorem precision_separates_after_one :
    let v := binary64AfterOne
    let scale : Nat := 10 ^ 16
    let index := (2 * v.num.natAbs * scale + v.den) / (2 * v.den)
    let decimal : Rat := (index : Rat) / (scale : Rat)
    v = 1 + 1 / 2 ^ 52 ∧ index = scale + 2 ∧
    v - 1 / 2 ^ 53 < decimal ∧ decimal < v + 1 / 2 ^ 53 ∧
    coreShiftCode v = 0 ∧ coreMultiplierCode v = -1 := by decide +kernel

theorem selector_and_shift_distinguished :
    let p : Parameters := { fftSize := 4, nInputs := 1, hardcodeShifts := true }
    let q := { p with shiftSchedule := [1, 1, 1, binary64AfterOne] }
    freshPlan { p with multSpec := [binary64AfterOne] } = .error (.invalidMultiplier 1) ∧
      FreshReady q ∧ directShifts q = [binary64AfterOne] ∧
      FftDirectFamily.stageDownshift (directParameters q) 0 = false := by
  dsimp only
  refine ⟨?_, by decide +kernel, rfl, by decide +kernel⟩
  have hi : invalidSelector { initializerDefaults with fftSize := 4, nInputs := 1, hardcodeShifts := true, multSpec := [binary64AfterOne] } = some 0 := by decide +kernel
  have h : scalarArithmeticExact { initializerDefaults with fftSize := 4, nInputs := 1, hardcodeShifts := true, multSpec := [binary64AfterOne] } = true := by decide +kernel
  dsimp only [initializerDefaults] at hi h
  simp [freshPlan, h, validSelectors, hi, gap, badUnscrambler]

theorem default_root_productive_geometry : FreshReady initializerDefaults := by decide +kernel

theorem default_root_plan :
    freshPlan initializerDefaults = .planned (requestedPlan initializerDefaults) :=
  fresh_plan_of_ready _ default_root_productive_geometry

end Casper.FftFamily
