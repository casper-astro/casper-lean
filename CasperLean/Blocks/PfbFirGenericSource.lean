import CasperLean.Blocks.PfbFirCoeffGenRuntime
import CasperLean.Blocks.PfbFirTapsContract

/-!
Source requests and resolved geometry for `casper_library_pfbs/pfb_fir_generic`
at the local mlib_devel revision recorded by `sourceRevision`.

The wrapper validates even tap counts of at least four before cache lookup and
child generation, retaining the zero-tap storage case. Further
diagnoses distinguish child restrictions from the domain of the resolved model;
they do not invent a MATLAB exception or repair a vendor primitive. Numeric
mask arguments remain integers until resolution. Window/sinc evaluation and the
MATLAB max-gain/nextpow2 result are external compile-time inputs. In particular,
the unquantized gain vector is distinct from the quantized ROM table. The child
uses a folded table only after checking quantized symmetry; otherwise it stores
every coefficient directly. The legacy fixed_to_float SLX remains disconnected,
but the repaired taps child draws its converters directly and does not invoke it.
-/
namespace Casper.PfbFirGeneric

set_option maxHeartbeats 2000000

def sourceRevision : String := "1525e02316c693758db9f4fd3199e1c9e7c61bb2"
def sourceRef : String := "1525e02316c693758db9f4fd3199e1c9e7c61bb2"
def catalogEntry : String := "casper_library_pfbs/pfb_fir_generic"

inductive Quantization where
  | truncate
  | nearestAway
  | nearestEven
  deriving DecidableEq

def quantizationOfString (value : String) : Quantization :=
  if value = "Truncate" then .truncate
  else if value = "Round  (unbiased: +/- Inf)" then .nearestAway
  else .nearestEven

structure Resolved where
  streams : Nat
  inputExp : Nat
  pfbExp : Nat
  taps : Nat
  dataWidth : Nat
  coeffWidth : Nat
  outputWidth : Nat
  gainBits : Nat
  complexData : Bool
  asyncMode : Bool
  fanLatency : Nat
  bramLatency : Nat
  multLatency : Nat
  addLatency : Nat
  convLatency : Nat
  quantization : Quantization
  coefficientArea : Bool
  delayOptimization : String
  window : String
  fwidthNumerator : Int
  fwidthDenominator : Nat
  /-- Result of the child quantized-symmetry test, not a user mask parameter. -/
  coefficientFolded : Bool := true
  deriving DecidableEq

def phaseLanes (c : Resolved) : Nat := 2 ^ c.inputExp
def componentsPerLane (c : Resolved) : Nat := if c.complexData then 2 else 1
def dataLanes (c : Resolved) : Nat := c.streams * phaseLanes c
def components (c : Resolved) : Nat := componentsPerLane c * dataLanes c

def coefficientConfig (c : Resolved) : Casper.PfbFirCoeffGen.Config :=
  { pfbSize := c.pfbExp, nInputs := c.inputExp, taps := c.taps,
    width := c.coeffWidth, fan := c.fanLatency, bram := c.bramLatency,
    async := c.asyncMode, area := c.coefficientArea, maxFanout := 1,
    addLatency := c.addLatency, window := c.window,
    fwidthNumerator := c.fwidthNumerator, fwidthDenominator := c.fwidthDenominator,
    folded := c.coefficientFolded }

def tapsConfig (c : Resolved) : Casper.PfbFirTaps.Resolved :=
  { streams := c.streams, inputExp := c.inputExp, pfbExp := c.pfbExp,
    outputs := dataLanes c, taps := c.taps, dataWidth := c.dataWidth,
    coeffWidth := c.coeffWidth, coeffBp := (c.coeffWidth : Int) - 1,
    complexData := c.complexData, asyncMode := c.asyncMode,
    multLatency := c.multLatency, addLatency := c.addLatency,
    fanLatency := c.fanLatency, bramLatency := c.bramLatency,
    bramOptimization := c.delayOptimization, multiplierImplementation := "behavioral HDL" }

def totalLatency (c : Resolved) : Nat :=
  (coefficientConfig c).latency + Casper.PfbFirTaps.totalLatency (tapsConfig c) +
    c.convLatency

def sumWidth (c : Resolved) : Nat :=
  c.dataWidth + c.coeffWidth + Casper.PfbFirTaps.ceilLog2 c.taps
def productBinaryPoint (c : Resolved) : Int :=
  (c.dataWidth : Int) + (c.coeffWidth : Int) - 2
def scaledBinaryPoint (c : Resolved) : Int := productBinaryPoint c + c.gainBits
def outputBinaryPoint (c : Resolved) : Int := (c.outputWidth : Int) - 1
def coefficientMemoryWidth (c : Resolved) : Nat :=
  phaseLanes c * (c.taps / 2) * c.coeffWidth
def tapMemoryWidth (c : Resolved) : Nat :=
  components c * c.dataWidth * (c.taps - 1)

/-- The parent and coefficient child expose the same window popup. Evaluating
the selected window vector requires an external provider. -/
def windowOptions : List String :=
  ["bartlett", "barthannwin", "blackman", "blackmanharris", "bohamwin", "chebwin",
   "flattopwin", "gausswin", "hamming", "hann", "kaiser", "nuttallwin", "parzenwin",
   "rectwin", "tukeywin", "triang", "userwindow", "bohmanwin", "hanning"]

/-- Domain of the exact-integer fixed interpreter. Source drawing feasibility
is checked separately by `SourceAdmissible`, including the finite bank-grid
search and the child exact-range checks. -/
def Resolved.Valid (c : Resolved) : Prop :=
  0 < c.streams ∧ c.inputExp ≤ c.pfbExp ∧ 4 ≤ c.taps ∧ c.taps % 2 = 0 ∧
  0 < c.dataWidth ∧ 0 < c.coeffWidth ∧ 0 < c.outputWidth ∧
  0 < c.fwidthDenominator ∧ (c.asyncMode = true → 1 ≤ c.fanLatency) ∧
  (c.delayOptimization = "Area" ∨ c.delayOptimization = "Speed") ∧
  c.window ∈ windowOptions ∧ c.gainBits ≤ Casper.PfbFirTaps.ceilLog2 c.taps + 2

instance resolvedValidDecidable (c : Resolved) : Decidable c.Valid := by
  unfold Resolved.Valid
  infer_instance

theorem converter_input_format_iff (c : Resolved) :
    scaledBinaryPoint c ≤ (sumWidth c : Int) ↔
      c.gainBits ≤ Casper.PfbFirTaps.ceilLog2 c.taps + 2 := by
  unfold scaledBinaryPoint productBinaryPoint sumWidth
  omega

theorem valid_converter_input_format (c : Resolved) (h : c.Valid) :
    scaledBinaryPoint c ≤ (sumWidth c : Int) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hg⟩ := h
  exact (converter_input_format_iff c).mpr hg

theorem phase_lanes_positive (c : Resolved) : 0 < phaseLanes c :=
  Nat.pow_pos (by decide)

theorem components_per_lane_positive (c : Resolved) : 0 < componentsPerLane c := by
  cases h : c.complexData <;> simp [componentsPerLane, h]

theorem coefficient_child_geometry (c : Resolved) :
    (coefficientConfig c).lanes = phaseLanes c ∧
    (coefficientConfig c).halfWidth = coefficientMemoryWidth c ∧
    (coefficientConfig c).latency = c.fanLatency + c.bramLatency ∧
    (coefficientConfig c).maxFanout = 1 := by
  simp [coefficientConfig, Casper.PfbFirCoeffGen.Config.lanes,
    Casper.PfbFirCoeffGen.Config.halfWidth, Casper.PfbFirCoeffGen.Config.half,
    Casper.PfbFirCoeffGen.Config.latency, phaseLanes, coefficientMemoryWidth]

theorem taps_child_geometry (c : Resolved) :
    Casper.PfbFirTaps.components (tapsConfig c) = components c ∧
    Casper.PfbFirTaps.memoryBusWidth (tapsConfig c) = tapMemoryWidth c ∧
    Casper.PfbFirTaps.outputWidth (tapsConfig c) = sumWidth c ∧
    Casper.PfbFirTaps.productBp (tapsConfig c) = productBinaryPoint c := by
  cases hm : c.complexData <;>
    simp [Casper.PfbFirTaps.components, Casper.PfbFirTaps.memoryBusWidth,
    Casper.PfbFirTaps.dataBusWidth, Casper.PfbFirTaps.outputWidth,
    Casper.PfbFirTaps.productWidth, Casper.PfbFirTaps.productBp,
    tapsConfig, components, componentsPerLane, tapMemoryWidth, sumWidth,
    productBinaryPoint, hm] <;> omega

theorem coefficient_child_valid (c : Resolved) (h : c.Valid) :
    (coefficientConfig c).Valid := by
  rcases h with ⟨_, ha, ht, he, _, hc, _, hd, _⟩
  simp only [Casper.PfbFirCoeffGen.Config.Valid, coefficientConfig]
  exact ⟨ha, ht, he, hc, by decide, hd⟩

theorem total_latency_formula (c : Resolved) :
    totalLatency c = 2 * (c.fanLatency + c.bramLatency) + c.multLatency +
      Casper.PfbFirTaps.ceilLog2 c.taps * c.addLatency + c.convLatency := by
  simp only [totalLatency, coefficientConfig, Casper.PfbFirCoeffGen.Config.latency,
    Casper.PfbFirTaps.totalLatency, Casper.PfbFirTaps.readLatency,
    Casper.PfbFirTaps.arithmeticLatency, tapsConfig]
  omega

/-- The source evaluates its window, sinc, full max absolute row-sum, and
nextpow2 before constructing children. This records the resulting integer,
not a new mask knob or a theorem about external MATLAB floating evaluation. -/
structure GrowthResolution where
  nextPowerOfMaxGain : Int
  deriving DecidableEq

def growthBits (g : GrowthResolution) : Nat := (max 0 g.nextPowerOfMaxGain).toNat

theorem growth_resolution_exact (g : GrowthResolution) :
    (growthBits g : Int) = max 0 g.nextPowerOfMaxGain := by
  simp only [growthBits]
  omega

/-- Raw resolved scalar inputs retain every negative/error boundary. The two
ignored fields record inert legacy reads/defaults rather than active controls. -/
structure RawConfig where
  streams : Int := 1
  inputExp : Int := 0
  pfbExp : Int := 5
  taps : Int := 4
  dataWidth : Int := 8
  coeffWidth : Int := 12
  requestedOutputWidth : Int := 18
  complexData : Bool := true
  asyncMode : Bool := true
  floatingPoint : Casper.PfbFirTaps.FloatFlag := .off
  floatSelector : Int := 1
  expWidth : Int := 8
  fracWidth : Int := 24
  fixedFloatLatency : Int := 0
  fanLatency : Int := 1
  bramLatency : Int := 2
  multLatency : Int := 2
  addLatency : Int := 1
  convLatency : Int := 1
  quantization : String := "Truncate"
  coefficientOptimization : String := "Area"
  delayOptimization : String := "Area"
  window : String := "hamming"
  /-- Numeric fwidth resolved from the same round-trip decimal request used by
  the wrapper and the child. MATLAB binary64 evaluation remains external. -/
  fwidthNumerator : Int := 1
  fwidthDenominator : Int := 1
  /-- Resolved result of the child quantized-symmetry comparison. -/
  coefficientFolded : Bool := true
  ignoredMultiplierImplementation : Option String := none
  unusedFallbackFanout : Int := 4
  deriving DecidableEq

def fallbackDefaults : RawConfig := {}

/-- Saved mask SID 40, distinct from the initializer fallback values. -/
def libraryDefaults : RawConfig :=
  { taps := 0, complexData := false, asyncMode := false, expWidth := 0,
    fracWidth := 0, quantization := "Round  (unbiased: Even Values)" }

def normalizeFloat (c : RawConfig) : Casper.PfbFirTaps.FloatRequest :=
  if Casper.PfbFirTaps.floatEnabled c.floatingPoint then
    if c.floatSelector = 2 then
      ⟨true, true, c.expWidth, c.fracWidth, c.fixedFloatLatency⟩
    else ⟨true, false, 8, 24, c.fixedFloatLatency⟩
  else ⟨false, false, 8, 24, 0⟩

def floatingDataWidth (c : RawConfig) : Int :=
  (normalizeFloat c).exponent + (normalizeFloat c).fraction

def requestedFixedOutputWidth (c : RawConfig) (g : GrowthResolution) : Int :=
  if c.requestedOutputWidth = 0 then
    c.dataWidth + c.coeffWidth - 1 + (growthBits g : Int)
  else c.requestedOutputWidth

/-- Used after source classification; toNat is not an implicit validation. -/
def resolve (c : RawConfig) (g : GrowthResolution) : Resolved :=
  { streams := c.streams.toNat, inputExp := c.inputExp.toNat,
    pfbExp := c.pfbExp.toNat, taps := c.taps.toNat,
    dataWidth := c.dataWidth.toNat, coeffWidth := c.coeffWidth.toNat,
    outputWidth := (requestedFixedOutputWidth c g).toNat, gainBits := growthBits g,
    complexData := c.complexData, asyncMode := c.asyncMode,
    fanLatency := c.fanLatency.toNat, bramLatency := c.bramLatency.toNat,
    multLatency := c.multLatency.toNat, addLatency := c.addLatency.toNat,
    convLatency := c.convLatency.toNat, quantization := quantizationOfString c.quantization,
    coefficientArea := c.coefficientOptimization == "Area",
    delayOptimization := c.delayOptimization, window := c.window,
    fwidthNumerator := c.fwidthNumerator, fwidthDenominator := c.fwidthDenominator.toNat,
    coefficientFolded := c.coefficientFolded }

def rawCoefficientConfig (c : RawConfig) : Casper.PfbFirCoeffGen.RawConfig :=
  { pfbSize := c.pfbExp, nInputs := c.inputExp, taps := c.taps,
    width := c.coeffWidth, fan := c.fanLatency, bram := c.bramLatency,
    async := if c.asyncMode then "on" else "off",
    optimization := c.coefficientOptimization, maxFanout := 1,
    addLatency := c.addLatency, window := c.window,
    fwidthNumerator := c.fwidthNumerator, fwidthDenominator := c.fwidthDenominator,
    folded := c.coefficientFolded }

def rawTapsConfig (c : RawConfig) : Casper.PfbFirTaps.RawConfig :=
  let format := normalizeFloat c
  { streams := c.streams, inputExp := c.inputExp, pfbExp := c.pfbExp, taps := c.taps,
    dataWidth := if Casper.PfbFirTaps.floatEnabled c.floatingPoint then floatingDataWidth c else c.dataWidth,
    coeffWidth := c.coeffWidth, coeffBp := c.coeffWidth - 1,
    complexData := c.complexData, asyncMode := c.asyncMode,
    floatingPoint := if Casper.PfbFirTaps.floatEnabled c.floatingPoint then .on else .off,
    floatSelector := if format.custom then 2 else 1,
    expWidth := format.exponent, fracWidth := format.fraction,
    fixedFloatLatency := format.conversionLatency, multLatency := c.multLatency,
    addLatency := c.addLatency, fanLatency := c.fanLatency, bramLatency := c.bramLatency,
    multiplierImplementation := "behavioral HDL", bramOptimization := c.delayOptimization }

theorem float_normalization_matches_child (c : RawConfig) :
    normalizeFloat c = Casper.PfbFirTaps.normalizeFloat (rawTapsConfig c) := by
  cases hf : Casper.PfbFirTaps.floatEnabled c.floatingPoint <;> by_cases hs : c.floatSelector = 2 <;>
    (simp only [Casper.PfbFirTaps.normalizeFloat, rawTapsConfig, normalizeFloat, hf, hs];
      simp [Casper.PfbFirTaps.floatEnabled])

theorem single_float_taps_fields :
    let child := rawTapsConfig { fallbackDefaults with
      floatingPoint := .on, floatSelector := 1, expWidth := 0, fracWidth := 0, fixedFloatLatency := 3 }
    child.floatingPoint = .on ∧ child.floatSelector = 1 ∧ child.dataWidth = 32 ∧
      child.expWidth = 8 ∧ child.fracWidth = 24 ∧ child.fixedFloatLatency = 3 := by decide

theorem fixed_taps_fields :
    let child := rawTapsConfig { fallbackDefaults with
      floatingPoint := .off, floatSelector := 2, expWidth := 5, fracWidth := 11, fixedFloatLatency := 3 }
    child.floatingPoint = .off ∧ child.floatSelector = 1 ∧ child.dataWidth = 8 ∧
      child.expWidth = 8 ∧ child.fracWidth = 24 ∧ child.fixedFloatLatency = 0 := by decide

theorem fixed_float_parameters_disabled (c : RawConfig)
    (h : Casper.PfbFirTaps.floatEnabled c.floatingPoint = false) :
    normalizeFloat c = ⟨false, false, 8, 24, 0⟩ := by
  simp [normalizeFloat, h]

theorem custom_float_parameters_preserved (c : RawConfig)
    (h : Casper.PfbFirTaps.floatEnabled c.floatingPoint = true)
    (hs : c.floatSelector = 2) :
    normalizeFloat c = ⟨true, true, c.expWidth, c.fracWidth, c.fixedFloatLatency⟩ := by
  simp [normalizeFloat, h, hs]

theorem single_float_parameters_forced (c : RawConfig)
    (h : Casper.PfbFirTaps.floatEnabled c.floatingPoint = true)
    (hs : c.floatSelector ≠ 2) :
    normalizeFloat c = ⟨true, false, 8, 24, c.fixedFloatLatency⟩ := by
  simp [normalizeFloat, h, hs]

theorem auto_output_width (c : RawConfig) (g : GrowthResolution)
    (h : c.requestedOutputWidth = 0) :
    requestedFixedOutputWidth c g = c.dataWidth + c.coeffWidth - 1 + growthBits g := by
  simp [requestedFixedOutputWidth, h]

theorem explicit_output_width (c : RawConfig) (g : GrowthResolution)
    (h : c.requestedOutputWidth ≠ 0) :
    requestedFixedOutputWidth c g = c.requestedOutputWidth := by
  simp [requestedFixedOutputWidth, h]

inductive SourceError where
  | invalidTapCount
  | minimumTaps
  | asyncFanLatency
  deriving DecidableEq

/-- Child diagnoses name the source request that fails or falls outside the
represented integer domain. They are not an asserted MATLAB exception trace:
window evaluation and deferred child-mask evaluation are external boundaries. -/
inductive RequestIssue where
  | nonpositiveOutputCount (streams : Int)
  | negativeInputExponent (value : Int)
  | nonpositiveAddressWidth (difference : Int)
  | coefficientMinimum (taps : Int)
  | coefficientOdd (taps : Int)
  | nonpositiveDataWidth (width : Int)
  | nonpositiveCoefficientWidth (width : Int)
  | nonpositiveOutputWidth (width : Int)
  | invalidFwidthDenominator (value : Int)
  | negativeLatency (stage : String) (value : Int)
  | unsupportedCoefficientOptimization (value : String)
  | unsupportedDelayOptimization (value : String)
  | unsupportedWindow (value : String)
  | invalidConverterInputFormat (point : Int) (width : Nat)
  | coefficientRamNonconvergent (bits : Nat)
  | tapRamNonconvergent (bits : Nat)
  | asyncFanBelowOne (value : Int)
  | coefficientLayoutRejected (bits : Nat)
  | coefficientMungeLimit (columns : Nat)
  | wrapperMungeLimit (columns : Nat)
  | tapsChild (issue : Casper.PfbFirTaps.RequestIssue)
  | nonpositiveFloatWidth (width : Int)
  | negativeFixedFloatLatency (value : Int)
  deriving DecidableEq

def issueWhen (condition : Prop) [Decidable condition]
    (issue : RequestIssue) : List RequestIssue := if condition then [issue] else []

/-- The wrapper repeats each selected coefficient across streams and I/Q. -/
def wrapperSelectedFields (c : RawConfig) : Nat :=
  c.streams.toNat * (if c.complexData then 2 else 1) * 2 ^ c.inputExp.toNat * c.taps.toNat

/-- The fixed branch resolves automatic output width. The floating branch supplies
the literal expander width, including zero, and zero postconversion latency. -/
def commonRequestIssues (c : RawConfig) (g : GrowthResolution)
    (outputWidth : Int := requestedFixedOutputWidth c g) : List RequestIssue :=
  issueWhen (c.streams ≤ 0) (.nonpositiveOutputCount c.streams) ++
  issueWhen (c.inputExp < 0) (.negativeInputExponent c.inputExp) ++
  issueWhen (c.pfbExp < c.inputExp) (.nonpositiveAddressWidth (c.pfbExp - c.inputExp)) ++
  issueWhen (c.taps < 4) (.coefficientMinimum c.taps) ++
  issueWhen (c.taps % 2 ≠ 0) (.coefficientOdd c.taps) ++
  issueWhen (c.dataWidth ≤ 0) (.nonpositiveDataWidth c.dataWidth) ++
  issueWhen (c.coeffWidth ≤ 0) (.nonpositiveCoefficientWidth c.coeffWidth) ++
  issueWhen (outputWidth ≤ 0) (.nonpositiveOutputWidth outputWidth) ++
  issueWhen (c.fwidthDenominator ≤ 0) (.invalidFwidthDenominator c.fwidthDenominator) ++
  issueWhen (c.multLatency < 0) (.negativeLatency "mult" c.multLatency) ++
  issueWhen (c.addLatency < 0) (.negativeLatency "add" c.addLatency) ++
  issueWhen (c.fanLatency < 0) (.negativeLatency "fan" c.fanLatency) ++
  issueWhen (c.bramLatency < 0) (.negativeLatency "bram" c.bramLatency) ++
  issueWhen (c.convLatency < 0) (.negativeLatency "conv" c.convLatency) ++
  issueWhen (c.asyncMode = true ∧ c.fanLatency < 1) (.asyncFanBelowOne c.fanLatency) ++
  issueWhen (¬ (c.coefficientOptimization = "Area" ∨ c.coefficientOptimization = "Speed"))
    (.unsupportedCoefficientOptimization c.coefficientOptimization) ++
  issueWhen ((Casper.PfbFirCoeffGen.layoutWordSize? (rawCoefficientConfig c).toConfig).isSome ≠ true)
    (.coefficientLayoutRejected (rawCoefficientConfig c).toConfig.romBusWidth) ++
  issueWhen (¬ (c.coefficientFolded = false ∨ (rawCoefficientConfig c).toConfig.half ≤ 1024))
    (.coefficientMungeLimit (rawCoefficientConfig c).toConfig.half) ++
  issueWhen (1024 < 2 ^ c.inputExp.toNat * c.taps.toNat)
    (.wrapperMungeLimit (2 ^ c.inputExp.toNat * c.taps.toNat)) ++
  issueWhen (1024 < wrapperSelectedFields c) (.wrapperMungeLimit (wrapperSelectedFields c)) ++
  issueWhen (¬ (c.delayOptimization = "Area" ∨ c.delayOptimization = "Speed"))
    (.unsupportedDelayOptimization c.delayOptimization) ++
  issueWhen (c.window ∉ windowOptions) (.unsupportedWindow c.window) ++
  (Casper.PfbFirTaps.requestIssues (rawTapsConfig c)).map RequestIssue.tapsChild

/-- Fixed bus_convert checks the scaled point against the sum width when the
request supplies an integral, nonempty lane vector and valid scalar widths. -/
def requestIssues (c : RawConfig) (g : GrowthResolution) : List RequestIssue :=
  commonRequestIssues c g (requestedFixedOutputWidth c g) ++
  issueWhen ((0 < c.streams ∧ 0 ≤ c.inputExp ∧ 0 < c.dataWidth ∧ 0 < c.coeffWidth ∧ 2 ≤ c.taps) ∧
      Casper.PfbFirTaps.ceilLog2 c.taps.toNat + 2 < growthBits g)
    (.invalidConverterInputFormat (scaledBinaryPoint (resolve c g)) (sumWidth (resolve c g)))

/-- Admissibility for the fixed branch. Negative exponents are retained
as diagnoses: unlike the taps child alone, this wrapper enumerates per-stream
phase ports and builds a coefficient generator whose lane count is integral. -/
def SourceAdmissible (c : RawConfig) (g : GrowthResolution) : Prop :=
  0 < c.streams ∧ 0 ≤ c.inputExp ∧ c.inputExp ≤ c.pfbExp ∧
  4 ≤ c.taps ∧ c.taps % 2 = 0 ∧ 0 < c.dataWidth ∧ 0 < c.coeffWidth ∧
  0 < requestedFixedOutputWidth c g ∧ 0 < c.fwidthDenominator ∧
  0 ≤ c.multLatency ∧ 0 ≤ c.addLatency ∧ 0 ≤ c.fanLatency ∧
  0 ≤ c.bramLatency ∧ 0 ≤ c.convLatency ∧
  (c.asyncMode = true → 1 ≤ c.fanLatency) ∧
  (c.coefficientOptimization = "Area" ∨ c.coefficientOptimization = "Speed") ∧
  (Casper.PfbFirCoeffGen.layoutWordSize? (rawCoefficientConfig c).toConfig).isSome = true ∧
  (c.coefficientFolded = false ∨ (rawCoefficientConfig c).toConfig.half ≤ 1024) ∧
  2 ^ c.inputExp.toNat * c.taps.toNat ≤ 1024 ∧ wrapperSelectedFields c ≤ 1024 ∧
  (c.delayOptimization = "Area" ∨ c.delayOptimization = "Speed") ∧
  c.window ∈ windowOptions ∧ Casper.PfbFirTaps.SourceAdmissible (rawTapsConfig c) ∧
  growthBits g ≤ Casper.PfbFirTaps.ceilLog2 c.taps.toNat + 2

instance sourceAdmissibleDecidable (c : RawConfig) (g : GrowthResolution) :
    Decidable (SourceAdmissible c g) := by
  unfold SourceAdmissible
  infer_instance

theorem issueWhen_empty_iff (condition : Prop) [Decidable condition]
    (issue : RequestIssue) : issueWhen condition issue = [] ↔ ¬ condition := by
  by_cases h : condition <;> simp [issueWhen, h]

set_option maxHeartbeats 2000000 in
theorem request_issues_complete (c : RawConfig) (g : GrowthResolution) :
    requestIssues c g = [] ↔ SourceAdmissible c g := by
  have hfan : (¬ (c.asyncMode = true ∧ c.fanLatency < 1)) ↔
      (c.asyncMode = true → 1 ≤ c.fanLatency) := by
    cases hm : c.asyncMode <;> simp [hm, Int.not_lt]
  have hnn (p : Prop) [Decidable p] : (¬ ¬ p) ↔ p :=
    ⟨Decidable.of_not_not, fun hp hn => hn hp⟩
  have guarded (p : Prop) (a b : Nat) : (¬ (p ∧ a < b)) ↔ (p → b ≤ a) := by
    constructor
    · intro h hp
      exact Nat.not_lt.mp (fun hab => h ⟨hp, hab⟩)
    · intro h hab
      exact (Nat.not_lt.mpr (h hab.1)) hab.2
  simp only [requestIssues, commonRequestIssues, List.append_eq_nil_iff, issueWhen_empty_iff,
    List.map_eq_nil_iff, Casper.PfbFirTaps.request_issues_complete,
    SourceAdmissible, guarded, ne_eq, hnn, Int.not_le, Int.not_lt, Nat.not_lt, hfan]
  simp only [and_assoc]
  constructor
  · rintro ⟨hs, hi, hp, ht, he, hw, hc, ho, hd, hm, ha, hf, hb, hv, hsync,
      hopt, hcm, hmunge, hparent, hselected, hdelay, hwindow, hchild, hg⟩
    exact ⟨hs, hi, hp, ht, he, hw, hc, ho, hd, hm, ha, hf, hb, hv, hsync, hopt,
      hcm, hmunge, hparent, hselected, hdelay, hwindow, hchild, hg ⟨hs, hi, hw, hc, by omega⟩⟩
  · rintro ⟨hs, hi, hp, ht, he, hw, hc, ho, hd, hm, ha, hf, hb, hv, hsync,
      hopt, hcm, hmunge, hparent, hselected, hdelay, hwindow, hchild, hg⟩
    exact ⟨hs, hi, hp, ht, he, hw, hc, ho, hd, hm, ha, hf, hb, hv, hsync, hopt,
      hcm, hmunge, hparent, hselected, hdelay, hwindow, hchild, fun _ => hg⟩

theorem resolve_valid (c : RawConfig) (g : GrowthResolution)
    (h : SourceAdmissible c g) : (resolve c g).Valid := by
  rcases h with ⟨hs, hi, hp, ht, he, hw, hc, ho, hd,
    hm, ha, hf, hb, hv, hsync, hopt, hcm, hmunge, hparent, hselected, hdelay, hwindow, hchild, hg⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hdelay, hwindow, hg⟩
  · change 0 < c.streams.toNat; omega
  · change c.inputExp.toNat ≤ c.pfbExp.toNat; omega
  · change 4 ≤ c.taps.toNat; omega
  · change c.taps.toNat % 2 = 0; omega
  · change 0 < c.dataWidth.toNat; omega
  · change 0 < c.coeffWidth.toNat; omega
  · change 0 < (requestedFixedOutputWidth c g).toNat; omega
  · change 0 < c.fwidthDenominator.toNat; omega
  · intro hmode
    have hfan := hsync hmode
    change 1 ≤ c.fanLatency.toNat; omega

theorem coefficient_config_correspondence (c : RawConfig) (g : GrowthResolution)
    (ha : 0 ≤ c.addLatency) :
    coefficientConfig (resolve c g) = (rawCoefficientConfig c).toConfig := by
  have hadd : (c.addLatency.toNat : Int) = c.addLatency := by omega
  cases hm : c.asyncMode <;>
    simp [coefficientConfig, resolve, rawCoefficientConfig,
      Casper.PfbFirCoeffGen.RawConfig.toConfig, hm, hadd]

theorem coefficient_request_ready (c : RawConfig) (g : GrowthResolution)
    (h : SourceAdmissible c g) :
    Casper.PfbFirCoeffGen.plan (rawCoefficientConfig c) =
      .ready (coefficientConfig (resolve c g)) := by
  rcases h with ⟨hs, hi, hp, ht, he, hw, hc, ho, hd,
    hm, ha, hf, hb, hv, hsync, hopt, hlay, hmunge, _⟩
  have hr : (rawCoefficientConfig c).resolved := by
    cases hm : c.asyncMode <;>
      simp [Casper.PfbFirCoeffGen.RawConfig.resolved, rawCoefficientConfig, hm]
    all_goals exact ⟨hi, hp, hc, hf, hb, hd, hopt⟩
  rw [coefficient_config_correspondence c g ha]
  exact Casper.PfbFirCoeffGen.raw_ready (rawCoefficientConfig c) hr ht he hlay hmunge

theorem taps_config_correspondence (c : RawConfig) (g : GrowthResolution)
    (hf : Casper.PfbFirTaps.floatEnabled c.floatingPoint = false)
    (hi : 0 ≤ c.inputExp) (hp : c.inputExp ≤ c.pfbExp) (hc : 0 < c.coeffWidth) :
    tapsConfig (resolve c g) = Casper.PfbFirTaps.resolve (rawTapsConfig c) := by
  have hi' : (c.inputExp.toNat : Int) = c.inputExp := by omega
  have hp' : (c.pfbExp.toNat : Int) = c.pfbExp := by omega
  have hc' : (c.coeffWidth.toNat : Int) = c.coeffWidth := by omega
  have hn : (-c.inputExp).toNat = 0 := by omega
  have hbits : Casper.PfbFirTaps.dataBits (rawTapsConfig c) = c.dataWidth := by
    rw [Casper.PfbFirTaps.dataBits, ← float_normalization_matches_child c]
    simp [normalizeFloat, rawTapsConfig, hf]
  simp only [tapsConfig, resolve, Casper.PfbFirTaps.resolve, hbits]
  simp [dataLanes, phaseLanes, rawTapsConfig,
    Casper.PfbFirTaps.resolvedOutputs, Casper.PfbFirTaps.outputNumerator,
    Casper.PfbFirTaps.outputDenominator, hi', hp', hc', hn, hf]

theorem taps_request_admissible (c : RawConfig) (g : GrowthResolution)
    (hfixed : Casper.PfbFirTaps.floatEnabled c.floatingPoint = false)
    (h : SourceAdmissible c g) : Casper.PfbFirTaps.SourceAdmissible (rawTapsConfig c) := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hchild, _⟩
  exact hchild

theorem taps_request_ready (c : RawConfig) (g : GrowthResolution)
    (hf : Casper.PfbFirTaps.floatEnabled c.floatingPoint = false)
    (h : SourceAdmissible c g) :
    Casper.PfbFirTaps.plan (rawTapsConfig c) = .fixed (tapsConfig (resolve c g)) := by
  rw [taps_config_correspondence c g hf h.2.1 h.2.2.1 h.2.2.2.2.2.2.1]
  have hchild : Casper.PfbFirTaps.floatEnabled (rawTapsConfig c).floatingPoint = false := by
    simp only [rawTapsConfig, hf]
    rfl
  exact Casper.PfbFirTaps.source_fixed_plan (rawTapsConfig c) hchild
    (taps_request_admissible c g hf h)

/-- Fieldwise relation independent of the executable planner. -/
def ResolvedMatches (c : RawConfig) (g : GrowthResolution) (r : Resolved) : Prop :=
  r.streams = c.streams.toNat ∧ r.inputExp = c.inputExp.toNat ∧
  r.pfbExp = c.pfbExp.toNat ∧ r.taps = c.taps.toNat ∧
  r.dataWidth = c.dataWidth.toNat ∧ r.coeffWidth = c.coeffWidth.toNat ∧
  r.outputWidth = (requestedFixedOutputWidth c g).toNat ∧ r.gainBits = growthBits g ∧
  r.complexData = c.complexData ∧ r.asyncMode = c.asyncMode ∧
  r.fanLatency = c.fanLatency.toNat ∧ r.bramLatency = c.bramLatency.toNat ∧
  r.multLatency = c.multLatency.toNat ∧ r.addLatency = c.addLatency.toNat ∧
  r.convLatency = c.convLatency.toNat ∧
  r.quantization = quantizationOfString c.quantization ∧
  r.coefficientArea = (c.coefficientOptimization == "Area") ∧
  r.delayOptimization = c.delayOptimization ∧ r.window = c.window ∧
  r.fwidthNumerator = c.fwidthNumerator ∧ r.fwidthDenominator = c.fwidthDenominator.toNat ∧
  r.coefficientFolded = c.coefficientFolded

theorem resolve_matches (c : RawConfig) (g : GrowthResolution) :
    ResolvedMatches c g (resolve c g) := by
  simp [ResolvedMatches, resolve]

/-- The floating taps and expander receive the normalized component width.
The shared geometry checks use this data width and zero postconversion latency. -/
def floatDiagnosticConfig (c : RawConfig) : RawConfig :=
  { c with
    dataWidth := floatingDataWidth c, requestedOutputWidth := floatingDataWidth c,
    convLatency := 0 }

def floatRequestIssues (c : RawConfig) (g : GrowthResolution) : List RequestIssue :=
  commonRequestIssues (floatDiagnosticConfig c) g (floatingDataWidth c) ++
  issueWhen (floatingDataWidth c ≤ 0) (.nonpositiveFloatWidth (floatingDataWidth c)) ++
  issueWhen (c.fixedFloatLatency < 0) (.negativeFixedFloatLatency c.fixedFloatLatency)

theorem zero_custom_float_diagnostics :
    let c := { fallbackDefaults with
      floatingPoint := .on, floatSelector := 2, expWidth := 0, fracWidth := 0,
      taps := 4, coeffWidth := 1, requestedOutputWidth := 18 }
    .nonpositiveDataWidth 0 ∈ floatRequestIssues c ⟨0⟩ ∧
    .nonpositiveOutputWidth 0 ∈ floatRequestIssues c ⟨0⟩ ∧
    .nonpositiveFloatWidth 0 ∈ floatRequestIssues c ⟨0⟩ ∧
    .tapsChild .invalidFormat ∈ floatRequestIssues c ⟨0⟩ := by decide

inductive Plan where
  | empty
  | rejected (reason : SourceError)
  | fixed (config : Resolved)
  | floating (request : Casper.PfbFirTaps.FloatRequest) (issues : List RequestIssue)
  | unrepresented (issues : List RequestIssue)
  deriving DecidableEq

/-- Exact integer guard order, followed by child request classification. The
floating tag describes the repaired drawing; it does not certify IEEE numeric
execution or claim use of the separately deferred legacy SLX converter. -/
def plan (c : RawConfig) (g : GrowthResolution) : Plan :=
  if c.taps < 0 then .rejected .invalidTapCount
  else if c.taps = 0 then .empty
  else if c.taps < 4 ∨ c.taps % 2 ≠ 0 then .rejected .minimumTaps
  else if c.asyncMode = true ∧ c.fanLatency < 1 then .rejected .asyncFanLatency
  else if Casper.PfbFirTaps.floatEnabled c.floatingPoint then
    .floating (normalizeFloat c) (floatRequestIssues c g)
  else if requestIssues c g = [] then .fixed (resolve c g)
  else .unrepresented (requestIssues c g)

def WrapperProceed (c : RawConfig) : Prop :=
  4 ≤ c.taps ∧ c.taps % 2 = 0 ∧ ¬ (c.asyncMode = true ∧ c.fanLatency < 1)

/-- Independent complete source partition. Floating classifications establish
no numerical converter; child diagnoses do not imply a fabricated upstream fix. -/
def SourceContract (c : RawConfig) (g : GrowthResolution) : Plan → Prop
  | .empty => c.taps = 0
  | .rejected .invalidTapCount => c.taps < 0
  | .rejected .minimumTaps => 0 ≤ c.taps ∧ c.taps ≠ 0 ∧ (c.taps < 4 ∨ c.taps % 2 ≠ 0)
  | .rejected .asyncFanLatency =>
      4 ≤ c.taps ∧ c.taps % 2 = 0 ∧ c.asyncMode = true ∧ c.fanLatency < 1
  | .fixed r =>
      Casper.PfbFirTaps.floatEnabled c.floatingPoint = false ∧
      SourceAdmissible c g ∧ ResolvedMatches c g r
  | .floating request issues =>
      WrapperProceed c ∧ Casper.PfbFirTaps.floatEnabled c.floatingPoint = true ∧
      request = normalizeFloat c ∧ issues = floatRequestIssues c g
  | .unrepresented issues =>
      WrapperProceed c ∧ Casper.PfbFirTaps.floatEnabled c.floatingPoint = false ∧
      ¬ SourceAdmissible c g ∧ issues = requestIssues c g

theorem source_planner_complete (c : RawConfig) (g : GrowthResolution) :
    SourceContract c g (plan c g) := by
  unfold plan
  split
  · assumption
  · rename_i hn
    split
    · assumption
    · rename_i hz
      split
      · rename_i hm
        exact ⟨by omega, hz, hm⟩
      · rename_i hm
        split
        · rename_i hf
          exact ⟨by omega, by omega, hf.1, hf.2⟩
        · rename_i hf
          have hp : WrapperProceed c := ⟨by omega, by omega, hf⟩
          split
          · rename_i hfloat
            exact ⟨hp, hfloat, rfl, rfl⟩
          · rename_i hfloat
            have hfixed : Casper.PfbFirTaps.floatEnabled c.floatingPoint = false := by
              cases h : Casper.PfbFirTaps.floatEnabled c.floatingPoint <;> simp_all
            split
            · rename_i hi
              exact ⟨hfixed, (request_issues_complete c g).mp hi, resolve_matches c g⟩
            · rename_i hi
              exact ⟨hp, hfixed, fun h => hi ((request_issues_complete c g).mpr h), rfl⟩

theorem source_empty_priority (c : RawConfig) (g : GrowthResolution)
    (h : c.taps = 0) : plan c g = .empty := by
  simp [plan, h]

theorem negative_taps_rejected (c : RawConfig) (g : GrowthResolution)
    (h : c.taps < 0) : plan c g = .rejected .invalidTapCount := by
  simp [plan, h]

theorem minimum_guard_before_async (c : RawConfig) (g : GrowthResolution)
    (hn : 0 ≤ c.taps) (hz : c.taps ≠ 0) (hm : c.taps < 4 ∨ c.taps % 2 ≠ 0) :
    plan c g = .rejected .minimumTaps := by
  simp [plan, show ¬ c.taps < 0 by omega, hz, hm]

theorem fixed_plan (c : RawConfig) (g : GrowthResolution)
    (hf : Casper.PfbFirTaps.floatEnabled c.floatingPoint = false)
    (ha : SourceAdmissible c g) : plan c g = .fixed (resolve c g) := by
  have ht : 4 ≤ c.taps := ha.2.2.2.1
  have hsync : c.asyncMode = true → 1 ≤ c.fanLatency :=
    ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hz : c.taps ≠ 0 := by omega
  have hodd : c.taps % 2 = 0 := ha.2.2.2.2.1
  have hm : ¬ (c.taps < 4 ∨ c.taps % 2 ≠ 0) := by omega
  have he : ¬ (c.asyncMode = true ∧ c.fanLatency < 1) := by
    rintro ⟨ha, hl⟩
    have := hsync ha
    omega
  simp [plan, show ¬ c.taps < 0 by omega, hz, hm, he, hf, (request_issues_complete c g).mpr ha]

/-- Repaired source classification and the still-deferred library SLX defect
are separate facts: the repaired taps generator uses per-lane vendor Convert
blocks, so its floating graph does not invoke the disconnected library block. -/
theorem source_float_obstruction_classified (c : RawConfig) (g : GrowthResolution)
    (hp : WrapperProceed c)
    (hf : Casper.PfbFirTaps.floatEnabled c.floatingPoint = true) :
    plan c g = .floating (normalizeFloat c) (floatRequestIssues c g) ∧
      ¬ Casper.PfbFirTaps.FloatRouted 427 := by
  have hz : c.taps ≠ 0 := by have := hp.1; omega
  have hm : ¬ (c.taps < 4 ∨ c.taps % 2 ≠ 0) := by
    have := hp.1; have := hp.2.1; omega
  have hn : ¬ c.taps < 0 := by have := hp.1; omega
  exact ⟨by simp [plan, hn, hz, hm, hp.2.2, hf],
    Casper.PfbFirTaps.fixed_to_float_output_unreachable⟩

theorem float_converter_obstruction_inherited :
    ¬ Casper.PfbFirTaps.FloatRouted 427 :=
  Casper.PfbFirTaps.fixed_to_float_output_unreachable

theorem ignored_parameters_inert (c : RawConfig) (g : GrowthResolution)
    (implementation : Option String) (fanout : Int) :
    plan { c with
      ignoredMultiplierImplementation := implementation,
      unusedFallbackFanout := fanout } g = plan c g := by
  rfl

theorem fixed_float_parameters_inert (c : RawConfig) (g : GrowthResolution)
    (selector exponent fraction latency : Int)
    (hf : Casper.PfbFirTaps.floatEnabled c.floatingPoint = false) :
    plan { c with
      floatSelector := selector, expWidth := exponent,
      fracWidth := fraction, fixedFloatLatency := latency } g = plan c g := by
  let c' : RawConfig := { c with
    floatSelector := selector, expWidth := exponent,
    fracWidth := fraction, fixedFloatLatency := latency }
  have hr : rawTapsConfig c' = rawTapsConfig c := by
    simp only [c', rawTapsConfig, normalizeFloat, hf, Bool.false_eq_true, ↓reduceIte]
  have hi : requestIssues c' g = requestIssues c g := by
    unfold requestIssues commonRequestIssues
    rw [hr]
    rfl
  change plan c' g = plan c g
  unfold plan
  simp only [show c'.taps = c.taps from rfl,
    show c'.asyncMode = c.asyncMode from rfl,
    show c'.fanLatency = c.fanLatency from rfl,
    show c'.floatingPoint = c.floatingPoint from rfl, hf,
    Bool.false_eq_true, ↓reduceIte, hi]
  rfl

theorem mask_is_empty (g : GrowthResolution) : plan libraryDefaults g = .empty := by
  simp [plan, libraryDefaults]

/-- The 128-point symmetric Hamming/sinc fallback gives maximum absolute
phase sum 1.1876491395545437. Its externally resolved gain exponent is one. -/
theorem fallback_is_productive :
    SourceAdmissible fallbackDefaults ⟨1⟩ ∧
    plan fallbackDefaults ⟨1⟩ = .fixed (resolve fallbackDefaults ⟨1⟩) := by
  have ha : SourceAdmissible fallbackDefaults ⟨1⟩ := by decide
  exact ⟨ha, fixed_plan _ _ rfl ha⟩

/-- With fwidth zero, a constant user window of eight gives phase sum 32. -/
def converterWitness : RawConfig :=
  { fallbackDefaults with
    pfbExp := 2, complexData := false, dataWidth := 4,
    coeffWidth := 4, requestedOutputWidth := 4, bramLatency := 1, multLatency := 1,
    window := "userwindow", fwidthNumerator := 0 }

/-- The signed child lane count is 256 / 2. The wrapper rejects the exponent
before attributing either resolved RAM width to this request. -/
theorem negative_exponent_ram_diagnostics :
    let c := { converterWitness with
      streams := 256, inputExp := -1, dataWidth := 32, window := "rectwin", fixedFloatLatency := 1 }
    let f := { c with floatingPoint := .on }
    let issues : List RequestIssue := [.negativeInputExponent (-1)]
    requestIssues c ⟨2⟩ = issues ∧ plan c ⟨2⟩ = .unrepresented issues ∧
      floatRequestIssues f ⟨2⟩ = issues ∧ plan f ⟨2⟩ = .floating ⟨true, false, 8, 24, 1⟩ issues :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem negative_data_width_converter_diagnostics :
    let c := { converterWitness with dataWidth := -1 }
    .nonpositiveDataWidth (-1) ∈ requestIssues c ⟨5⟩ ∧
    .tapsChild (.nonpositiveDataWidth (-1)) ∈ requestIssues c ⟨5⟩ ∧
    plan c ⟨5⟩ = .unrepresented (requestIssues c ⟨5⟩) := by decide

theorem zero_stream_converter_diagnostics :
    let c := { converterWitness with streams := 0 }
    .nonpositiveOutputCount 0 ∈ requestIssues c ⟨5⟩ ∧
    .tapsChild (.nonpositiveStreams 0) ∈ requestIssues c ⟨5⟩ ∧
    plan c ⟨5⟩ = .unrepresented (requestIssues c ⟨5⟩) ∧
    plan converterWitness ⟨5⟩ = .unrepresented [.invalidConverterInputFormat 11 10] := by decide

theorem converter_gain_five_rejected :
    plan converterWitness ⟨5⟩ = .unrepresented [.invalidConverterInputFormat 11 10] := rfl

theorem converter_gain_four_boundary :
    scaledBinaryPoint (resolve converterWitness ⟨4⟩) = 10 ∧
    sumWidth (resolve converterWitness ⟨4⟩) = 10 ∧
    plan converterWitness ⟨4⟩ = .fixed (resolve converterWitness ⟨4⟩) :=
  ⟨rfl, rfl, fixed_plan _ _ rfl (by decide)⟩

theorem floating_bypasses_converter_guard :
    plan { converterWitness with floatingPoint := .on } ⟨5⟩ =
      .floating ⟨true, false, 8, 24, 0⟩ [] := rfl

theorem unsupported_delay_rejected :
    plan { fallbackDefaults with delayOptimization := "Bogus" } ⟨1⟩ =
      .unrepresented [.unsupportedDelayOptimization "Bogus"] := rfl

theorem unsupported_window_rejected :
    plan { fallbackDefaults with window := "Bogus" } ⟨1⟩ =
      .unrepresented [.unsupportedWindow "Bogus"] := rfl

theorem mask_default_differences :
    libraryDefaults.taps = 0 ∧ fallbackDefaults.taps = 4 ∧
    libraryDefaults.complexData = false ∧ fallbackDefaults.complexData = true ∧
    libraryDefaults.asyncMode = false ∧ fallbackDefaults.asyncMode = true ∧
    quantizationOfString libraryDefaults.quantization = .nearestEven ∧
    quantizationOfString fallbackDefaults.quantization = .truncate := by decide

theorem child_minimum_three_visible :
    .coefficientMinimum 3 ∈ requestIssues { fallbackDefaults with taps := 3 } ⟨0⟩ := by decide

theorem child_odd_taps_visible :
    .coefficientOdd 5 ∈ requestIssues { fallbackDefaults with taps := 5 } ⟨0⟩ := by decide

theorem child_zero_stream_visible :
    .nonpositiveOutputCount 0 ∈ requestIssues { fallbackDefaults with streams := 0 } ⟨0⟩ ∧
    plan { fallbackDefaults with streams := 0 } ⟨0⟩ ≠ .empty := by decide

/-- The formerly rejected zero logical address width now has a one-phase
register history and a padded physical coefficient-ROM address. -/
theorem zero_address_width_visible :
    let c := { fallbackDefaults with pfbExp := 0 }
    SourceAdmissible c ⟨0⟩ ∧
    plan c ⟨0⟩ = .fixed (resolve c ⟨0⟩) ∧
    (coefficientConfig (resolve c ⟨0⟩)).physAddrBits = 1 := by decide

theorem empty_overrides_malformed_float :
    plan { fallbackDefaults with
      taps := 0, streams := -3, dataWidth := -5,
      fanLatency := -8, floatingPoint := .on, fixedFloatLatency := -7 } ⟨-9⟩ = .empty := by
  decide

/-- CASPER-347: each physical-bank write enable is a Boolean comparison and
AND, so its value is finite at every address width. No one-hot ROM is emitted. -/
theorem write_decoder_bounded (c : Resolved) (selector bank : Nat) (we valid : Bool) :
    (Casper.PfbFirTaps.writeGate we valid
      (Casper.PfbFirTaps.bankCount (tapsConfig c)) selector bank).toNat ≤ 1 := by
  cases Casper.PfbFirTaps.writeGate we valid
    (Casper.PfbFirTaps.bankCount (tapsConfig c)) selector bank <;> decide

theorem write_decoder_bank_exact (c : Resolved) (selector bank : Nat) (we valid : Bool)
    (h : 1 < Casper.PfbFirTaps.bankCount (tapsConfig c)) :
    Casper.PfbFirTaps.writeGate we valid
      (Casper.PfbFirTaps.bankCount (tapsConfig c)) selector bank = true ↔
      we = true ∧ valid = true ∧ selector = bank :=
  Casper.PfbFirTaps.deep_bank_decode _ selector bank we valid h

/-- Resolved-configuration witnesses take gain zero at arbitrary address depth.
Source drawing feasibility is a separate finite-layout predicate. -/
def productiveWitness (streams addressBits fan bram mult add conv : Nat)
    (complexData asyncMode : Bool) (quantization : Quantization) : Resolved :=
  { streams := streams + 1, inputExp := 0, pfbExp := addressBits + 1,
    taps := 4, dataWidth := 1, coeffWidth := 1, outputWidth := 1, gainBits := 0,
    complexData := complexData, asyncMode := asyncMode, fanLatency := fan + 1,
    bramLatency := bram, multLatency := mult, addLatency := add, convLatency := conv,
    quantization := quantization, coefficientArea := true, delayOptimization := "Area",
    window := "hamming", fwidthNumerator := 1, fwidthDenominator := 1 }

theorem productive_witness_valid (streams addressBits fan bram mult add conv : Nat)
    (complexData asyncMode : Bool) (quantization : Quantization)
    (hs : streams < 3570) :
    (productiveWitness streams addressBits fan bram mult add conv
      complexData asyncMode quantization).Valid := by
  have hw : "hamming" ∈ windowOptions := by decide
  cases hc : complexData <;> cases ha : asyncMode <;>
    simp [productiveWitness, Resolved.Valid, coefficientMemoryWidth, tapMemoryWidth,
      phaseLanes, components, componentsPerLane, dataLanes, hc, ha, hw] <;> omega

theorem quantization_partition (value : String) :
    (value = "Truncate" ∧ quantizationOfString value = .truncate) ∨
    (value ≠ "Truncate" ∧ value = "Round  (unbiased: +/- Inf)" ∧
      quantizationOfString value = .nearestAway) ∨
    (value ≠ "Truncate" ∧ value ≠ "Round  (unbiased: +/- Inf)" ∧
      quantizationOfString value = .nearestEven) := by
  by_cases ht : value = "Truncate"
  · exact Or.inl ⟨ht, by simp [quantizationOfString, ht]⟩
  · by_cases hr : value = "Round  (unbiased: +/- Inf)"
    · exact Or.inr (Or.inl ⟨ht, hr, by simp [quantizationOfString, ht, hr]⟩)
    · exact Or.inr (Or.inr ⟨ht, hr, by simp [quantizationOfString, ht, hr]⟩)

/-! Exact parent-level child requests and wiring. Child primitive semantics and
unset vendor settings are retained by the imported accepted child contracts. -/

structure FixedOutputRequests where
  scalarCount : Nat
  sumWidth : Nat
  productPoint : Int
  scaleFactor : Int
  convertPoint : Int
  outputWidth : Nat
  outputPoint : Int
  quantization : Quantization
  overflow : String
  converterLatency : Nat
  converterOverflowPort : Bool
  converterMiscPort : Bool
  scaleMiscPort : Bool
  expandedWidth : Nat
  expandedPoint : Int
  expandedSigned : Bool

def fixedOutputRequests (c : Resolved) : FixedOutputRequests :=
  { scalarCount := components c, sumWidth := sumWidth c,
    productPoint := productBinaryPoint c, scaleFactor := -(c.gainBits : Int),
    convertPoint := scaledBinaryPoint c, outputWidth := c.outputWidth,
    outputPoint := outputBinaryPoint c, quantization := c.quantization,
    overflow := "Saturate", converterLatency := c.convLatency,
    converterOverflowPort := false, converterMiscPort := false, scaleMiscPort := false,
    expandedWidth := componentsPerLane c * c.outputWidth,
    expandedPoint := if c.complexData then 0 else outputBinaryPoint c,
    expandedSigned := !c.complexData }

theorem source_converter_input_format (c : RawConfig) (g : GrowthResolution)
    (h : SourceAdmissible c g) :
    (fixedOutputRequests (resolve c g)).convertPoint ≤
      ((fixedOutputRequests (resolve c g)).sumWidth : Int) :=
  valid_converter_input_format _ (resolve_valid c g h)

theorem fixed_output_requests_exact (c : Resolved) :
    (fixedOutputRequests c).sumWidth =
      c.dataWidth + c.coeffWidth + Casper.PfbFirTaps.ceilLog2 c.taps ∧
    (fixedOutputRequests c).scaleFactor = -(c.gainBits : Int) ∧
    (fixedOutputRequests c).convertPoint =
      (c.dataWidth : Int) + c.coeffWidth - 2 + c.gainBits ∧
    (fixedOutputRequests c).outputPoint = (c.outputWidth : Int) - 1 ∧
    (fixedOutputRequests c).overflow = "Saturate" ∧
    (fixedOutputRequests c).converterLatency = c.convLatency ∧
    (fixedOutputRequests c).converterOverflowPort = false ∧
    (fixedOutputRequests c).converterMiscPort = false ∧
    (fixedOutputRequests c).scaleMiscPort = false := by
  simp [fixedOutputRequests, sumWidth, scaledBinaryPoint,
    productBinaryPoint, outputBinaryPoint]

theorem real_output_metadata (c : Resolved) (h : c.complexData = false) :
    (fixedOutputRequests c).expandedWidth = c.outputWidth ∧
    (fixedOutputRequests c).expandedPoint = (c.outputWidth : Int) - 1 ∧
    (fixedOutputRequests c).expandedSigned = true := by
  simp [fixedOutputRequests, componentsPerLane, outputBinaryPoint, h]

theorem complex_output_metadata (c : Resolved) (h : c.complexData = true) :
    (fixedOutputRequests c).expandedWidth = 2 * c.outputWidth ∧
    (fixedOutputRequests c).expandedPoint = 0 ∧
    (fixedOutputRequests c).expandedSigned = false := by
  simp [fixedOutputRequests, componentsPerLane, h]

structure FloatingWrapperRequests where
  normalized : Casper.PfbFirTaps.FloatRequest
  tapsDataWidth : Int
  expandedWidth : Int
  expandedPoint : Int
  expandedSigned : Bool
  hasScale : Bool
  hasConvert : Bool
  wrapperSyncDelay : Nat
  wrapperValidDelay : Nat
  complexData : Bool

def floatingWrapperRequests (c : RawConfig) : FloatingWrapperRequests :=
  { normalized := normalizeFloat c,
    tapsDataWidth := floatingDataWidth c,
    expandedWidth := (if c.complexData then 2 else 1) * floatingDataWidth c,
    expandedPoint := 0, expandedSigned := false, hasScale := false, hasConvert := false,
    wrapperSyncDelay := 0, wrapperValidDelay := 0, complexData := c.complexData }

theorem floating_child_width_agrees (c : RawConfig)
    (hf : Casper.PfbFirTaps.floatEnabled c.floatingPoint = true) :
    (rawTapsConfig c).dataWidth = (floatingWrapperRequests c).tapsDataWidth ∧
    (rawTapsConfig c).dataWidth = (floatDiagnosticConfig c).dataWidth := by
  simp [rawTapsConfig, floatingWrapperRequests, floatDiagnosticConfig, hf]

theorem single_float_taps_width (c : RawConfig)
    (hf : Casper.PfbFirTaps.floatEnabled c.floatingPoint = true) (hs : c.floatSelector ≠ 2) :
    (rawTapsConfig c).dataWidth = 32 := by
  simp [rawTapsConfig, floatingDataWidth, single_float_parameters_forced c hf hs, hf]

theorem custom_float_taps_width (c : RawConfig)
    (hf : Casper.PfbFirTaps.floatEnabled c.floatingPoint = true) (hs : c.floatSelector = 2) :
    (rawTapsConfig c).dataWidth = c.expWidth + c.fracWidth := by
  simp [rawTapsConfig, floatingDataWidth, custom_float_parameters_preserved c hf hs, hf]

/-- CASPER-279: one public complex stream carries both scalar components.
The taps component width remains exponent plus fraction; only the public
expander width receives the real/complex factor. -/
theorem floating_requests_preserved (c : RawConfig) :
    (floatingWrapperRequests c).tapsDataWidth =
      (normalizeFloat c).exponent + (normalizeFloat c).fraction ∧
    (floatingWrapperRequests c).expandedWidth =
      (if c.complexData then 2 else 1) *
        ((normalizeFloat c).exponent + (normalizeFloat c).fraction) ∧
    (floatingWrapperRequests c).expandedPoint = 0 ∧
    (floatingWrapperRequests c).expandedSigned = false ∧
    (floatingWrapperRequests c).hasScale = false ∧
    (floatingWrapperRequests c).hasConvert = false ∧
    (floatingWrapperRequests c).wrapperSyncDelay = 0 ∧
    (floatingWrapperRequests c).wrapperValidDelay = 0 := by
  simp [floatingWrapperRequests, floatingDataWidth]

inductive SourceNode where
  | sync
  | enable
  | inputData (stream phase : Nat)
  | busCreate
  | coefficients
  | coefficientMunge
  | taps
  | scale
  | convert
  | busExpand
  | syncDelay
  | validDelay
  | syncOut
  | validOut
  | outputData (stream phase : Nat)
  deriving DecidableEq

abbrev SourcePort := SourceNode × Nat
abbrev SourceWire := SourcePort × SourcePort

def fixedControlWires : List SourceWire :=
  [((.sync, 1), (.coefficients, 1)),
   ((.busCreate, 1), (.coefficients, 2)),
   ((.coefficients, 1), (.taps, 1)),
   ((.coefficients, 2), (.taps, 2)),
   ((.coefficients, 3), (.coefficientMunge, 1)),
   ((.coefficientMunge, 1), (.taps, 3)),
   ((.taps, 2), (.scale, 1)),
   ((.scale, 1), (.convert, 1)),
   ((.convert, 1), (.busExpand, 1)),
   ((.taps, 1), (.syncDelay, 1)),
   ((.syncDelay, 1), (.syncOut, 1))]

def asynchronousWires : List SourceWire :=
  [((.enable, 1), (.coefficients, 3)),
   ((.coefficients, 4), (.taps, 4)),
   ((.taps, 3), (.validDelay, 1)),
   ((.validDelay, 1), (.validOut, 1))]

def dataPortWires (c : Resolved) (stream phase : Nat) : List SourceWire :=
  [((.inputData stream phase, 1), (.busCreate, phase * c.streams + stream + 1)),
   ((.busExpand, phase * c.streams + stream + 1), (.outputData stream phase, 1))]

def fixedSourceWires (c : Resolved) : List SourceWire :=
  fixedControlWires ++ (if c.asyncMode then asynchronousWires else []) ++
    (List.range c.streams).flatMap fun stream =>
      (List.range (phaseLanes c)).flatMap fun phase => dataPortWires c stream phase

theorem child_composition_wiring (c : Resolved) :
    ((.busCreate, 1), (.coefficients, 2)) ∈ fixedSourceWires c ∧
    ((.coefficients, 2), (.taps, 2)) ∈ fixedSourceWires c ∧
    ((.coefficients, 3), (.coefficientMunge, 1)) ∈ fixedSourceWires c ∧
    ((.coefficientMunge, 1), (.taps, 3)) ∈ fixedSourceWires c ∧
    ((.coefficients, 1), (.taps, 1)) ∈ fixedSourceWires c ∧
    ((.convert, 1), (.busExpand, 1)) ∈ fixedSourceWires c := by
  simp [fixedSourceWires, fixedControlWires]

theorem async_control_wiring (c : Resolved) (h : c.asyncMode = true) :
    ((.enable, 1), (.coefficients, 3)) ∈ fixedSourceWires c ∧
    ((.coefficients, 4), (.taps, 4)) ∈ fixedSourceWires c ∧
    ((.taps, 3), (.validDelay, 1)) ∈ fixedSourceWires c ∧
    ((.validDelay, 1), (.validOut, 1)) ∈ fixedSourceWires c := by
  simp [fixedSourceWires, asynchronousWires, h]

theorem data_port_wiring_exact (c : Resolved) (stream phase : Nat) :
    dataPortWires c stream phase =
      [((.inputData stream phase, 1), (.busCreate, phase * c.streams + stream + 1)),
       ((.busExpand, phase * c.streams + stream + 1), (.outputData stream phase, 1))] := rfl


/-! ## Positive contracts for repaired parent and delegated source -/

/-- The child derives folding from the quantized vector on every redraw. This
is resolved coefficient data, never an independently selectable mask parameter. -/
def bindCoefficientFolding (c : Resolved) (coefficients : Casper.PfbFirCoeffGen.Coefficients) : Resolved :=
  { c with coefficientFolded := Casper.PfbFirCoeffGen.computeFolded (coefficientConfig c) coefficients }

theorem coefficient_folding_selected (c : Resolved) (coefficients : Casper.PfbFirCoeffGen.Coefficients) :
    (coefficientConfig (bindCoefficientFolding c coefficients)).folded =
      Casper.PfbFirCoeffGen.computeFolded (coefficientConfig (bindCoefficientFolding c coefficients)) coefficients := rfl

theorem coefficient_folding_valid (c : Resolved) (coefficients : Casper.PfbFirCoeffGen.Coefficients)
    (hv : c.Valid) : (bindCoefficientFolding c coefficients).Valid := hv

/-- CASPER-028: every coefficient vector, including every asymmetric user
window, emits the direct quantized coefficient at every post-fill cycle. The
folding selection is computed here, not supplied as an output-side premise. -/
theorem direct_coefficients_correct (c : Resolved) (hv : c.Valid)
    (coefficients : Casper.PfbFirCoeffGen.Coefficients)
    (policy : Casper.PfbFirCoeffGen.ResetPolicy) (initialData : Nat)
    (data : Nat → Nat) (sync en : Nat → Bool) (t : Nat)
    (ht : (coefficientConfig c).latency ≤ t) :
    let cfg := coefficientConfig (bindCoefficientFolding c coefficients)
    Casper.PfbFirCoeffGen.unpackWords cfg.width cfg.count
      (Casper.PfbFirCoeffGen.run policy cfg (Casper.PfbFirCoeffGen.resolveROM cfg coefficients)
        initialData data sync en t).coefficients.toNat =
      (List.range cfg.count).map (fun j =>
        Casper.PfbFirCoeffGen.quantize cfg.width
          (coefficients (Casper.PfbFirCoeffGen.columnIndex cfg j
            (Casper.PfbFirCoeffGen.phaseSpec policy cfg sync en (t - cfg.latency)))).1
          (coefficients (Casper.PfbFirCoeffGen.columnIndex cfg j
            (Casper.PfbFirCoeffGen.phaseSpec policy cfg sync en (t - cfg.latency)))).2) :=
  Casper.PfbFirCoeffGen.direct_coefficients_both_modes policy _
    (coefficient_child_valid _ (coefficient_folding_valid c coefficients hv)) coefficients
    (coefficient_folding_selected c coefficients) initialData data sync en t ht

theorem asymmetric_coefficients_use_full_rom (c : Resolved)
    (coefficients : Casper.PfbFirCoeffGen.Coefficients)
    (h : ¬ Casper.PfbFirCoeffGen.SymmetricCoefficients
      ((coefficientConfig c).taps * (coefficientConfig c).points)
      (fun k => Casper.PfbFirCoeffGen.quantizedInteger c.coeffWidth
        (coefficients k).1 (coefficients k).2)) :
    (bindCoefficientFolding c coefficients).coefficientFolded = false ∧
    (coefficientConfig (bindCoefficientFolding c coefficients)).storedTaps = c.taps := by
  have hn : Casper.PfbFirCoeffGen.computeFolded (coefficientConfig c) coefficients ≠ true := by
    intro hf
    exact h ((Casper.PfbFirCoeffGen.computeFolded_iff_quantized_symmetric _ coefficients).mp hf)
  have hf : Casper.PfbFirCoeffGen.computeFolded (coefficientConfig c) coefficients = false :=
    Bool.eq_false_iff.mpr hn
  refine ⟨hf, ?_⟩
  change (if Casper.PfbFirCoeffGen.computeFolded (coefficientConfig c) coefficients
    then c.taps / 2 else c.taps) = c.taps
  rw [hf]
  rfl

/-- CASPER-064: both serialization boundaries use the same 17-digit round-trip
format and forward the same resolved fwidth. Binary64 parsing itself remains
an external numeric frontend boundary. -/
def fwidthFormatSpec : String := "%.17g"

theorem fwidth_requests_roundtrip_format (c : RawConfig) (g : GrowthResolution) (lane : Nat) :
    fwidthFormatSpec = "%.17g" ∧
    Casper.PfbFirCoeffGen.fwidthFormatSpec = fwidthFormatSpec ∧
    (rawCoefficientConfig c).fwidthNumerator = c.fwidthNumerator ∧
    (rawCoefficientConfig c).fwidthDenominator = c.fwidthDenominator ∧
    (Casper.PfbFirCoeffGen.helperConfig (coefficientConfig (resolve c g)) lane).fwidthNumerator =
      c.fwidthNumerator ∧
    (Casper.PfbFirCoeffGen.helperConfig (coefficientConfig (resolve c g)) lane).fwidthDenominator =
      c.fwidthDenominator.toNat := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CASPER-013: coefficient-port bank selectors and the tap read selector
follow their registered address paths, independently of write-data registers. -/
theorem source_read_bank_alignment (c : Resolved) :
    (Casper.PfbFirCoeffGen.romPlan (coefficientConfig c)).addressARegistered = true ∧
    (Casper.PfbFirCoeffGen.romPlan (coefficientConfig c)).dataARegistered = false ∧
    (Casper.PfbFirCoeffGen.romPlan (coefficientConfig c)).bankSelectorDelayA =
      c.fanLatency + c.bramLatency ∧
    (Casper.PfbFirCoeffGen.romPlan (coefficientConfig c)).bankSelectorDelayB =
      c.fanLatency + c.bramLatency ∧
    (Casper.PfbFirTaps.childRequests (tapsConfig c)).ramBankSelectorDelay =
      c.fanLatency + c.bramLatency := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- CASPER-188: every generated coefficient RAM has positive physical address
width, including logical depth one; the one-phase tap history uses registers. -/
theorem physical_addresses_positive (c : Resolved) :
    1 ≤ (coefficientConfig c).physAddrBits :=
  Casper.PfbFirCoeffGen.phys_addr_bits_positive _

theorem one_phase_uses_padded_address_and_registers (c : Resolved) (hv : c.Valid)
    (h : c.inputExp = c.pfbExp) :
    (coefficientConfig c).physAddrBits = 1 ∧
    Casper.PfbFirTaps.historyStorage (tapsConfig c) = .registers := by
  have ht : 1 < c.taps := by have := hv.2.2.1; omega
  refine ⟨(Casper.PfbFirCoeffGen.zero_address_width _ h).2.2, ?_⟩
  simp [Casper.PfbFirTaps.historyStorage, Casper.PfbFirTaps.storage,
    Casper.PfbFirTaps.depth, tapsConfig, h, show ¬ c.taps ≤ 1 by omega]

/-- CASPER-187: the unchanged saved SLX spelling is accepted as an alias;
canonical source requests are accepted as well. -/
theorem bohman_alias_text_half_fixed :
    Casper.PfbCoeffGen.canonicalWindow "bohamwin" = "bohmanwin" ∧
    Casper.PfbCoeffGen.Window.method "bohamwin" = some .bohmanwin ∧
    Casper.PfbCoeffGen.Window.method "bohmanwin" = some .bohmanwin := by decide

/-- CASPER-192: every advertised wrapper window dispatches to a stock recipe
or to the explicit user-supplied function. -/
theorem advertised_window_dispatch_complete (name : String) (h : name ∈ windowOptions) :
    name = "userwindow" ∨ ∃ recipe, Casper.PfbCoeffGen.Window.method name = some recipe := by
  have hall : windowOptions.all (fun n => n == "userwindow" ||
      (Casper.PfbCoeffGen.Window.method n).isSome) = true := by decide
  have hn := List.all_eq_true.mp hall name h
  cases hm : Casper.PfbCoeffGen.Window.method name with
  | none => exact Or.inl (by simpa [hm] using hn)
  | some recipe => exact Or.inr ⟨recipe, rfl⟩

theorem advertised_window_fallback_correct (o : Casper.PfbCoeffGen.Window.Math)
    (custom : Casper.PfbCoeffGen.Window.Custom) (window : Casper.PfbCoeffGen.Window.Stock)
    (c : Resolved) (hm : c.taps * (coefficientConfig c).points ≤ 2147483647)
    (s : List Rat) (indices : List Nat) :
    Casper.PfbCoeffGen.Window.calculate o custom (Casper.PfbCoeffGen.Window.advertised window)
      (c.taps * (coefficientConfig c).points) (fun _ _ => .undefined) .undefined
      (fun _ => some s) false indices =
      .ok (indices.map fun i => if i = 0 then none else
        ((Casper.PfbCoeffGen.Window.vector o window
          (c.taps * (coefficientConfig c).points)).zipWith (· * ·) s)[i - 1]?) :=
  Casper.PfbFirCoeffGen.pfb_fir_window_fallback_complete o custom window (coefficientConfig c) hm s indices

/-- CASPER-330: the shared RAM layout search always returns a fitting candidate
or rejects after exhausting a finite list; the maximum-width case cannot loop. -/
theorem coefficient_layout_search_complete (c : Resolved) :
    (Casper.PfbFirCoeffGen.layoutCandidates (coefficientConfig c)).length ≤ 6 ∧
    ((∃ w, Casper.PfbFirCoeffGen.layoutWordSize? (coefficientConfig c) = some w ∧
      w ∈ Casper.PfbFirCoeffGen.layoutCandidates (coefficientConfig c) ∧
      Casper.PfbFirCoeffGen.layoutFits (coefficientConfig c).romBusWidth
        (coefficientConfig c).maxFanout (coefficientConfig c).bankCount w = true) ∨
    (Casper.PfbFirCoeffGen.layoutWordSize? (coefficientConfig c) = none ∧
      ∀ w ∈ Casper.PfbFirCoeffGen.layoutCandidates (coefficientConfig c),
        Casper.PfbFirCoeffGen.layoutFits (coefficientConfig c).romBusWidth
          (coefficientConfig c).maxFanout (coefficientConfig c).bankCount w = false)) :=
  ⟨(Casper.PfbFirCoeffGen.layout_candidates_nonempty_and_bounded _).2.1,
    Casper.PfbFirCoeffGen.layout_search_total _⟩

theorem tap_layout_search_complete (rows banks bits : Nat) (area : Bool) :
    (∃ w, w ∈ [1, 2, 4, 9, 18, 36] ∧ Casper.PfbFirTaps.tileMinimum rows area ≤ w ∧
      Casper.PfbFirTaps.layoutFits banks bits w = true ∧ 0 < bits ∧
      Casper.PfbFirTaps.ramLayout rows banks bits area = some w) ∨
    (Casper.PfbFirTaps.ramLayout rows banks bits area = none ∧
      (bits = 0 ∨ ∀ w ∈ [1, 2, 4, 9, 18, 36], Casper.PfbFirTaps.tileMinimum rows area ≤ w →
        Casper.PfbFirTaps.layoutFits banks bits w = false)) :=
  Casper.PfbFirTaps.ram_layout_bounded_and_total rows banks bits area

/-- CASPER-365: both address-implementation parameters are explicitly set. -/
theorem coefficient_both_port_implementations (c : Resolved) :
    (Casper.PfbFirCoeffGen.romPlan (coefficientConfig c)).addressAImplementation = "core" ∧
    (Casper.PfbFirCoeffGen.romPlan (coefficientConfig c)).addressBImplementation = "core" ∧
    Casper.PfbFirCoeffGen.sourceAddressImplementationAssignments =
      [("addra_implementation", "core"), ("addrb_implementation", "core")] :=
  Casper.PfbFirCoeffGen.explicit_AB_address_implementations _

/-- CASPER-337: all requested mask widths are clamped and formed in uint64,
including widths beyond binary64's consecutive-integer range. -/
theorem coefficient_masks_exact (width : Nat) :
    Casper.PfbFirCoeffGen.lowBitsMask width = 2 ^ (min 64 width) - 1 := by
  have h := Casper.PfbFirCoeffGen.lowBitsMask_exact (min 64 width) (Nat.min_le_left _ _)
  simpa [Casper.PfbFirCoeffGen.lowBitsMask] using h

/-- Finite-width complement is exact at every width, with no binary64 step. -/
theorem complement_mask_exact (width n : Nat) (hn : n < 2 ^ width) :
    Nat.xor (2 ^ width - 1) n = 2 ^ width - 1 - n := by
  let x := BitVec.ofNat width n
  have hx : x.toNat = n := by simp [x, Nat.mod_eq_of_lt hn]
  have h := BitVec.toNat_not (x := x)
  simpa only [BitVec.not_def, BitVec.toNat_xor, BitVec.toNat_allOnes, hx, Nat.xor_eq] using h


/-- The negative branch keeps the significand and its binary scale separate:
subtracting one from the significand and filling the vacated low bits equals
subtracting one after exact scaling, at every magnitude and scale. -/
theorem scaled_significand_complement_input (significand shift : Nat)
    (hs : 0 < significand) :
    Nat.lor ((significand - 1) * 2 ^ shift) (2 ^ shift - 1) =
      significand * 2 ^ shift - 1 := by
  have hp : 0 < 2 ^ shift := Nat.two_pow_pos _
  have hb : 2 ^ shift - 1 < 2 ^ shift := by omega
  have ho := Nat.two_pow_add_eq_or_of_lt hb (significand - 1)
  have hm : (significand - 1) * 2 ^ shift + 2 ^ shift = significand * 2 ^ shift := by
    calc
      (significand - 1) * 2 ^ shift + 2 ^ shift = (significand - 1 + 1) * 2 ^ shift := by
        rw [Nat.add_mul, Nat.one_mul]
      _ = significand * 2 ^ shift := by rw [Nat.sub_add_cancel hs]
  have ha : (significand - 1) * 2 ^ shift + (2 ^ shift - 1) =
      significand * 2 ^ shift - 1 := by omega
  simpa only [Nat.lor_eq, Nat.mul_comm] using ho.symm.trans (by simpa [Nat.mul_comm] using ha)

/-- Per-word negative packing after the exact significand/scale construction.
Only the physical chunk mask is uint64; the logical lane width is unrestricted. -/
def negativeCoefficientChunk (magnitude offset bits : Nat) : Nat :=
  Nat.xor (Casper.PfbFirCoeffGen.lowBitsMask bits)
    ((magnitude - 1) / 2 ^ offset % 2 ^ bits)

/-- CASPER-326/337: every physical chunk equals the corresponding chunk of the
full-width two's-complement code. This covers arbitrary logical lane widths,
not only the uint64 scalar-quantizer correspondence domain. -/
theorem negative_coefficient_chunks_exact (width magnitude offset bits : Nat)
    (hm : 0 < magnitude) (hfit : magnitude ≤ 2 ^ width)
    (hrange : offset + bits ≤ width) (hword : bits ≤ 64) :
    negativeCoefficientChunk magnitude offset bits =
      ((2 ^ width - magnitude) / 2 ^ offset) % 2 ^ bits := by
  let x := BitVec.ofNat width (magnitude - 1)
  have hx : x.toNat = magnitude - 1 := by
    simp [x, Nat.mod_eq_of_lt (show magnitude - 1 < 2 ^ width by omega)]
  have hn : (~~~x).extractLsb' offset bits = ~~~(x.extractLsb' offset bits) := by
    ext i hi
    simp
    omega
  have he := congrArg BitVec.toNat hn
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_not, hx, Nat.shiftRight_eq_div_pow] at he
  have hw : 2 ^ width - 1 - (magnitude - 1) = 2 ^ width - magnitude := by omega
  rw [hw] at he
  unfold negativeCoefficientChunk
  rw [Casper.PfbFirCoeffGen.lowBitsMask_exact bits hword,
    complement_mask_exact bits _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
  exact he.symm

/-- CASPER-326: the integer complement construction preserves every low bit of
all legal negative magnitudes in each uint64 word, not just selected examples. -/
theorem negative_coefficient_encoding_exact (width magnitude : Nat)
    (hw : width ≤ 64) (hm : 0 < magnitude) (hfit : magnitude ≤ 2 ^ width) :
    Casper.PfbFirCoeffGen.twosComplementFromMagnitude width magnitude =
      2 ^ width - magnitude := by
  have hn : magnitude - 1 < 2 ^ width := by omega
  rw [Casper.PfbFirCoeffGen.twosComplementFromMagnitude,
    if_neg (by omega), Casper.PfbFirCoeffGen.lowBitsMask_exact width hw,
    complement_mask_exact width (magnitude - 1) hn]
  omega

/-- The complete encoded scalar also round-trips for every supported uint64
coefficient width and arbitrary signed numerator/denominator. -/
theorem signed_coefficient_roundtrip (width : Nat) (num : Int) (den : Nat)
    (hw : 0 < width) (h64 : width ≤ 64) :
    Casper.PfbFirCoeffGen.signedWord width (Casper.PfbFirCoeffGen.quantize width num den) =
      Casper.PfbFirCoeffGen.quantizedInteger width num den :=
  Casper.PfbFirCoeffGen.quantize_signed_roundtrip width num den hw h64

/-- CASPER-199: the repaired generated child does not instantiate the deferred
SLX library converter at any configuration. -/
theorem repaired_float_avoids_deferred_slx (c : Resolved) (f : Casper.PfbFirTaps.FloatRequest) :
    ∀ b ∈ (Casper.PfbFirTaps.drawPfbFirTaps (tapsConfig c) f).nodes,
      b.ref ≠ "casper_library_misc/fixed_to_float" :=
  Casper.PfbFirTaps.drawing_never_instantiates_fixed_to_float _ f

/-- CASPER-199/221: all requested scalar products receive a converter with the
requested exponent, fraction and latency, and both wire endpoints are present. -/
theorem floating_conversion_lanes_complete (c : Resolved) (hv : c.Valid)
    (f : Casper.PfbFirTaps.FloatRequest) (hf : f.enabled = true) :
    ∀ idx, idx < c.taps * components c →
      let name := "coeff_float_" ++ toString (idx + 1)
      (∃ b ∈ (Casper.PfbFirTaps.drawPfbFirTaps (tapsConfig c) f).nodes,
        b.name = name ∧ b.ref = "xbsIndex_r4/Convert" ∧
        Casper.PfbFirTaps.lookupParam b.params "exp_bits" = some (toString f.exponent) ∧
        Casper.PfbFirTaps.lookupParam b.params "fraction_bits" = some (toString f.fraction) ∧
        Casper.PfbFirTaps.lookupParam b.params "latency" = some (toString f.conversionLatency.toNat)) ∧
      ⟨"coeff_split", idx + 1, name, 1⟩ ∈ (Casper.PfbFirTaps.drawPfbFirTaps (tapsConfig c) f).wires ∧
      ⟨name, 1, "coeff_float_bus", idx + 1⟩ ∈ (Casper.PfbFirTaps.drawPfbFirTaps (tapsConfig c) f).wires := by
  have ht : 0 < (tapsConfig c).taps := by have := hv.2.2.1; change 0 < c.taps; omega
  have hs : 0 < (tapsConfig c).streams := hv.1
  have h := (Casper.PfbFirTaps.drawing_float_converters_exact (tapsConfig c) f ht hs hf).2.2.2.2
  simpa only [(taps_child_geometry c).1, show (tapsConfig c).taps = c.taps from rfl] using h

/-- CASPER-221/279: both physical components of a complex public stream are
counted for multiplication, conversion, summation and output expansion. -/
theorem floating_component_counts (c : RawConfig) (hi : 0 ≤ c.inputExp) :
    let child := rawTapsConfig c
    let lanes := (if c.complexData then 2 else 1) * (c.streams.toNat * 2 ^ c.inputExp.toNat)
    (Casper.PfbFirTaps.floatChildRequests child).multiplierVectorA = c.taps.toNat * lanes ∧
    (Casper.PfbFirTaps.floatChildRequests child).multiplierVectorB = c.taps.toNat * lanes ∧
    (Casper.PfbFirTaps.floatChildRequests child).converterVectors = c.taps.toNat * lanes ∧
    (Casper.PfbFirTaps.floatChildRequests child).adderVectorCount = lanes ∧
    (floatingWrapperRequests c).expandedWidth =
      (if c.complexData then 2 else 1) * floatingDataWidth c := by
  have hn : (-c.inputExp).toNat = 0 := by omega
  simp [Casper.PfbFirTaps.floatChildRequests, Casper.PfbFirTaps.components,
    Casper.PfbFirTaps.resolve, Casper.PfbFirTaps.resolvedOutputs,
    Casper.PfbFirTaps.outputNumerator, Casper.PfbFirTaps.outputDenominator,
    rawTapsConfig, floatingWrapperRequests, hn]

/-- CASPER-280: invalid nonzero tap counts are rejected before any child branch,
regardless of all remaining mask inputs. -/
theorem invalid_taps_rejected_before_children (c : RawConfig) (g : GrowthResolution)
    (hz : c.taps ≠ 0) (hbad : c.taps < 4 ∨ c.taps % 2 ≠ 0) :
    plan c g = .rejected (if c.taps < 0 then .invalidTapCount else .minimumTaps) := by
  by_cases hn : c.taps < 0
  · simp [plan, hn]
  · simpa [hn] using minimum_guard_before_async c g (by omega) hz hbad

theorem productive_children_have_even_taps (c : RawConfig) (hp : WrapperProceed c) :
    4 ≤ (rawCoefficientConfig c).taps ∧ (rawCoefficientConfig c).taps % 2 = 0 ∧
    4 ≤ (rawTapsConfig c).taps ∧ (rawTapsConfig c).taps % 2 = 0 :=
  ⟨hp.1, hp.2.1, hp.1, hp.2.1⟩



/-! ## Independent parent and coefficient-child cache lifecycles -/

/-- The numeric formatter supplies the serialized binary64 fwidth. The source
places this text and both drawing versions before the original mask arguments. -/
def wrapperStateArgs (defaults : Casper.PfbFirCoeffGen.MatlabValue) (fwidthText : String)
    (arguments : List Casper.PfbFirCoeffGen.MatlabValue) : List Casper.PfbFirCoeffGen.MatlabValue :=
  [Casper.PfbFirCoeffGen.matlabChar "defaults", defaults,
   Casper.PfbFirCoeffGen.matlabChar "fwidth_text", Casper.PfbFirCoeffGen.matlabChar fwidthText,
   Casper.PfbFirCoeffGen.matlabChar "draw_version", Casper.PfbFirCoeffGen.matlabReal .double 5,
   Casper.PfbFirCoeffGen.matlabChar "drawing_version", Casper.PfbFirCoeffGen.matlabReal .double 1] ++ arguments

theorem wrapper_cache_key_exact (defaults : Casper.PfbFirCoeffGen.MatlabValue)
    (text : String) (arguments : List Casper.PfbFirCoeffGen.MatlabValue) :
    (wrapperStateArgs defaults text arguments)[3]? = some (Casper.PfbFirCoeffGen.matlabChar text) ∧
    (wrapperStateArgs defaults text arguments)[5]? = some (Casper.PfbFirCoeffGen.matlabReal .double 5) ∧
    (wrapperStateArgs defaults text arguments)[7]? = some (Casper.PfbFirCoeffGen.matlabReal .double 1) :=
  ⟨rfl, rfl, rfl⟩

def customWindow (c : RawConfig) : Bool := decide (0 < c.taps) && c.window == "userwindow"

def wrapperParentCacheHit (c : RawConfig) (isLibrary : Bool)
    (previous : Option Casper.PfbFirCoeffGen.SavedUserData)
    (defaults : Casper.PfbFirCoeffGen.MatlabValue) (text : String)
    (arguments : List Casper.PfbFirCoeffGen.MatlabValue) (hash : Nat) : Bool :=
  !customWindow c && Casper.PfbFirCoeffGen.sameStateCheck isLibrary previous
    (wrapperStateArgs defaults text arguments) hash

/-- The predicate supplied to reuse_block is the source's resolved strcmpi
comparison after link-status/ancestor resolution. Force-reuse is a distinct
input: it can retain a stale child unless the parent first deletes that child. -/
inductive CoefficientChildAction where
  | freshMissing | freshCustom | reuseMatching | retainForcedStale | replaceStale
  deriving DecidableEq

def coefficientChildAction (c : RawConfig)
    (previous : Option Casper.PfbFirCoeffGen.ChildBlockState) (sourceMatches forceReuse : Bool) :
    CoefficientChildAction :=
  if customWindow c then .freshCustom
  else match previous with
    | none => .freshMissing
    | some _ => if sourceMatches then .reuseMatching
        else if forceReuse then .retainForcedStale else .replaceStale

def coefficientChildAfter (c : RawConfig)
    (previous : Option Casper.PfbFirCoeffGen.ChildBlockState) (sourceMatches forceReuse : Bool)
    (libraryDefaults overrides : List (String × String)) : Casper.PfbFirCoeffGen.ChildBlockState :=
  let fresh : Casper.PfbFirCoeffGen.ChildBlockState :=
    { refblk := "casper_library_pfbs/pfb_fir_coeff_gen"
      params := Casper.PfbFirCoeffGen.applyParams libraryDefaults overrides }
  if customWindow c then fresh
  else match previous with
    | none => fresh
    | some child => if sourceMatches || forceReuse then
        { child with params := Casper.PfbFirCoeffGen.applyParams child.params overrides }
      else fresh

/-- CASPER-028/064: every nonempty custom-window request bypasses the parent
cache and recreates the coefficient generator, for every old cache and child. -/
theorem custom_window_rebuilds_child (c : RawConfig) (ht : 0 < c.taps)
    (hw : c.window = "userwindow") (isLibrary : Bool)
    (parent : Option Casper.PfbFirCoeffGen.SavedUserData)
    (defaults : Casper.PfbFirCoeffGen.MatlabValue) (text : String)
    (arguments : List Casper.PfbFirCoeffGen.MatlabValue) (hash : Nat)
    (child : Option Casper.PfbFirCoeffGen.ChildBlockState) (matchesSource forced : Bool)
    (libraryDefaults overrides : List (String × String)) :
    wrapperParentCacheHit c isLibrary parent defaults text arguments hash = false ∧
    coefficientChildAction c child matchesSource forced = .freshCustom ∧
    (coefficientChildAfter c child matchesSource forced libraryDefaults overrides).refblk =
      "casper_library_pfbs/pfb_fir_coeff_gen" ∧
    (coefficientChildAfter c child matchesSource forced libraryDefaults overrides).params =
      Casper.PfbFirCoeffGen.applyParams libraryDefaults overrides := by
  simp [customWindow, wrapperParentCacheHit, coefficientChildAction, coefficientChildAfter, ht, hw]

/-- All ordinary reuse branches stay visible, independently of the parent's
cache result. A forced mismatch does not become a fresh correct child. -/
theorem coefficient_child_lifecycle_cases (c : RawConfig) (hc : customWindow c = false)
    (old : Casper.PfbFirCoeffGen.ChildBlockState) (libraryDefaults overrides : List (String × String)) :
    coefficientChildAction c none false false = .freshMissing ∧
    coefficientChildAction c (some old) true false = .reuseMatching ∧
    coefficientChildAction c (some old) false true = .retainForcedStale ∧
    coefficientChildAction c (some old) false false = .replaceStale ∧
    (coefficientChildAfter c (some old) true false libraryDefaults overrides).refblk = old.refblk ∧
    (coefficientChildAfter c (some old) false true libraryDefaults overrides).refblk = old.refblk ∧
    (coefficientChildAfter c (some old) false false libraryDefaults overrides).refblk =
      "casper_library_pfbs/pfb_fir_coeff_gen" := by
  simp [coefficientChildAction, coefficientChildAfter, hc]

theorem ordinary_parent_cache_independent (c : RawConfig) (hc : customWindow c = false)
    (isLibrary : Bool) (parent : Option Casper.PfbFirCoeffGen.SavedUserData)
    (defaults : Casper.PfbFirCoeffGen.MatlabValue) (text : String)
    (arguments : List Casper.PfbFirCoeffGen.MatlabValue) (hash : Nat) :
    wrapperParentCacheHit c isLibrary parent defaults text arguments hash =
      Casper.PfbFirCoeffGen.sameStateCheck isLibrary parent (wrapperStateArgs defaults text arguments) hash := by
  simp [wrapperParentCacheHit, hc]

/-- Clearing the parent's state field before delete_lines makes every later
cache lookup miss, even if a child callback throws before save_state. -/
theorem redraw_invalidates_parent_cache (c : RawConfig)
    (old : Casper.PfbFirCoeffGen.SavedUserData)
    (defaults : Casper.PfbFirCoeffGen.MatlabValue) (text : String)
    (arguments : List Casper.PfbFirCoeffGen.MatlabValue) (hash : Nat) :
    wrapperParentCacheHit c false (Casper.PfbFirCoeffGen.invalidateStateRecord (some old))
      defaults text arguments hash = false ∧
    (Casper.PfbFirCoeffGen.invalidateStateRecord (some old)).map (·.snapshot) = some old.snapshot ∧
    (Casper.PfbFirCoeffGen.invalidateStateRecord (some old)).map (·.parameters) = some old.parameters := by
  have h := Casper.PfbFirCoeffGen.invalidate_state_clears_general_cache old
  refine ⟨?_, h.2.1, h.2.2⟩
  simp [wrapperParentCacheHit, h.1 hash (wrapperStateArgs defaults text arguments)]

inductive WrapperCacheStage where
  | rejectTaps | cached | clearThenEmpty | clearThenRedraw
  deriving DecidableEq

/-- Tap validation precedes same_state; empty storage follows a cache miss. -/
def wrapperCacheStage (c : RawConfig) (parentSameState : Bool) : WrapperCacheStage :=
  if c.taps ≠ 0 ∧ (c.taps < 4 ∨ c.taps % 2 ≠ 0) then .rejectTaps
  else if !customWindow c && parentSameState then .cached
  else if c.taps = 0 then .clearThenEmpty else .clearThenRedraw

theorem invalid_taps_precede_cache (c : RawConfig) (cached : Bool)
    (hz : c.taps ≠ 0) (hbad : c.taps < 4 ∨ c.taps % 2 ≠ 0) :
    wrapperCacheStage c cached = .rejectTaps := by
  simp [wrapperCacheStage, hz, hbad]

theorem custom_redraw_precedes_children (c : RawConfig) (hp : WrapperProceed c)
    (hw : c.window = "userwindow") (cached : Bool) :
    wrapperCacheStage c cached = .clearThenRedraw := by
  have ht : 0 < c.taps := by have := hp.1; omega
  have he := hp.2.1
  have hn : ¬ c.taps < 4 := by have := hp.1; omega
  simp [wrapperCacheStage, customWindow, ht, hw, he, hn, show c.taps ≠ 0 by omega]


end Casper.PfbFirGeneric
