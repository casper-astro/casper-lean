import Std

/-!
Source requests for `casper_library_ffts/butterfly_direct`, at
`xzackli/mlib_devel@6989d899ee09873333fdad1b6c182869bcfa027f`.

The 34 public mask parameters are represented after evaluation, with signed
integral values preserved. The empty branch precedes fixed policy decoding.
A nonempty request still awaits concrete child resolution and packing checks.
-/

namespace Casper.ButterflyDirectFamily

structure Parameters where
  nInputs : Int := 1
  biplex : Bool := true
  fftSize : Int := 6
  coeffs : List Int :=
    [0, 16, 8, 24, 4, 20, 12, 28, 2, 18, 10, 26, 6, 22, 14, 30,
     1, 17, 9, 25, 5, 21, 13, 29, 3, 19, 11, 27, 7, 23, 15, 31]
  stepPeriod : Int := 1
  coeffBitWidth : Int := 18
  inputBitWidth : Int := 18
  binPtIn : Int := 17
  bitgrowth : Bool := false
  downshift : Bool := false
  floating : Bool := false
  floatSelection : Int := 1
  expWidth : Int := 6
  fracWidth : Int := 25
  async : Bool := false
  addLatency : Int := 1
  multLatency : Int := 2
  bramLatency : Int := 2
  convLatency : Int := 1
  addPipeLatency : Int := 0
  multPipeLatency : Int := 0
  quantization : String := "Truncate"
  overflow : String := "Wrap"
  coeffsBitLimit : Int := 8
  coeffSharing : Bool := true
  coeffDecimation : Bool := true
  coeffGeneration : Bool := true
  calBits : Int := 1
  rotationBits : Int := 25
  maxFanout : Int := 4
  useHdl : Bool := false
  useEmbedded : Bool := false
  hardcodeShifts : Bool := false
  dsp48Adders : Bool := false
  deriving DecidableEq, Repr

/-- The direct initializer now supplies the same logical false to all branches. -/
def initializerDefaults : Parameters := {}

/-- The actual stored SID14 mask is a successful empty configuration. -/
def libraryDefaults : Parameters :=
  { fftSize := 0, coeffs := [0, 1, 2, 3], addLatency := 2,
    expWidth := 8, fracWidth := 24 }

def publicMaskParameters : List String :=
  ["n_inputs", "biplex", "FFTSize", "Coeffs", "StepPeriod", "coeff_bit_width",
   "input_bit_width", "bin_pt_in", "bitgrowth", "downshift", "floating_point",
   "float_type", "exp_width", "frac_width", "async", "add_latency",
   "mult_latency", "bram_latency", "conv_latency", "add_pipe_latency",
   "mult_pipe_latency", "quantization", "overflow", "coeffs_bit_limit",
   "coeff_sharing", "coeff_decimation", "coeff_generation", "cal_bits",
   "n_bits_rotation", "max_fanout", "use_hdl", "use_embedded",
   "hardcode_shifts", "dsp48_adders"]

def maskQuantizationOptions : List String :=
  ["Truncate", "Round  (unbiased: +/- Inf)", "Round  (unbiased: Even Values)"]

def maskOverflowOptions : List String := ["Wrap", "Saturate", "Error"]

inductive TwiddleKind
  | passThrough | coeffZero | coeffOne | stageTwo | general
  deriving DecidableEq, Repr

def twiddleKind (p : Parameters) : TwiddleKind :=
  match p.coeffs with
  | [c] =>
      if c = 0 then (if p.biplex then .passThrough else .coeffZero)
      else if c = 1 ∧ p.floating = false then .coeffOne else .general
  | [c, d] =>
      if c = 0 ∧ d = 1 ∧ p.stepPeriod = p.fftSize - 2 then .stageTwo else .general
  | _ => .general

def twiddleLibraryPath : TwiddleKind → String
  | .passThrough => "casper_library_ffts_twiddle/twiddle_pass_through"
  | .coeffZero => "casper_library_ffts_twiddle/twiddle_coeff_0"
  | .coeffOne => "casper_library_ffts_twiddle/twiddle_coeff_1"
  | .stageTwo => "casper_library_ffts_twiddle/twiddle_stage_2"
  | .general => "casper_library_ffts_twiddle/twiddle_general"

def effectiveBinPt (p : Parameters) : Int :=
  if p.binPtIn = -1 then p.inputBitWidth - 1 else p.binPtIn

def effectiveAddLatency (p : Parameters) : Int :=
  if p.dsp48Adders then 2 else p.addLatency

def selectedExpWidth (p : Parameters) : Int :=
  if p.floatSelection = 2 then p.expWidth else 8

def selectedFracWidth (p : Parameters) : Int :=
  if p.floatSelection = 2 then p.fracWidth else 24

def selectedFloatType (p : Parameters) : Int :=
  if p.floatSelection = 2 then 2 else 1

def addPipeline (p : Parameters) : Int :=
  if 0 < p.addPipeLatency then p.addPipeLatency else 0

def pipelineEnabled (p : Parameters) : Bool := decide (0 < p.addPipeLatency)

/-- A fixed DSP request and every floating adder use the DSP48 core. -/
def adderImplementation (p : Parameters) : String :=
  if p.floating || p.dsp48Adders then "DSP48 core" else "behavioral HDL"

def muxLatency (p : Parameters) : Int :=
  if p.bitgrowth || p.hardcodeShifts then 0 else 1

def generalWidthExtra (p : Parameters) : Int :=
  if twiddleKind p = .general then 1 else 0

def twiddleFixedOutputWidth (p : Parameters) : Int :=
  p.inputBitWidth + generalWidthExtra p

def addsubFixedOutputWidth (p : Parameters) : Int :=
  twiddleFixedOutputWidth p + 1

def fixedOutputWidth (p : Parameters) : Int :=
  p.inputBitWidth + if p.bitgrowth then 1 else 0

inductive ScaleMode
  | floating | grow | hardcodedKeep | hardcodedHalf | dynamic
  deriving DecidableEq, Repr

def scaleMode (p : Parameters) : ScaleMode :=
  if p.floating then .floating
  else if p.bitgrowth then .grow
  else if p.hardcodeShifts then
    if p.downshift then .hardcodedHalf else .hardcodedKeep
  else .dynamic

/-- Source lines239--255 execute independently of the eventual float branch. -/
def convertInputWidth (p : Parameters) : Int :=
  addsubFixedOutputWidth p + if !p.bitgrowth && !p.hardcodeShifts then 1 else 0

def convertInputBinPt (p : Parameters) : Int :=
  effectiveBinPt p +
    if !p.bitgrowth && (!p.hardcodeShifts || p.downshift) then 1 else 0

def quantizationCode (s : String) : Option Int :=
  if s = "Truncate" then some 0
  else if s = "Round  (unbiased: +/- Inf)" then some 1
  else if s = "Round  (unbiased: Even Values)" then some 2
  else none

def childOverflow (s : String) : String :=
  if s = "Flag as error" then "Error" else s

def overflowCode (s : String) : Option Int :=
  let s := childOverflow s
  if s = "Wrap" then some 0
  else if s = "Saturate" then some 1
  else if s = "Error" then some 2
  else none

structure Port where
  number : Nat
  name : String
  deriving DecidableEq, Repr

/-- Requested ports of a nonempty construction, created before the twiddle. -/
def inputPorts (p : Parameters) : List Port :=
  [⟨1, "a"⟩, ⟨2, "b"⟩, ⟨3, "sync_in"⟩, ⟨4, "shift"⟩] ++
    if p.async then [⟨5, "en"⟩] else []

def outputPorts (p : Parameters) : List Port :=
  [⟨1, "a+bw"⟩, ⟨2, "a-bw"⟩, ⟨3, "of"⟩, ⟨4, "sync_out"⟩] ++
    if p.async then [⟨5, "dvalid"⟩] else []

def outputComponentWidth (p : Parameters) : Int :=
  if p.floating then selectedExpWidth p + selectedFracWidth p else fixedOutputWidth p

def outputBusWidth (p : Parameters) : Int := 2 * p.nInputs * outputComponentWidth p

/-- Both the floating zero constant and grouped fixed flags are one bit per lane. -/
def overflowPortWidth (p : Parameters) : Int := p.nInputs

structure AdderRequest where
  lanes : Int
  subtract : Bool
  inputAWidth : Int
  inputBWidth : Int
  binaryPoint : Int
  outputWidth : Int
  complex : Bool := true
  misc : Bool := false
  async : Bool := false
  floating : Bool
  floatSelection : Int
  exponentWidth : Int
  fractionWidth : Int
  quantization : Int := 0
  overflow : Int := 0
  implementation : String
  latency : Int
  pipelineEnabled : Bool
  pipelineLatency : Int
  deriving DecidableEq, Repr

/-- Mask values passed to each bus_addsub; child float normalization follows. -/
def adderRequest (p : Parameters) (subtract : Bool) : AdderRequest :=
  { lanes := p.nInputs, subtract := subtract,
    inputAWidth := p.inputBitWidth, inputBWidth := twiddleFixedOutputWidth p,
    binaryPoint := effectiveBinPt p, outputWidth := addsubFixedOutputWidth p,
    floating := p.floating, floatSelection := selectedFloatType p,
    exponentWidth := selectedExpWidth p, fractionWidth := selectedFracWidth p,
    implementation := adderImplementation p, latency := effectiveAddLatency p,
    pipelineEnabled := pipelineEnabled p, pipelineLatency := p.addPipeLatency }

structure ConversionRequest where
  complexLanes : Int
  inputWidth : Int
  inputBinaryPoint : Int
  outputWidth : Int
  outputBinaryPoint : Int
  quantization : Int
  overflow : Int
  latency : Int
  complex : Bool := true
  misc : Bool := false
  overflowOutput : Bool := true
  deriving DecidableEq, Repr

inductive ConversionFailure
  | undefinedQuantization (value : String)
  | undefinedOverflow (value : String)
  deriving DecidableEq, Repr

/-- The fixed overflow switch is checked before child construction. Quantization
is decoded only when drawing the output converter. -/
def conversionRequest (p : Parameters) : Except ConversionFailure ConversionRequest := do
  let some q := quantizationCode p.quantization
    | throw (.undefinedQuantization p.quantization)
  let some o := overflowCode p.overflow
    | throw (.undefinedOverflow p.overflow)
  pure
    { complexLanes := 2 * p.nInputs
      inputWidth := convertInputWidth p
      inputBinaryPoint := convertInputBinPt p
      outputWidth := fixedOutputWidth p
      outputBinaryPoint := effectiveBinPt p
      quantization := q
      overflow := o
      latency := p.convLatency }

/-- Exact finite-integer form of ceiling log2 on positive integer arguments. -/
def ceilingLogTwo (n : Nat) : Nat :=
  if n ≤ 1 then 0 else (n - 1).log2 + 1

inductive FanLatencyRequest
  | resolved (cycles : Nat)
  | nonpositiveRatio (numerator denominator : Int)
  deriving DecidableEq, Repr

/-- For positive lane count and fanout this computes max(1,ceil(log2(4n/f))).
Other signed values remain an explicit MATLAB log/format correspondence case,
including when the expression is evaluated but no dynamic path consumes it. -/
def shiftFanRequest (p : Parameters) : FanLatencyRequest :=
  if 0 < p.nInputs ∧ 0 < p.maxFanout then
    .resolved (max 1 (ceilingLogTwo ((4 * p.nInputs + p.maxFanout - 1) / p.maxFanout).toNat))
  else .nonpositiveRatio (4 * p.nInputs) p.maxFanout

/-- Source-relative delay after twiddle output, as requested by data nodes. -/
def tailDataLatency (p : Parameters) : Int :=
  effectiveAddLatency p + 2 * addPipeline p +
    if p.floating then 0 else muxLatency p + p.convLatency

/-- Both input and output adder banks contribute to sync and dvalid. -/
def tailControlLatency (p : Parameters) : Int :=
  effectiveAddLatency p + 2 * max 0 p.addPipeLatency +
    if p.floating then 0 else muxLatency p + p.convLatency

/-- Float flags are constants. Fixed detector output then crosses a one-cycle
bus_relational; constant-false child flags have their own startup convention. -/
def tailFlagLatency (p : Parameters) : Option Int :=
  if p.floating then none else some (tailDataLatency p + 1)

def commonTwiddleParameterNames : List String := ["n_inputs", "async"]
def delayedTwiddleParameterNames : List String :=
  ["add_latency", "mult_latency", "bram_latency", "conv_latency"]
def floatingTwiddleParameterNames : List String :=
  ["input_bit_width", "bin_pt_in", "floating_point", "float_type", "exp_width", "frac_width"]

def twiddleParameterNames : TwiddleKind → List String
  | .passThrough => commonTwiddleParameterNames
  | .coeffZero => commonTwiddleParameterNames ++ delayedTwiddleParameterNames
  | .coeffOne => commonTwiddleParameterNames ++ delayedTwiddleParameterNames ++
      ["input_bit_width", "bin_pt_in"]
  | .stageTwo => commonTwiddleParameterNames ++ delayedTwiddleParameterNames ++
      ["FFTSize"] ++ floatingTwiddleParameterNames
  | .general => commonTwiddleParameterNames ++ delayedTwiddleParameterNames ++
      ["FFTSize", "Coeffs", "StepPeriod", "coeff_bit_width", "input_bit_width",
       "bin_pt_in", "coeffs_bit_limit", "coeff_sharing", "coeff_decimation",
       "coeff_generation", "cal_bits", "n_bits_rotation", "floating_point",
       "float_type", "exp_width", "frac_width", "add_pipe_latency",
       "mult_pipe_latency", "max_fanout", "use_hdl", "use_embedded",
       "quantization", "overflow"]

/-- Exact fields in pinned twiddle SLX SID8 (coefficient-one mask). -/
def coeffOneMaskParameters : List String :=
  ["n_inputs", "input_bit_width", "bin_pt_in", "add_latency", "mult_latency",
   "bram_latency", "conv_latency", "async"]

structure Plan where
  parameters : Parameters
  twiddle : TwiddleKind
  scale : ScaleMode
  plus : AdderRequest
  minus : AdderRequest
  dataLatencyAfterTwiddle : Int
  controlLatencyAfterTwiddle : Int
  flagLatencyAfterTwiddle : Option Int
  shiftFan : FanLatencyRequest
  deriving DecidableEq, Repr

def requestedPlan (p : Parameters) : Plan :=
  { parameters := p, twiddle := twiddleKind p, scale := scaleMode p,
    plus := adderRequest p false, minus := adderRequest p true,
    dataLatencyAfterTwiddle := tailDataLatency p,
    controlLatencyAfterTwiddle := tailControlLatency p,
    flagLatencyAfterTwiddle := tailFlagLatency p, shiftFan := shiftFanRequest p }

inductive ConstructionFailure
  | invalidOverflow (label : String)
  | packingBounds
  | negativeCoefficientOneDelay (latency : Int)
  deriving DecidableEq, Repr

inductive RequestOutcome
  | empty
  | failed (error : ConstructionFailure)
  /-- A source request awaiting the exact reachable child resolvers. -/
  | needsChildren (plan : Plan)
  deriving DecidableEq, Repr

def PolicyReady (p : Parameters) : Prop :=
  p.floating = true ∨ (overflowCode p.overflow).isSome = true

instance policyReadyDecidable (p : Parameters) : Decidable (PolicyReady p) := by
  unfold PolicyReady
  infer_instance

def buildRequest (p : Parameters) : RequestOutcome :=
  if p.nInputs = 0 ∨ p.fftSize = 0 then .empty
  else if PolicyReady p then .needsChildren (requestedPlan p)
  else .failed (.invalidOverflow p.overflow)

theorem all_mask_parameters_represented : publicMaskParameters.length = 34 := by decide

theorem library_default_is_empty : buildRequest libraryDefaults = .empty := by decide

theorem initializer_and_library_defaults_differ :
    initializerDefaults.fftSize = 6 ∧ libraryDefaults.fftSize = 0 ∧
    initializerDefaults.addLatency = 1 ∧ libraryDefaults.addLatency = 2 ∧
    initializerDefaults.expWidth = 6 ∧ libraryDefaults.expWidth = 8 ∧
    initializerDefaults.fracWidth = 25 ∧ libraryDefaults.fracWidth = 24 := by decide

theorem empty_has_priority (p : Parameters) (h : p.nInputs = 0 ∨ p.fftSize = 0) :
    buildRequest p = .empty := by simp [buildRequest, h]

theorem request_partition (p : Parameters) :
    buildRequest p = .empty ∨ buildRequest p = .needsChildren (requestedPlan p) ∨
    buildRequest p = .failed (.invalidOverflow p.overflow) := by
  unfold buildRequest
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

theorem nonempty_request (p : Parameters) (hn : p.nInputs ≠ 0) (hf : p.fftSize ≠ 0)
    (ho : p.floating = true ∨ (overflowCode p.overflow).isSome = true) :
    buildRequest p = .needsChildren (requestedPlan p) := by
  simp [buildRequest, hn, hf, show PolicyReady p from ho]

theorem coeff_one_choice (p : Parameters) :
    twiddleKind { p with coeffs := [1] } = if p.floating then .general else .coeffOne := by
  cases hf : p.floating <;> simp [twiddleKind]

theorem coeff_zero_biplex_choice (p : Parameters) :
    twiddleKind { p with coeffs := [0], biplex := true } = .passThrough := by
  simp [twiddleKind]

theorem coeff_zero_direct_choice (p : Parameters) :
    twiddleKind { p with coeffs := [0], biplex := false } = .coeffZero := by
  simp [twiddleKind]

theorem stage_two_choice (p : Parameters) :
    twiddleKind { p with coeffs := [0, 1], stepPeriod := p.fftSize - 2 } = .stageTwo := by
  simp [twiddleKind]

theorem empty_coefficients_reach_general (p : Parameters) :
    twiddleKind { p with coeffs := [] } = .general := by simp [twiddleKind]

theorem coeff_one_declared_mask (p : Parameters) (hk : (requestedPlan p).twiddle = .coeffOne) :
    (twiddleParameterNames (requestedPlan p).twiddle).Perm coeffOneMaskParameters := by
  rw [hk]
  exact List.perm_ext_iff_of_nodup (by decide) (by decide) |>.mpr
    (by intro s; simp [twiddleParameterNames, commonTwiddleParameterNames,
      delayedTwiddleParameterNames, coeffOneMaskParameters]; grind)

theorem initializer_floating_fallback_fixed :
    initializerDefaults.floating = false ∧
    (requestedPlan initializerDefaults).scale = .dynamic ∧
    (requestedPlan initializerDefaults).plus.floating = false ∧
    (requestedPlan initializerDefaults).minus.floating = false ∧
    (requestedPlan initializerDefaults).plus.implementation = "behavioral HDL" := by decide

theorem backwards_binary_point (p : Parameters) :
    effectiveBinPt { p with binPtIn := -1 } = p.inputBitWidth - 1 := by
  simp [effectiveBinPt]

theorem dsp48_requests (p : Parameters) (h : p.dsp48Adders = true) :
    (requestedPlan p).plus.implementation = "DSP48 core" ∧
    (requestedPlan p).minus.implementation = "DSP48 core" ∧
    (requestedPlan p).plus.latency = 2 ∧ (requestedPlan p).minus.latency = 2 := by
  simp [requestedPlan, adderRequest, adderImplementation, effectiveAddLatency, h]

theorem single_precision_widths (p : Parameters) (h : p.floatSelection ≠ 2) :
    selectedExpWidth p = 8 ∧ selectedFracWidth p = 24 := by
  simp [selectedExpWidth, selectedFracWidth, h]

theorem downstream_adders_are_clocked (p : Parameters) (subtract : Bool) :
    (adderRequest p subtract).async = false ∧
      (adderRequest p subtract).complex = true ∧
      (adderRequest p subtract).misc = false := by simp [adderRequest]

theorem floating_overflow_width (p : Parameters) :
    overflowPortWidth { p with floating := true } = p.nInputs := by simp [overflowPortWidth]

theorem fixed_overflow_width (p : Parameters) :
    overflowPortWidth { p with floating := false } = p.nInputs := by simp [overflowPortWidth]

theorem pipeline_alignment (p : Parameters) :
    tailDataLatency p = tailControlLatency p := by
  unfold tailDataLatency tailControlLatency addPipeline
  split <;> omega

theorem floating_timing_aligned (p : Parameters) (_h : p.floating = true) :
    tailDataLatency p = tailControlLatency p := pipeline_alignment p

theorem fixed_pipeline_alignment (p : Parameters) (hf : p.floating = false) :
    (requestedPlan p).controlLatencyAfterTwiddle =
      effectiveAddLatency p + 2 * max 0 p.addPipeLatency + (muxLatency p + p.convLatency) ∧
    (requestedPlan p).controlLatencyAfterTwiddle =
      (requestedPlan p).dataLatencyAfterTwiddle := by
  exact ⟨by simp [requestedPlan, tailControlLatency, hf], (pipeline_alignment p).symm⟩

theorem mask_error_conversion (p : Parameters) (hq : quantizationCode p.quantization = some q)
    (he : p.overflow = "Error" ∨ p.overflow = "Flag as error") :
    childOverflow p.overflow = "Error" ∧
    ∃ r, conversionRequest p = .ok r ∧ r.overflow = 2 ∧ r.quantization = q := by
  rcases he with he | he <;> simp only [conversionRequest, he, hq] <;> exact ⟨rfl, _, rfl, rfl, rfl⟩

theorem mask_quantization_options_have_codes :
    quantizationCode "Truncate" = some 0 ∧
    quantizationCode "Round  (unbiased: +/- Inf)" = some 1 ∧
    quantizationCode "Round  (unbiased: Even Values)" = some 2 := by decide

theorem positive_default_fan_latency : shiftFanRequest initializerDefaults = .resolved 1 := by decide

theorem integer_inputs_preserved :
    (requestedPlan { initializerDefaults with nInputs := -3 }).parameters.nInputs = -3 ∧
    (requestedPlan { initializerDefaults with convLatency := -2 }).parameters.convLatency = -2 := by
  decide

theorem no_backpressure_ports (p : Parameters) :
    !(inputPorts p).any (fun port => port.name == "ready") = true ∧
      !(outputPorts p).any (fun port => port.name == "ready") = true := by
  cases ha : p.async <;> simp [inputPorts, outputPorts, ha]

end Casper.ButterflyDirectFamily
