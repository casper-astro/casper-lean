import CasperLean.Blocks.ButterflyDirectFamilyConfig
import Init.Data.Rat

/-!
Resolved source planning for `casper_library_ffts/fft_direct`, m2025a
`6989d899ee09873333fdad1b6c182869bcfa027f`, initializer and stored SID19 mask.

Signed dimension values are retained. Multiplier codes and shift schedules use
exact rationals, distinguishing rejected selectors from legal fractional schedule values. A planned
request is not a claim that its butterfly children initialize. The execution
layer closes their resolvers. NaN/infinity, raw nonintegral dimensions,
character-row fallbacks, expression lookup, and vendor diagram edits remain
explicit external correspondence boundaries.
-/

namespace Casper.FftDirectFamily

structure Parameters where
  nStreams : Int := 1
  fftSize : Int := 2
  inputBitWidth : Int := 18
  binPtIn : Int := 17
  coeffBitWidth : Int := 18
  mapTail : Bool := true
  largerFftSize : Int := 12
  startStage : Int := 10
  async : Bool := false
  addLatency : Int := 1
  multLatency : Int := 2
  bramLatency : Int := 2
  convLatency : Int := 1
  addPipeLatency : Int := 0
  multPipeLatency : Int := 0
  quantization : String := "Round  (unbiased: +/- Inf)"
  overflow : String := "Saturate"
  coeffsBitLimit : Int := 9
  coeffSharing : Bool := true
  coeffDecimation : Bool := true
  coeffGeneration : Bool := true
  floating : Bool := false
  floatSelection : Int := 1
  expWidth : Int := 8
  fracWidth : Int := 24
  calBits : Int := 1
  rotationBits : Int := 25
  maxFanout : Int := 4
  multSpec : List Rat := [2]
  bitgrowth : Bool := false
  maxBits : Int := 19
  hardcodeShifts : Bool := true
  shiftSchedule : List Rat := [1, 1, 0]
  dsp48Adders : Bool := false
  deriving DecidableEq

/-- Logical/numeric mask adapter of fallback values, not raw MATLAB char rows. -/
def initializerDefaults : Parameters := {}

/-- The stored mask uses a negative placeholder exponent, guarded by library context. -/
def libraryDefaults : Parameters := { fftSize := -1, binPtIn := -1 }

def publicMaskParameters : List String :=
  ["n_streams", "FFTSize", "input_bit_width", "bin_pt_in", "coeff_bit_width",
   "map_tail", "LargerFFTSize", "StartStage", "async", "floating_point",
   "float_type", "exp_width", "frac_width", "add_latency", "mult_latency",
   "bram_latency", "conv_latency", "add_pipe_latency", "mult_pipe_latency",
   "quantization", "overflow", "coeffs_bit_limit", "coeff_sharing",
   "coeff_decimation", "coeff_generation", "cal_bits", "n_bits_rotation",
   "max_fanout", "mult_spec", "bitgrowth", "max_bits", "hardcode_shifts",
   "shift_schedule", "dsp48_adders"]

def maskQuantizationOptions : List String :=
  ["Truncate", "Round  (unbiased: +/- Inf)", "Round  (unbiased: Even Values)"]

def maskOverflowOptions : List String := ["Wrap", "Saturate", "Error"]

def stageCount (p : Parameters) : Nat := p.fftSize.toNat
def streamCount (p : Parameters) : Nat := p.nStreams.toNat
def laneCount (p : Parameters) : Nat := 2 ^ stageCount p
def dataPortCount (p : Parameters) : Nat := streamCount p * laneCount p

def exponentWidth (p : Parameters) : Int := if p.floatSelection = 2 then p.expWidth else 8
def fractionWidth (p : Parameters) : Int := if p.floatSelection = 2 then p.fracWidth else 24

def effectiveInputWidth (p : Parameters) : Int :=
  if p.floating then exponentWidth p + fractionWidth p else p.inputBitWidth

def growthEnabled (p : Parameters) : Bool := !p.floating && p.bitgrowth
def widthLimit (p : Parameters) : Int :=
  if growthEnabled p then p.maxBits else effectiveInputWidth p

def effectiveBinPt (p : Parameters) : Int :=
  if p.floating then 0
  else if p.binPtIn = -1 then p.inputBitWidth - 1 else p.binPtIn

def selectedFloatType (p : Parameters) : Int := if p.floatSelection = 2 then 2 else 1

/-- Bit i of the nonnegative index becomes bit width-1-i. -/
def bitReverse : Nat → Nat → Nat
  | 0, _ => 0
  | width + 1, value => (value % 2) * 2 ^ width + bitReverse width (value / 2)

theorem bitReverse_bound (width value : Nat) : bitReverse width value < 2 ^ width := by
  induction width generalizing value with
  | zero => simp [bitReverse]
  | succ width ih =>
      have lower := ih (value / 2)
      have digit : value % 2 = 0 ∨ value % 2 = 1 := by omega
      rcases digit with digit | digit <;>
        simp only [bitReverse, digit, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.pow_succ] <;>
        omega

theorem bitReverse_injective (width a b : Nat) (ha : a < 2 ^ width)
    (hb : b < 2 ^ width) (heq : bitReverse width a = bitReverse width b) : a = b := by
  induction width generalizing a b with
  | zero => simp at ha hb; omega
  | succ width ih =>
      have lowerA := bitReverse_bound width (a / 2)
      have lowerB := bitReverse_bound width (b / 2)
      have qa : a / 2 < 2 ^ width := by
        simp only [Nat.pow_succ] at ha
        omega
      have qb : b / 2 < 2 ^ width := by
        simp only [Nat.pow_succ] at hb
        omega
      have digitA : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have digitB : b % 2 = 0 ∨ b % 2 = 1 := by omega
      simp only [bitReverse] at heq
      rcases digitA with digitA | digitA <;> rcases digitB with digitB | digitB <;>
        simp only [digitA, digitB, Nat.zero_mul, Nat.one_mul, Nat.zero_add] at heq
      all_goals
        have tailEq : bitReverse width (a / 2) = bitReverse width (b / 2) := by omega
        have quotientEq := ih (a / 2) (b / 2) qa qb tailEq
        omega

def stageGroupCount (stage : Nat) : Nat := 2 ^ stage
def stageMultiplicity (p : Parameters) (stage : Nat) : Nat :=
  2 ^ (stageCount p - stage - 1)
def stageIterationIndex (p : Parameters) (stage group : Nat) : Nat :=
  group * stageMultiplicity p stage

def tailCoefficientCount (p : Parameters) : Nat :=
  if p.fftSize ≤ p.largerFftSize then 2 ^ (p.largerFftSize - p.fftSize).toNat else 0

/-- Exact floor of an integral numerator divided by 2 to a signed exponent. -/
def floorDivPowerTwo (numerator exponent : Int) : Int :=
  if 0 ≤ exponent then numerator / (2 ^ exponent.toNat : Nat)
  else numerator * (2 ^ (-exponent).toNat : Nat)

def tailCoefficientIndex (p : Parameters) (stage group tick : Nat) : Int :=
  floorDivPowerTwo
    ((stageIterationIndex p stage group : Int) +
      (bitReverse (p.largerFftSize - p.fftSize).toNat tick : Int) *
        (2 ^ (stageCount p - 1) : Nat))
    (p.largerFftSize - (p.startStage + (stage : Int)))

def stageCoefficients (p : Parameters) (stage group : Nat) : List Int :=
  if p.mapTail then
    (List.range (tailCoefficientCount p)).map (tailCoefficientIndex p stage group)
  else [(group : Int)]

def childFftSize (p : Parameters) : Int := if p.mapTail then p.largerFftSize else p.fftSize

inductive MultiplierChoice
  | core | embedded | hdl
  deriving DecidableEq

def normalizeMultiplierCodes (size : Nat) (codes : List Rat) : List Rat :=
  match codes with
  | [code] => List.replicate size code
  | _ => (codes ++ List.replicate size 2).take size

def multiplierChoice (code : Rat) : MultiplierChoice :=
  if code = 0 then .core else if code = 1 then .embedded else .hdl

def validMultiplier (code : Rat) : Bool := decide (code = 0 ∨ code = 1 ∨ code = 2)

/-- Zero-based index. The source diagnostic reports index + 1. -/
def firstInvalidMultiplier : List Rat → Option Nat
  | [] => none
  | code :: rest =>
      if validMultiplier code then (firstInvalidMultiplier rest).map Nat.succ else some 0

/-- The multiplier record array is never partially populated on failure. -/
def multiplierChoices (codes : List Rat) : Option (List MultiplierChoice) :=
  if (firstInvalidMultiplier codes).isSome then none else some (codes.map multiplierChoice)

def normalizedMultiplierSpec (p : Parameters) : List Rat :=
  normalizeMultiplierCodes (stageCount p) p.multSpec

def stageMultiplier (p : Parameters) (stage : Nat) : MultiplierChoice :=
  ((normalizedMultiplierSpec p).map multiplierChoice)[stage]?.getD .hdl

def multiplierUseHdl : MultiplierChoice → Bool
  | .hdl => true
  | _ => false

def multiplierUseEmbedded : MultiplierChoice → Bool
  | .embedded => true
  | _ => false

/-- Zero-based access into the source stage_widths vector. -/
def stageInputWidth (p : Parameters) (stage : Nat) : Int :=
  min (widthLimit p) (effectiveInputWidth p + (stage : Int))

def stageGrows (p : Parameters) (stage : Nat) : Bool :=
  decide (stageInputWidth p stage < stageInputWidth p (stage + 1))

def scheduleAvailable (p : Parameters) (stage : Nat) : Prop :=
  p.hardcodeShifts = false ∨ stage < p.shiftSchedule.length

def stageDownshift (p : Parameters) (stage : Nat) : Bool :=
  p.hardcodeShifts && decide (p.shiftSchedule[stage]?.getD 0 = 1)

/-- Every child mask field written by the repaired initializer. -/
def stageParameters (p : Parameters) (stage group : Nat) : ButterflyDirectFamily.Parameters :=
  { nInputs := p.nStreams * (stageMultiplicity p stage : Int)
    biplex := false
    fftSize := childFftSize p
    coeffs := stageCoefficients p stage group
    stepPeriod := 0
    coeffBitWidth := p.coeffBitWidth
    inputBitWidth := stageInputWidth p stage
    binPtIn := effectiveBinPt p
    bitgrowth := stageGrows p stage
    downshift := stageDownshift p stage
    floating := p.floating
    floatSelection := selectedFloatType p
    expWidth := exponentWidth p
    fracWidth := fractionWidth p
    async := p.async
    addLatency := p.addLatency
    multLatency := p.multLatency
    bramLatency := p.bramLatency
    convLatency := p.convLatency
    addPipeLatency := p.addPipeLatency
    multPipeLatency := p.multPipeLatency
    quantization := p.quantization
    overflow := p.overflow
    coeffsBitLimit := p.coeffsBitLimit
    coeffSharing := p.coeffSharing
    coeffDecimation := p.coeffDecimation
    coeffGeneration := p.coeffGeneration
    calBits := p.calBits
    rotationBits := p.rotationBits
    maxFanout := p.maxFanout
    useHdl := multiplierUseHdl (stageMultiplier p stage)
    useEmbedded := multiplierUseEmbedded (stageMultiplier p stage)
    hardcodeShifts := p.hardcodeShifts
    dsp48Adders := p.dsp48Adders }

/-- The physical child width and the parent split requests are computed independently. -/
def stageOutputWidth (p : Parameters) (stage : Nat) : Int :=
  ButterflyDirectFamily.outputComponentWidth (stageParameters p stage 0)

def intermediateComponentWidth (p : Parameters) (stage : Nat) : Int :=
  stageInputWidth p (stage + 1)

def intermediateHalfWidth (p : Parameters) (stage : Nat) : Nat :=
  (intermediateComponentWidth p stage * (stageMultiplicity p stage : Int) * p.nStreams).toNat

def finalComponentWidth (p : Parameters) : Int := stageInputWidth p (stageCount p)

def packedWidth (p : Parameters) : Nat :=
  laneCount p * streamCount p * (finalComponentWidth p).toNat

def finalWordWidth (p : Parameters) : Nat := (2 * finalComponentWidth p).toNat

def inputDataPortNumber (p : Parameters) (stream lane : Nat) : Nat :=
  stream * laneCount p + lane + 3

def outputDataPortNumber (p : Parameters) (stream lane : Nat) : Nat :=
  stream * laneCount p + lane + 2

/-- The legacy decimal concatenation survives exactly for singleton classes. -/
def dataPortName (stem : String) (stream lane : Nat) : String :=
  stem ++ toString stream ++ toString lane

def collision (p : Parameters) (s n : Nat) : Prop :=
  ∃ (t : Fin (streamCount p)) (m : Fin (laneCount p)),
    (s ≠ t.val ∨ n ≠ m.val) ∧ dataPortName "" s n = dataPortName "" t.val m.val

instance collisionDecidable (p : Parameters) (s n : Nat) : Decidable (collision p s n) := by
  unfold collision
  infer_instance

def portLabel (p : Parameters) (stem : String) (s n : Nat) : String :=
  if collision p s n then stem ++ toString s ++ "_" ++ toString n
  else dataPortName stem s n

theorem separated_digits (a b c d : List Char)
    (ha : '_' ∉ a) (hc : '_' ∉ c)
    (eq : a ++ ('_' :: b) = c ++ ('_' :: d)) : a = c ∧ b = d := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => simpa using eq
    | cons x xs =>
      have hx : '_' ≠ x := by simp_all
      simp [hx] at eq
  | cons y ys ih =>
    cases c with
    | nil =>
      have hy : y ≠ '_' := fun e => ha (by rw [e]; simp)
      simp [hy] at eq
    | cons x xs =>
      simp only [List.cons_append, List.cons.injEq] at eq
      obtain ⟨rfl, ht⟩ := eq
      obtain ⟨rfl, rfl⟩ := ih xs (fun h => ha (List.mem_cons_of_mem _ h)) (fun h => hc (List.mem_cons_of_mem _ h)) ht
      exact ⟨rfl, rfl⟩

theorem port_label_injective (p : Parameters) (stem : String)
    (s t : Fin (streamCount p)) (n m : Fin (laneCount p))
    (eq : portLabel p stem s.val n.val = portLabel p stem t.val m.val) :
    s.val = t.val ∧ n.val = m.val := by
  unfold portLabel at eq
  split at eq <;> split at eq
  · have digits := congrArg String.toList eq
    simp only [String.toList_append, Nat.toString_eq_repr, Nat.toList_repr,
      List.append_assoc, show "_".toList = ['_'] by rfl, List.singleton_append] at digits
    obtain ⟨hs, hn⟩ := separated_digits _ _ _ _ Nat.underscore_not_in_toDigits
      Nat.underscore_not_in_toDigits (List.append_cancel_left digits)
    constructor
    · simpa only [Nat.ofDigitChars_ten_toDigits] using
        congrArg (fun z => Nat.ofDigitChars 10 z 0) hs
    · simpa only [Nat.ofDigitChars_ten_toDigits] using
        congrArg (fun z => Nat.ofDigitChars 10 z 0) hn
  · have digits := congrArg String.toList eq
    simp only [dataPortName, String.toList_append, Nat.toString_eq_repr, Nat.toList_repr,
      List.append_assoc] at digits
    have hu := congrArg (fun z : List Char => '_' ∈ z) (List.append_cancel_left digits)
    simp [Nat.underscore_not_in_toDigits, show "_".toList = ['_'] by rfl] at hu
  · have digits := congrArg String.toList eq
    simp only [dataPortName, String.toList_append, Nat.toString_eq_repr, Nat.toList_repr,
      List.append_assoc] at digits
    have hu := congrArg (fun z : List Char => '_' ∈ z) (List.append_cancel_left digits)
    simp [Nat.underscore_not_in_toDigits, show "_".toList = ['_'] by rfl] at hu
  · rename_i hs _
    by_cases h : s.val = t.val ∧ n.val = m.val
    · exact h
    · apply False.elim
      refine hs ⟨t, m, by omega, ?_⟩
      simp [dataPortName, String.append_assoc] at eq ⊢
      exact eq

def AliasFreeInterface (p : Parameters) : Prop :=
  ∀ (streamA streamB : Fin (streamCount p)) (laneA laneB : Fin (laneCount p)),
    (portLabel p "in" streamA.val laneA.val = portLabel p "in" streamB.val laneB.val ∨
      portLabel p "out" streamA.val laneA.val = portLabel p "out" streamB.val laneB.val) →
    streamA.val = streamB.val ∧ laneA.val = laneB.val

instance aliasFreeInterfaceDecidable (p : Parameters) : Decidable (AliasFreeInterface p) := by
  unfold AliasFreeInterface
  infer_instance

theorem all_ports_injective (p : Parameters) : AliasFreeInterface p := by
  intro s t n m h
  cases h with
  | inl e => exact port_label_injective p "in" s t n m e
  | inr e => exact port_label_injective p "out" s t n m e

def portNameAliasDetected (p : Parameters) : Bool := !decide (AliasFreeInterface p)

def ingressWordIndex (p : Parameters) (stream lane : Nat) : Nat :=
  lane * streamCount p + stream

def finalWireIndex (p : Parameters) (lane : Nat) : Nat :=
  bitReverse (stageCount p) lane

structure Port where
  number : Nat
  name : String
  deriving DecidableEq

def dataInputPorts (p : Parameters) : List Port :=
  (List.range (streamCount p)).flatMap fun stream =>
    (List.range (laneCount p)).map fun lane =>
      ⟨inputDataPortNumber p stream lane, portLabel p "in" stream lane⟩

def dataOutputPorts (p : Parameters) : List Port :=
  (List.range (streamCount p)).flatMap fun stream =>
    (List.range (laneCount p)).map fun lane =>
      ⟨outputDataPortNumber p stream lane, portLabel p "out" stream lane⟩

def inputPorts (p : Parameters) : List Port :=
  [⟨1, "sync"⟩, ⟨2, "shift"⟩] ++ dataInputPorts p ++
    if p.async then [⟨dataPortCount p + 3, "en"⟩] else []

def outputPorts (p : Parameters) : List Port :=
  [⟨1, "sync_out"⟩] ++ dataOutputPorts p ++ [⟨dataPortCount p + 2, "of"⟩] ++
    if p.async then [⟨dataPortCount p + 3, "dvalid"⟩] else []

def butterflyName (stage group : Nat) : String :=
  "butterfly" ++ toString stage ++ "_" ++ toString group

def parentGroup (group : Nat) : Nat := group / 2
def parentBranch (group : Nat) : Nat := group % 2
def shiftBit (stage : Nat) : Nat := stage

def overflowReductionLatency (p : Parameters) : Nat := if p.fftSize = 1 then 0 else 4
def overflowReductionGroups (p : Parameters) : Nat := 2 ^ (stageCount p - 1)

inductive StageRequest
  | scheduleIndexFailure (stage : Nat)
  | child (parameters : ButterflyDirectFamily.Parameters)
  deriving DecidableEq

/-- The schedule access precedes any butterfly construction within this stage. -/
def stageRequest (p : Parameters) (stage group : Nat) : StageRequest :=
  if p.hardcodeShifts && decide (p.shiftSchedule.length ≤ stage) then
    .scheduleIndexFailure stage
  else .child (stageParameters p stage group)

structure StageCell where
  stage : Nat
  group : Nat
  request : StageRequest
  parent : Nat
  branch : Nat
  shift : Nat
  deriving DecidableEq

def stageCell (p : Parameters) (stage group : Nat) : StageCell :=
  ⟨stage, group, stageRequest p stage group, parentGroup group, parentBranch group, shiftBit stage⟩

def plannedStage (p : Parameters) (stage : Nat) : List StageCell :=
  (List.range (stageGroupCount stage)).map (stageCell p stage)

structure Plan where
  source : Parameters
  inputs : List Port
  outputs : List Port
  stages : List (List StageCell)
  finalWidth : Int
  overflowLatency : Nat
  interfaceAliases : Bool
  deriving DecidableEq

def requestedPlan (p : Parameters) : Plan :=
  ⟨p, inputPorts p, outputPorts p,
    (List.range (stageCount p)).map (plannedStage p),
    finalComponentWidth p, overflowReductionLatency p, portNameAliasDetected p⟩

structure InitializationContext where
  inLibrary : Bool := false
  explicitFftSize : Option Int := none
  hasNStreamsParameter : Bool := true
  sameState : Bool := false
  correctMask : Bool := true
  deriving DecidableEq

def activeContext (p : Parameters) : InitializationContext :=
  { explicitFftSize := some p.fftSize }

inductive PreservedReason
  | library | explicitZero | unchanged
  deriving DecidableEq

inductive SetupFailure
  | obsoleteBlock | wrongMask | invalidDimensions | busTooWide
  | invalidMultiplier (index : Nat)
  deriving DecidableEq

inductive RequestOutcome
  | preserved (reason : PreservedReason)
  | failed (reason : SetupFailure)
  | planned (plan : Plan)
  deriving DecidableEq

def Dimensions (p : Parameters) : Prop :=
  0 < p.fftSize ∧ 0 < p.nStreams ∧ 0 < effectiveInputWidth p ∧
  effectiveInputWidth p ≤ widthLimit p ∧
  (p.floating = true → 0 < exponentWidth p ∧ 0 < fractionWidth p)

instance dimensionsDecidable (p : Parameters) : Decidable (Dimensions p) := by
  unfold Dimensions
  infer_instance

/-- Reject oversize exponents before allocating the integer 2^FFTSize. -/
def BusFits (p : Parameters) : Prop :=
  stageCount p ≤ 30 ∧ packedWidth p ≤ 2147483647

instance busFitsDecidable (p : Parameters) : Decidable (BusFits p) := by
  unfold BusFits
  infer_instance

def buildRequest (context : InitializationContext) (p : Parameters) : RequestOutcome :=
  if context.inLibrary then .preserved .library
  else if context.explicitFftSize = some 0 then .preserved .explicitZero
  else if !context.hasNStreamsParameter then .failed .obsoleteBlock
  else if !context.correctMask then .failed .wrongMask
  else if ¬ Dimensions p then .failed .invalidDimensions
  else if ¬ BusFits p then .failed .busTooWide
  else if context.sameState then .preserved .unchanged
  else match firstInvalidMultiplier (normalizedMultiplierSpec p) with
    | some k => .failed (.invalidMultiplier (k+1))
    | none => .planned (requestedPlan p)

def ReadyForChildren (p : Parameters) : Prop :=
  0 < p.fftSize ∧ 0 < p.nStreams ∧
    (p.hardcodeShifts = false ∨ stageCount p ≤ p.shiftSchedule.length) ∧
    Dimensions p ∧ BusFits p ∧ firstInvalidMultiplier (normalizedMultiplierSpec p) = none

theorem all_mask_parameters_represented : publicMaskParameters.length = 34 := by decide

theorem mask_and_initializer_defaults_differ :
    libraryDefaults.fftSize = -1 ∧ initializerDefaults.fftSize = 2 ∧
    libraryDefaults.binPtIn = -1 ∧ initializerDefaults.binPtIn = 17 := by decide

theorem library_guard_precedes_everything (context : InitializationContext) (p : Parameters) :
    buildRequest { context with inLibrary := true } p = .preserved .library := by
  simp [buildRequest]

theorem explicit_zero_precedes_legacy_check (context : InitializationContext) (p : Parameters) :
    buildRequest { context with inLibrary := false, explicitFftSize := some 0, hasNStreamsParameter := false } p = .preserved .explicitZero := by
  simp [buildRequest]

theorem legacy_check_precedes_cache (context : InitializationContext) (p : Parameters)
    (h : context.explicitFftSize ≠ some 0) :
    buildRequest { context with inLibrary := false, hasNStreamsParameter := false, sameState := true } p = .failed .obsoleteBlock := by
  simp [buildRequest, h]

theorem mask_check_precedes_cache (context : InitializationContext) (p : Parameters)
    (h : context.explicitFftSize ≠ some 0) :
    buildRequest { context with inLibrary := false, hasNStreamsParameter := true, sameState := true, correctMask := false } p = .failed .wrongMask := by
  simp [buildRequest, h]

theorem active_request_ready (p : Parameters) (h : ReadyForChildren p) :
    buildRequest (activeContext p) p = .planned (requestedPlan p) := by
  rcases h with ⟨hf, _, _, hd, hb, hm⟩
  simp [buildRequest, activeContext, show p.fftSize ≠ 0 by omega, hd, hb, hm]

theorem invalid_dimensions_before_cache (p : Parameters) (h : ¬ Dimensions p)
    (hf : p.fftSize ≠ 0) (same : Bool) :
    buildRequest { activeContext p with sameState := same } p = .failed .invalidDimensions := by
  simp [buildRequest, activeContext, hf, h]

theorem zero_streams_rejected_after_setup (p : Parameters) (hf : 0 < p.fftSize) :
    buildRequest (activeContext { p with nStreams := 0 }) { p with nStreams := 0 } =
      .failed .invalidDimensions := by
  simp [buildRequest, activeContext, show p.fftSize ≠ 0 by omega, Dimensions]

theorem negative_fft_size_rejected (p : Parameters) (h : p.fftSize < 0) :
    buildRequest (activeContext p) p = .failed .invalidDimensions := by
  simp [buildRequest, activeContext, show p.fftSize ≠ 0 by omega, Dimensions, show ¬0 < p.fftSize by omega]

theorem request_source_order (p : Parameters) (hd : Dimensions p) (same : Bool) :
    buildRequest { activeContext p with sameState := same } p =
      if ¬ BusFits p then .failed .busTooWide
      else if same then .preserved .unchanged
      else match firstInvalidMultiplier (normalizedMultiplierSpec p) with
        | some k => .failed (.invalidMultiplier (k+1))
        | none => .planned (requestedPlan p) := by
  have h := hd.1
  simp [buildRequest, activeContext, hd, show p.fftSize ≠ 0 by omega]

theorem ready_schedule_available (p : Parameters) (h : ReadyForChildren p)
    (stage : Nat) (hs : stage < stageCount p) : scheduleAvailable p stage := by
  rcases h.2.2.1 with hc | hl
  · exact Or.inl hc
  · exact Or.inr (Nat.lt_of_lt_of_le hs hl)

theorem available_stage_request (p : Parameters) (stage group : Nat)
    (h : scheduleAvailable p stage) :
    stageRequest p stage group = .child (stageParameters p stage group) := by
  rcases h with hc | hl
  · simp [stageRequest, hc]
  · have hn : ¬ p.shiftSchedule.length ≤ stage := by omega
    simp [stageRequest, hn]

theorem short_hardcoded_schedule_fails (p : Parameters) (stage group : Nat)
    (h : p.shiftSchedule.length ≤ stage) :
    stageRequest { p with hardcodeShifts := true } stage group =
      .scheduleIndexFailure stage := by simp [stageRequest, h]

theorem dynamic_schedule_does_not_index (p : Parameters) (stage group : Nat) :
    stageRequest { p with hardcodeShifts := false, shiftSchedule := [] } stage group =
      .child (stageParameters { p with hardcodeShifts := false, shiftSchedule := [] } stage group) := by
  simp [stageRequest]

theorem floating_format_width (p : Parameters) (stage : Nat) (h : p.floating = true) :
    stageInputWidth p stage = (if p.floatSelection = 2 then p.expWidth + p.fracWidth else 32) ∧
    effectiveBinPt p = 0 ∧ stageGrows p stage = false := by
  simp only [stageGrows, stageInputWidth, widthLimit, growthEnabled, effectiveInputWidth,
    effectiveBinPt, exponentWidth, fractionWidth, h, Bool.not_true, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
  by_cases hc : p.floatSelection = 2 <;> simp [hc] <;> omega

theorem stage_width_bounds (p : Parameters) (i : Nat) (hd : Dimensions p) :
    0 < stageInputWidth p i ∧ effectiveInputWidth p ≤ stageInputWidth p i ∧
    stageInputWidth p i ≤ stageInputWidth p (i + 1) ∧
    stageInputWidth p (i + 1) ≤ stageInputWidth p i + 1 := by
  have h0 := hd.2.2.1
  have h1 := hd.2.2.2.1
  unfold stageInputWidth
  omega

theorem every_child_width_matches (p : Parameters) (i g : Nat) (hd : Dimensions p) :
    ButterflyDirectFamily.outputComponentWidth (stageParameters p i g) =
      intermediateComponentWidth p i := by
  have h := stage_width_bounds p i hd
  cases hf : p.floating
  · simp only [ButterflyDirectFamily.outputComponentWidth, stageParameters, hf, Bool.false_eq_true,
      ↓reduceIte, ButterflyDirectFamily.fixedOutputWidth, stageGrows, decide_eq_true_eq,
      intermediateComponentWidth]
    split <;> omega
  · unfold intermediateComponentWidth
    rw [(floating_format_width p (i+1) hf).1]
    by_cases custom : p.floatSelection = 2 <;>
      simp [ButterflyDirectFamily.outputComponentWidth, stageParameters, hf, selectedFloatType,
        ButterflyDirectFamily.selectedExpWidth, ButterflyDirectFamily.selectedFracWidth,
        exponentWidth, fractionWidth, custom]

theorem final_width_matches (p : Parameters) (g : Nat) (hd : Dimensions p) :
    ButterflyDirectFamily.outputComponentWidth (stageParameters p (stageCount p - 1) g) =
      finalComponentWidth p := by
  rw [every_child_width_matches _ _ _ hd]
  have h := hd.1
  unfold intermediateComponentWidth finalComponentWidth stageCount
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p.fftSize.toNat)]

theorem bus_guard_exact (p : Parameters) (hd : Dimensions p) :
    BusFits p ↔ packedWidth p ≤ 2147483647 := by
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have hs : 1 ≤ streamCount p := by
    have h := hd.2.1
    unfold streamCount
    omega
  have hw : 1 ≤ (finalComponentWidth p).toNat := by
    have h := (stage_width_bounds p (stageCount p) hd).1
    unfold finalComponentWidth
    omega
  apply Classical.byContradiction
  intro hlarge
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show 31 ≤ stageCount p by omega)
  have hm := Nat.mul_le_mul (Nat.mul_le_mul hp hs) hw
  unfold packedWidth laneCount at h
  omega

theorem compatibility_binary_point (p : Parameters) :
    effectiveBinPt { p with floating := false, binPtIn := -1 } = p.inputBitWidth - 1 := by
  simp [effectiveBinPt]

theorem child_fixed_structure (p : Parameters) (stage group : Nat) :
    (stageParameters p stage group).biplex = false ∧
    (stageParameters p stage group).stepPeriod = 0 ∧
    (stageParameters p stage group).nInputs = p.nStreams * (stageMultiplicity p stage : Int) := by
  simp [stageParameters]

theorem child_forwarded_controls (p : Parameters) (stage group : Nat) :
    (stageParameters p stage group).async = p.async ∧
    (stageParameters p stage group).hardcodeShifts = p.hardcodeShifts ∧
    (stageParameters p stage group).dsp48Adders = p.dsp48Adders ∧
    (stageParameters p stage group).binPtIn = effectiveBinPt p := by simp [stageParameters]

theorem child_forwarded_numeric_modes (p : Parameters) (stage group : Nat) :
    (stageParameters p stage group).quantization = p.quantization ∧
    (stageParameters p stage group).overflow = p.overflow ∧
    (stageParameters p stage group).coeffBitWidth = p.coeffBitWidth ∧
    (stageParameters p stage group).floating = p.floating := by simp [stageParameters]

theorem child_forwarded_latencies (p : Parameters) (stage group : Nat) :
    (stageParameters p stage group).addLatency = p.addLatency ∧
    (stageParameters p stage group).multLatency = p.multLatency ∧
    (stageParameters p stage group).bramLatency = p.bramLatency ∧
    (stageParameters p stage group).convLatency = p.convLatency ∧
    (stageParameters p stage group).addPipeLatency = p.addPipeLatency ∧
    (stageParameters p stage group).multPipeLatency = p.multPipeLatency := by simp [stageParameters]

theorem ordinary_coefficients (p : Parameters) (stage group : Nat) :
    stageCoefficients { p with mapTail := false } stage group = [(group : Int)] := by
  simp [stageCoefficients]

/-- The literal fallback tail start stage makes the two stage-one groups
request identical temporal coefficient lists; no ideal-FFT repair is applied. -/
theorem initializer_tail_stage_one_groups_equal :
    stageCoefficients initializerDefaults 1 0 = stageCoefficients initializerDefaults 1 1 := by
  have sameIndex : tailCoefficientIndex initializerDefaults 1 0 =
      tailCoefficientIndex initializerDefaults 1 1 := by
    funext tick
    change ((0 : Int) + (bitReverse 10 tick : Int) * 2) / 2 =
      ((1 : Int) + (bitReverse 10 tick : Int) * 2) / 2
    omega
  change (List.range (tailCoefficientCount initializerDefaults)).map
      (tailCoefficientIndex initializerDefaults 1 0) =
    (List.range (tailCoefficientCount initializerDefaults)).map
      (tailCoefficientIndex initializerDefaults 1 1)
  rw [sameIndex]

theorem negative_tail_redundancy_empty (p : Parameters) (h : p.largerFftSize < p.fftSize)
    (stage group : Nat) :
    stageCoefficients { p with mapTail := true } stage group = [] := by
  have hn : ¬ p.fftSize ≤ p.largerFftSize := by omega
  simp [stageCoefficients, tailCoefficientCount, hn]

theorem selector_check_exact (codes : List Rat) :
    firstInvalidMultiplier codes = none ↔ ∀ c ∈ codes, c = 0 ∨ c = 1 ∨ c = 2 := by
  induction codes with
  | nil => simp [firstInvalidMultiplier]
  | cons c rest ih =>
    by_cases h : c = 0 ∨ c = 1 ∨ c = 2 <;>
      simp [firstInvalidMultiplier, validMultiplier, h, ih]

theorem multiplier_record_count (p : Parameters) (h : ReadyForChildren p) :
    ∃ records, multiplierChoices (normalizedMultiplierSpec p) = some records ∧
      records.length = stageCount p ∧
      ∀ i < stageCount p, records[i]? = some (stageMultiplier p i) := by
  have len : (normalizedMultiplierSpec p).length = stageCount p := by
    unfold normalizedMultiplierSpec normalizeMultiplierCodes
    split
    · simp
    · simp
  refine ⟨(normalizedMultiplierSpec p).map multiplierChoice, ?_, ?_, ?_⟩
  · change (if (firstInvalidMultiplier (normalizedMultiplierSpec p)).isSome then none
      else some ((normalizedMultiplierSpec p).map multiplierChoice)) = _
    rw [h.2.2.2.2.2]
    rfl
  · simp [len]
  · intro i hi
    have hl : i < ((normalizedMultiplierSpec p).map multiplierChoice).length := by simpa [len] using hi
    unfold stageMultiplier
    rw [List.getElem?_eq_getElem hl]
    rfl

theorem invalid_selector_no_partial_plan (p : Parameters) (hd : Dimensions p)
    (hb : BusFits p) (k : Nat) (hk : firstInvalidMultiplier (normalizedMultiplierSpec p) = some k) :
    buildRequest (activeContext p) p = .failed (.invalidMultiplier (k+1)) ∧
    multiplierChoices (normalizedMultiplierSpec p) = none := by
  have h := hd.1
  constructor
  · simp [buildRequest, activeContext, show p.fftSize ≠ 0 by omega, hd, hb, hk]
  · change (if (firstInvalidMultiplier (normalizedMultiplierSpec p)).isSome then none
      else some ((normalizedMultiplierSpec p).map multiplierChoice)) = none
    rw [hk]
    rfl

theorem multiplier_length_cases :
    normalizeMultiplierCodes 3 [] = [2, 2, 2] ∧
    normalizeMultiplierCodes 3 [1] = [1, 1, 1] ∧
    normalizeMultiplierCodes 3 [0, 1] = [0, 1, 2] ∧
    normalizeMultiplierCodes 2 [0, 1, 2] = [0, 1] := by decide

theorem non_binary_multiplier_code_uses_hdl (value : Rat) (h0 : value ≠ 0) (h1 : value ≠ 1) :
    multiplierChoice value = .hdl := by simp [multiplierChoice, h0, h1]

/-- Canonical exact fractional examples avoid opaque rational arithmetic in certificates. -/
def oneHalf : Rat := Rat.mk' 1 2 (by decide) (by decide)
def threeHalves : Rat := Rat.mk' 3 2 (by decide) (by decide)

theorem fractional_multiplier_codes_rejected :
    multiplierChoices [oneHalf, 0, threeHalves, 1, 2] = none ∧
    firstInvalidMultiplier [0, 1, threeHalves, 1, 2] = some 2 := by decide

theorem non_one_schedule_keeps (p : Parameters) (value : Rat) (h : value ≠ 1) :
    stageDownshift { p with hardcodeShifts := true, shiftSchedule := [value] } 0 = false := by
  simp [stageDownshift, h]

theorem fractional_shift_schedule_preserved :
    stageDownshift { initializerDefaults with shiftSchedule := [oneHalf, threeHalves, 1] } 0 = false ∧
    stageDownshift { initializerDefaults with shiftSchedule := [oneHalf, threeHalves, 1] } 1 = false ∧
    stageDownshift { initializerDefaults with shiftSchedule := [oneHalf, threeHalves, 1] } 2 = true := by decide

theorem overflow_reduction_partition (p : Parameters) :
    overflowReductionLatency p = if p.fftSize = 1 then 0 else 4 := by rfl

theorem repaired_collision_labels :
    let p := { initializerDefaults with nStreams := 12, fftSize := 4 }
    portLabel p "in" 1 10 = "in1_10" ∧ portLabel p "in" 11 0 = "in11_0" ∧
    portLabel p "out" 1 0 = "out10" := by decide +kernel

theorem port_alias_diagnostic_complete (p : Parameters) :
    portNameAliasDetected p = false := by
  simp [portNameAliasDetected, all_ports_injective]

theorem alias_free_input_names (p : Parameters) (h : AliasFreeInterface p)
    (streamA streamB laneA laneB : Nat)
    (hsa : streamA < streamCount p) (hsb : streamB < streamCount p)
    (hla : laneA < laneCount p) (hlb : laneB < laneCount p)
    (heq : portLabel p "in" streamA laneA = portLabel p "in" streamB laneB) :
    streamA = streamB ∧ laneA = laneB :=
  h ⟨streamA, hsa⟩ ⟨streamB, hsb⟩ ⟨laneA, hla⟩ ⟨laneB, hlb⟩ (Or.inl heq)

theorem alias_free_output_names (p : Parameters) (h : AliasFreeInterface p)
    (streamA streamB laneA laneB : Nat)
    (hsa : streamA < streamCount p) (hsb : streamB < streamCount p)
    (hla : laneA < laneCount p) (hlb : laneB < laneCount p)
    (heq : portLabel p "out" streamA laneA = portLabel p "out" streamB laneB) :
    streamA = streamB ∧ laneA = laneB :=
  h ⟨streamA, hsa⟩ ⟨streamB, hsb⟩ ⟨laneA, hla⟩ ⟨laneB, hlb⟩ (Or.inr heq)

theorem bit_reverse_four_points :
    (List.range 4).map (bitReverse 2) = [0, 2, 1, 3] := by decide

theorem final_width_growth_examples :
    finalComponentWidth { initializerDefaults with fftSize := 3, bitgrowth := true, maxBits := 30, mapTail := false } = 21 ∧
    finalComponentWidth { initializerDefaults with fftSize := 1, bitgrowth := true, mapTail := false } = 19 := by decide

theorem mask_error_label_mapped :
    "Error" ∈ maskOverflowOptions ∧
    ButterflyDirectFamily.overflowCode "Error" = some 2 := by decide

theorem ordinary_group_one_dispatch (p : Parameters) (stage : Nat) :
    ButterflyDirectFamily.twiddleKind (stageParameters { p with mapTail := false } stage 1) =
      if p.floating then .general else .coeffOne := by
  cases h : p.floating <;> simp [ButterflyDirectFamily.twiddleKind, stageParameters, stageCoefficients]

def butterflyCount : Nat → Nat
  | 0 => 0
  | n + 1 => butterflyCount n + 2 ^ n

theorem butterfly_count (n : Nat) : butterflyCount n + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [butterflyCount, Nat.pow_succ]
      omega

end Casper.FftDirectFamily
