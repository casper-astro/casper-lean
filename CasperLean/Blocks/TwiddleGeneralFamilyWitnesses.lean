import CasperLean.Blocks.TwiddleGeneralFamilyContract

/-!
Constructive successful source configurations, productive clock observations,
and distinguishing numerical/control witnesses. The coefficient constants in
the execution example encode exactly -i for the singleton Coeffs=[1], FFTSize=2
fixed branch. Other coefficient evaluations remain explicit resolved data,
never child-correctness hypotheses.
-/

namespace Casper.TwiddleGeneralFamily

def resolvedConfig? (p : Parameters) : Option Config :=
  match resolve p with
  | .ready c => some c
  | _ => none

theorem resolvedConfig_ready (p : Parameters) (h : (resolvedConfig? p).isSome = true) :
    resolve p = .ready ((resolvedConfig? p).get h) := by
  cases hr : resolve p <;> simp [resolvedConfig?, hr] at h ⊢

theorem coefficient_lookup_exists (c : Config)
    (h : (match c.coefficient with | .lookup _ => true | _ => false) = true) :
    ∃ child, c.coefficient = .lookup child := by
  cases hc : c.coefficient with
  | constant _ => simp [hc] at h
  | lookup child => exact ⟨child, rfl⟩
  | oscillator _ => simp [hc] at h

theorem coefficient_oscillator_exists (c : Config)
    (h : (match c.coefficient with | .oscillator _ => true | _ => false) = true) :
    ∃ child, c.coefficient = .oscillator child := by
  cases hc : c.coefficient with
  | constant _ => simp [hc] at h
  | lookup _ => simp [hc] at h
  | oscillator child => exact ⟨child, rfl⟩

def lookupWitness : Parameters :=
  { fixedWitness with fftSize := 4, coeffs := [0, 1, 2, 3], coeffGeneration := false, async := true }

def oscillatorWitness : Parameters :=
  { fixedWitness with fftSize := 7, coeffs := (List.range 64).map (fun i => (CoeffGenFamily.reverseBits 6 i : Int)), coeffGeneration := true, async := true, stepPeriod := 1 }

theorem unused_negative_latencies_are_represented :
    ∃ c, resolve { fixedWitness with floating := true, inputBitWidth := 32, convLatency := -7, addPipeLatency := -2, multPipeLatency := -3 } = .ready c := by
  exact ⟨_, rfl⟩

theorem negative_conversion_latency_is_not_clamped :
    resolve { fixedWitness with convLatency := -1 } =
      .converterError .negativeLatency := by rfl

theorem signed_negative_lane_width_interaction :
    resolve { fixedWitness with nInputs := -2, inputBitWidth := -3 } =
      .adapterError (.nonpositiveLaneReplication (-2)) := by rfl

def executionParameters : Parameters :=
  { fixedWitness with coeffs := [1], async := true }

/-- Option.get is executable; the proof only witnesses successful construction. -/
def executionConfiguration : Config :=
  (resolvedConfig? executionParameters).get (by rfl)

def alignedFloatingConfiguration : Config :=
  (resolvedConfig? { fixedWitness with floating := true }).get (by rfl)

def lookupConfiguration : Config :=
  (resolvedConfig? lookupWitness).get (by decide +kernel)

def negativeIData : CoeffGenFamily.ResolvedData :=
  { staticWords := fun c =>
      (⟨0, CoeffGenFamily.modulus_positive c.width⟩,
       ⟨2 ^ (c.width - 1) % CoeffGenFamily.modulus c.width,
        Nat.mod_lt _ (CoeffGenFamily.modulus_positive _)⟩),
    tableValues := fun _ => ⟨0, 0, false⟩,
    explicitWords := fun c _ =>
      (⟨0, CoeffGenFamily.modulus_positive c.outputWidth⟩,
       ⟨0, CoeffGenFamily.modulus_positive c.outputWidth⟩),
    rotation := fun _ => ⟨0, 0⟩,
    referenceValues := fun _ _ => (0, ⟨0, 0⟩) }

/-- Equal bi payloads make the independent clock tags observable. The sync on
clock 2 coincides with enable=false and must still traverse the parent. -/
def witnessInputs (t : Nat) : Input :=
  { ai := 17 + t, bi := 10, sync := t == 2, enable := t != 1 && t != 2 }

theorem executable_configuration_resolved :
    resolve executionParameters = .ready executionConfiguration := by rfl

theorem executable_static_coefficient :
    (coefficientTrace executionConfiguration negativeIData witnessInputs 0).coefficient =
      some ⟨0, 4, 3, 2, .fixed, none, none⟩ := by rfl

theorem executable_latency :
    totalDataLatency executionConfiguration negativeIData = 5 ∧
    conversionLatency executionConfiguration = 1 := by exact ⟨rfl, rfl⟩

/-- (1 + 2i) * (-i) = 2 - i in input integer units, packed as 2*16+15. -/
theorem executable_nonzero_product :
    (execute executionConfiguration negativeIData witnessInputs 5).bwo =
      some ⟨0, .word ⟨8, 47⟩⟩ := by decide +kernel

theorem executable_sideband_alignment :
    (execute executionConfiguration negativeIData witnessInputs 5).ao = some 17 ∧
    (execute executionConfiguration negativeIData witnessInputs 5).sync = some false ∧
    (execute executionConfiguration negativeIData witnessInputs 5).dvalid = some (some true) := by
  decide +kernel

theorem disabled_event_still_advances_pipeline :
    (execute executionConfiguration negativeIData witnessInputs 6).bwo =
      some ⟨1, .word ⟨8, 47⟩⟩ ∧
    (execute executionConfiguration negativeIData witnessInputs 6).ao = some 18 ∧
    (execute executionConfiguration negativeIData witnessInputs 6).dvalid = some (some false) := by
  decide +kernel

theorem simultaneous_sync_and_disabled_event :
    (execute executionConfiguration negativeIData witnessInputs 7).bwo =
      some ⟨2, .word ⟨8, 47⟩⟩ ∧
    (execute executionConfiguration negativeIData witnessInputs 7).ao = some 19 ∧
    (execute executionConfiguration negativeIData witnessInputs 7).sync = some true ∧
    (execute executionConfiguration negativeIData witnessInputs 7).dvalid = some (some false) := by
  decide +kernel

theorem startup_distinguished_from_valid_false :
    (execute executionConfiguration negativeIData witnessInputs 4).bwo = none ∧
    (execute executionConfiguration negativeIData witnessInputs 4).ao = none ∧
    (execute executionConfiguration negativeIData witnessInputs 4).dvalid = some none := by
  decide +kernel

/-- Format-aware exact unity samples. Fixed +1 is clamped to the positive rail;
floating +1 uses the selected exponent bias and mantissa placement. -/
def unityData : CoeffGenFamily.ResolvedData :=
  { negativeIData with
    staticWords := fun c =>
      let realCode := if c.format = .fixed then 2 ^ (c.width - 1) - 1
        else (2 ^ (c.expWidth - 1) - 1) * 2 ^ (c.fracWidth - 1)
      (⟨realCode % CoeffGenFamily.modulus c.width,
        Nat.mod_lt _ (CoeffGenFamily.modulus_positive _)⟩,
       ⟨0, CoeffGenFamily.modulus_positive c.width⟩) }

/-- The repaired singleton child preserves the public numeric format. The two
source instances request their actual phase values: fixed -i and floating +1. -/
theorem fixed_and_floating_singleton_encodings (t : Nat) :
    (coefficientTrace executionConfiguration negativeIData witnessInputs t).coefficient =
      some ⟨0, 4, 3, 2, .fixed, none, none⟩ ∧
    (coefficientTrace alignedFloatingConfiguration unityData witnessInputs t).coefficient =
      some ⟨1065353216, 0, 32, 0, .single, none, none⟩ := by exact ⟨rfl, rfl⟩

def lookupAddressAt (input : Nat → Input) (t : Nat) : Nat :=
  match lookupConfiguration.coefficient with
  | .lookup child => CoeffGenFamily.lookupAddress child (coefficientInput lookupWitness input) t
  | _ => 0

/-- The actual resolved lookup counter observes the previous state, holds on
an enable gap, and resets even when sync coincides with enable=false. -/
theorem lookup_control_priority_witness :
    lookupAddressAt witnessInputs 0 = 0 ∧
    lookupAddressAt witnessInputs 1 = 2 ∧
    lookupAddressAt witnessInputs 2 = 2 ∧
    lookupAddressAt witnessInputs 3 = 0 ∧
    lookupAddressAt witnessInputs 4 = 2 := by decide +kernel

theorem fixed_rounding_modes_distinguished :
    BusConvertFamily.conversion .truncate .wrap 4 2 0 10 = some 2 ∧
    BusConvertFamily.conversion .roundAway .wrap 4 2 0 10 = some 3 ∧
    BusConvertFamily.conversion .roundEven .wrap 4 2 0 10 = some 2 ∧
    BusConvertFamily.conversion .roundAway .wrap 4 2 0 (-10) = some 13 ∧
    BusConvertFamily.conversion .roundEven .wrap 4 2 0 (-10) = some 14 := by decide

theorem fixed_overflow_modes_distinguished :
    BusConvertFamily.conversion .truncate .wrap 4 0 0 9 = some 9 ∧
    BusConvertFamily.conversion .truncate .saturate 4 0 0 9 = some 7 ∧
    BusConvertFamily.conversion .truncate .error 4 0 0 9 = none := by decide

/-- Unbounded width/bin-point and all-mode legal numerical witnesses. -/
theorem zero_product_conversion_productive (width : Nat) (q : BusConvertFamily.Quant)
    (o : BusConvertFamily.OverflowMode) (inputPoint outputPoint : Int) :
    BusConvertFamily.conversion q o (width + 1) inputPoint outputPoint 0 = some 0 ∧
    BusConvertFamily.ConversionContract q o (width + 1) inputPoint outputPoint 0 (some 0) := by
  refine ⟨BusConvertFamily.conversion_zero q o (width + 1) inputPoint outputPoint, ?_⟩
  have h := BusConvertFamily.conversion_contract q o (width + 1) (by omega)
    inputPoint outputPoint 0
  simpa only [BusConvertFamily.conversion_zero] using h

/-- These explicit dyadic samples exercise phase zero: cos(0)=1 and sin(0)=0.
Only the first source event is claimed below. Other table entries and the
unused oscillator rotation are test data, not a claim about the complete
MATLAB/libm coefficient evaluation. Both table conversion and reference
saturation are executed inside the accepted child models. -/
def firstPhaseData : CoeffGenFamily.ResolvedData :=
  { negativeIData with
    tableValues := fun request =>
      if request.phaseNumerator = 0 ∧ request.index = 0 then
        match request.wave with
        | .cos => ⟨1, 0, false⟩
        | .negCos => ⟨-1, 0, false⟩
        | .sin => ⟨0, 0, false⟩
        | .negSin => ⟨0, 0, true⟩
      else ⟨0, 0, false⟩,
    referenceValues := fun c address =>
      if address = 0 then
        (0, ⟨(2 ^ (c.child.parameters.nBits.toNat - 1) : Nat), 0⟩)
      else (0, ⟨0, 0⟩) }

def packedLookupParameters : Parameters :=
  { lookupWitness with coeffSharing := false }

def packedLookupConfiguration : Config :=
  (resolvedConfig? packedLookupParameters).get (by decide +kernel)

def oscillatorConfiguration : Config :=
  (resolvedConfig? oscillatorWitness).get (by decide +kernel)

def singleLookupParameters : Parameters :=
  { packedLookupParameters with floating := true, inputBitWidth := 32 }

def singleLookupConfiguration : Config :=
  (resolvedConfig? singleLookupParameters).get (by decide +kernel)

def customLookupParameters : Parameters :=
  { packedLookupParameters with floating := true, inputBitWidth := 7, floatSelection := 2, expWidth := 3, fracWidth := 4, multPipeLatency := 2 }

def customLookupConfiguration : Config :=
  (resolvedConfig? customLookupParameters).get (by decide +kernel)

theorem lookup_configuration_witness :
    ∃ c child, resolve lookupWitness = .ready c ∧ c.coefficient = .lookup child := by
  obtain ⟨child, hc⟩ := coefficient_lookup_exists lookupConfiguration (by decide +kernel)
  exact ⟨lookupConfiguration, child, resolvedConfig_ready lookupWitness _, hc⟩

theorem oscillator_configuration_witness :
    ∃ c child, resolve oscillatorWitness = .ready c ∧ c.coefficient = .oscillator child := by
  obtain ⟨child, hc⟩ := coefficient_oscillator_exists oscillatorConfiguration (by decide +kernel)
  exact ⟨oscillatorConfiguration, child, resolvedConfig_ready oscillatorWitness _, hc⟩

/-- The integer encodings are supplied explicitly; no host float evaluator is
used for either the product or its expected value. -/
def floatingWitnessInputs (width one two : Nat) (t : Nat) : Input :=
  { ai := 17 + t, bi := one * 2 ^ width + two,
    sync := t == 2, enable := t != 1 && t != 2 }

theorem active_execution_classes :
    (∃ child, packedLookupConfiguration.coefficient = .lookup child) ∧
    (∃ child, oscillatorConfiguration.coefficient = .oscillator child) ∧
    (∃ child, singleLookupConfiguration.coefficient = .lookup child) ∧
    (∃ child, customLookupConfiguration.coefficient = .lookup child) := by
  exact ⟨coefficient_lookup_exists packedLookupConfiguration (by decide +kernel),
    coefficient_oscillator_exists oscillatorConfiguration (by decide +kernel),
    coefficient_lookup_exists singleLookupConfiguration (by decide +kernel),
    coefficient_lookup_exists customLookupConfiguration (by decide +kernel)⟩

/-- The fixed table saturates +1 to 3/4 at coefficient width three; rounding
the nonzero product returns integer component codes 1 and 2. -/
theorem lookup_nonzero_execution :
    totalDataLatency packedLookupConfiguration firstPhaseData = 10 ∧
    (execute packedLookupConfiguration firstPhaseData witnessInputs 10).bwo =
      some ⟨6, .word ⟨8, 18⟩⟩ := by decide +kernel

/-- The oscillator's first reference follows its actual ROM saturation and
clocked recurrence, not an ideal exponential supplied as an output premise. -/
theorem oscillator_nonzero_execution :
    totalDataLatency oscillatorConfiguration firstPhaseData = 15 ∧
    (execute oscillatorConfiguration firstPhaseData witnessInputs 15).bwo =
      some ⟨11, .word ⟨8, 18⟩⟩ := by decide +kernel

/-- Packed fixed-ROM conversion rounds the saturated near-one coefficient to
Single 1.0; the independent integer floating primitives preserve 1+2i. -/
theorem single_nonzero_execution :
    totalDataLatency singleLookupConfiguration firstPhaseData = 11 ∧
    (execute singleLookupConfiguration firstPhaseData
      (floatingWitnessInputs 32 1065353216 1073741824) 11).bwo =
      some ⟨7, .word ⟨64, 1065353216 * 2 ^ 32 + 1073741824⟩⟩ := by
  decide +kernel

/-- Custom exponent three/precision four encodes 1 as 24 and 2 as 32.
The enabled multiplier pipeline adds two physical clocks. -/
theorem custom_pipeline_nonzero_execution :
    totalDataLatency customLookupConfiguration firstPhaseData = 13 ∧
    customLookupConfiguration.multiplier.extraDelay = 2 ∧
    (execute customLookupConfiguration firstPhaseData
      (floatingWitnessInputs 7 24 32) 13).bwo =
      some ⟨7, .word ⟨14, 3104⟩⟩ := by decide +kernel

def twoLaneConfiguration : Config :=
  (resolvedConfig? { executionParameters with nInputs := 2 }).get (by rfl)

/-- MSB-first input lanes are (1+2i) and (-2-i), in integer component units. -/
def twoLaneInputs (t : Nat) : Input :=
  { ai := 1025 + t, bi := 10 * 64 + 55,
    sync := t == 2, enable := t != 1 && t != 2 }

/-- Multiplication by -i gives (2-i) then (-1+2i). Unequal signed lane words
47 and 242 distinguish both lane order and the imaginary-product sign. -/
theorem two_lane_order_and_tags :
    (execute twoLaneConfiguration negativeIData twoLaneInputs 5).bwo =
      some ⟨0, .word ⟨16, 12274⟩⟩ ∧
    (execute twoLaneConfiguration negativeIData twoLaneInputs 5).ao = some 1025 ∧
    (execute twoLaneConfiguration negativeIData twoLaneInputs 5).dvalid = some (some true) := by
  decide +kernel

/-- The fixed input-width mask is deliberately three, while selected Single
uses two complete 32-bit components throughout the parent and multiplier. -/
theorem floating_selected_boundary_execution :
    alignedFloatingConfiguration.source.dataWidth = 64 ∧
    (execute alignedFloatingConfiguration unityData
      (floatingWitnessInputs 32 1065353216 1073741824) 4).bwo =
      some ⟨0, .word ⟨64, 1065353216 * 2 ^ 32 + 1073741824⟩⟩ := by decide +kernel

def fixedPipelineConfiguration : Config :=
  (resolvedConfig? { executionParameters with useEmbedded := true, multPipeLatency := 2, addPipeLatency := 3 }).get (by rfl)

def floatingPipelineConfiguration : Config :=
  (resolvedConfig? { fixedWitness with floating := true, async := true, multPipeLatency := 2, addPipeLatency := 3 }).get (by rfl)

/-- Two embedded multiplier stages and three matched post stages delay the
fixed product and all sidebands by the same additional five physical clocks. -/
theorem fixed_mult_and_add_pipeline_execution :
    totalDataLatency fixedPipelineConfiguration negativeIData = 10 ∧
    (execute fixedPipelineConfiguration negativeIData witnessInputs 10).bwo =
      some ⟨0, .word ⟨8, 47⟩⟩ ∧
    (execute fixedPipelineConfiguration negativeIData witnessInputs 10).ao = some 17 ∧
    (execute fixedPipelineConfiguration negativeIData witnessInputs 10).dvalid = some (some true) := by
  decide +kernel

/-- Floating uses the same paired post delay without a fixed converter. A
disabled event still advances and arrives with a false dvalid at its own clock. -/
theorem floating_mult_and_add_pipeline_execution :
    totalDataLatency floatingPipelineConfiguration unityData = 9 ∧
    (execute floatingPipelineConfiguration unityData
      (floatingWitnessInputs 32 1065353216 1073741824) 10).bwo =
      some ⟨1, .word ⟨64, 1065353216 * 2 ^ 32 + 1073741824⟩⟩ ∧
    (execute floatingPipelineConfiguration unityData
      (floatingWitnessInputs 32 1065353216 1073741824) 10).ao = some 18 ∧
    (execute floatingPipelineConfiguration unityData
      (floatingWitnessInputs 32 1065353216 1073741824) 10).dvalid = some (some false) := by
  decide +kernel

def resolvedQuarterTurn? (p : Parameters) : Option QuarterTurnConfig :=
  match resolve p with
  | .quarterTurn c => some c
  | _ => none

theorem resolvedQuarterTurn_ready (p : Parameters)
    (h : (resolvedQuarterTurn? p).isSome = true) :
    resolve p = .quarterTurn ((resolvedQuarterTurn? p).get h) := by
  cases hr : resolve p <;> simp [resolvedQuarterTurn?, hr] at h ⊢

def singleQuarterTurnConfiguration : QuarterTurnConfig :=
  (resolvedQuarterTurn? { fixedWitness with floating := true, coeffs := [1], async := true }).get (by rfl)

def customQuarterTurnParameters : Parameters :=
  { fixedWitness with floating := true, coeffs := [1], nInputs := 2, async := true, floatSelection := 2, expWidth := 3, fracWidth := 4, multPipeLatency := 2, addPipeLatency := 3 }

def customQuarterTurnConfiguration : QuarterTurnConfig :=
  (resolvedQuarterTurn? customQuarterTurnParameters).get (by rfl)

/-- Real is +0, imaginary is -0: rewiring returns [-0,-0] and startup remains
absent until the exact four-stage delay has filled. No float evaluator is used. -/
theorem quarter_turn_signed_zero_execution :
    (executeQuarterTurn singleQuarterTurnConfiguration
      (fun _ => { bi := 2147483648, enable := false }) 3).bwo = none ∧
    (executeQuarterTurn singleQuarterTurnConfiguration
      (fun _ => { bi := 2147483648, enable := false }) 4).bwo =
      some ⟨0, .word ⟨64, 2147483648 * 2 ^ 32 + 2147483648⟩⟩ ∧
    (executeQuarterTurn singleQuarterTurnConfiguration
      (fun _ => { bi := 2147483648, enable := false }) 4).dvalid = some (some false) := by
  decide +kernel

/-- A signaling/quiet-agnostic NaN payload is moved intact; only the original
real sign is flipped. The imaginary infinity bit pattern is copied unchanged. -/
theorem quarter_turn_nan_payload_execution :
    quarterTurnWord singleQuarterTurnConfiguration.source
      (2143294004 * 2 ^ 32 + 4286578688) =
      ⟨64, 4286578688 * 2 ^ 32 + 4290777652⟩ := by decide +kernel

/-- Custom 7-bit words use the selected sign position (bit six), not bit 31.
The lanes [1,2] and [-0,NaN payload 59] become [2,-1] and [59,+0]. -/
def customQuarterTurnInputs (t : Nat) : Input :=
  { ai := 2049 + t, bi := (24 * 128 + 32) * 16384 + (64 * 128 + 59),
    sync := t == 2, enable := t != 1 && t != 2 }

theorem quarter_turn_custom_lanes_and_pipeline_execution :
    rotationLatency customQuarterTurnConfiguration = 10 ∧
    (executeQuarterTurn customQuarterTurnConfiguration customQuarterTurnInputs 12).bwo =
      some ⟨2, .word ⟨28, (32 * 128 + 88) * 16384 + 59 * 128⟩⟩ ∧
    (executeQuarterTurn customQuarterTurnConfiguration customQuarterTurnInputs 12).ao = some 2051 ∧
    (executeQuarterTurn customQuarterTurnConfiguration customQuarterTurnInputs 12).sync = some true ∧
    (executeQuarterTurn customQuarterTurnConfiguration customQuarterTurnInputs 12).dvalid = some (some false) := by
  decide +kernel

end Casper.TwiddleGeneralFamily

