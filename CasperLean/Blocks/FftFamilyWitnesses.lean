import CasperLean.Blocks.FftFamilyResolution
import CasperLean.Blocks.FftFamilyProvenance
import CasperLean.Blocks.FftDirectFamilyWitnesses

/-!
Computable source-resolved fft witnesses. The selected modes cover constant
and dynamic scaling, growth, all operational quantization/overflow selections, either
async interface, either final branch, one/two streams, and the three final RAM
map classes. Every configuration is extracted from the actual child resolver;
no interpreter result or refinement premise is stored in a witness.
-/
namespace Casper.FftFamily

inductive WitnessArithmetic
  | keep | half | dynamic | grow | saturate | roundInf
  deriving DecidableEq

inductive WitnessGeometry
  | general | orderTwo | identity
  deriving DecidableEq

def witnessFFTSize : WitnessGeometry → Int
  | .general => 4
  | .orderTwo => 6
  | .identity => 6

def witnessLaneExponent : WitnessGeometry → Int
  | .general => 1
  | .orderTwo => 2
  | .identity => 3

def witnessParameters (mode : WitnessArithmetic) (geometry : WitnessGeometry)
    (asynchronous unscramble twoStreams : Bool) : Parameters :=
  { fftSize := witnessFFTSize geometry, nInputs := witnessLaneExponent geometry,
    nStreams := if twoStreams then 2 else 1,
    inputBitWidth := 4, binPtIn := 0, coeffBitWidth := 3,
    async := asynchronous, unscramble := unscramble, bramLatency := 1,
    quantization := if mode == .roundInf then "Round  (unbiased: +/- Inf)" else "Truncate",
    overflow := if mode == .saturate then "Saturate" else "Wrap",
    bitgrowth := mode == .grow, maxBits := if mode == .grow then 7 else 19,
    hardcodeShifts := mode != .dynamic,
    shiftSchedule := List.replicate (witnessFFTSize geometry).toNat
      (if mode == .half || mode == .roundInf then 1 else 0) }

theorem witness_parent_ready (mode : WitnessArithmetic) (geometry : WitnessGeometry)
    (asynchronous unscramble twoStreams : Bool) :
    FreshReady (witnessParameters mode geometry asynchronous unscramble twoStreams) := by
  cases mode <;> cases geometry <;> cases asynchronous <;> cases unscramble <;> cases twoStreams <;> decide +kernel

theorem resolved_core_get (p : Blocks.BiplexCoreFamily.Parameters)
    (present : (Blocks.BiplexCoreFamily.resolvedWitnessConfig p).isSome = true) :
    Blocks.BiplexCoreFamily.resolve p = .ready
      ((Blocks.BiplexCoreFamily.resolvedWitnessConfig p).get present) := by
  revert present
  unfold Blocks.BiplexCoreFamily.resolvedWitnessConfig
  cases result : Blocks.BiplexCoreFamily.resolve p <;> simp

private theorem witness_core_present_keep (geometry : WitnessGeometry)
    (asynchronous twoStreams : Bool) :
    (Blocks.BiplexCoreFamily.resolvedWitnessConfig
      (coreParameters (witnessParameters .keep geometry asynchronous false twoStreams))).isSome = true := by
  cases geometry <;> cases asynchronous <;> cases twoStreams <;> decide +kernel

private theorem witness_core_present_half (geometry : WitnessGeometry)
    (asynchronous twoStreams : Bool) :
    (Blocks.BiplexCoreFamily.resolvedWitnessConfig
      (coreParameters (witnessParameters .half geometry asynchronous false twoStreams))).isSome = true := by
  cases geometry <;> cases asynchronous <;> cases twoStreams <;> decide +kernel

private theorem witness_core_present_dynamic (geometry : WitnessGeometry)
    (asynchronous twoStreams : Bool) :
    (Blocks.BiplexCoreFamily.resolvedWitnessConfig
      (coreParameters (witnessParameters .dynamic geometry asynchronous false twoStreams))).isSome = true := by
  cases geometry <;> cases asynchronous <;> cases twoStreams <;> decide +kernel

private theorem witness_core_present_grow (geometry : WitnessGeometry)
    (asynchronous twoStreams : Bool) :
    (Blocks.BiplexCoreFamily.resolvedWitnessConfig
      (coreParameters (witnessParameters .grow geometry asynchronous false twoStreams))).isSome = true := by
  cases geometry <;> cases asynchronous <;> cases twoStreams <;> decide +kernel

private theorem witness_core_present_saturate (geometry : WitnessGeometry)
    (asynchronous twoStreams : Bool) :
    (Blocks.BiplexCoreFamily.resolvedWitnessConfig
      (coreParameters (witnessParameters .saturate geometry asynchronous false twoStreams))).isSome = true := by
  cases geometry <;> cases asynchronous <;> cases twoStreams <;> decide +kernel

private theorem witness_core_present_roundInf (geometry : WitnessGeometry)
    (asynchronous twoStreams : Bool) :
    (Blocks.BiplexCoreFamily.resolvedWitnessConfig
      (coreParameters (witnessParameters .roundInf geometry asynchronous false twoStreams))).isSome = true := by
  cases geometry <;> cases asynchronous <;> cases twoStreams <;> decide +kernel

theorem witness_core_present (mode : WitnessArithmetic) (geometry : WitnessGeometry)
    (asynchronous twoStreams : Bool) :
    (Blocks.BiplexCoreFamily.resolvedWitnessConfig
      (coreParameters (witnessParameters mode geometry asynchronous false twoStreams))).isSome = true := by
  cases mode with
  | keep => exact witness_core_present_keep geometry asynchronous twoStreams
  | half => exact witness_core_present_half geometry asynchronous twoStreams
  | dynamic => exact witness_core_present_dynamic geometry asynchronous twoStreams
  | grow => exact witness_core_present_grow geometry asynchronous twoStreams
  | saturate => exact witness_core_present_saturate geometry asynchronous twoStreams
  | roundInf => exact witness_core_present_roundInf geometry asynchronous twoStreams

def witnessCore (mode : WitnessArithmetic) (geometry : WitnessGeometry)
    (asynchronous twoStreams : Bool) : Blocks.BiplexCoreFamily.Config :=
  (Blocks.BiplexCoreFamily.resolvedWitnessConfig
    (coreParameters (witnessParameters mode geometry asynchronous false twoStreams))).get
      (witness_core_present mode geometry asynchronous twoStreams)

private def directWitnessCellsReady (p : Parameters) : Bool :=
  match FftDirectFamily.resolveStageCells
      (FftDirectFamily.sourceStageCells (directParameters p)) with
  | .ready => true
  | _ => false

private theorem direct_cells_of_check (p : Parameters)
    (checked : directWitnessCellsReady p = true) :
    FftDirectFamily.resolveStageCells
      (FftDirectFamily.sourceStageCells (directParameters p)) = .ready := by
  unfold directWitnessCellsReady at checked
  cases outcome : FftDirectFamily.resolveStageCells
      (FftDirectFamily.sourceStageCells (directParameters p)) with
  | ready => rfl
  | scheduleIndexFailure stage => simp only [outcome, Bool.false_eq_true] at checked
  | childResult stage group result => simp only [outcome, Bool.false_eq_true] at checked

private theorem witness_direct_cells_keep (geometry : WitnessGeometry)
    (asynchronous twoStreams : Bool) :
    directWitnessCellsReady (witnessParameters .keep geometry asynchronous false twoStreams) = true := by
  cases geometry <;> cases asynchronous <;> cases twoStreams <;> decide +kernel

private theorem witness_direct_cells_half (geometry : WitnessGeometry)
    (asynchronous twoStreams : Bool) :
    directWitnessCellsReady (witnessParameters .half geometry asynchronous false twoStreams) = true := by
  cases geometry <;> cases asynchronous <;> cases twoStreams <;> decide +kernel

private theorem witness_direct_cells_dynamic (geometry : WitnessGeometry)
    (asynchronous twoStreams : Bool) :
    directWitnessCellsReady (witnessParameters .dynamic geometry asynchronous false twoStreams) = true := by
  cases geometry <;> cases asynchronous <;> cases twoStreams <;> decide +kernel

private theorem witness_direct_cells_grow (geometry : WitnessGeometry)
    (asynchronous twoStreams : Bool) :
    directWitnessCellsReady (witnessParameters .grow geometry asynchronous false twoStreams) = true := by
  cases geometry <;> cases asynchronous <;> cases twoStreams <;> decide +kernel

private theorem witness_direct_cells_saturate (geometry : WitnessGeometry)
    (asynchronous twoStreams : Bool) :
    directWitnessCellsReady (witnessParameters .saturate geometry asynchronous false twoStreams) = true := by
  cases geometry <;> cases asynchronous <;> cases twoStreams <;> decide +kernel

private theorem witness_direct_cells_roundInf (geometry : WitnessGeometry)
    (asynchronous twoStreams : Bool) :
    directWitnessCellsReady (witnessParameters .roundInf geometry asynchronous false twoStreams) = true := by
  cases geometry <;> cases asynchronous <;> cases twoStreams <;> decide +kernel

private theorem witness_direct_cells (mode : WitnessArithmetic) (geometry : WitnessGeometry)
    (asynchronous twoStreams : Bool) :
    directWitnessCellsReady (witnessParameters mode geometry asynchronous false twoStreams) = true := by
  cases mode with
  | keep => exact witness_direct_cells_keep geometry asynchronous twoStreams
  | half => exact witness_direct_cells_half geometry asynchronous twoStreams
  | dynamic => exact witness_direct_cells_dynamic geometry asynchronous twoStreams
  | grow => exact witness_direct_cells_grow geometry asynchronous twoStreams
  | saturate => exact witness_direct_cells_saturate geometry asynchronous twoStreams
  | roundInf => exact witness_direct_cells_roundInf geometry asynchronous twoStreams

theorem witness_direct_ready (mode : WitnessArithmetic) (geometry : WitnessGeometry)
    (asynchronous twoStreams : Bool) :
    FftDirectFamily.resolveSource
      (FftDirectFamily.activeContext
        (directParameters (witnessParameters mode geometry asynchronous false twoStreams)))
      (directParameters (witnessParameters mode geometry asynchronous false twoStreams)) =
        .stages .ready := by
  have directReady : FftDirectFamily.ReadyForChildren
      (directParameters (witnessParameters mode geometry asynchronous false twoStreams)) := by
    cases mode <;> cases geometry <;> cases asynchronous <;> cases twoStreams <;>
      unfold FftDirectFamily.ReadyForChildren <;> decide +kernel
  have cellsReady := direct_cells_of_check
    (witnessParameters mode geometry asynchronous false twoStreams)
    (witness_direct_cells mode geometry asynchronous twoStreams)
  simp only [FftDirectFamily.resolveSource,
    FftDirectFamily.active_request_ready _ directReady, cellsReady]

def witnessDirect (mode : WitnessArithmetic) (geometry : WitnessGeometry)
    (asynchronous twoStreams : Bool) : FftDirectFamily.Network :=
  resolvedDirectNetwork (witnessParameters mode geometry asynchronous false twoStreams)
    (witness_parent_ready mode geometry asynchronous false twoStreams)
    (witness_direct_ready mode geometry asynchronous twoStreams)

def resolvedFinal? (p : Parameters) (synchronousEnable : Bool) : Option FftUnscrambler.CircuitConfig :=
  match FftUnscrambler.resolveCircuit
      (FftUnscrambler.resolvedContext (unscramblerParameters p))
      (unscramblerParameters p) synchronousEnable with
  | .ok config => some config
  | .error _ => none

theorem resolved_final_get (p : Parameters) (synchronousEnable : Bool)
    (present : (resolvedFinal? p synchronousEnable).isSome = true) :
    FftUnscrambler.resolveCircuit
      (FftUnscrambler.resolvedContext (unscramblerParameters p))
      (unscramblerParameters p) synchronousEnable =
        .ok ((resolvedFinal? p synchronousEnable).get present) := by
  revert present
  unfold resolvedFinal?
  cases outcome : FftUnscrambler.resolveCircuit
      (FftUnscrambler.resolvedContext (unscramblerParameters p))
      (unscramblerParameters p) synchronousEnable <;> simp

theorem witness_final_present (mode : WitnessArithmetic) (geometry : WitnessGeometry)
    (asynchronous twoStreams : Bool) :
    (resolvedFinal? (witnessParameters mode geometry asynchronous false twoStreams) true).isSome = true := by
  cases mode <;> cases geometry <;> cases asynchronous <;> cases twoStreams <;> decide +kernel

def witnessFinal (mode : WitnessArithmetic) (geometry : WitnessGeometry)
    (asynchronous twoStreams : Bool) : FftUnscrambler.CircuitConfig :=
  (resolvedFinal? (witnessParameters mode geometry asynchronous false twoStreams) true).get
    (witness_final_present mode geometry asynchronous twoStreams)

theorem witness_final_widths_agree (mode : WitnessArithmetic) (geometry : WitnessGeometry)
    (asynchronous unscramble twoStreams : Bool) :
    FinalWidthsAgree (witnessParameters mode geometry asynchronous unscramble twoStreams) := by
  cases mode <;> cases geometry <;> rfl

def witnessNetwork (mode : WitnessArithmetic) (geometry : WitnessGeometry)
    (asynchronous unscramble twoStreams : Bool) : Network :=
  { source := witnessParameters mode geometry asynchronous unscramble twoStreams
    parentReady := witness_parent_ready mode geometry asynchronous unscramble twoStreams
    wrapperPopupReady := by cases mode <;> rfl
    wrapperReady := by
      cases mode <;> cases geometry <;> cases twoStreams <;> rfl
    core := witnessCore mode geometry asynchronous twoStreams
    coreReady := resolved_core_get _ _
    direct := witnessDirect mode geometry asynchronous twoStreams
    directSource := rfl
    bcuSyncEnable := true
    bcuPositive := by
      change 0 < witnessFFTSize geometry - witnessLaneExponent geometry
      cases geometry <;> decide
    bcuLatency := by change (0 : Int) ≤ 1; decide
    bcuFits := by
      change (1 : Int) ≤ 2147483647 ∧ witnessFFTSize geometry - witnessLaneExponent geometry ≤ 9007199254740992
      cases geometry <;> decide
    finalSyncEnable := true
    final := if enabled : unscramble = true then
      .reorder (witnessFinal mode geometry asynchronous twoStreams) enabled
        (resolved_final_get _ _ _)
      else .bypass (by change unscramble = false; cases h : unscramble <;> simp_all)
    finalWidthReady := fun _ => witness_final_widths_agree mode geometry asynchronous unscramble twoStreams }

def witnessEnvironment (network : Network) : Environment network :=
  { core := Blocks.BiplexCoreFamily.zeroCoefficientEnvironment network.core.stages
    direct := FftDirectFamily.witnessEnvironment network.direct
    coreDataCompletion := fun _ _ => 0
    coreControlCompletion := fun _ _ => false
    directDataCompletion := fun _ _ _ => 0
    directControlCompletion := fun _ _ => false
    finalInitial := fun _ _ => ⟨0, 0, false, 0⟩
    overflowInitialBits := 0 }

def constantInput (bits : Nat) (enabled : Bool := true) : Nat → Input :=
  fun _ => { data := fun _ _ => bits, sync := false, shift := 0, enable := enabled }

theorem witness_network_exists (mode : WitnessArithmetic) (geometry : WitnessGeometry)
    (asynchronous unscramble twoStreams : Bool) :
    ∃ (network : Network) (env : Environment network),
      network.source = witnessParameters mode geometry asynchronous unscramble twoStreams ∧
      network.bcuSyncEnable = true ∧ network.finalSyncEnable = true ∧
      ∀ input, FamilyContract network env input (execute network env input) :=
  ⟨witnessNetwork mode geometry asynchronous unscramble twoStreams,
    witnessEnvironment _, rfl, rfl, rfl, full_contract _ _⟩

theorem witness_ready_classification (mode : WitnessArithmetic) (geometry : WitnessGeometry)
    (asynchronous unscramble twoStreams : Bool) :
    descendantsReady (witnessParameters mode geometry asynchronous unscramble twoStreams) true true = true := by
  apply (descendants_ready_iff_network _ _ _
    (witness_parent_ready mode geometry asynchronous unscramble twoStreams)).2
  exact ⟨witnessNetwork mode geometry asynchronous unscramble twoStreams, rfl, rfl, rfl⟩

theorem two_stream_growth_resolved :
    let p := { witnessParameters .grow .general false true true with maxBits := 19 }
    descendantsReady p true true = true ∧
    FftDirectFamily.finalWordWidth (directParameters p) = 16 ∧
    FinalWidthsAgree p ∧ FftUnscrambler.packMSB 16 [1, 0] = 65536 := by
  exact ⟨by decide +kernel, rfl, rfl, rfl⟩

theorem wrapper_zero_width_precedes_core (bcuSync finalSync : Bool) :
    let p : Parameters := { fftSize := 3, nInputs := 2, inputBitWidth := 0, binPtIn := 0 }
    FreshReady p ∧ descendantResolution p bcuSync finalSync =
      .wrapperExpand "Need non-zero output width!" ∧
      Blocks.BiplexCoreFamily.resolve (coreParameters p) = .fftTooSmall 1 := by
  exact ⟨by decide +kernel, rfl, rfl⟩

theorem wrapper_popup_precedes_zero_width (bcuSync finalSync : Bool) :
    let p : Parameters := { fftSize := 3, nInputs := 2, inputBitWidth := 0, binPtIn := 0, overflow := "Flag as error" }
    FreshReady p ∧ descendantResolution p bcuSync finalSync = .wrapperPopup ("overflow", "Flag as error") ∧
      descendantResolution { p with quantization := "unlisted" } bcuSync finalSync =
        .wrapperPopup ("quantization", "unlisted") ∧
      descendantResolution { p with overflow := "Wrap" } bcuSync finalSync =
        .wrapperExpand "Need non-zero output width!" := by
  exact ⟨by decide +kernel, rfl, rfl, rfl⟩

private theorem rejected_scalar_request (p : Parameters) (hp : 0 < p.nInputs)
    (hf : p.nInputs < p.fftSize) (hs : 0 < p.nStreams) (outside : scalarArithmeticExact p = false) :
    scalarArithmeticExact p = false ∧ freshPlan p = .boundary .scalarArithmetic ∧ ¬ FreshReady p :=
  ⟨outside, fresh_plan_scalar_boundary p hp hf hs outside, by simp [FreshReady, outside]⟩

theorem wrapper_offsets_bounded (p : Parameters) (size index : Nat)
    (hi : index ≤ size) (h : expanderArithmeticExact (2 * directWidth p) size = true) :
    index * (2 * directWidth p).toNat ≤ 2147483647 ∧
      index * (2 * directWidth p).toNat < 2 ^ 53 := by
  have hbound := (of_decide_eq_true h).2
  have hmul := Nat.mul_le_mul_right (2 * directWidth p).toNat hi
  rw [Nat.mul_comm] at hbound
  omega

theorem direct_word_serialization (network : Network) (stream : Nat)
    (hs : stream ≤ streams network.source) :
    Nat.ofDigitChars 10 (FftDirectFamily.widthText
      (FftDirectFamily.finalWordWidth network.direct.source)) 0 =
        FftDirectFamily.finalWordWidth network.direct.source ∧
      stream * FftDirectFamily.finalWordWidth network.direct.source < 2 ^ 53 := by
  have ready := network.direct.sourceReady
  have h0 : 0 < FftDirectFamily.stageCount network.direct.source := by
    unfold FftDirectFamily.stageCount
    have hp := ready.1
    omega
  have hs' : stream ≤ FftDirectFamily.streamCount network.direct.source := by
    rw [network.directSource]; exact hs
  have serial := FftDirectFamily.source_serialization_exact _ ready 0 stream h0 hs'
  exact ⟨serial.1, serial.2.1⟩

theorem final_reorder_delay_rejected :
    let p : Parameters := { fftSize := 6, nInputs := 3, nStreams := 1, inputBitWidth := 1024, binPtIn := 0, async := true, unscramble := true, bramLatency := 9007199254740990 }
    ReorderFamily.planRaw (FftUnscrambler.reorderParameters (unscramblerParameters p)) =
      .sourceError .badBramLatency := by rfl

/-- The distributed stage uses its 243 input pairs as the fan load.
Dividing two floating logarithms at this higher power of three can put
the quotient just above five before the source ceiling. -/
theorem stage_fanout_power_witness :
    let p : Parameters := { fftSize := 4, nInputs := 1, nStreams := 243, maxFanout := 3 }
    (biplexLanes p = 3 ^ 5 ∧ fanLogExact 3 (biplexLanes p) = false ∧
      stageFanoutArithmeticExact p = false) ∧
    (scalarArithmeticExact p = false ∧ freshPlan p = .boundary .scalarArithmetic ∧ ¬ FreshReady p) := by
  dsimp only
  refine ⟨by decide +kernel, ?_⟩
  apply rejected_scalar_request <;> decide +kernel

/-- The direct oscillator evaluates 2^(3-1078) before multiplying by 3 and 2.
Disabling lookup sharing and decimation isolates the calibration-exponent bound. -/
theorem oscillator_volume_underflow_witness :
    let p : Parameters := { fftSize := 8, nInputs := 1, inputBitWidth := 4, binPtIn := 0, coeffBitWidth := 3, calBits := -1078, coeffsBitLimit := -1074, coeffSharing := false, coeffDecimation := false, quantization := "Truncate", overflow := "Wrap", unscramble := false }
    scalarArithmeticExact p = false ∧ freshPlan p = .boundary .scalarArithmetic ∧ ¬ FreshReady p := by
  dsimp only
  exact rejected_scalar_request _ (by decide : (0 : Int) < 1) (by decide : (1 : Int) < 8)
    (by decide : (0 : Int) < 1) rfl

theorem wide_coefficient_paths_admitted :
    let p : Parameters := { fftSize := 8, nInputs := 1, inputBitWidth := 4, binPtIn := 0, coeffBitWidth := 27, calBits := 2, coeffsBitLimit := 9, quantization := "Truncate", overflow := "Wrap", unscramble := false }
    FreshReady p ∧ FreshReady
      { p with coeffSharing := false, coeffDecimation := false, coeffGeneration := false } :=
  by decide +kernel

private theorem witness_direct_total_keep (geometry : WitnessGeometry)
    (asynchronous twoStreams : Bool) :
    FftDirectFamily.TotalNetwork (witnessDirect .keep geometry asynchronous twoStreams) := by
  cases geometry <;> cases asynchronous <;> cases twoStreams <;> decide +kernel

private theorem witness_direct_total_half (geometry : WitnessGeometry)
    (asynchronous twoStreams : Bool) :
    FftDirectFamily.TotalNetwork (witnessDirect .half geometry asynchronous twoStreams) := by
  cases geometry <;> cases asynchronous <;> cases twoStreams <;> decide +kernel

private theorem witness_direct_total_dynamic (geometry : WitnessGeometry)
    (asynchronous twoStreams : Bool) :
    FftDirectFamily.TotalNetwork (witnessDirect .dynamic geometry asynchronous twoStreams) := by
  cases geometry <;> cases asynchronous <;> cases twoStreams <;> decide +kernel

private theorem witness_direct_total_grow (geometry : WitnessGeometry)
    (asynchronous twoStreams : Bool) :
    FftDirectFamily.TotalNetwork (witnessDirect .grow geometry asynchronous twoStreams) := by
  cases geometry <;> cases asynchronous <;> cases twoStreams <;> decide +kernel

private theorem witness_direct_total_saturate (geometry : WitnessGeometry)
    (asynchronous twoStreams : Bool) :
    FftDirectFamily.TotalNetwork (witnessDirect .saturate geometry asynchronous twoStreams) := by
  cases geometry <;> cases asynchronous <;> cases twoStreams <;> decide +kernel

private theorem witness_direct_total_roundInf (geometry : WitnessGeometry)
    (asynchronous twoStreams : Bool) :
    FftDirectFamily.TotalNetwork (witnessDirect .roundInf geometry asynchronous twoStreams) := by
  cases geometry <;> cases asynchronous <;> cases twoStreams <;> decide +kernel

theorem witness_direct_total (mode : WitnessArithmetic) (geometry : WitnessGeometry)
    (asynchronous twoStreams : Bool) :
    FftDirectFamily.TotalNetwork (witnessDirect mode geometry asynchronous twoStreams) := by
  cases mode with
  | keep => exact witness_direct_total_keep geometry asynchronous twoStreams
  | half => exact witness_direct_total_half geometry asynchronous twoStreams
  | dynamic => exact witness_direct_total_dynamic geometry asynchronous twoStreams
  | grow => exact witness_direct_total_grow geometry asynchronous twoStreams
  | saturate => exact witness_direct_total_saturate geometry asynchronous twoStreams
  | roundInf => exact witness_direct_total_roundInf geometry asynchronous twoStreams

/-- Every bypassed witness is numerically productive on every history under
its static conversion policy, with exact clock-indexed identities.
The source's unmapped Error label is classified separately below. -/
theorem witness_bypass_every_event (mode : WitnessArithmetic) (geometry : WitnessGeometry)
    (asynchronous twoStreams : Bool)
    (env : Environment (witnessNetwork mode geometry asynchronous false twoStreams))
    (input : Nat → Input) (stream lane event : Nat)
    (hs : stream < streams (witnessParameters mode geometry asynchronous false twoStreams))
    (hl : lane < lanes (witnessParameters mode geometry asynchronous false twoStreams)) :
    ∃ time word, event ≤ time ∧
      (execute (witnessNetwork mode geometry asynchronous false twoStreams) env input time).data
        stream lane = some word ∧
      tailOrigin (witnessNetwork mode geometry asynchronous false twoStreams) env input lane time = some event :=
  bypass_numeric_progress _ (witness_direct_total mode geometry asynchronous twoStreams)
    env input rfl stream lane event hs hl

def witnessReorderMode : WitnessGeometry → ReorderFamily.Mode
  | .general => .inplaceGeneral
  | .orderTwo => .inplaceTwo
  | .identity => .identity

theorem witness_final_mode (mode : WitnessArithmetic) (geometry : WitnessGeometry)
    (asynchronous twoStreams : Bool) :
    (witnessFinal mode geometry asynchronous twoStreams).reorder.mode = witnessReorderMode geometry := by
  cases mode <;> cases geometry <;> cases asynchronous <;> cases twoStreams <;> decide +kernel

/-- Each resolved map class has the accepted input-side service theorem.
Its premise concerns enables/resets, not any desired output or refinement. -/
theorem witness_final_service (mode : WitnessArithmetic) (geometry : WitnessGeometry)
    (asynchronous twoStreams : Bool) :
    FftUnscrambler.UsefulModeContract (witnessFinal mode geometry asynchronous twoStreams) := by
  exact (FftUnscrambler.resolved_family_complete
    (FftUnscrambler.resolvedContext
      (unscramblerParameters (witnessParameters mode geometry asynchronous false twoStreams)))
    (unscramblerParameters (witnessParameters mode geometry asynchronous false twoStreams))
    true { data := fun _ _ _ => 0, sync := fun _ => false, enable := fun _ => true }
    (fun _ _ => ⟨0, 0, false, 0⟩) (witnessFinal mode geometry asynchronous twoStreams)
    (resolved_final_get _ _ _)).2.2.1

def errorLabelParameters (geometry : WitnessGeometry) (asynchronous unscramble twoStreams : Bool) : Parameters :=
  { witnessParameters .keep geometry asynchronous unscramble twoStreams with overflow := "Error" }

private theorem mask_error_label_resolves_general_false (unscramble twoStreams : Bool) :
    descendantsReady (errorLabelParameters .general false unscramble twoStreams) true true = true := by
  cases unscramble <;> cases twoStreams <;> decide +kernel

private theorem mask_error_label_resolves_general_true (unscramble twoStreams : Bool) :
    descendantsReady (errorLabelParameters .general true unscramble twoStreams) true true = true := by
  cases unscramble <;> cases twoStreams <;> decide +kernel

private theorem mask_error_label_resolves_orderTwo_false (unscramble twoStreams : Bool) :
    descendantsReady (errorLabelParameters .orderTwo false unscramble twoStreams) true true = true := by
  cases unscramble <;> cases twoStreams <;> decide +kernel

private theorem mask_error_label_resolves_orderTwo_true (unscramble twoStreams : Bool) :
    descendantsReady (errorLabelParameters .orderTwo true unscramble twoStreams) true true = true := by
  cases unscramble <;> cases twoStreams <;> decide +kernel

private theorem mask_error_label_resolves_identity_false (unscramble twoStreams : Bool) :
    descendantsReady (errorLabelParameters .identity false unscramble twoStreams) true true = true := by
  cases unscramble <;> cases twoStreams <;> decide +kernel

private theorem mask_error_label_resolves_identity_true (unscramble twoStreams : Bool) :
    descendantsReady (errorLabelParameters .identity true unscramble twoStreams) true true = true := by
  cases unscramble <;> cases twoStreams <;> decide +kernel

theorem mask_error_label_resolves (geometry : WitnessGeometry)
    (asynchronous unscramble twoStreams : Bool) :
    descendantsReady (errorLabelParameters geometry asynchronous unscramble twoStreams) true true = true := by
  cases geometry <;> cases asynchronous
  · exact mask_error_label_resolves_general_false _ _
  · exact mask_error_label_resolves_general_true _ _
  · exact mask_error_label_resolves_orderTwo_false _ _
  · exact mask_error_label_resolves_orderTwo_true _ _
  · exact mask_error_label_resolves_identity_false _ _
  · exact mask_error_label_resolves_identity_true _ _


theorem mask_error_network (geometry : WitnessGeometry)
    (asynchronous unscramble twoStreams : Bool) :
    ∃ network : Network, network.source = errorLabelParameters geometry asynchronous unscramble twoStreams ∧
      network.bcuSyncEnable = true ∧ network.finalSyncEnable = true := by
  apply (descendants_ready_iff_network _ _ _ ?_).mp
  · exact mask_error_label_resolves _ _ _ _
  · cases geometry <;> cases asynchronous <;> cases unscramble <;> cases twoStreams <;> decide +kernel

def roundEvenLabelParameters (geometry : WitnessGeometry)
    (asynchronous unscramble twoStreams : Bool) : Parameters :=
  { witnessParameters .half geometry asynchronous unscramble twoStreams with
    quantization := "Round  (unbiased: Even Values)" }

private theorem mask_round_even_resolves_general_false (unscramble twoStreams : Bool) :
    descendantsReady (roundEvenLabelParameters .general false unscramble twoStreams) true true = true := by
  cases unscramble <;> cases twoStreams <;> decide +kernel

private theorem mask_round_even_resolves_general_true (unscramble twoStreams : Bool) :
    descendantsReady (roundEvenLabelParameters .general true unscramble twoStreams) true true = true := by
  cases unscramble <;> cases twoStreams <;> decide +kernel

private theorem mask_round_even_resolves_orderTwo_false (unscramble twoStreams : Bool) :
    descendantsReady (roundEvenLabelParameters .orderTwo false unscramble twoStreams) true true = true := by
  cases unscramble <;> cases twoStreams <;> decide +kernel

private theorem mask_round_even_resolves_orderTwo_true (unscramble twoStreams : Bool) :
    descendantsReady (roundEvenLabelParameters .orderTwo true unscramble twoStreams) true true = true := by
  cases unscramble <;> cases twoStreams <;> decide +kernel

private theorem mask_round_even_resolves_identity_false (unscramble twoStreams : Bool) :
    descendantsReady (roundEvenLabelParameters .identity false unscramble twoStreams) true true = true := by
  cases unscramble <;> cases twoStreams <;> decide +kernel

private theorem mask_round_even_resolves_identity_true (unscramble twoStreams : Bool) :
    descendantsReady (roundEvenLabelParameters .identity true unscramble twoStreams) true true = true := by
  cases unscramble <;> cases twoStreams <;> decide +kernel

theorem mask_round_even_resolves (geometry : WitnessGeometry)
    (asynchronous unscramble twoStreams : Bool) :
    descendantsReady (roundEvenLabelParameters geometry asynchronous unscramble twoStreams) true true = true := by
  cases geometry <;> cases asynchronous
  · exact mask_round_even_resolves_general_false _ _
  · exact mask_round_even_resolves_general_true _ _
  · exact mask_round_even_resolves_orderTwo_false _ _
  · exact mask_round_even_resolves_orderTwo_true _ _
  · exact mask_round_even_resolves_identity_false _ _
  · exact mask_round_even_resolves_identity_true _ _


theorem mask_round_even_network (geometry : WitnessGeometry)
    (asynchronous unscramble twoStreams : Bool) :
    ∃ network : Network, network.source = roundEvenLabelParameters geometry asynchronous unscramble twoStreams ∧
      network.bcuSyncEnable = true ∧ network.finalSyncEnable = true := by
  apply (descendants_ready_iff_network _ _ _ ?_).mp
  · exact mask_round_even_resolves _ _ _ _
  · cases geometry <;> cases asynchronous <;> cases unscramble <;> cases twoStreams <;> decide +kernel

theorem witness_completions_quiet (network : Network) : QuietCompletions network (witnessEnvironment network) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

/-- A quiet root synchronization history remains quiet at the actual final
child input, for arbitrary data/shift/enable histories and every resolved
configuration. The only startup assumption sets absent sync completions false. -/
theorem final_input_quiet (network : Network) (env : Environment network)
    (input : Nat → Input) (completion : QuietCompletions network env)
    (quiet : ∀ time, (input time).sync = false) :
    ∀ time, (finalInput network env (directTrace network env input
      (biplexTrace network env (coreTrace network env input)))).sync time = false := by
  have coreQuiet : ∀ time, completedCoreSync env (coreTrace network env input) time = false := by
    intro time
    rw [completedCoreSync, completion.1]
    exact root_quiet_core_sync network env input quiet time
  have biplexQuiet := specifiedBcuSync_quiet network env (coreTrace network env input) coreQuiet
  have tailQuiet : ∀ time, (tailInput network env input time).sync = false := by
    intro time
    change (biplexTrace network env (coreTrace network env input) time).sync.getD
      (env.directControlCompletion false time) = false
    rw [(biplex_contract network env (coreTrace network env input)).sync]
    exact biplexQuiet time
  have directQuiet := direct_sync_quiet network.direct env.direct (tailInput network env input)
    tailQuiet completion.2.2
  intro time
  change (FftDirectFamily.execute network.direct env.direct (tailInput network env input) time).sync.getD
    (env.directControlCompletion false time) = false
  rw [completion.2.1]
  exact directQuiet time

def finalInputEnableLatency (network : Network) (env : Environment network) : Nat :=
  coreControlLatency network env + bcuValidLatency network + tailControlLatency network env

/-- This input-side control theorem joins all upstream child timing. It is
the actual final-unscrambler enable wire, with no desired-output premise. -/
theorem root_to_final_input_enable (network : Network) (env : Environment network)
    (input : Nat → Input) (async : network.source.async = true) (event : Nat) :
    (finalInput network env (directTrace network env input
      (biplexTrace network env (coreTrace network env input)))).enable
      (event + finalInputEnableLatency network env) = (input event).enable := by
  have h := core_to_tail_valid_clock network env input async (event + coreControlLatency network env)
  rw [core_control_completion_unused_after_fill network env input async event] at h
  have clock : event + finalInputEnableLatency network env =
      event + coreControlLatency network env + bcuValidLatency network + tailControlLatency network env := by
    simp only [finalInputEnableLatency, Nat.add_assoc]
  simp only [finalInput, async, ↓reduceIte, clock, h, Option.getD_some]

theorem full_rate_final_input_enabled_suffix (network : Network) (env : Environment network)
    (input : Nat → Input) (async : network.source.async = true)
    (fullRate : ∀ event, (input event).enable = true) :
    ∀ time, finalInputEnableLatency network env ≤ time →
      (finalInput network env (directTrace network env input
        (biplexTrace network env (coreTrace network env input)))).enable time = true := by
  intro time filled
  have h := root_to_final_input_enable network env input async (time - finalInputEnableLatency network env)
  rw [Nat.sub_add_cancel filled, fullRate] at h
  exact h

end Casper.FftFamily
