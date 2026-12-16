import CasperLean.Blocks.FftWidebandRealContract
import CasperLean.Blocks.BiplexCoreFamilyWitnesses
import CasperLean.Blocks.BiRealUnscr4xWitnesses
import CasperLean.Blocks.FftDirectFamilyWitnesses

/-!
Jointly resolved parent configurations, useful numerical operation, and source
boundaries. Every child is obtained from its accepted resolver. Coefficient
fixtures are explicit zero data, not an assertion that they are FFT roots.
-/
namespace Casper.FftWidebandReal

inductive WitnessMode
  | fixed | dynamic | grow | capped | half | roundedHalf | saturated | singleFloat | customFloat | bram
  deriving DecidableEq

/-- The narrow layout has two streams of two real inputs and forces output
unscrambling off. The wide layout has one stream of four real inputs and a
live output unscrambler. A separate asynchronous example selects one-cycle BRAM. -/
def witnessParameters (mode : WitnessMode) (asynchronous wide : Bool) : Parameters :=
  { nStreams := if wide then 1 else 2
    fftSize := if wide then 5 else 3
    nInputs := if wide then 2 else 1
    inputBitWidth := 3, binPtIn := 0, coeffBitWidth := 3
    floating := mode == .singleFloat || mode == .customFloat
    floatSelection := if mode == .customFloat then 2 else 1
    expWidth := 3, fracWidth := 4
    async := asynchronous, unscramble := true
    addLatency := 1, multLatency := 2
    bramLatency := if mode == .bram then 2 else 1
    convLatency := 1
    inputLatency := 0, biplexDirectLatency := if wide then 1 else 0
    quantization := if mode == .roundedHalf then "Round  (unbiased: +/- Inf)" else "Truncate"
    overflow := if mode == .saturated then "Saturate" else "Wrap"
    delaysBitLimit := if mode == .bram then 0 else if mode == .singleFloat then 10 else 8
    coeffsBitLimit := if mode == .bram then 0 else 8
    maxBits := if mode == .capped then 3 else if mode == .grow then 8 else 40
    bitgrowth := mode == .grow || mode == .capped
    hardcodeShifts := mode != .dynamic && mode != .grow
    shiftSchedule := List.replicate 5
      (if mode == .half || mode == .roundedHalf then 1 else 0) }

theorem witness_requests_ready (mode : WitnessMode) (asynchronous wide : Bool) :
    ReadyForChildren (witnessParameters mode asynchronous wide) := by
  cases mode <;> cases asynchronous <;> cases wide <;> decide

def witnessCore (mode : WitnessMode) (asynchronous wide : Bool) :
    Blocks.BiplexCoreFamily.Config :=
  (Blocks.BiplexCoreFamily.resolvedWitnessConfig
    (coreParameters (witnessParameters mode asynchronous wide))).get
      (by cases mode <;> cases asynchronous <;> cases wide <;> decide +kernel)

theorem witness_core_resolved (mode : WitnessMode) (asynchronous wide : Bool) :
    Blocks.BiplexCoreFamily.resolve (coreParameters (witnessParameters mode asynchronous wide)) =
      .ready (witnessCore mode asynchronous wide) :=
  Blocks.BiplexCoreFamily.resolvedWitnessConfig_get_is_resolved _ _

theorem witness_core_source (mode : WitnessMode) (asynchronous wide : Bool) :
    (witnessCore mode asynchronous wide).source =
      coreParameters (witnessParameters mode asynchronous wide) :=
  Blocks.BiplexCoreFamily.resolve_source _ _ (witness_core_resolved mode asynchronous wide)

def witnessReal (mode : WitnessMode) (asynchronous wide : Bool) : BiRealUnscr4x.Config :=
  BiRealUnscr4x.configurationOf (realParameters (witnessParameters mode asynchronous wide))
    (by cases mode <;> cases asynchronous <;> cases wide <;> decide +kernel)

theorem witness_real_source (mode : WitnessMode) (asynchronous wide : Bool) :
    (witnessReal mode asynchronous wide).raw =
      realParameters (witnessParameters mode asynchronous wide) := by
  cases mode <;> cases asynchronous <;> cases wide <;> rfl

theorem witness_real_compiles (mode : WitnessMode) (asynchronous wide : Bool) :
    BiRealUnscr4x.compile (realParameters (witnessParameters mode asynchronous wide)) =
      .live (witnessReal mode asynchronous wide) := by
  cases mode <;> cases asynchronous <;> cases wide <;> rfl

def witnessDirectFirst (mode : WitnessMode) (asynchronous wide : Bool) :
    ButterflyDirectFamily.Config :=
  (FftDirectFamily.resolvedChild? (FftDirectFamily.stageParameters
    (directParameters (witnessParameters mode asynchronous wide)) 0 0)).get
      (by cases mode <;> cases asynchronous <;> cases wide <;> decide +kernel)

def witnessDirectSecond (mode : WitnessMode) (asynchronous : Bool) :
    ButterflyDirectFamily.Config :=
  (FftDirectFamily.resolvedChild? (FftDirectFamily.stageParameters
    (directParameters (witnessParameters mode asynchronous true)) 1 0)).get
      (by cases mode <;> cases asynchronous <;> decide +kernel)

def witnessDirectThird (mode : WitnessMode) (asynchronous : Bool) :
    ButterflyDirectFamily.Config :=
  (FftDirectFamily.resolvedChild? (FftDirectFamily.stageParameters
    (directParameters (witnessParameters mode asynchronous true)) 1 1)).get
      (by cases mode <;> cases asynchronous <;> decide +kernel)

def witnessDirectChild (mode : WitnessMode) (asynchronous wide : Bool)
    (stage group : Nat) : ButterflyDirectFamily.Config :=
  if wide then
    if stage = 0 then witnessDirectFirst mode asynchronous true
    else if group = 0 then witnessDirectSecond mode asynchronous
    else witnessDirectThird mode asynchronous
  else witnessDirectFirst mode asynchronous false

def witnessDirect (mode : WitnessMode) (asynchronous wide : Bool) : FftDirectFamily.Network :=
  { source := directParameters (witnessParameters mode asynchronous wide)
    sourceReady := by
      unfold FftDirectFamily.ReadyForChildren
      cases mode <;> cases asynchronous <;> cases wide <;> decide
    aliasFree := FftDirectFamily.all_ports_injective _
    child := witnessDirectChild mode asynchronous wide
    childReady := by
      intro stage group hs hg
      cases wide
      · have hstage : stage = 0 := by
          have bound : stage < 1 := hs
          omega
        subst stage
        have hgroup : group = 0 := by simpa using hg
        subst group
        exact FftDirectFamily.resolved_child_get _ _
      · have hstage : stage = 0 ∨ stage = 1 := by
          have bound : stage < 2 := hs
          omega
        rcases hstage with hstage | hstage
        · subst stage
          have hgroup : group = 0 := by simpa using hg
          subst group
          exact FftDirectFamily.resolved_child_get _ _
        · subst stage
          have hgroup : group = 0 ∨ group = 1 := by
            have bound : group < 2 := hg
            omega
          rcases hgroup with hgroup | hgroup <;> subst group <;>
            exact FftDirectFamily.resolved_child_get _ _ }

def resolvedUnscrambler? (p : Parameters) : Option FftUnscrambler.CircuitConfig :=
  (FftUnscrambler.resolveCircuit
    (FftUnscrambler.resolvedContext (unscramblerParameters p))
    (unscramblerParameters p) true).toOption

theorem resolved_unscrambler_get (p : Parameters)
    (present : (resolvedUnscrambler? p).isSome = true) :
    FftUnscrambler.resolveCircuit
      (FftUnscrambler.resolvedContext (unscramblerParameters p))
      (unscramblerParameters p) true =
        .ok ((resolvedUnscrambler? p).get present) := by
  revert present
  unfold resolvedUnscrambler?
  cases result : FftUnscrambler.resolveCircuit
    (FftUnscrambler.resolvedContext (unscramblerParameters p))
    (unscramblerParameters p) true <;> simp [Except.toOption]

def witnessUnscrambler (mode : WitnessMode) (asynchronous : Bool) :
    OutputUnscrambler (witnessParameters mode asynchronous true) :=
  { config := (resolvedUnscrambler? (witnessParameters mode asynchronous true)).get
      (by cases mode <;> cases asynchronous <;> decide +kernel)
    synchronousEnable := true
    ready := resolved_unscrambler_get _ _ }

def witnessOutputStage (mode : WitnessMode) (asynchronous wide : Bool) :
    OutputStage (witnessParameters mode asynchronous wide) :=
  match wide with
  | false => .bypass (by rfl)
  | true => .reordered (by rfl) (witnessUnscrambler mode asynchronous)

def witnessNetwork (mode : WitnessMode) (asynchronous wide : Bool) : Network :=
  { source := witnessParameters mode asynchronous wide
    sourceReady := witness_requests_ready mode asynchronous wide
    core := witnessCore mode asynchronous wide
    coreSource := witness_core_source mode asynchronous wide
    real := witnessReal mode asynchronous wide
    realSource := witness_real_source mode asynchronous wide
    direct := witnessDirect mode asynchronous wide
    directSource := rfl
    outputStage := witnessOutputStage mode asynchronous wide }

/-- Turning off the final reorder at p=2 leaves all resolved arithmetic
children and their exact source requests unchanged. -/
def wideBypassNetwork (mode : WitnessMode) (asynchronous : Bool) : Network :=
  { source := { witnessParameters mode asynchronous true with unscramble := false }
    sourceReady := by cases mode <;> cases asynchronous <;> decide
    core := witnessCore mode asynchronous true
    coreSource := witness_core_source mode asynchronous true
    real := witnessReal mode asynchronous true
    realSource := witness_real_source mode asynchronous true
    direct := witnessDirect mode asynchronous true
    directSource := rfl
    outputStage := .bypass (by rfl) }

def witnessEnvironment (network : Network) : Environment network :=
  { core := Blocks.BiplexCoreFamily.zeroCoefficientEnvironment network.core.stages
    direct := FftDirectFamily.witnessEnvironment network.direct
    coreDataCompletion := fun _ _ => 0
    coreControlCompletion := fun _ _ => false
    realDataCompletion := fun _ _ => 0
    directDataCompletion := fun _ _ _ => 0
    directControlCompletion := fun _ _ => false
    outputInitial := fun _ _ => ⟨0, 2 * (finalWidth network.source).toNat, false, 0⟩ }

theorem witness_joint_source_resolution (mode : WitnessMode) (asynchronous wide : Bool) :
    buildRequest (activeContext (witnessParameters mode asynchronous wide))
      (witnessParameters mode asynchronous wide) =
        .planned (requestedPlan (witnessParameters mode asynchronous wide)) ∧
    Blocks.BiplexCoreFamily.resolve (coreParameters (witnessParameters mode asynchronous wide)) =
      .ready (witnessNetwork mode asynchronous wide).core ∧
    BiRealUnscr4x.compile (realParameters (witnessParameters mode asynchronous wide)) =
      .live (witnessNetwork mode asynchronous wide).real :=
  ⟨ready_build_request _ (witness_requests_ready mode asynchronous wide),
    witness_core_resolved mode asynchronous wide, witness_real_compiles mode asynchronous wide⟩

theorem witness_core_stage_checks (mode : WitnessMode) (asynchronous wide : Bool) :
    Blocks.BiplexCoreFamily.allStagesAdmissibleCheck
      (witnessNetwork mode asynchronous wide).core.stages = true := by
  cases mode <;> cases asynchronous <;> cases wide <;> decide +kernel

theorem witness_core_endpoint_admissible (mode : WitnessMode) (asynchronous wide : Bool) :
    Blocks.BiplexCoreFamily.EndpointAdmissible
      (witnessNetwork mode asynchronous wide).core.stages :=
  Blocks.BiplexCoreFamily.checkedConfig_endpoint_admissible _
    (witness_core_stage_checks mode asynchronous wide)

theorem witness_network_total (mode : WitnessMode) (asynchronous wide : Bool) :
    FftDirectFamily.TotalNetwork (witnessNetwork mode asynchronous wide).direct := by
  cases mode <;> cases asynchronous <;> cases wide <;> decide +kernel

theorem witness_direct_output_fits (mode : WitnessMode) (asynchronous wide : Bool) :
    DirectOutputFits (witnessNetwork mode asynchronous wide).direct.source := by
  cases mode <;> cases asynchronous <;> cases wide <;> decide

theorem witness_final_output_fits (mode : WitnessMode) (asynchronous wide : Bool) :
    FinalOutputFits (witnessNetwork mode asynchronous wide) := by
  unfold FinalOutputFits
  cases mode <;> cases asynchronous <;> cases wide <;> decide

theorem wide_bypass_final_output_fits (mode : WitnessMode) (asynchronous : Bool) :
    FinalOutputFits (wideBypassNetwork mode asynchronous) := by
  intro enabled
  cases enabled

theorem wide_bypass_direct_output_fits (mode : WitnessMode) (asynchronous : Bool) :
    DirectOutputFits (wideBypassNetwork mode asynchronous).direct.source :=
  witness_direct_output_fits mode asynchronous true

/-- Both actual core numerical buses are productive at arbitrary clocks after
the last arithmetic latency, for every input history and resolved environment.
This claim alone does not assert original-root ancestry. -/
theorem witness_core_numeric_progress (mode : WitnessMode) (asynchronous wide : Bool)
    (env : Environment (witnessNetwork mode asynchronous wide))
    (input : Nat → Input) (event : Nat) :
    let network := witnessNetwork mode asynchronous wide
    let time := event + Blocks.BiplexCoreFamily.finalArithmeticLatency
      (Blocks.BiplexCoreFamily.normalizeEnvironment network.core.source.nInputs.toNat env.core)
    ((coreTrace network env input).values time).plus.isSome = true ∧
      ((coreTrace network env input).values time).minus.isSome = true :=
  Blocks.BiplexCoreFamily.public_numeric_progress _ env.core
    (witness_core_endpoint_admissible mode asynchronous wide)
    (coreInput (witnessParameters mode asynchronous wide) input) event

/-- The mapped direct tail produces every requested retained or terminated
bin for every input history. Its event identity is the input clock of that
tail; the private real-unpacking wiring supplies the actual preceding data. -/
theorem witness_direct_every_frame_delivered (mode : WitnessMode) (asynchronous wide : Bool)
    (env : Environment (witnessNetwork mode asynchronous wide))
    (input : Nat → Input) (stream bin event : Nat)
    (hs : stream < streamCount (witnessParameters mode asynchronous wide))
    (hb : bin < lanesPerStream (witnessParameters mode asynchronous wide)) :
    let network := witnessNetwork mode asynchronous wide
    ∃ word,
      (directTrace network env input
        (event + FftDirectFamily.finalPathLatency network.direct env.direct bin)).data
        stream bin = some word ∧
      FftDirectFamily.finalFrameOrigin network.direct env.direct
        (directInput network env input (realTrace network env input)) bin
        (event + FftDirectFamily.finalPathLatency network.direct env.direct bin) = some event ∧
      directFieldSample network.direct.source stream (finalButterflyBus network.direct env.direct
        (directInput network env input (realTrace network env input))
        (event + FftDirectFamily.finalPathLatency network.direct env.direct bin) bin) =
          some (directBusValue word) :=
  wrapper_direct_numeric_delivery _ env input (witness_network_total mode asynchronous wide)
    (witness_direct_output_fits mode asynchronous wide) stream bin event hs hb

def constantInputs (word : Nat) (enabled : Bool := true) : Nat → Input :=
  fun _ => { data := fun _ _ => word, sync := true, enable := enabled }

theorem constant_inputs_service (word : Nat) : InputService (constantInputs word) :=
  ⟨0, fun _ _ => rfl⟩

/-- The real reordering child's input-side service premise is satisfiable in
every exhibited arithmetic, latency and enable class using actual parent
enables transported through the resolved core. -/
theorem witness_real_input_service (mode : WitnessMode) (asynchronous wide : Bool)
    (env : Environment (witnessNetwork mode asynchronous wide)) :
    BiRealUnscr4x.Progress.InputService (witnessNetwork mode asynchronous wide).real
      (realInput (witnessNetwork mode asynchronous wide) env
        (coreTrace (witnessNetwork mode asynchronous wide) env (constantInputs 1))) :=
  real_service_from_parent_input _ env (constantInputs 1) (constant_inputs_service 1)

def varyingInputs : Nat → Input := fun time =>
  { data := fun stream lane => 1 + time + 2 * stream + lane
    sync := time == 2, shift := time, enable := time % 3 != 0 }

theorem fixed_pair_order_distinguishes_swapped_inputs :
    (realPair (witnessParameters .fixed true false) 1 2).bits = 10 ∧
    (realPair (witnessParameters .fixed true false) 2 1).bits = 17 := by decide

theorem input_pipeline_aligns_shift :
    (coreInput { witnessParameters .dynamic true false with inputLatency := 2 }
      varyingInputs 3).shift = 1 ∧
    (coreInput { witnessParameters .dynamic true false with inputLatency := 2 }
      varyingInputs 3).pol1 = 19 ∧
    (coreInput { witnessParameters .dynamic true false with inputLatency := 2 }
      varyingInputs 3).enable = true := by decide +kernel

theorem output_unscrambler_modes_are_distinct (mode : WitnessMode) (asynchronous : Bool) :
    effectiveUnscramble (witnessParameters mode asynchronous false) = false ∧
    effectiveUnscramble (witnessParameters mode asynchronous true) = true := by
  constructor <;> rfl

theorem source_minimum_parallel_layout :
    groupCount (witnessParameters .fixed false false) = 1 ∧
    inputLaneCount (witnessParameters .fixed false false) = 4 ∧
    outputLaneCount (witnessParameters .fixed false false) = 2 := by decide

theorem growing_and_capped_widths_are_distinct :
    biplexWidth (witnessParameters .grow false true) = 6 ∧
    finalWidth (witnessParameters .grow false true) = 8 ∧
    biplexWidth (witnessParameters .capped false true) = 3 ∧
    finalWidth (witnessParameters .capped false true) = 3 := by decide

/-- Both geometries grow in the biplex and last direct butterfly. -/
theorem growing_direct_widths (asynchronous : Bool) :
    let narrow := directParameters (witnessParameters .grow asynchronous false)
    let wide := directParameters (witnessParameters .grow asynchronous true)
    narrow.inputBitWidth = 5 ∧ directOutputWidth narrow = 12 ∧ butterflyComplexWidth narrow = 12 ∧
    wide.inputBitWidth = 6 ∧ directOutputWidth wide = 16 ∧ butterflyComplexWidth wide = 16 := by
  cases asynchronous <;> decide

theorem wide_growth_field_fits :
    let d := directParameters { witnessParameters .grow false true with maxBits := 40 }
    directOutputWidth d = 16 ∧ butterflyComplexWidth d = 16 ∧ DirectOutputFits d := by decide

theorem wide_bypass_observes_retained_direct_lanes (mode : WitnessMode) (asynchronous : Bool)
    (env : Environment (wideBypassNetwork mode asynchronous)) (input : Nat → Input) (time : Nat) :
    (execute (wideBypassNetwork mode asynchronous) env input time).data =
      retainedData (wideBypassNetwork mode asynchronous).source
        (directTrace (wideBypassNetwork mode asynchronous) env input time) ∧
    (execute (wideBypassNetwork mode asynchronous) env input time).sync =
      (directTrace (wideBypassNetwork mode asynchronous) env input time).sync := by
  constructor <;> rfl

/-- The positive-dimension gate rejects negative exponents before the lane product. -/
theorem binary64_lane_underflow_boundary :
    let p := { initializerDefaults with nInputs := -1076 }
    ¬ Binary64ExactLaneArithmetic p ∧
      buildRequest (activeContext p) p = .failed .invalidParallelExponent :=
  ⟨fun h => (show ¬ (-1074 : Int) ≤ -1076 by decide) h.1, rfl⟩

theorem binary64_lane_overflow_boundaries :
    (¬ Binary64ExactLaneArithmetic { initializerDefaults with nInputs := 1024 }) ∧
    (¬ Binary64ExactLaneArithmetic { initializerDefaults with nInputs := 1023, nStreams := 2 }) := by
  constructor
  · intro h
    exact (show ¬ (1024 : Int) ≤ 1023 by decide) h.2.1
  · intro h
    rcases h.2.2.2.1 with zero | high
    · exact (show (2 : Int) ≠ 0 by decide) zero
    · have hlt : 2 < 2 ^ (Nat.log2 2 + 1) := Nat.lt_log2_self
      have hpos : 1 ≤ Nat.log2 2 := by
        by_contra h0
        have hz : Nat.log2 2 = 0 := by omega
        rw [hz] at hlt
        exact (show ¬ (2 : Nat) < 2 ^ (0 + 1) by decide) hlt
      change ((Nat.log2 2 : Nat) : Int) + 1023 ≤ 1023 at high
      omega

theorem floating_width_precedes_legacy_subtraction :
    let p := { initializerDefaults with fftSize := 5, floating := true, binPtIn := -1, inputBitWidth := 9007199254740996 }
    effectiveBinaryPoint p = 0 ∧ effectiveInputWidth p = 32 := by decide

theorem negative_fft_rejected_first :
    let p := { initializerDefaults with fftSize := -1, nInputs := 1 }
    buildRequest (activeContext p) p = .failed .invalidFFTSize := rfl

theorem mask_precedes_same_state_error :
    buildRequest { sameStateError := true, sameState := true, correctMask := false }
      initializerDefaults = .failed .wrongMask := rfl

theorem final_child_guard_witnesses :
    let bad := { witnessParameters .fixed false true with fftSize := 4 }
    let wide := witnessParameters .fixed false true
    let narrow := witnessParameters .fixed false false
    buildRequest (activeContext bad) bad = .failed .unsupportedUnscrambler ∧
      (unscramblerParameters bad).fftSize = 3 ∧ (unscramblerParameters bad).logLanes = 1 ∧
      (diagnoseChildren wide true).output = some (.ok (witnessUnscrambler .fixed false).config) ∧
      (diagnoseChildren narrow true).output = none :=
  ⟨rfl, rfl, rfl, diagnosed_output_is_resolved _ (witnessUnscrambler .fixed false) rfl, rfl⟩

theorem invalid_geometry_precedes_cached_state :
    let c : InitializationContext := { sameState := true }
    let p := witnessParameters .fixed false false
    buildRequest c { p with nInputs := -1 } = .failed .invalidParallelExponent ∧
    buildRequest c { p with nInputs := 0, nStreams := 4 } = .failed .invalidParallelExponent ∧
    buildRequest c { p with nInputs := 2, fftSize := 2 } = .failed .biplexTooSmall ∧
    buildRequest c { p with nStreams := 0 } = .failed .invalidStreams ∧
    buildRequest c { p with nStreams := 1 } = .failed .laneMultiplicity ∧
    buildRequest c { p with fftSize := 4, nInputs := 2 } = .failed .unsupportedUnscrambler :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem invalid_custom_float_rejected :
    let p := { witnessParameters .customFloat false false with fracWidth := 0 }
    buildRequest (activeContext p) p = .failed .invalidFloatWidth := rfl

theorem short_hardcoded_schedule_is_not_padded :
    buildRequest (activeContext { witnessParameters .fixed false false with shiftSchedule := [] })
      { witnessParameters .fixed false false with shiftSchedule := [] } =
        .failed .hardcodedScheduleIndex := by rfl

theorem near_one_rejected :
    let original : Rat := 1 + 1 / 4503599627370496
    coreMultiplierCode original = -1 ∧ coreMultiplierCode 1 = 1 ∧
    coreShiftCode original = 0 ∧ coreShiftCode 1 = 1 := by decide +kernel

theorem floating_growth_ignored :
    let p := { witnessParameters .singleFloat false false with bitgrowth := true, maxBits := 0 }
    ReadyForChildren p ∧ biplexWidth p = 32 ∧ finalWidth p = 32 := by decide

def oversizedFloatParameters : Parameters :=
  { witnessParameters .singleFloat false false with bitgrowth := true, maxBits := 40 }

theorem floating_growth_bus_agrees :
    ReadyForChildren oversizedFloatParameters ∧
    (realParameters oversizedFloatParameters).nBits = 32 ∧
    BiRealUnscr4x.effectiveWidth (realParameters oversizedFloatParameters) = 32 ∧
    (realOutputDivision oversizedFloatParameters).width = 64 := by decide

theorem capped_single_float_entry_agrees :
    let p := { witnessParameters .singleFloat false true with bitgrowth := true, maxBits := 16 }
    (realOutputDivision p).width = 64 ∧
    2 * (BiRealUnscr4x.effectiveWidth (realParameters p)).toNat = 64 ∧
    FftDirectFamily.entryComponentWordWidth (directParameters p) = 64 ∧
    (realOutputDivision p).width = FftDirectFamily.entryComponentWordWidth (directParameters p) := by
  decide

def cappedSingleParameters (twoStreams : Bool) : Parameters :=
  { witnessParameters .singleFloat false true with nStreams := if twoStreams then 2 else 1, bitgrowth := true, maxBits := 16 }

private theorem capped_direct_child_present (twoStreams : Bool) (stage group : Nat)
    (hs : stage < 2) (hg : group < 2 ^ stage) :
    (FftDirectFamily.resolvedChild? (FftDirectFamily.stageParameters
      (directParameters (cappedSingleParameters twoStreams)) stage group)).isSome = true := by
  have stages : stage = 0 ∨ stage = 1 := by omega
  rcases stages with h | h <;> subst stage
  · have g : group = 0 := by simpa using hg
    subst group
    cases twoStreams <;> decide +kernel
  · have bound : group < 2 := hg
    have groups : group = 0 ∨ group = 1 := by omega
    rcases groups with g | g <;> subst group <;> cases twoStreams <;> decide +kernel

private def cappedDirect (twoStreams : Bool) : FftDirectFamily.Network :=
  let cell := fun stage group => FftDirectFamily.resolvedChild?
    (FftDirectFamily.stageParameters (directParameters (cappedSingleParameters twoStreams)) stage group)
  { source := directParameters (cappedSingleParameters twoStreams)
    sourceReady := by unfold FftDirectFamily.ReadyForChildren; cases twoStreams <;> decide
    aliasFree := FftDirectFamily.all_ports_injective _
    child := fun stage group =>
      if h : stage < 2 ∧ group < 2 ^ stage then
        (cell stage group).get (capped_direct_child_present twoStreams stage group h.1 h.2)
      else (cell 0 0).get (capped_direct_child_present twoStreams 0 0 (by decide) (by decide))
    childReady := by
      intro stage group hs hg
      have active : stage < 2 ∧ group < 2 ^ stage := ⟨hs, hg⟩
      simp only [dite_eq_left active]
      exact FftDirectFamily.resolved_child_get _ _ }

def cappedSingleNetwork (twoStreams : Bool) : Network :=
  { source := cappedSingleParameters twoStreams
    sourceReady := by cases twoStreams <;> decide
    core := (Blocks.BiplexCoreFamily.resolvedWitnessConfig
      (coreParameters (cappedSingleParameters twoStreams))).get (by cases twoStreams <;> decide +kernel)
    coreSource := Blocks.BiplexCoreFamily.resolve_source _ _
      (Blocks.BiplexCoreFamily.resolvedWitnessConfig_get_is_resolved _ _)
    real := BiRealUnscr4x.configurationOf (realParameters (cappedSingleParameters twoStreams))
      (by cases twoStreams <;> decide +kernel)
    realSource := by cases twoStreams <;> rfl
    direct := cappedDirect twoStreams
    directSource := rfl
    outputStage := .reordered (by rfl)
      { config := (resolvedUnscrambler? (cappedSingleParameters twoStreams)).get
          (by cases twoStreams <;> decide +kernel)
        synchronousEnable := true
        ready := resolved_unscrambler_get _ _ } }

theorem capped_single_float_real_output_fits (twoStreams : Bool) :
    RealOutputFits (cappedSingleNetwork twoStreams) :=
  real_output_fits_of_total_width _ (by cases twoStreams <;> decide +kernel)
    (by cases twoStreams <;> decide)

theorem capped_single_float_final_pack_agrees :
    let n := cappedSingleNetwork true
    n.source.nStreams = 2 ∧ effectiveUnscramble n.source = true ∧
      DirectOutputFits n.direct.source ∧ directOutputWidth n.direct.source = 64 ∧
      finalSlotWidth n.source = 64 ∧ FinalOutputFits n ∧
      FftUnscrambler.packMSB (directOutputWidth n.direct.source) [1, 2] = 2 ^ 64 + 2 ∧
      FftUnscrambler.packMSB (finalSlotWidth n.source) [1, 2] = 2 ^ 64 + 2 :=
  ⟨rfl, rfl, by decide, by decide, by decide, fun _ => by decide,
    by decide +kernel, by decide +kernel⟩

def singleBramParameters : Parameters :=
  { witnessParameters .singleFloat true true with delaysBitLimit := 8 }

theorem wide_single_bram_one_cycle_live :
    realBramDelays singleBramParameters = true ∧
    BiRealUnscr4x.compile (realParameters singleBramParameters) =
      .live (BiRealUnscr4x.configurationOf (realParameters singleBramParameters) (by decide +kernel)) :=
  ⟨rfl, rfl⟩

theorem floating_binary_point_normalized :
    let p := { witnessParameters .singleFloat false false with inputBitWidth := 0, binPtIn := -1 }
    effectiveBinaryPoint p = 0 ∧ (coreParameters p).binPtIn = 0 ∧
    (directParameters p).binPtIn = 0 := by decide

theorem overflow_shared_and_reduced :
    regroup { initializerDefaults with nInputs := 1, nStreams := 4 } 2 = 12 ∧
    regroup { initializerDefaults with nInputs := 3, nStreams := 2 } 4 = 2 ∧
    regroup { initializerDefaults with nInputs := 3, nStreams := 2 } 9 = 3 ∧
    regroup { initializerDefaults with nInputs := 2, nStreams := 2 } 2 = 2 := by decide +kernel

/-- A nonconstant sync marker and nonzero real inputs produce the packed
root sample (8,16), with no startup or absent-wire completion in its ancestry. -/
def serviceInputs : Nat → Input := fun time =>
  { data := fun stream lane => if lane = 0 then stream + 1 else 0
    sync := time == 0, shift := 0, enable := true }

def serviceNetwork : Network := witnessNetwork .grow true false
def serviceCoreInput := coreInput serviceNetwork.source serviceInputs

def serviceFirstStage : Blocks.BiplexCoreFamily.StageConfig :=
  serviceNetwork.core.stages[0]'(by decide +kernel)

def serviceSecondStage : Blocks.BiplexCoreFamily.StageConfig :=
  serviceNetwork.core.stages[1]'(by decide +kernel)

theorem service_core_stage_list :
    serviceNetwork.core.stages = [serviceFirstStage, serviceSecondStage] := by rfl

def serviceFirstPolicy : Blocks.BiplexCoreFamily.StagePolicy :=
  { Blocks.FftStageNFamily.conventionalPolicy serviceFirstStage with
    overflowInputWidth := serviceNetwork.core.source.nInputs.toNat }

def serviceSecondPolicy : Blocks.BiplexCoreFamily.StagePolicy :=
  { Blocks.FftStageNFamily.conventionalPolicy serviceSecondStage with
    overflowInputWidth := Blocks.BiplexCoreFamily.overflowWidthAfter
      serviceNetwork.core.source.nInputs.toNat serviceFirstStage }

def serviceFirstCoefficients : Blocks.BiplexCoreFamily.StageCoefficients serviceFirstStage :=
  Blocks.FftStageNFamily.zeroCoefficients serviceFirstStage.butterfly.twiddle

def serviceSecondCoefficients : Blocks.BiplexCoreFamily.StageCoefficients serviceSecondStage :=
  Blocks.FftStageNFamily.zeroCoefficients serviceSecondStage.butterfly.twiddle

def serviceRootTrace : Blocks.BiplexCoreFamily.Trace :=
  Blocks.BiplexCoreFamily.seedTrace serviceNetwork.core.source serviceCoreInput

def serviceFirstInput : Nat → Blocks.FftStageNFamily.Input :=
  Blocks.BiplexCoreFamily.connect serviceNetwork.core.source.async
    (fun time => (serviceCoreInput time).shift) serviceRootTrace.values

def serviceFirstTrace : Blocks.BiplexCoreFamily.Trace :=
  Blocks.BiplexCoreFamily.executeStage serviceFirstStage serviceFirstPolicy
    serviceFirstCoefficients serviceNetwork.core.source.async
    (fun time => (serviceCoreInput time).shift) serviceRootTrace

def serviceSecondInput : Nat → Blocks.FftStageNFamily.Input :=
  Blocks.BiplexCoreFamily.connect serviceNetwork.core.source.async
    (fun time => (serviceCoreInput time).shift) serviceFirstTrace.values

theorem service_first_control_routes :
    Blocks.BiplexCoreFamily.FrontAService serviceFirstStage serviceFirstPolicy
      serviceFirstInput ⟨0, false⟩ 3 ∧
    Blocks.BiplexCoreFamily.FrontBService serviceFirstStage serviceFirstPolicy
      serviceFirstInput ⟨0, true⟩ 3 := by
  constructor
  · refine ⟨1, ⟨0, ?_, ?_, ?_⟩, ?_⟩
    · rfl
    · decide +kernel
    · rfl
    · change Blocks.FftStageNFamily.QueueService
        (Blocks.FftStageNFamily.backEnableSpec serviceFirstStage serviceFirstInput) 2 1 3
      unfold Blocks.FftStageNFamily.QueueService
      decide +kernel
  · refine ⟨3, ?_, ⟨2, ?_, ?_, ?_⟩⟩
    · rfl
    · rfl
    · decide +kernel
    · change Blocks.FftStageNFamily.QueueService
        (Blocks.FftStageNFamily.frontEnableSpec serviceFirstStage serviceFirstInput) 2 0 2
      unfold Blocks.FftStageNFamily.QueueService
      decide +kernel

theorem service_second_control_routes :
    Blocks.BiplexCoreFamily.FrontAService serviceSecondStage serviceSecondPolicy
      serviceSecondInput ⟨5, false⟩ 7 ∧
    Blocks.BiplexCoreFamily.FrontBService serviceSecondStage serviceSecondPolicy
      serviceSecondInput ⟨5, true⟩ 7 := by
  constructor
  · refine ⟨6, ⟨5, ?_, ?_, ?_⟩, ?_⟩
    · rfl
    · decide +kernel
    · rfl
    · change Blocks.FftStageNFamily.QueueService
        (Blocks.FftStageNFamily.backEnableSpec serviceSecondStage serviceSecondInput) 1 6 7
      unfold Blocks.FftStageNFamily.QueueService
      decide +kernel
  · refine ⟨7, ?_, ⟨6, ?_, ?_, ?_⟩⟩
    · rfl
    · rfl
    · decide +kernel
    · change Blocks.FftStageNFamily.QueueService
        (Blocks.FftStageNFamily.frontEnableSpec serviceSecondStage serviceSecondInput) 1 5 6
      unfold Blocks.FftStageNFamily.QueueService
      decide +kernel

theorem service_first_arithmetic_legal :
    Blocks.BiplexCoreFamily.ArithmeticAdmissible serviceFirstStage.butterfly ∧
    Blocks.BiplexCoreFamily.TwiddleAdmissible serviceFirstStage.butterfly.twiddle :=
  Blocks.BiplexCoreFamily.stageAdmissibleCheck_sound serviceFirstStage (by decide +kernel)

theorem service_second_arithmetic_legal :
    Blocks.BiplexCoreFamily.ArithmeticAdmissible serviceSecondStage.butterfly ∧
    Blocks.BiplexCoreFamily.TwiddleAdmissible serviceSecondStage.butterfly.twiddle :=
  Blocks.BiplexCoreFamily.stageAdmissibleCheck_sound serviceSecondStage (by decide +kernel)

theorem service_first_input_tree (second : Bool) :
    Blocks.BiplexCoreFamily.ControlServiceTree serviceNetwork.core.source serviceCoreInput
      (.cons serviceFirstPolicy serviceFirstCoefficients .nil) 5 second := by
  exact Blocks.BiplexCoreFamily.ControlServiceTree.step .nil serviceFirstStage
    serviceFirstPolicy serviceFirstCoefficients 3 ⟨0, false⟩ ⟨0, true⟩ second
    service_first_arithmetic_legal.1 service_first_arithmetic_legal.2
    service_first_control_routes.1 service_first_control_routes.2
    (.root 0 false (Or.inr rfl)) (.root 0 true (Or.inr rfl))

/-- Concrete service of both recursive stages, stated entirely through the
input enables, phases and queue admissions of the accepted core. -/
theorem useful_input_service (second : Bool) :
    Blocks.BiplexCoreFamily.ControlServiceTree serviceNetwork.core.source serviceCoreInput
      (Blocks.BiplexCoreFamily.normalizeEnvironment serviceNetwork.core.source.nInputs.toNat
        (witnessEnvironment serviceNetwork).core) 14 second := by
  change Blocks.BiplexCoreFamily.ControlServiceTree serviceNetwork.core.source serviceCoreInput
    (Blocks.BiplexCoreFamily.appendEnvironment
      (.cons serviceFirstPolicy serviceFirstCoefficients .nil)
      (.cons serviceSecondPolicy serviceSecondCoefficients .nil)) 14 second
  exact Blocks.BiplexCoreFamily.ControlServiceTree.step
    (.cons serviceFirstPolicy serviceFirstCoefficients .nil) serviceSecondStage
    serviceSecondPolicy serviceSecondCoefficients 7 ⟨5, false⟩ ⟨5, true⟩ second
    service_second_arithmetic_legal.1 service_second_arithmetic_legal.2
    service_second_control_routes.1 service_second_control_routes.2
    (service_first_input_tree false) (service_first_input_tree true)

theorem useful_nonzero_root_admitted :
    (serviceCoreInput 0).pol1 = 8 ∧ (serviceCoreInput 0).pol2 = 16 ∧
    0 < (serviceCoreInput 0).pol1 ∧ 0 < (serviceCoreInput 0).pol2 ∧
    Blocks.BiplexCoreFamily.RootAdmission serviceNetwork.core.source serviceCoreInput 0 := by
  exact ⟨rfl, rfl, by decide, by decide, Or.inr rfl⟩

/-- An actual parent input history services both private core buses; every leaf
of the produced arithmetic tree is an admitted original real-input pair. -/
theorem useful_admitted_core_production (second : Bool) :
    (Blocks.BiplexCoreFamily.selectedWord
      ((coreTrace serviceNetwork (witnessEnvironment serviceNetwork) serviceInputs).values 14)
      second).isSome = true ∧
    Blocks.BiplexCoreFamily.AdmittedRooted serviceNetwork.core.source serviceCoreInput
      ((coreTrace serviceNetwork (witnessEnvironment serviceNetwork) serviceInputs).lineage
        14 second) :=
  Blocks.BiplexCoreFamily.public_admitted_rooted_production serviceNetwork.core
    (witnessEnvironment serviceNetwork).core serviceCoreInput 14 second (useful_input_service second)

theorem useful_original_scalar_production (second : Bool) :
    (Blocks.BiplexCoreFamily.selectedWord
      ((coreTrace serviceNetwork (witnessEnvironment serviceNetwork) serviceInputs).values 14)
      second).isSome = true ∧
    OriginalRooted serviceNetwork.source serviceInputs 0
      ((coreTrace serviceNetwork (witnessEnvironment serviceNetwork) serviceInputs).lineage
        14 second) :=
  core_service_original_production serviceNetwork (witnessEnvironment serviceNetwork)
    serviceInputs 14 0 (by decide) second (Or.inl rfl) (useful_input_service second)

/-- Eight real lanes require two private four-lane groups. Both pipeline
locations are nonzero and the mapped direct tail has three stages. -/
def multiGroupParameters (asynchronous : Bool) : Parameters :=
  { witnessParameters .fixed asynchronous true with
    fftSize := 6, nInputs := 3, shiftSchedule := List.replicate 6 0,
    inputLatency := 1, biplexDirectLatency := 2 }

theorem multi_group_parent_ready (asynchronous : Bool) :
    ReadyForChildren (multiGroupParameters asynchronous) := by
  cases asynchronous <;> decide

def multiGroupCore (asynchronous : Bool) : Blocks.BiplexCoreFamily.Config :=
  (Blocks.BiplexCoreFamily.resolvedWitnessConfig (coreParameters (multiGroupParameters asynchronous))).get
    (by cases asynchronous <;> decide +kernel)

theorem multi_group_core_resolved (asynchronous : Bool) :
    Blocks.BiplexCoreFamily.resolve (coreParameters (multiGroupParameters asynchronous)) =
      .ready (multiGroupCore asynchronous) :=
  Blocks.BiplexCoreFamily.resolvedWitnessConfig_get_is_resolved _ _

def multiGroupReal (asynchronous : Bool) : BiRealUnscr4x.Config :=
  BiRealUnscr4x.configurationOf (realParameters (multiGroupParameters asynchronous))
    (by cases asynchronous <;> decide +kernel)

theorem multi_group_direct_child_present (asynchronous : Bool) (stage group : Nat)
    (hs : stage < 3) (hg : group < 2 ^ stage) :
    (FftDirectFamily.resolvedChild? (FftDirectFamily.stageParameters
      (directParameters (multiGroupParameters asynchronous)) stage group)).isSome = true := by
  have stageCases : stage = 0 ∨ stage = 1 ∨ stage = 2 := by omega
  rcases stageCases with stageCase | stageCase | stageCase
  · subst stage
    have groupCase : group = 0 := by simpa using hg
    subst group
    cases asynchronous <;> decide +kernel
  · subst stage
    have groupCases : group = 0 ∨ group = 1 := by
      have bound : group < 2 := hg
      omega
    rcases groupCases with groupCase | groupCase <;> subst group <;>
      cases asynchronous <;> decide +kernel
  · subst stage
    have groupCases : group = 0 ∨ group = 1 ∨ group = 2 ∨ group = 3 := by
      have bound : group < 4 := hg
      omega
    rcases groupCases with groupCase | groupCase | groupCase | groupCase <;>
      subst group <;> cases asynchronous <;> decide +kernel

def multiGroupDirectChild (asynchronous : Bool) (stage group : Nat) :
    ButterflyDirectFamily.Config :=
  if active : stage < 3 ∧ group < 2 ^ stage then
    (FftDirectFamily.resolvedChild? (FftDirectFamily.stageParameters
      (directParameters (multiGroupParameters asynchronous)) stage group)).get
      (multi_group_direct_child_present asynchronous stage group active.1 active.2)
  else
    (FftDirectFamily.resolvedChild? (FftDirectFamily.stageParameters
      (directParameters (multiGroupParameters asynchronous)) 0 0)).get
      (multi_group_direct_child_present asynchronous 0 0 (by decide) (by decide))

def multiGroupDirect (asynchronous : Bool) : FftDirectFamily.Network :=
  { source := directParameters (multiGroupParameters asynchronous)
    sourceReady := by
      unfold FftDirectFamily.ReadyForChildren
      cases asynchronous <;> decide
    aliasFree := FftDirectFamily.all_ports_injective _
    child := multiGroupDirectChild asynchronous
    childReady := by
      intro stage group hs hg
      have active : stage < 3 ∧ group < 2 ^ stage := ⟨hs, hg⟩
      simp only [multiGroupDirectChild, dite_eq_left active]
      exact FftDirectFamily.resolved_child_get _ _ }

def multiGroupUnscrambler (asynchronous : Bool) :
    OutputUnscrambler (multiGroupParameters asynchronous) :=
  { config := (resolvedUnscrambler? (multiGroupParameters asynchronous)).get
      (by cases asynchronous <;> decide +kernel)
    synchronousEnable := true
    ready := resolved_unscrambler_get _ _ }

def multiGroupNetwork (asynchronous : Bool) : Network :=
  { source := multiGroupParameters asynchronous
    sourceReady := multi_group_parent_ready asynchronous
    core := multiGroupCore asynchronous
    coreSource := Blocks.BiplexCoreFamily.resolve_source _ _
      (multi_group_core_resolved asynchronous)
    real := multiGroupReal asynchronous
    realSource := by cases asynchronous <;> rfl
    direct := multiGroupDirect asynchronous
    directSource := rfl
    outputStage := .reordered (by rfl) (multiGroupUnscrambler asynchronous) }

theorem multi_group_core_admissible (asynchronous : Bool) :
    Blocks.BiplexCoreFamily.EndpointAdmissible (multiGroupNetwork asynchronous).core.stages :=
  Blocks.BiplexCoreFamily.checkedConfig_endpoint_admissible _
    (by cases asynchronous <;> decide +kernel)

theorem multi_group_final_output_fits (asynchronous : Bool) :
    FinalOutputFits (multiGroupNetwork asynchronous) := by
  unfold FinalOutputFits
  cases asynchronous <;> decide

theorem multi_group_direct_output_fits (asynchronous : Bool) :
    DirectOutputFits (multiGroupNetwork asynchronous).direct.source := by cases asynchronous <;> decide

theorem multi_group_direct_total (asynchronous : Bool) :
    FftDirectFamily.TotalNetwork (multiGroupNetwork asynchronous).direct := by
  cases asynchronous <;> decide +kernel

theorem multi_group_direct_delivers_every_bin (asynchronous : Bool)
    (env : Environment (multiGroupNetwork asynchronous)) (input : Nat → Input)
    (bin event : Nat) (hb : bin < 8) :
    ∃ word,
      (directTrace (multiGroupNetwork asynchronous) env input
        (event + FftDirectFamily.finalPathLatency
          (multiGroupNetwork asynchronous).direct env.direct bin)).data 0 bin = some word ∧
      FftDirectFamily.finalFrameOrigin (multiGroupNetwork asynchronous).direct env.direct
        (directInput (multiGroupNetwork asynchronous) env input
          (realTrace (multiGroupNetwork asynchronous) env input)) bin
        (event + FftDirectFamily.finalPathLatency
          (multiGroupNetwork asynchronous).direct env.direct bin) = some event := by
  obtain ⟨word, present, frame, _⟩ := wrapper_direct_numeric_delivery (multiGroupNetwork asynchronous)
    env input (multi_group_direct_total asynchronous) (multi_group_direct_output_fits asynchronous)
    0 bin event (by change 0 < 1; decide) hb
  exact ⟨word, present, frame⟩

def multiGroupInputs : Nat → Input := fun time =>
  { data := fun _ lane => (time + lane) % 8
    sync := time == 0, enable := true, shift := time + 1 }

/-- Group zero is the high packed word and group one the low word. The four
branches retain global-lane order 0,1 / 2,3 / 4,5 / 6,7 after the input clock. -/
theorem multi_group_exact_packing (asynchronous : Bool) :
    groupCount (multiGroupParameters asynchronous) = 2 ∧
    (pairAt (multiGroupParameters asynchronous) multiGroupInputs 1 0 false).bits = 1 ∧
    (pairAt (multiGroupParameters asynchronous) multiGroupInputs 1 1 false).bits = 37 ∧
    (pairAt (multiGroupParameters asynchronous) multiGroupInputs 1 0 true).bits = 19 ∧
    (pairAt (multiGroupParameters asynchronous) multiGroupInputs 1 1 true).bits = 55 ∧
    (coreInput (multiGroupParameters asynchronous) multiGroupInputs 1).pol1 = 101 ∧
    (coreInput (multiGroupParameters asynchronous) multiGroupInputs 1).pol2 = 1271 ∧
    (coreInput (multiGroupParameters asynchronous) multiGroupInputs 1).shift = 1 := by
  cases asynchronous <;> decide +kernel

theorem multi_group_has_eight_inputs_four_outputs (asynchronous : Bool) :
    inputLaneCount (multiGroupParameters asynchronous) = 8 ∧
    outputLaneCount (multiGroupParameters asynchronous) = 4 ∧
    inputCycles (multiGroupParameters asynchronous) = 1 ∧
    interstageCycles (multiGroupParameters asynchronous) = 2 := by
  cases asynchronous <;> decide

theorem rounding_and_saturation_reach_exact_children :
    (coreParameters (witnessParameters .roundedHalf false false)).quantization =
      "Round  (unbiased: +/- Inf)" ∧
    (directParameters (witnessParameters .roundedHalf false false)).quantization =
      "Round  (unbiased: +/- Inf)" ∧
    (coreParameters (witnessParameters .saturated false false)).overflow = "Saturate" ∧
    (directParameters (witnessParameters .saturated false false)).overflow = "Saturate" := by decide

/-! Sustained input-side core service, rather than a single selected output. -/

private theorem always_queue_service (depth event time : Nat) (positive : 0 < depth)
    (clock : time = event + depth) :
    Blocks.FftStageNFamily.QueueService (fun _ => true) depth event time := by
  subst time
  refine ⟨positive, ?_⟩
  have lookup := Blocks.FftStageNFamily.always_enabled_admission_lookup
    (event + depth) (depth - 1) (by omega)
  have index : event + depth - 1 - (depth - 1) = event := by omega
  simpa only [index] using lookup

def queueSourceOrigin (depth sample : Nat) (second : Bool) : Blocks.FftStageNFamily.Origin :=
  ⟨sample - if second then depth else 0, second⟩

private theorem synchronous_input_port_service (stage : Blocks.BiplexCoreFamily.StageConfig)
    (input : Nat → Blocks.FftStageNFamily.Input) (sample : Nat) (second : Bool)
    (asynchronous : stage.source.async = false)
    (distributed : Blocks.FftStageNFamily.effectiveBram stage.source = false)
    (fan : stage.fan = 0) (bram : stage.bram = 0) (positive : 0 < stage.depth)
    (filled : stage.depth ≤ sample) :
    Blocks.BiplexCoreFamily.InputPortService stage input
      (queueSourceOrigin stage.depth sample second) sample := by
  cases second
  · simp [Blocks.BiplexCoreFamily.InputPortService, queueSourceOrigin, fan, bram]
  · simp only [Blocks.BiplexCoreFamily.InputPortService, queueSourceOrigin,
      ↓reduceIte, Blocks.BiplexCoreFamily.FirstBufferService,
      distributed, Bool.false_eq_true, Blocks.FftStageNFamily.frontEnableSpec,
      asynchronous, fan, Nat.add_zero]
    exact always_queue_service stage.depth (sample - stage.depth) sample positive (by omega)

/-- For every sufficiently late clock, both source mux/buffer routes have
input-side service to earlier clocks beyond any requested cutoff. The choice
of source input is made from the actual selector, with no phase assumption. -/
theorem synchronous_front_service (stage : Blocks.BiplexCoreFamily.StageConfig)
    (policy : Blocks.BiplexCoreFamily.StagePolicy) (input : Nat → Blocks.FftStageNFamily.Input)
    (cutoff time : Nat) (asynchronous : stage.source.async = false)
    (distributed : Blocks.FftStageNFamily.effectiveBram stage.source = false)
    (fan : stage.fan = 0) (bram : stage.bram = 0) (positive : 0 < stage.depth)
    (filled : cutoff + 2 * stage.depth + stage.mux ≤ time) :
    ∃ a b : Blocks.FftStageNFamily.Origin,
      cutoff ≤ a.clock ∧ cutoff ≤ b.clock ∧
      Blocks.BiplexCoreFamily.FrontAService stage policy input a time ∧
      Blocks.BiplexCoreFamily.FrontBService stage policy input b time := by
  let sampleA := time - stage.depth - stage.mux
  let sampleB := time - stage.mux
  let chooseA := Blocks.FftStageNFamily.selectedUpper policy
    (Blocks.FftStageNFamily.phaseSpec stage input sampleA)
  let chooseB := !(Blocks.FftStageNFamily.selectedUpper policy
    (Blocks.FftStageNFamily.phaseSpec stage input sampleB))
  have aFilled : cutoff + stage.depth ≤ sampleA := by dsimp only [sampleA]; omega
  have bFilled : cutoff + stage.depth ≤ sampleB := by dsimp only [sampleB]; omega
  refine ⟨queueSourceOrigin stage.depth sampleA chooseA,
    queueSourceOrigin stage.depth sampleB chooseB, ?_, ?_, ?_, ?_⟩
  · cases choice : chooseA <;> simp [queueSourceOrigin, choice] <;> omega
  · cases choice : chooseB <;> simp [queueSourceOrigin, choice] <;> omega
  · refine ⟨sampleA + stage.mux, ⟨sampleA, rfl, rfl, ?_⟩, ?_⟩
    · exact synchronous_input_port_service stage input sampleA chooseA asynchronous
        distributed fan bram positive (by omega)
    · simp only [Blocks.BiplexCoreFamily.SecondBufferService, distributed,
        Bool.false_eq_true, ↓reduceIte, Blocks.FftStageNFamily.backEnableSpec,
        asynchronous, fan, Nat.add_zero]
      exact always_queue_service stage.depth (sampleA + stage.mux) time positive
        (by dsimp only [sampleA]; omega)
  · refine ⟨time, by simp [fan, bram], ⟨sampleB, ?_, ?_, ?_⟩⟩
    · dsimp only [sampleB]
      omega
    · simp [queueSourceOrigin, chooseB]
    · exact synchronous_input_port_service stage input sampleB chooseB asynchronous
        distributed fan bram positive (by omega)

/-- Appending one source stage preserves cofinal service. The only numerical
premises are finite configuration legality checks, not output correctness. -/
theorem append_synchronous_core_service
    (p : Blocks.BiplexCoreFamily.Parameters) (input : Nat → Blocks.BiplexCoreFamily.Input)
    {prior : List Blocks.BiplexCoreFamily.StageConfig}
    (before : Blocks.BiplexCoreFamily.Environment prior) (cutoff : Nat)
    (previous : ∀ time, cutoff ≤ time → ∀ second,
      Blocks.BiplexCoreFamily.ControlServiceTree p input before time second)
    (stage : Blocks.BiplexCoreFamily.StageConfig) (policy : Blocks.BiplexCoreFamily.StagePolicy)
    (coefficients : Blocks.BiplexCoreFamily.StageCoefficients stage)
    (asynchronous : stage.source.async = false)
    (distributed : Blocks.FftStageNFamily.effectiveBram stage.source = false)
    (fan : stage.fan = 0) (bram : stage.bram = 0) (positive : 0 < stage.depth)
    (arithmetic : Blocks.BiplexCoreFamily.ArithmeticAdmissible stage.butterfly)
    (twiddle : Blocks.BiplexCoreFamily.TwiddleAdmissible stage.butterfly.twiddle)
    (time : Nat)
    (filled : cutoff + 2 * stage.depth + stage.mux +
      Blocks.FftStageNFamily.arithmeticLatency stage coefficients ≤ time) (second : Bool) :
    Blocks.BiplexCoreFamily.ControlServiceTree p input
      (Blocks.BiplexCoreFamily.appendEnvironment before (.cons policy coefficients .nil))
      time second := by
  let event := time - Blocks.FftStageNFamily.arithmeticLatency stage coefficients
  have eventBound : cutoff + 2 * stage.depth + stage.mux ≤ event := by
    dsimp only [event]
    omega
  obtain ⟨a, b, afterA, afterB, routeA, routeB⟩ := synchronous_front_service stage policy
    (Blocks.BiplexCoreFamily.connect p.async (fun t => (input t).shift)
      (Blocks.BiplexCoreFamily.cascade before p.async (fun t => (input t).shift)
        (Blocks.BiplexCoreFamily.seedTrace p input)).values)
    cutoff event asynchronous distributed fan bram positive eventBound
  have serviced := Blocks.BiplexCoreFamily.ControlServiceTree.step before stage policy coefficients
    event a b second arithmetic twiddle routeA routeB
    (previous a.clock afterA a.secondInput) (previous b.clock afterB b.secondInput)
  have delivery : event + Blocks.FftStageNFamily.arithmeticLatency stage coefficients = time := by
    dsimp only [event]
    omega
  simpa only [delivery] using serviced

def sustainedNetwork : Network := witnessNetwork .grow false false

def quietInputs : Nat → Input := fun _ =>
  { data := fun stream lane => if lane = 0 then stream + 1 else 0
    sync := false, shift := 0, enable := true }

def sustainedFirstStage : Blocks.BiplexCoreFamily.StageConfig :=
  sustainedNetwork.core.stages[0]'(by decide +kernel)

def sustainedSecondStage : Blocks.BiplexCoreFamily.StageConfig :=
  sustainedNetwork.core.stages[1]'(by decide +kernel)

def sustainedFirstPolicy : Blocks.BiplexCoreFamily.StagePolicy :=
  { Blocks.FftStageNFamily.conventionalPolicy sustainedFirstStage with
    overflowInputWidth := sustainedNetwork.core.source.nInputs.toNat }

def sustainedSecondPolicy : Blocks.BiplexCoreFamily.StagePolicy :=
  { Blocks.FftStageNFamily.conventionalPolicy sustainedSecondStage with
    overflowInputWidth := Blocks.BiplexCoreFamily.overflowWidthAfter
      sustainedNetwork.core.source.nInputs.toNat sustainedFirstStage }

def sustainedFirstCoefficients : Blocks.BiplexCoreFamily.StageCoefficients sustainedFirstStage :=
  Blocks.FftStageNFamily.zeroCoefficients sustainedFirstStage.butterfly.twiddle

def sustainedSecondCoefficients : Blocks.BiplexCoreFamily.StageCoefficients sustainedSecondStage :=
  Blocks.FftStageNFamily.zeroCoefficients sustainedSecondStage.butterfly.twiddle

def sustainedFirstFill : Nat := 0 + 2 * sustainedFirstStage.depth + sustainedFirstStage.mux +
  Blocks.FftStageNFamily.arithmeticLatency sustainedFirstStage sustainedFirstCoefficients

def sustainedFill : Nat := sustainedFirstFill +
  2 * sustainedSecondStage.depth + sustainedSecondStage.mux +
  Blocks.FftStageNFamily.arithmeticLatency sustainedSecondStage sustainedSecondCoefficients

theorem sustained_first_service (time : Nat) (filled : sustainedFirstFill ≤ time) (second : Bool) :
    Blocks.BiplexCoreFamily.ControlServiceTree sustainedNetwork.core.source
      (coreInput sustainedNetwork.source quietInputs)
      (.cons sustainedFirstPolicy sustainedFirstCoefficients .nil) time second := by
  have legal := Blocks.BiplexCoreFamily.stageAdmissibleCheck_sound sustainedFirstStage
    (by decide +kernel)
  exact append_synchronous_core_service sustainedNetwork.core.source
    (coreInput sustainedNetwork.source quietInputs) .nil 0
    (fun clock _ side => .root clock side (Or.inl rfl)) sustainedFirstStage sustainedFirstPolicy
    sustainedFirstCoefficients rfl rfl rfl rfl (by decide) legal.1 legal.2 time filled second

/-- A concrete original-input history services both source stages at EVERY
clock beyond startup. This proves the cofinal premise used by the full real
ancestry theorem is satisfiable, rather than assuming it from an output. -/
theorem sustained_core_input_service :
    CoreInputService sustainedNetwork (witnessEnvironment sustainedNetwork) quietInputs sustainedFill := by
  intro time filled second
  change Blocks.BiplexCoreFamily.ControlServiceTree sustainedNetwork.core.source
    (coreInput sustainedNetwork.source quietInputs)
    (Blocks.BiplexCoreFamily.appendEnvironment
      (.cons sustainedFirstPolicy sustainedFirstCoefficients .nil)
      (.cons sustainedSecondPolicy sustainedSecondCoefficients .nil)) time second
  have legal := Blocks.BiplexCoreFamily.stageAdmissibleCheck_sound sustainedSecondStage
    (by decide +kernel)
  exact append_synchronous_core_service sustainedNetwork.core.source
    (coreInput sustainedNetwork.source quietInputs)
    (.cons sustainedFirstPolicy sustainedFirstCoefficients .nil) sustainedFirstFill
    sustained_first_service sustainedSecondStage sustainedSecondPolicy sustainedSecondCoefficients
    rfl rfl rfl rfl (by decide) legal.1 legal.2 time filled second

theorem quiet_input_service : InputService quietInputs := ⟨0, fun _ _ => rfl⟩

theorem sustained_original_scalar_production (time : Nat) (filled : sustainedFill ≤ time)
    (second : Bool) :
    (Blocks.BiplexCoreFamily.selectedWord
      ((coreTrace sustainedNetwork (witnessEnvironment sustainedNetwork) quietInputs).values time)
      second).isSome = true ∧
    OriginalRooted sustainedNetwork.source quietInputs 0
      ((coreTrace sustainedNetwork (witnessEnvironment sustainedNetwork) quietInputs).lineage
        time second) :=
  core_service_original_production sustainedNetwork (witnessEnvironment sustainedNetwork)
    quietInputs time 0 (by decide) second (Or.inr rfl) (sustained_core_input_service time filled second)

theorem sustained_real_original_ancestry :
    ∃ fill, ∀ time, fill ≤ time → ∀ lane : BiRealUnscr4x.Stream,
      ∃ event : BiRealUnscr4x.Identity.PublicEvents,
        privateRealIdentity sustainedNetwork (witnessEnvironment sustainedNetwork)
          quietInputs lane time = some event ∧
        OriginalRooted sustainedNetwork.source quietInputs 0
          (contributingCoreLineages sustainedNetwork (witnessEnvironment sustainedNetwork)
            quietInputs event).1 ∧
        OriginalRooted sustainedNetwork.source quietInputs 0
          (contributingCoreLineages sustainedNetwork (witnessEnvironment sustainedNetwork)
            quietInputs event).2 ∧
        (((realTrace sustainedNetwork (witnessEnvironment sustainedNetwork) quietInputs).outputs
          time).data lane).value = BiRealUnscr4x.Identity.publicValue sustainedNetwork.real
          (realInput sustainedNetwork (witnessEnvironment sustainedNetwork)
            (coreTrace sustainedNetwork (witnessEnvironment sustainedNetwork) quietInputs)) event :=
  real_original_productive_ancestry sustainedNetwork (witnessEnvironment sustainedNetwork)
    quietInputs quiet_input_service (Or.inr rfl) sustainedFill sustained_core_input_service 0 (by decide)

/-! A genuinely order-two final reorder, distinct from general production mode. -/

def orderTwoParameters : Parameters :=
  { multiGroupParameters false with fftSize := 7, shiftSchedule := List.replicate 7 0 }

def orderTwoCore : Blocks.BiplexCoreFamily.Config :=
  (Blocks.BiplexCoreFamily.resolvedWitnessConfig (coreParameters orderTwoParameters)).get
    (by decide +kernel)

def orderTwoReal : BiRealUnscr4x.Config :=
  BiRealUnscr4x.configurationOf (realParameters orderTwoParameters) (by decide +kernel)

theorem order_two_direct_child_present (stage group : Nat)
    (hs : stage < 3) (hg : group < 2 ^ stage) :
    (FftDirectFamily.resolvedChild? (FftDirectFamily.stageParameters
      (directParameters orderTwoParameters) stage group)).isSome = true := by
  have stageCases : stage = 0 ∨ stage = 1 ∨ stage = 2 := by omega
  rcases stageCases with stageCase | stageCase | stageCase
  · subst stage
    have groupCase : group = 0 := by simpa using hg
    subst group
    decide +kernel
  · subst stage
    have groupCases : group = 0 ∨ group = 1 := by
      have bound : group < 2 := hg
      omega
    rcases groupCases with groupCase | groupCase <;> subst group <;> decide +kernel
  · subst stage
    have groupCases : group = 0 ∨ group = 1 ∨ group = 2 ∨ group = 3 := by
      have bound : group < 4 := hg
      omega
    rcases groupCases with groupCase | groupCase | groupCase | groupCase <;>
      subst group <;> decide +kernel

def orderTwoDirectChild (stage group : Nat) : ButterflyDirectFamily.Config :=
  if active : stage < 3 ∧ group < 2 ^ stage then
    (FftDirectFamily.resolvedChild? (FftDirectFamily.stageParameters
      (directParameters orderTwoParameters) stage group)).get
      (order_two_direct_child_present stage group active.1 active.2)
  else
    (FftDirectFamily.resolvedChild? (FftDirectFamily.stageParameters
      (directParameters orderTwoParameters) 0 0)).get
      (order_two_direct_child_present 0 0 (by decide) (by decide))

def orderTwoDirect : FftDirectFamily.Network :=
  { source := directParameters orderTwoParameters
    sourceReady := by unfold FftDirectFamily.ReadyForChildren; decide
    aliasFree := FftDirectFamily.all_ports_injective _
    child := orderTwoDirectChild
    childReady := by
      intro stage group hs hg
      have active : stage < 3 ∧ group < 2 ^ stage := ⟨hs, hg⟩
      simp only [orderTwoDirectChild, dite_eq_left active]
      exact FftDirectFamily.resolved_child_get _ _ }

def orderTwoUnscrambler : OutputUnscrambler orderTwoParameters :=
  { config := (resolvedUnscrambler? orderTwoParameters).get (by decide +kernel)
    synchronousEnable := true
    ready := resolved_unscrambler_get _ _ }

def orderTwoNetwork : Network :=
  { source := orderTwoParameters
    sourceReady := by decide
    core := orderTwoCore
    coreSource := Blocks.BiplexCoreFamily.resolve_source _ _
      (Blocks.BiplexCoreFamily.resolvedWitnessConfig_get_is_resolved _ _)
    real := orderTwoReal
    realSource := rfl
    direct := orderTwoDirect
    directSource := rfl
    outputStage := .reordered (by rfl) orderTwoUnscrambler }

theorem order_two_mode_is_resolved : orderTwoUnscrambler.config.reorder.mode = .inplaceTwo :=
  by decide +kernel

theorem order_two_final_output_fits :
    FinalOutputFits orderTwoNetwork := by
  unfold FinalOutputFits
  decide

theorem order_two_direct_output_fits :
    DirectOutputFits orderTwoNetwork.direct.source := by decide

theorem order_two_direct_total : FftDirectFamily.TotalNetwork orderTwoNetwork.direct := by
  decide +kernel

theorem witness_quiet_completions (network : Network) :
    QuietCompletions network (witnessEnvironment network) :=
  ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩

/-- Every retained direct-bin event has a real public sorted-output delivery.
All service premises are discharged from the original quiet input history,
the explicit synchronous Constant, and actual child configuration checks. -/
theorem order_two_every_retained_event_delivered (event lane : Nat) (bound : lane < 4) :
    ∃ time outputLane word,
      outputLane < outputsPerStream orderTwoNetwork.source ∧
      (directTrace orderTwoNetwork (witnessEnvironment orderTwoNetwork) quietInputs
        (event + interstageCycles orderTwoNetwork.source +
          FftDirectFamily.finalPathLatency orderTwoNetwork.direct
            (witnessEnvironment orderTwoNetwork).direct lane)).data 0 lane = some word ∧
      FftDirectFamily.finalFrameOrigin orderTwoNetwork.direct
        (witnessEnvironment orderTwoNetwork).direct
        (directInput orderTwoNetwork (witnessEnvironment orderTwoNetwork) quietInputs
          (realTrace orderTwoNetwork (witnessEnvironment orderTwoNetwork) quietInputs)) lane
        (event + interstageCycles orderTwoNetwork.source +
          FftDirectFamily.finalPathLatency orderTwoNetwork.direct
            (witnessEnvironment orderTwoNetwork).direct lane) =
              some (event + interstageCycles orderTwoNetwork.source) ∧
      FftUnscrambler.originalEvent orderTwoUnscrambler.config
        (outputUnscramblerInput orderTwoNetwork (witnessEnvironment orderTwoNetwork)
          (directTrace orderTwoNetwork (witnessEnvironment orderTwoNetwork) quietInputs))
        (witnessEnvironment orderTwoNetwork).outputInitial time 0 outputLane =
          some ⟨event + interstageCycles orderTwoNetwork.source +
            FftDirectFamily.finalPathLatency orderTwoNetwork.direct (witnessEnvironment orderTwoNetwork).direct lane +
            interstageCycles orderTwoNetwork.source, 0, lane⟩ ∧
      (execute orderTwoNetwork (witnessEnvironment orderTwoNetwork) quietInputs time).data[outputLane]? =
        some (some ⟨FftUnscrambler.complexWidth orderTwoUnscrambler.config,
          word.bits % 2 ^ FftUnscrambler.complexWidth orderTwoUnscrambler.config⟩) := by
  have directBound : lane < FftDirectFamily.laneCount orderTwoNetwork.direct.source := by
    change lane < 8
    omega
  simpa only [Nat.zero_mul, Nat.zero_add] using
    synchronous_reordered_numeric_delivery orderTwoNetwork (witnessEnvironment orderTwoNetwork)
      quietInputs (witness_quiet_completions orderTwoNetwork) (fun _ => rfl) rfl
      order_two_direct_total order_two_direct_output_fits order_two_final_output_fits
      rfl orderTwoUnscrambler rfl order_two_mode_is_resolved rfl
      event 0 lane (by decide) bound directBound

def identityParameters : Parameters :=
  { multiGroupParameters false with
    fftSize := 7, nInputs := 4, shiftSchedule := List.replicate 7 0 }

def identityCore : Blocks.BiplexCoreFamily.Config :=
  (Blocks.BiplexCoreFamily.resolvedWitnessConfig (coreParameters identityParameters)).get
    (by decide +kernel)

def identityReal : BiRealUnscr4x.Config :=
  BiRealUnscr4x.configurationOf (realParameters identityParameters) (by decide +kernel)

theorem identity_direct_child_present (stage group : Nat)
    (hs : stage < 4) (hg : group < 2 ^ stage) :
    (FftDirectFamily.resolvedChild? (FftDirectFamily.stageParameters
      (directParameters identityParameters) stage group)).isSome = true := by
  have stageCases : stage = 0 ∨ stage = 1 ∨ stage = 2 ∨ stage = 3 := by omega
  rcases stageCases with stageCase | stageCase | stageCase | stageCase
  · subst stage
    have groupCase : group = 0 := by simpa using hg
    subst group
    decide +kernel
  · subst stage
    have groupCases : group = 0 ∨ group = 1 := by
      have bound : group < 2 := hg
      omega
    rcases groupCases with groupCase | groupCase <;> subst group <;> decide +kernel
  · subst stage
    have groupCases : group = 0 ∨ group = 1 ∨ group = 2 ∨ group = 3 := by
      have bound : group < 4 := hg
      omega
    rcases groupCases with groupCase | groupCase | groupCase | groupCase <;>
      subst group <;> decide +kernel
  · subst stage
    have groupCases : group = 0 ∨ group = 1 ∨ group = 2 ∨ group = 3 ∨
        group = 4 ∨ group = 5 ∨ group = 6 ∨ group = 7 := by
      have bound : group < 8 := hg
      omega
    rcases groupCases with groupCase | groupCase | groupCase | groupCase |
      groupCase | groupCase | groupCase | groupCase <;> subst group <;> decide +kernel

def identityDirectChild (stage group : Nat) : ButterflyDirectFamily.Config :=
  if active : stage < 4 ∧ group < 2 ^ stage then
    (FftDirectFamily.resolvedChild? (FftDirectFamily.stageParameters
      (directParameters identityParameters) stage group)).get
      (identity_direct_child_present stage group active.1 active.2)
  else
    (FftDirectFamily.resolvedChild? (FftDirectFamily.stageParameters
      (directParameters identityParameters) 0 0)).get
      (identity_direct_child_present 0 0 (by decide) (by decide))

def identityDirect : FftDirectFamily.Network :=
  { source := directParameters identityParameters
    sourceReady := by unfold FftDirectFamily.ReadyForChildren; decide
    aliasFree := FftDirectFamily.all_ports_injective _
    child := identityDirectChild
    childReady := by
      intro stage group hs hg
      have active : stage < 4 ∧ group < 2 ^ stage := ⟨hs, hg⟩
      simp only [identityDirectChild, dite_eq_left active]
      exact FftDirectFamily.resolved_child_get _ _ }

def identityUnscrambler : OutputUnscrambler identityParameters :=
  { config := (resolvedUnscrambler? identityParameters).get (by decide +kernel)
    synchronousEnable := true
    ready := resolved_unscrambler_get _ _ }

def identityNetwork : Network :=
  { source := identityParameters
    sourceReady := by decide
    core := identityCore
    coreSource := Blocks.BiplexCoreFamily.resolve_source _ _
      (Blocks.BiplexCoreFamily.resolvedWitnessConfig_get_is_resolved _ _)
    real := identityReal
    realSource := rfl
    direct := identityDirect
    directSource := rfl
    outputStage := .reordered (by rfl) identityUnscrambler }

theorem identity_mode_is_resolved : identityUnscrambler.config.reorder.mode = .identity :=
  by decide +kernel

theorem identity_final_output_fits :
    FinalOutputFits identityNetwork := by
  unfold FinalOutputFits
  decide

theorem identity_direct_output_fits :
    DirectOutputFits identityNetwork.direct.source := by decide

theorem identity_direct_total : FftDirectFamily.TotalNetwork identityNetwork.direct := by
  decide +kernel

/-- This third final-child class delivers all retained events under arbitrary
original synchronization, using the source-resolved identity map and Constant. -/
theorem identity_every_retained_event_delivered (input : Nat → Input)
    (event lane : Nat) (bound : lane < 8) :
    ∃ time outputLane word,
      outputLane < outputsPerStream identityNetwork.source ∧
      (directTrace identityNetwork (witnessEnvironment identityNetwork) input
        (event + interstageCycles identityNetwork.source +
          FftDirectFamily.finalPathLatency identityNetwork.direct
            (witnessEnvironment identityNetwork).direct lane)).data 0 lane = some word ∧
      FftDirectFamily.finalFrameOrigin identityNetwork.direct
        (witnessEnvironment identityNetwork).direct
        (directInput identityNetwork (witnessEnvironment identityNetwork) input
          (realTrace identityNetwork (witnessEnvironment identityNetwork) input)) lane
        (event + interstageCycles identityNetwork.source +
          FftDirectFamily.finalPathLatency identityNetwork.direct
            (witnessEnvironment identityNetwork).direct lane) =
              some (event + interstageCycles identityNetwork.source) ∧
      FftUnscrambler.originalEvent identityUnscrambler.config
        (outputUnscramblerInput identityNetwork (witnessEnvironment identityNetwork)
          (directTrace identityNetwork (witnessEnvironment identityNetwork) input))
        (witnessEnvironment identityNetwork).outputInitial time 0 outputLane =
          some ⟨event + interstageCycles identityNetwork.source +
            FftDirectFamily.finalPathLatency identityNetwork.direct (witnessEnvironment identityNetwork).direct lane +
            interstageCycles identityNetwork.source, 0, lane⟩ ∧
      (execute identityNetwork (witnessEnvironment identityNetwork) input time).data[outputLane]? =
        some (some ⟨FftUnscrambler.complexWidth identityUnscrambler.config,
          word.bits % 2 ^ FftUnscrambler.complexWidth identityUnscrambler.config⟩) := by
  have directBound : lane < FftDirectFamily.laneCount identityNetwork.direct.source := by
    change lane < 16
    omega
  simpa only [Nat.zero_mul, Nat.zero_add] using
    synchronous_identity_numeric_delivery identityNetwork (witnessEnvironment identityNetwork)
      input rfl identity_direct_total identity_direct_output_fits identity_final_output_fits
      rfl identityUnscrambler rfl identity_mode_is_resolved rfl
      event 0 lane (by decide) bound directBound

/-- All exhibited arithmetic classes have actual asynchronous sorted numerical
production under an explicit always-enabled original input history. Sync is
continuously asserted here, so arbitrary-reset service is exercised directly.
Every delivered word comes from a present direct result, with completion unused. -/
theorem witness_asynchronous_sorted_numerical_production (mode : WitnessMode) (cutoff : Nat) :
    let network := witnessNetwork mode true true
    let env := witnessEnvironment network
    let input := constantInputs 1
    let child := witnessUnscrambler mode true
    ∃ fill, ∀ time, fill ≤ time → ∀ stream lane,
      stream < streamCount network.source → lane < outputsPerStream network.source →
      ∃ (event : FftUnscrambler.InputEvent) (word : PackedWord),
        cutoff ≤ event.clock - interstageCycles network.source ∧
        event.stream = stream ∧ event.lane < outputsPerStream network.source ∧
        FftUnscrambler.originalEvent child.config
          (outputUnscramblerInput network env (directTrace network env input)) env.outputInitial
          time stream lane = some event ∧
        (directTrace network env input (event.clock - interstageCycles network.source)).data
          event.stream event.lane = some word ∧
        (execute network env input time).data[stream * outputsPerStream network.source + lane]? =
          some (some ⟨FftUnscrambler.complexWidth child.config,
            word.bits % 2 ^ FftUnscrambler.complexWidth child.config⟩) ∧
        (execute network env input time).valid = some (some true) := by
  exact asynchronous_reordered_numeric_production (witnessNetwork mode true true)
    (witnessEnvironment (witnessNetwork mode true true)) (constantInputs 1) rfl
    (constant_inputs_service 1) (witness_network_total mode true true)
    (witness_direct_output_fits mode true true) (witness_final_output_fits mode true true) rfl
    (witnessUnscrambler mode true) rfl cutoff

/-- The eight-real-input, two-group witness also services the entire sorted
public interface with both nonzero wrapper pipeline depths and changing shift. -/
theorem multi_group_asynchronous_sorted_numerical_production (cutoff : Nat) :
    let network := multiGroupNetwork true
    let env := witnessEnvironment network
    let input := multiGroupInputs
    let child := multiGroupUnscrambler true
    ∃ fill, ∀ time, fill ≤ time → ∀ stream lane,
      stream < streamCount network.source → lane < outputsPerStream network.source →
      ∃ (event : FftUnscrambler.InputEvent) (word : PackedWord),
        cutoff ≤ event.clock - interstageCycles network.source ∧
        event.stream = stream ∧ event.lane < outputsPerStream network.source ∧
        FftUnscrambler.originalEvent child.config
          (outputUnscramblerInput network env (directTrace network env input)) env.outputInitial
          time stream lane = some event ∧
        (directTrace network env input (event.clock - interstageCycles network.source)).data
          event.stream event.lane = some word ∧
        (execute network env input time).data[stream * outputsPerStream network.source + lane]? =
          some (some ⟨FftUnscrambler.complexWidth child.config,
            word.bits % 2 ^ FftUnscrambler.complexWidth child.config⟩) ∧
        (execute network env input time).valid = some (some true) := by
  exact asynchronous_reordered_numeric_production (multiGroupNetwork true)
    (witnessEnvironment (multiGroupNetwork true)) multiGroupInputs rfl
    ⟨0, fun _ _ => rfl⟩ (multi_group_direct_total true) (multi_group_direct_output_fits true) (multi_group_final_output_fits true) rfl
    (multiGroupUnscrambler true) rfl cutoff

theorem bram_memory_paths_are_selected (asynchronous : Bool) :
    realBramMap (witnessParameters .bram asynchronous false) = true ∧
    realBramDelays (witnessParameters .bram asynchronous false) = false ∧
    realBramMap (witnessParameters .bram asynchronous true) = true ∧
    realBramDelays (witnessParameters .bram asynchronous true) = true ∧
    (realParameters (witnessParameters .bram asynchronous true)).bramLatency = 2 := by
  cases asynchronous <;> decide

/-- Every productive base fixture uses exactly the real child's actual bus
width and the receiving direct port width. -/
theorem witness_real_output_fits (mode : WitnessMode) (asynchronous wide : Bool) :
    RealOutputFits (witnessNetwork mode asynchronous wide) :=
  real_output_fits_of_total_width _
    (by cases mode <;> cases asynchronous <;> cases wide <;> decide +kernel)
    (by cases mode <;> cases asynchronous <;> cases wide <;> decide)

theorem wide_bypass_real_output_fits (mode : WitnessMode) (asynchronous : Bool) :
    RealOutputFits (wideBypassNetwork mode asynchronous) :=
  witness_real_output_fits mode asynchronous true

theorem multi_group_real_output_fits (asynchronous : Bool) :
    RealOutputFits (multiGroupNetwork asynchronous) :=
  real_output_fits_of_total_width _ (by cases asynchronous <;> decide +kernel)
    (by cases asynchronous <;> decide)

theorem order_two_real_output_fits : RealOutputFits orderTwoNetwork :=
  real_output_fits_of_total_width _ (by decide +kernel) (by decide)

theorem identity_real_output_fits : RealOutputFits identityNetwork :=
  real_output_fits_of_total_width _ (by decide +kernel) (by decide)

/-- Actual real-child words, not absent-wire completions, enter every direct
input at the source interstage clock in every exhibited configuration class. -/
theorem witness_real_to_direct_numerical_delivery (mode : WitnessMode) (asynchronous wide : Bool)
    (env : Environment (witnessNetwork mode asynchronous wide)) (input : Nat → Input)
    (time stream lane : Nat)
    (streamBound : stream < streamCount (witnessParameters mode asynchronous wide))
    (laneBound : lane < lanesPerStream (witnessParameters mode asynchronous wide)) :
    let network := witnessNetwork mode asynchronous wide
    ∃ word,
      expandedRealWord network (realTrace network env input) time
        (stream * lanesPerStream network.source + lane) = some word ∧
      (directInput network env input (realTrace network env input)
        (time + interstageCycles network.source)).data stream lane = word.bits ∧
      word.ty = (realOutputDivision network.source).ty ∧
      word.ty.w = FftDirectFamily.entryComponentWordWidth network.direct.source ∧
      word.bits < 2 ^ word.ty.w :=
  real_to_direct_numerical_delivery _ env input (witness_real_output_fits mode asynchronous wide)
    time stream lane streamBound laneBound

end Casper.FftWidebandReal
