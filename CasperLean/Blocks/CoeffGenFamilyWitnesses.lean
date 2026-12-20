import CasperLean.Blocks.CoeffGenFamilyContract

/-! Productive source configurations, positive bug-fix witnesses, MATLAB value /
`strcmp` / `get_var` / cache v3 / `reuse_block` contracts, and generated-graph
topology & short-circuit callback witnesses at
`xzackli/mlib_devel@6989d899ee09873333fdad1b6c182869bcfa027f`.
Every decision below is evaluated by the Lean kernel. -/

namespace Casper.CoeffGenFamily

inductive ResolutionKind where
  | empty | adapter | source | cosinBoundary | oscillatorBoundary
  | constant | lookup | oscillator
  deriving DecidableEq, Repr

def resolutionKind : Resolution → ResolutionKind
  | .empty => .empty
  | .adapterError _ => .adapter
  | .sourceError _ => .source
  | .childCosin _ => .cosinBoundary
  | .childOsc _ => .oscillatorBoundary
  | .ready (.constant _) => .constant
  | .ready (.lookup _) => .lookup
  | .ready (.oscillator _) => .oscillator

def sourceErrorOf : Resolution → Option SourceError
  | .sourceError e => some e
  | _ => none

def adapterErrorOf : Resolution → Option AdapterError
  | .adapterError e => some e
  | _ => none

def oscillatorErrorOf : Resolution → Option Casper.FeedbackOsc.SourceError
  | .childOsc (.sourceError e) => some e
  | _ => none

def asConstant : Resolution → Option StaticConfig
  | .ready (.constant c) => some c
  | _ => none

def asLookup : Resolution → Option LookupConfig
  | .ready (.lookup c) => some c
  | _ => none

def asOscillator : Resolution → Option OscConfig
  | .ready (.oscillator c) => some c
  | _ => none

def isExplicitLookup : LookupConfig → Bool
  | c => match c.mode with
    | .explicit .. => true
    | .cosin .. => false

theorem lookup_kind_is_productive (p : Parameters)
    (h : resolutionKind (resolve p) = .lookup) :
    ∃ c, resolve p = .ready (.lookup c) := by
  cases hr : resolve p with
  | empty => simp [hr, resolutionKind] at h
  | adapterError e => simp [hr, resolutionKind] at h
  | sourceError e => simp [hr, resolutionKind] at h
  | childCosin r => simp [hr, resolutionKind] at h
  | childOsc r => simp [hr, resolutionKind] at h
  | ready c =>
    cases c with
    | constant c => simp [hr, resolutionKind] at h
    | lookup c => exact ⟨c, rfl⟩
    | oscillator c => simp [hr, resolutionKind] at h

theorem oscillator_kind_is_productive (p : Parameters)
    (h : resolutionKind (resolve p) = .oscillator) :
    ∃ c, resolve p = .ready (.oscillator c) := by
  cases hr : resolve p with
  | empty => simp [hr, resolutionKind] at h
  | adapterError e => simp [hr, resolutionKind] at h
  | sourceError e => simp [hr, resolutionKind] at h
  | childCosin r => simp [hr, resolutionKind] at h
  | childOsc r => simp [hr, resolutionKind] at h
  | ready c =>
    cases c with
    | constant c => simp [hr, resolutionKind] at h
    | lookup c => simp [hr, resolutionKind] at h
    | oscillator c => exact ⟨c, rfl⟩

def orderedLookupWitness : Parameters :=
  { fftSize := 4, coeffs := [0, 1, 2, 3] }

def reverseLookupWitness : Parameters :=
  { fftSize := 4, coeffs := [0, 4, 2, 6] }

def pairLookupWitness : Parameters :=
  { fftSize := 4, coeffs := [0, 2] }

theorem ordered_lookup_ready :
    resolutionKind (resolve orderedLookupWitness) = .lookup := by decide +kernel

theorem reversed_small_sequence_falls_back :
    (analyze reverseLookupWitness).bitReversed = true ∧
    checkOscillatorFeasibility reverseLookupWitness 2 = .fallbackToLookup ∧
    resolutionKind (resolve reverseLookupWitness) = .lookup := by decide +kernel

/-- Pair (`vlen = 2`) uses `draw_explicit_lookup` directly without order checks. -/
theorem pair_uses_explicit_table :
    resolutionKind (resolve pairLookupWitness) = .lookup ∧
    ((asLookup (resolve pairLookupWitness)).map isExplicitLookup) = some true := by
  decide +kernel

theorem lookup_all_public_interfaces (async misc : Bool) :
    resolutionKind (resolve { orderedLookupWitness with async := async, misc := misc }) =
      .lookup := by
  cases async <;> cases misc <;> decide +kernel

theorem lookup_all_formats (format : Casper.Blocks.CosinFamily.Format) :
    resolutionKind (resolve
      { orderedLookupWitness with
        floating := format != .fixed,
        floatSelection := if format = .custom then 2 else 1,
        expWidth := 5, fracWidth := 11 }) = .lookup := by
  cases format <;> decide +kernel

def eightCoefficients : List Int := [0, 1, 2, 3, 4, 5, 6, 7]

def reversedRange (bits : Nat) : List Int :=
  (List.range (2 ^ bits)).map fun i => (reverseBits bits i : Int)

theorem full_half_quarter_lookup_modes :
    (analyze { fftSize := 4, coeffs := eightCoefficients }).multipleBits = some 1 ∧
    resolutionKind (resolve { fftSize := 4, coeffs := eightCoefficients }) = .lookup ∧
    (analyze { fftSize := 5, coeffs := [0, 2, 4, 6, 8, 10, 12, 14] }).multipleBits = some 2 ∧
    resolutionKind (resolve { fftSize := 5, coeffs := [0, 2, 4, 6, 8, 10, 12, 14] }) = .lookup ∧
    (analyze { fftSize := 6, coeffs := [0, 4, 8, 12, 16, 20, 24, 28] }).multipleBits = some 3 ∧
    resolutionKind (resolve { fftSize := 6, coeffs := [0, 4, 8, 12, 16, 20, 24, 28] }) = .lookup := by
  decide +kernel

theorem sharing_off_packs :
    let p := { orderedLookupWitness with coeffSharing := false }
    let s := storagePlan p (analyze p) 2 1
    s.packed = true ∧ s.useBram = false ∧
      resolutionKind (resolve p) = .lookup := by decide +kernel

theorem bram_repacking_witness :
    let p : Parameters := { fftSize := 5, coeffs := eightCoefficients, coeffsBitLimit := 7 }
    let s := storagePlan p (analyze p) 3 1
    s.useBram = true ∧ s.canPack = true ∧ s.packed = true ∧
      resolutionKind (resolve p) = .lookup := by decide +kernel

theorem bram_shared_wide_witness :
    let p : Parameters :=
      { fftSize := 5, coeffs := eightCoefficients, coeffsBitLimit := 7, coeffBitWidth := 24 }
    let s := storagePlan p (analyze p) 3 1
    s.useBram = true ∧ s.canPack = false ∧ s.packed = false ∧
      resolutionKind (resolve p) = .lookup := by decide +kernel

/-- CASPER-331 positive witness: sharing halves `coeffs_volume` AND immediately
updates `n_brams`, so small tables without decimation see the halved count. -/
theorem shared_bram_count_exact :
    let p : Parameters := { fftSize := 4, coeffs := [0, 1, 2, 3] }
    let s := storagePlan p (analyze p) 2 1
    s.initialVolume = 144 ∧ s.sharedVolume = 72 ∧
    s.sharedNBrams = s.sharedVolume / 18432 ∧
    s.decimatedNBrams = s.sharedVolume / 18432 := by
  decide +kernel

theorem zero_bram_latency_forces_distributed_witness :
    let p : Parameters :=
      { fftSize := 5, coeffs := eightCoefficients, coeffsBitLimit := 7, bramLatency := 0 }
    let s := storagePlan p (analyze p) 3 1
    s.useBram = false ∧ resolutionKind (resolve p) = .lookup := by
  decide +kernel

def quarterPlanAnalysis : Analysis :=
  { vlen := 128, inOrder := true, bitReversed := false, phaseIndices := List.replicate 128 0,
    firstCoeff := 0, phaseOffset := 0, phaseStep := 1,
    phaseFraction := 0, phaseMultiple := 0, multipleBits := some 1 }

theorem decimation_then_expansion_witness :
    let p : Parameters := { coeffs := List.replicate 128 0 }
    let s := storagePlan p quarterPlanAnalysis 7 1
    s.initialStore = 2 ∧ s.store = 1 ∧
      s.decimatedVolume < s.expandedVolume := by decide +kernel

/-- CASPER-007 & wide explicit-table witness: fixed unshared table > 32 bits
switches to `draw_explicit_lookup` (`wideSplit = true` above 53 bits), while
width > 64 is rejected as `.sourceError .wideExplicitRomAbove64`. -/
theorem wide_explicit_lookup_witness :
    let p54 : Parameters :=
      { fftSize := 4, coeffs := [0, 1, 2, 3], coeffSharing := false, coeffBitWidth := 54 }
    let p65 : Parameters :=
      { fftSize := 4, coeffs := [0, 1, 2, 3], coeffSharing := false, coeffBitWidth := 65 }
    resolutionKind (resolve p54) = .lookup ∧
    ((asLookup (resolve p54)).map isExplicitLookup) = some true ∧
    sourceErrorOf (resolve p65) = some .wideExplicitRomAbove64 := by
  decide +kernel

/-- CASPER-052 & CASPER-053 positive witnesses: floating singletons emit
`.single`/`.custom`, wide fixed singletons (`54..64`) use `draw_wide_constant`
32-bit split, and `width > 64` is rejected. -/
theorem static_format_and_wide_witnesses :
    let pSingle : Parameters := { fftSize := 4, coeffs := [1], floating := true }
    let pCustom : Parameters :=
      { fftSize := 4, coeffs := [1], floating := true, floatSelection := 2, expWidth := 5, fracWidth := 11 }
    let pWide : Parameters := { fftSize := 4, coeffs := [0], coeffBitWidth := 60 }
    let pTooWide : Parameters := { fftSize := 4, coeffs := [0], coeffBitWidth := 65 }
    ((asConstant (resolve pSingle)).map fun c => (c.format, c.width, c.wideSplit)) =
      some (.single, 32, false) ∧
    ((asConstant (resolve pCustom)).map fun c => (c.format, c.width, c.wideSplit)) =
      some (.custom, 16, false) ∧
    ((asConstant (resolve pWide)).map fun c => (c.format, c.width, c.wideSplit)) =
      some (.fixed, 60, true) ∧
    sourceErrorOf (resolve pTooWide) = some .wideStaticConstantAbove64 ∧
    staticClampedRequestedValue
      ((asConstant (resolve { fftSize := 4, coeffs := [0], coeffBitWidth := 4 })).get (by decide +kernel)) 1 =
      7 / 8 := by
  decide +kernel

/-- Fixed singleton numerics `([rail, scaled, requested, clamp 1, clamp s], rounded)`
at coefficient width `w` for the exact-value witnesses below. -/
def staticNumericProbe (w : Nat) (s : Rat) : Option (List Rat × Int) :=
  (asConstant (resolve { fftSize := 4, coeffs := [0], coeffBitWidth := (w : Int) })).map
    fun c => ([staticPositiveRail c.width, staticScaled c s, staticRequestedValue c s,
      staticClampedRequestedValue c 1, staticClampedRequestedValue c s],
      staticRoundedInteger c s)

/-- CASPER-052 \& CASPER-053 bit-exact numerical pins for fixed singleton
constants. Each entry is `some ([rail, scaled, requested, clamp 1, clamp sample], rounded)`
with literal expected values: the positive rail is `1 - 2^(1-w)` (`7/8` at
`w = 4`, `(2^17 - 1)/2^17` at `w = 18`, ...) and the rounding grid is
`2^(w-1)`. The samples are chosen so that the old grid `2^(w-2)` (or a changed rail
or rail exponent) gives different literal values, hence mutating any of them
breaks this theorem. -/
theorem static_rail_and_grid_numeric_witnesses :
    staticNumericProbe 2 (5 / 16) = some ([1 / 2, 5 / 8, 1 / 2, 1 / 2, 1 / 2], 1) ∧
    staticNumericProbe 2 (1 / 6) = some ([1 / 2, 1 / 3, 0, 1 / 2, 0], 0) ∧
    staticNumericProbe 4 (9 / 64) = some ([7 / 8, 9 / 8, 1 / 8, 7 / 8, 1 / 8], 1) ∧
    staticNumericProbe 4 (15 / 16) = some ([7 / 8, 15 / 2, 1, 7 / 8, 7 / 8], 8) ∧
    staticNumericProbe 4 (3 / 4) = some ([7 / 8, 6, 3 / 4, 7 / 8, 3 / 4], 6) ∧
    staticNumericProbe 8 (5 / 1024) = some ([127 / 128, 5 / 8, 1 / 128, 127 / 128, 1 / 128], 1) ∧
    staticNumericProbe 18 (5 / 1048576) =
      some ([131071 / 131072, 5 / 8, 1 / 131072, 131071 / 131072, 1 / 131072], 1) ∧
    staticNumericProbe 18 (1 / 2) =
      some ([131071 / 131072, 65536, 1 / 2, 131071 / 131072, 1 / 2], 65536) ∧
    staticNumericProbe 32 (5 / 17179869184) =
      some ([2147483647 / 2147483648, 5 / 8, 1 / 2147483648, 2147483647 / 2147483648,
        1 / 2147483648], 1) := by
  decide +kernel

def fullOscillatorWitness : Parameters :=
  { fftSize := 7, coeffs := reversedRange 6 }

def compressedOscillatorWitness : Parameters :=
  { fftSize := 6, coeffs := reversedRange 5, convLatency := 1 }

def fallbackOscillatorWitness : Parameters :=
  { fftSize := 6, coeffs := reversedRange 5 }

theorem full_oscillator_ready :
    resolutionKind (resolve fullOscillatorWitness) = .oscillator := by decide +kernel

theorem compressed_oscillator_ready :
    resolutionKind (resolve compressedOscillatorWitness) = .oscillator := by decide +kernel

def fullOscillatorConfig : OscConfig :=
  (asOscillator (resolve fullOscillatorWitness)).get (by decide +kernel)

def compressedOscillatorConfig : OscConfig :=
  (asOscillator (resolve compressedOscillatorWitness)).get (by decide +kernel)

theorem full_oscillator_timing_witness :
    fullOscillatorConfig.child.timing.compressed = false ∧
      fullOscillatorConfig.child.timing.wcl = 11 := by decide +kernel

theorem compressed_oscillator_timing_witness :
    compressedOscillatorConfig.child.timing.compressed = true ∧
      compressedOscillatorConfig.child.timing.wcl = 8 := by decide +kernel

/-- CASPER-185 positive witnesses:
1. `fallbackOscillatorWitness` (formerly failing in `feedback_osc` with
   `.calibrationSize`) now falls back cleanly to lookup (`cosin`).
2. Excessive `bram_latency` for an otherwise feasible oscillator is rejected at
   preflight with `.sourceError .invalidOscillatorBramLatency`. -/
theorem infeasible_oscillator_falls_back_to_lookup :
    checkOscillatorFeasibility fallbackOscillatorWitness 5 = .fallbackToLookup ∧
    resolutionKind (resolve fallbackOscillatorWitness) = .lookup ∧
    checkOscillatorFeasibility { fullOscillatorWitness with bramLatency := 10 } 6 =
      .invalidBramLatency ∧
    sourceErrorOf (resolve { fullOscillatorWitness with bramLatency := 10 }) =
      some .invalidOscillatorBramLatency := by
  decide +kernel

theorem oscillator_all_rounding_and_memory_choices
    (q : Casper.FeedbackOsc.Rounding) (blockMemory : Bool) :
    resolutionKind (resolve
      { fullOscillatorWitness with
        quantization := q,
        coeffsBitLimit := if blockMemory then 8 else 20 }) = .oscillator := by
  cases q <;> cases blockMemory <;> decide +kernel

theorem oscillator_all_public_interfaces (async misc : Bool) :
    resolutionKind (resolve { fullOscillatorWitness with async := async, misc := misc }) =
      .oscillator := by
  cases async <;> cases misc <;> decide +kernel

/-- CASPER-050 positive witness: floating oscillator keeps fixed `nBits = 18`
inside `feedback_osc`, adds `osc_float1`/`osc_float2` conversion stages with
`extraConvertLatency = conv_latency`, and emits `.single`/`.custom` output. -/
def floatingOscillatorWitness : Parameters :=
  { fullOscillatorWitness with floating := true, coeffBitWidth := 18, async := true, misc := true }

def floatingOscillatorConfig : OscConfig :=
  (asOscillator (resolve floatingOscillatorWitness)).get (by decide +kernel)

theorem floating_oscillator_ready_and_converted :
    effectiveWidth floatingOscillatorWitness = 32 ∧
    floatingOscillatorConfig.childParameters.nBits = 18 ∧
    floatingOscillatorConfig.outputFormat = .single ∧
    floatingOscillatorConfig.outputWidth = 32 ∧
    floatingOscillatorConfig.extraConvertLatency = 2 ∧
    floatingOscillatorConfig.child.timing.wcl = 11 := by
  decide +kernel

/-- CASPER-056 positive witness: `[0, 1, 2, 7]` at `FFTSize = 4` (whose final
difference `7 - 2 = 5 ≠ 1` was previously skipped) is now rejected. -/
theorem full_difference_check_rejects_final_mismatch :
    sourceInOrder [0, 1, 2, 7] = false ∧
    sourceErrorOf (resolve { fftSize := 4, coeffs := [0, 1, 2, 7] }) =
      some .unsupportedCoefficientOrder := by
  decide +kernel

/-- Exact `coeff_gen_timing.m` error priority across all preflight guards. -/
theorem source_validation_order_witnesses :
    sourceErrorOf (resolve { fftSize := 4, coeffs := [] }) =
      some .emptyCoefficientVector ∧
    sourceErrorOf (resolve { fftSize := 4, coeffs := [0, 1, 2] }) =
      some .invalidCounterParameters ∧
    sourceErrorOf (resolve { fftSize := 4, coeffs := [0, 1, 2, 3], stepPeriod := -1 }) =
      some .invalidCounterParameters ∧
    sourceErrorOf (resolve { fftSize := 4, coeffs := [1, 2, 3, 4] }) =
      some .orderedNonzeroInitialPhase ∧
    sourceErrorOf (resolve { fftSize := 4, coeffs := [0, 1, 3, 1] }) =
      some .unsupportedCoefficientOrder ∧
    sourceErrorOf (resolve { fftSize := 4, coeffs := [2, 6, 1, 5] }) =
      some .phaseNotMultipleOfLength ∧
    sourceErrorOf (resolve { fftSize := 4, coeffs := [0, 3, 6, 9] }) =
      some .invalidPhaseStride ∧
    sourceErrorOf (resolve { fftSize := 4, coeffs := [0, 0, 0, 0] }) =
      some .invalidPhaseStride ∧
    sourceErrorOf (resolve { fftSize := 4, coeffs := [3, 2, 1, 0] }) =
      some .orderedNonzeroInitialPhase ∧
    sourceErrorOf (resolve { fftSize := 4, coeffs := [5, 5, 5, 5] }) =
      some .orderedNonzeroInitialPhase := by
  decide +kernel

def resetStallWitness : Nat → Input
  | 0 => { enable := true }
  | 1 => { enable := false }
  | 2 => { reset := true, enable := true }
  | _ => { enable := true }

theorem arbitrary_control_distinguishing_prefix :
    counter 2 true resetStallWitness 0 = 0 ∧
    counter 2 true resetStallWitness 1 = 1 ∧
    counter 2 true resetStallWitness 2 = 1 ∧
    counter 2 true resetStallWitness 3 = 0 ∧
    counter 2 true resetStallWitness 4 = 1 ∧
    events true resetStallWitness 4 = [3] := by decide +kernel

def gateOscillatorWitness : Parameters :=
  { fullOscillatorWitness with stepPeriod := 1, async := true }

def gateOscillatorConfig : OscConfig :=
  (asOscillator (resolve gateOscillatorWitness)).get (by decide +kernel)

def alwaysEnabled : Nat → Input := fun _ => { enable := true, misc := 7 }

theorem step_period_gate_witness :
    oscillatorEnable gateOscillatorConfig alwaysEnabled 0 = false ∧
    oscillatorEnable gateOscillatorConfig alwaysEnabled 1 = true ∧
    oscillatorEnable gateOscillatorConfig alwaysEnabled 2 = false ∧
    oscillatorEnable gateOscillatorConfig alwaysEnabled 3 = true := by decide +kernel

theorem gate_parent_flags :
    gateOscillatorConfig.source.async = true ∧
      gateOscillatorConfig.source.misc = false := by decide +kernel

/-- The public validity is the original enable carried in misc. The actual
decimated oscillator validity is terminated by the parent drawing. -/
theorem public_enable_differs_from_decimated_enable (data : ResolvedData)
    (miscWidth : Nat) :
    oscillatorEnable gateOscillatorConfig alwaysEnabled 0 = false ∧
    (oscillatorPublic gateOscillatorConfig data miscWidth
      (oscillatorTrace gateOscillatorConfig data miscWidth alwaysEnabled)
      (oscillatorTotalLatency gateOscillatorConfig data)).dvalid = some true := by
  refine ⟨step_period_gate_witness.1, ?_⟩
  have hsb := (oscillator_public_sidebands gateOscillatorConfig data miscWidth alwaysEnabled 0).1
  simpa only [Nat.zero_add, gate_parent_flags.1, alwaysEnabled, ↓reduceIte] using hsb

/-! ### MATLAB 11-class, UTF-16, standalone vs cell-element `strcmp`, cache v3, `reuse_block`, topology & callback contracts -/

theorem matlab_equality_contracts :
    allNumericClasses.length = 11 ∧
    isequal (matlabReal .int32 1) (matlabReal .double 1) = true ∧
    isequal (matlabReal .logical 1) (matlabReal .uint8 1) = true ∧
    sameValues (matlabReal .int32 1) (matlabReal .double 1) = false ∧
    isequal (.numeric .double [1, 1] [⟨.negZero, .finite 0 1⟩]) (matlabReal .double 0) = true ∧
    isequal (.numeric .double [1, 1] [⟨.posInf, .finite 0 1⟩]) (.numeric .double [1, 1] [⟨.posInf, .finite 0 1⟩]) = true ∧
    isequal (.numeric .double [1, 1] [⟨.posInf, .finite 0 1⟩]) (.numeric .double [1, 1] [⟨.negInf, .finite 0 1⟩]) = false ∧
    isequal (.numeric .double [1, 1] [⟨.finite 1 1, .nan⟩]) (.numeric .double [1, 1] [⟨.finite 1 1, .nan⟩]) = false ∧
    isequaln (.numeric .double [1, 1] [⟨.finite 1 1, .nan⟩]) (.numeric .double [1, 1] [⟨.finite 1 1, .nan⟩]) = true ∧
    isequaln (.numeric .double [1, 1] [⟨.finite 1 1, .nan⟩]) (.numeric .double [1, 1] [⟨.finite 2 1, .nan⟩]) = false ∧
    isequaln (.numeric .double [0, 0] []) (.numeric .double [0, 1] []) = false ∧
    isequaln (.numeric .double [0, 1] []) (.numeric .double [1, 0] []) = false ∧
    isequal (.char [1, 2] [0x03B1, 0x0041]) (.char [1, 2] [0x03B1, 0x0041]) = true ∧
    isequal (.char [1, 2] [0x03B1, 0x0041]) (.char [1, 2] [0x03B1, 0x0061]) = false ∧
    isequal (.char [1, 2] [0xD83D, 0xDE00]) (.char [1, 2] [0xD83D, 0xDE00]) = true ∧
    isequal (.char [1, 2] [0xD83D, 0xDE00]) (.char [1, 2] [0xD83D, 0xDE01]) = false ∧
    isequal (.char [1, 1] [65]) (matlabReal .double 65) = false ∧
    sameValues (.cell [1, 1] [matlabReal .double 1]) (.cell [1, 1] [matlabReal .int32 1]) = false := by
  decide

/-- Distinguishes standalone `strcmp` / `strcmpi` (accepts row char and 1×1
scalar cell of row char; rejects column char `[2, 1]`, nested `{{'on'}}`, empty
cell `{}`) from cell-element `get_var` lookup (char-only; NEVER unwraps nested
`{{'FFTSize'}}` or `{{'defaults'}}`). -/
theorem strcmp_and_get_var_contracts :
    -- Standalone strcmp positive & negative
    matlabStrcmp "on" (matlabChar "on") = true ∧
    matlabStrcmp "on" (.cell [1, 1] [matlabChar "on"]) = true ∧
    matlabStrcmp "on" (.cell [1, 1] [matlabChar "off"]) = false ∧
    matlabStrcmp "on" (.cell [0, 0] []) = false ∧
    matlabStrcmp "on" (matlabReal .double 1) = false ∧
    matlabStrcmp "on" (.char [2, 1] (asciiToUtf16 "on")) = false ∧
    matlabStrcmp "on" (.cell [1, 1] [.cell [1, 1] [matlabChar "on"]]) = false ∧
    matlabCharEq "" (.char [0, 0] []) = true ∧
    -- Floating token resolution (evaluated numeric + dialog char/1×1 cellstr; rejects nested/column)
    resolveFloatTokens (matlabReal .double 1) (matlabReal .double 2) = (true, true) ∧
    resolveFloatTokens (matlabChar "ON") (matlabChar "Custom") = (true, true) ∧
    resolveFloatTokens (.cell [1, 1] [matlabChar "1"]) (.cell [1, 1] [matlabChar "2"]) = (true, true) ∧
    resolveFloatTokens (.cell [1, 1] [.cell [1, 1] [matlabChar "on"]]) (matlabChar "custom") = (false, false) ∧
    resolveFloatTokens (.char [2, 1] (asciiToUtf16 "on")) (matlabChar "custom") = (false, false) ∧
    -- get_var cell-element strcmp rejects nested cell keys ({{'FFTSize'}}, {{'defaults'}}) & column char
    getVar "FFTSize" [.cell [1, 1] [matlabChar "FFTSize"], matlabReal .double 9] = none ∧
    getVar "FFTSize" [.cell [1, 1] [matlabChar "defaults"],
                      .cell [1, coeffGenDefaultsCell.length] coeffGenDefaultsCell] = none ∧
    getVar "FFTSize" [.char [7, 1] (asciiToUtf16 "FFTSize"), matlabReal .double 9] = none ∧
    -- get_var ignores values in even slots; first matching key wins; defaults match coeff_gen_init.m
    getVar "FFTSize" [matlabChar "other", matlabChar "FFTSize",
                      matlabChar "defaults", .cell [1, coeffGenDefaultsCell.length] coeffGenDefaultsCell] =
      some (matlabReal .double 6) ∧
    getVar "bram_latency" [matlabChar "bram_latency", matlabReal .double 4,
                           matlabChar "bram_latency", matlabReal .double 1] =
      some (matlabReal .double 4) ∧
    getVar "drawing_version" [matlabChar "defaults", .cell [1, coeffGenDefaultsCell.length] coeffGenDefaultsCell] =
      some (matlabReal .double 7) ∧
    getVar "init_version" [matlabChar "defaults", .cell [1, coeffGenDefaultsCell.length] coeffGenDefaultsCell] =
      some (matlabReal .double 4) ∧
    getVar "missing_key" [matlabChar "defaults", .cell [1, coeffGenDefaultsCell.length] coeffGenDefaultsCell] =
      none := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
         by decide, by decide, by decide, by decide, by decide,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem cache_lifecycle_contracts :
    let args := coeffGenStateArgs [matlabChar "FFTSize", matlabReal .double 4]
    let argsInt32 := coeffGenStateArgs [matlabChar "FFTSize", matlabReal .int32 4]
    let paramDouble := [matlabChar "FFTSize", matlabReal .double 4]
    let paramInt32 := [matlabChar "FFTSize", matlabReal .int32 4]
    let saved := saveStateRecord false args args 42
    let savedSep := saveStateRecord false args paramDouble 42
    let invalidated := invalidateStateRecord (some saved)
    sameStateCheck false (some saved) args 42 = true ∧
    sameStateCheck true (some saved) args 42 = false ∧
    sameStateCheck false (some { saved with version := some 2 }) args 42 = false ∧
    sameStateCheck false (some saved) argsInt32 42 = false ∧
    sameStateCheck false invalidated args 42 = false ∧
    (invalidated.map fun s => s.stateHash) = some none ∧
    (invalidated.map fun s => s.snapshot.isSome) = some true ∧
    (invalidated.map fun s => s.parameters.isEmpty) = some false ∧
    sameStateExactCheck false (some saved) args 42 = true ∧
    sameStateExactCheck false (some { saved with parameters := pairsToParams argsInt32 }) args 42 = false ∧
    (saveStateApply false true true (some savedSep) args paramDouble 42).1 = false ∧
    (saveStateApply false true true (some savedSep) args paramInt32 42).1 = true ∧
    (saveStateApply false false true (some saved) args args 42).1 = true := by
  decide

theorem reuse_block_preserves_omitted_params :
    let prev : BlockRecord :=
      { name := "cosin", source := "casper_library_downconverter/cosin",
        params := [("table_bits", "3"), ("user_note", "keep_me"), ("bram_latency", "1")] }
    let reused := reuseBlock (some prev) "cosin" "casper_library_downconverter/cosin"
      [("table_bits", "5"), ("bram_latency", "2")] [("bram_latency", "3")]
    let replaced := reuseBlock (some prev) "cosin" "xbsIndex_r4/ROM"
      [("depth", "4"), ("arith_type", "Unsigned")] [("latency", "2")]
    getParamStr reused.params "user_note" = some "keep_me" ∧
    getParamStr reused.params "table_bits" = some "3" ∧
    getParamStr reused.params "bram_latency" = some "3" ∧
    getParamStr replaced.params "user_note" = none ∧
    getParamStr replaced.params "depth" = some "4" ∧
    getParamStr replaced.params "latency" = some "2" := by
  decide

/-- Full generated-graph topology and wire routing across all 5 drawing branches:
1. wide fixed singleton (`draw_wide_constant`),
2. pair explicit packed lookup (`draw_explicit_lookup` -> `packed_coefficients/1 -> w/1`),
3. wide explicit split lookup (`unsigned_coeff_rom`),
4. `cosin` lookup (`bit_reverse` + `cosin` + `Slice1`/`Slice2`),
5. floating oscillator (`osc_float1`, `osc_float2`, `osc_misc_delay`, `t0`, `t1`). -/
theorem generated_topology_and_routing_exact :
    let wideConst := (asConstant (resolve { fftSize := 4, coeffs := [0], coeffBitWidth := 60 })).get (by decide +kernel)
    let pairLkp := (asLookup (resolve pairLookupWitness)).get (by decide +kernel)
    let wideLkp := (asLookup (resolve { fftSize := 4, coeffs := [0, 1, 2, 3], coeffSharing := false, coeffBitWidth := 54 })).get (by decide +kernel)
    let cosinLkp := (asLookup (resolve { orderedLookupWitness with async := true, misc := true })).get (by decide +kernel)
    let flOsc := floatingOscillatorConfig
    -- Wide static constant split (CASPER-053)
    (generatedNodes (.constant wideConst)).contains ("real_part1", "xbsIndex_r4/Constant") = true ∧
    (generatedNodes (.constant wideConst)).contains ("real", "xbsIndex_r4/Concat") = true ∧
    (generatedWires (.constant wideConst)).contains ("real_part1/1", "real/1") = true ∧
    (generatedWires (.constant wideConst)).contains ("real/1", "ri_to_c/1") = true ∧
    (generatedWires (.constant wideConst)).contains ("ri_to_c/1", "w/1") = true ∧
    -- Pair explicit packed ROM bypasses ri_to_c directly to w/1
    (generatedNodes (.lookup pairLkp)).contains ("lookup_address", "xbsIndex_r4/Delay") = true ∧
    (generatedNodes (.lookup pairLkp)).contains ("packed_coefficients", "xbsIndex_r4/ROM") = true ∧
    (generatedWires (.lookup pairLkp)).contains ("Slice/1", "lookup_address/1") = true ∧
    (generatedWires (.lookup pairLkp)).contains ("packed_coefficients/1", "w/1") = true ∧
    -- Wide explicit split ROM (CASPER-007)
    (generatedNodes (.lookup wideLkp)).contains ("coefficient_rom1_high", "xbsIndex_r4/ROM") = true ∧
    (generatedNodes (.lookup wideLkp)).contains ("coefficient_rom1", "xbsIndex_r4/Concat") = true ∧
    (generatedWires (.lookup wideLkp)).contains ("coefficient_rom1_high/1", "coefficient_rom1/1") = true ∧
    (generatedWires (.lookup wideLkp)).contains ("coefficient_rom1/1", "ri_to_c/1") = true ∧
    -- Cosin lookup with async + misc sideband slices
    (generatedNodes (.lookup cosinLkp)).contains ("bit_reverse", "casper_library_misc/bit_reverse") = true ∧
    (generatedNodes (.lookup cosinLkp)).contains ("cosin", "casper_library_downconverter/cosin") = true ∧
    (generatedNodes (.lookup cosinLkp)).contains ("Slice1", "xbsIndex_r4/Slice") = true ∧
    (generatedWires (.lookup cosinLkp)).contains ("bit_reverse/1", "cosin/1") = true ∧
    (generatedWires (.lookup cosinLkp)).contains ("cosin/3", "Slice1/1") = true ∧
    (generatedWires (.lookup cosinLkp)).contains ("Slice2/1", "misco/1") = true ∧
    -- Floating oscillator conversion + sideband alignment (CASPER-050)
    (generatedNodes (.oscillator flOsc)).contains ("osc_float1", "xbsIndex_r4/Convert") = true ∧
    (generatedNodes (.oscillator flOsc)).contains ("osc_float2", "xbsIndex_r4/Convert") = true ∧
    (generatedNodes (.oscillator flOsc)).contains ("osc_misc_delay", "xbsIndex_r4/Delay") = true ∧
    (generatedWires (.oscillator flOsc)).contains ("feedback_osc/2", "osc_float1/1") = true ∧
    (generatedWires (.oscillator flOsc)).contains ("osc_float1/1", "ri_to_c/1") = true ∧
    (generatedWires (.oscillator flOsc)).contains ("feedback_osc/5", "osc_misc_delay/1") = true ∧
    (generatedWires (.oscillator flOsc)).contains ("osc_misc_delay/1", "Slice1/1") = true ∧
    (generatedWires (.oscillator flOsc)).contains ("feedback_osc/4", "t1/1") = true := by
  decide +kernel

/-- Concrete non-vacuous callback lifecycle witness starting from a POPULATED
prior `SavedUserData` cache:
- cache hit skips `get_var`/`delete_lines` and preserves cache;
- preflight error (`[0, 1, 2, 7]`) aborts before `delete_lines` and preserves prior cache;
- child error (`feedback_osc`) invalidates `stateHash` while keeping `snapshot`/`parameters`,
  short-circuits `osc_float1`/`clean_blocks`/`save_state`, and forces `sameStateCheck` to miss;
- fresh success saves v3 cache and writes `AttributesFormatString = "64 @ (32,31)"`. -/
theorem callback_lifecycle_and_short_circuit_witness :
    let oldArgs := coeffGenStateArgs [matlabChar "FFTSize", matlabReal .double 4]
    let newArgs := coeffGenStateArgs [matlabChar "FFTSize", matlabReal .double 7]
    let populated : SavedUserData := saveStateRecord false oldArgs oldArgs 99
    let hitRes := runCoeffGenCallback orderedLookupWitness false (some populated) oldArgs 99 (fun _ => false)
    let badPreRes := runCoeffGenCallback { fftSize := 4, coeffs := [0, 1, 2, 7] } false (some populated) newArgs 100 (fun _ => false)
    let childErrRes := runCoeffGenCallback floatingOscillatorWitness false (some populated) newArgs 100 (fun n => n == "feedback_osc")
    let okRes := runCoeffGenCallback floatingOscillatorWitness false (some populated) newArgs 100 (fun _ => false)
    -- Cache hit
    hitRes.ok = true ∧ hitRes.trace = [.checkMaskType, .sameStateHit] ∧ hitRes.cache = some populated ∧
    -- Preflight error preserves populated prior cache
    badPreRes.ok = false ∧ badPreRes.trace = [.checkMaskType, .getVar, .preflightTiming] ∧
    badPreRes.cache = some populated ∧ sameStateCheck false badPreRes.cache oldArgs 99 = true ∧
    -- Child error invalidates populated cache (stateHash=none, snapshot kept) and short-circuits
    childErrRes.ok = false ∧ childErrRes.failedChild = some "feedback_osc" ∧
    (childErrRes.cache.map fun s => s.stateHash) = some none ∧
    (childErrRes.cache.map fun s => s.snapshot.isSome) = some true ∧
    sameStateCheck false childErrRes.cache oldArgs 99 = false ∧
    sameStateCheck false childErrRes.cache newArgs 100 = false ∧
    childErrRes.trace.contains .invalidateAndDeleteLines = true ∧
    childErrRes.trace.contains (.runChild "feedback_osc") = true ∧
    childErrRes.trace.contains (.runChild "osc_float1") = false ∧
    childErrRes.trace.contains .cleanBlocks = false ∧
    childErrRes.trace.contains .saveState = false ∧
    -- Fresh floating oscillator completion
    okRes.ok = true ∧ okRes.formatString = some "64 @ (32,31)" ∧
    sameStateCheck false okRes.cache newArgs 100 = true := by
  refine ⟨by decide +kernel, by decide +kernel, rfl,
          by decide +kernel, by decide +kernel, rfl, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel⟩

end Casper.CoeffGenFamily
