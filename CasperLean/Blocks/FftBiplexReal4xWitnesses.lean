import CasperLean.Blocks.FftBiplexReal4xContract

/-! Productive configuration classes and source-boundary witnesses. Closed
configuration decisions are checked by the kernel. The parameterized domain
result describes parent geometry only; live child existence is never inferred
from parent geometry without invoking the concrete child compilers. -/
namespace Casper.Blocks.FftBiplexReal4x

inductive NumericMode
  | fixed | single | custom
  deriving DecidableEq

def numericParameters (mode : NumericMode) (async : Bool) : Parameters :=
  { nInputs := 1, fftSize := 2,
    inputBitWidth := match mode with | .fixed => 3 | .single => 32 | .custom => 16,
    binPtIn := 0, coeffBitWidth := 3,
    floatingPoint := if mode = .fixed then 0 else 1,
    floatSelection := if mode = .custom then 2 else 1,
    expWidth := 5, fracWidth := 11, async := async,
    quantization := "Truncate", overflow := "Wrap", maxBits := 40 }

def positiveParameters (stages lanes width : Nat) (async : Bool) : Parameters :=
  { numericParameters .fixed async with
    fftSize := stages, nInputs := lanes, inputBitWidth := width }

theorem positive_parent_domain (stages lanes width : Nat) (async : Bool)
    (hs : 0 < stages) (hn : 0 < lanes) (hw : 0 < width)
    (offsets : (lanes : Int) * (2 * (width : Int)) ≤ 9007199254740992) :
    ParentDomain (positiveParameters stages lanes width async) := by
  simp [ParentDomain, positiveParameters, numericParameters, floating,
    inputComponentWidth, outputComponentWidth, effectiveGrowth, validFormat, hs, hn, hw, offsets,
    normalizedMultipliers, BiplexCoreFamily.multiplier_validation_iff,
    BiplexCoreFamily.normalizeMultiplierSpec]

theorem splitter_offset_bound :
    compile { inputBitWidth := 2251799813685249, nInputs := 2 } =
      .outside .inexactSliceOffsets ∧
    ∀ c : Config, c.source.nInputs * (2 * outputComponentWidth c.source) ≤ 9007199254740992 :=
  ⟨rfl, fun c => c.domain.2.2.2.2.2.2.2⟩

def isLive : Compilation → Bool
  | .live _ => true
  | _ => false

def configurationOf (p : Parameters) (h : isLive (compile p) = true) : Config :=
  match hc : compile p with
  | .live c => c
  | .unchanged => False.elim (by simp [hc, isLive] at h)
  | .maskError => False.elim (by simp [hc, isLive] at h)
  | .empty => False.elim (by simp [hc, isLive] at h)
  | .outside why => False.elim (by simp [hc, isLive] at h)
  | .coreResult result => False.elim (by simp [hc, isLive] at h)
  | .unscrResult result => False.elim (by simp [hc, isLive] at h)

theorem configurationOf_compiles (p : Parameters) (h : isLive (compile p) = true) :
    compile p = .live (configurationOf p h) := by
  unfold configurationOf
  split
  next c heq => exact heq
  all_goals
    rename_i heq
    have impossible : False := by
      rw [heq] at h
      cases h
    exact False.elim impossible

theorem configurationOf_source (p : Parameters) (h : isLive (compile p) = true) :
    (configurationOf p h).source = p :=
  compile_source p _ (configurationOf_compiles p h)

theorem small_numeric_modes_live (mode : NumericMode) (async : Bool) :
    isLive (compile (numericParameters mode async)) = true := by
  cases mode <;> cases async <;> decide +kernel

theorem two_lane_modes_live (mode : NumericMode) (async : Bool) :
    isLive (compile { numericParameters mode async with nInputs := 2 }) = true := by
  cases mode <;> cases async <;> decide +kernel

theorem fixed_growth_live (async : Bool) :
    isLive (compile { numericParameters .fixed async with
      bitgrowth := true, maxBits := 4 }) = true := by
  cases async <;> decide +kernel

theorem fixed_hardcoded_live (async : Bool) :
    isLive (compile { numericParameters .fixed async with
      hardcodeShifts := true, shiftSchedule := [1, 0] }) = true := by
  cases async <;> decide +kernel

def mismatchedFloatParams (async : Bool) : Parameters :=
  { numericParameters .single async with inputBitWidth := 18 }

theorem mismatched_float_live (async : Bool) :
    isLive (compile (mismatchedFloatParams async)) = true := by
  cases async <;> decide +kernel

theorem bram_delay_live (async : Bool) :
    isLive (compile { numericParameters .fixed async with
      fftSize := 3, delaysBitLimit := 0 }) = true := by
  cases async <;> decide +kernel

theorem bram_map_live (async : Bool) :
    isLive (compile { numericParameters .fixed async with
      fftSize := 3, coeffsBitLimit := 0 }) = true := by
  cases async <;> decide +kernel

theorem invalid_multiplier_refused (async : Bool) :
    compile { numericParameters .fixed async with multSpec := [-1, 2] } =
      .outside (.multiplier 1) := by cases async <;> rfl

theorem empty_multiplier_vector_live (async : Bool) :
    isLive (compile { numericParameters .fixed async with multSpec := [] }) = true := by
  cases async <;> decide +kernel

def usefulConfig : Config :=
  configurationOf (numericParameters .fixed true) (small_numeric_modes_live .fixed true)

def synchronousConfig : Config :=
  configurationOf (numericParameters .fixed false) (small_numeric_modes_live .fixed false)

def singleConfig : Config :=
  configurationOf (numericParameters .single true) (small_numeric_modes_live .single true)

def customConfig : Config :=
  configurationOf (numericParameters .custom true) (small_numeric_modes_live .custom true)

theorem useful_config_resolved :
    compile (numericParameters .fixed true) = .live usefulConfig :=
  configurationOf_compiles _ _

theorem useful_config_parameters :
    usefulConfig.source.async = true ∧ usefulConfig.source.nInputs = 1 ∧
    usefulConfig.source.fftSize = 2 := by
  have h := configurationOf_source (numericParameters .fixed true)
    (small_numeric_modes_live .fixed true)
  change (configurationOf _ _).source.async = true ∧
    (configurationOf _ _).source.nInputs = 1 ∧
    (configurationOf _ _).source.fftSize = 2
  rw [h]
  exact ⟨rfl, rfl, rfl⟩

theorem source_boundary_witnesses :
    compile { initializerDefaults with cached := true, maskMatches := false } = .maskError ∧
    compile { initializerDefaults with maskMatches := false, nInputs := 0 } = .maskError ∧
    compile { initializerDefaults with
      nInputs := 0, fftSize := -3, inputBitWidth := -5 } = .empty ∧
    compile { initializerDefaults with nInputs := -3, fftSize := 0 } = .empty ∧
    compile { initializerDefaults with fftSize := -1 } = .outside .negativeFFT ∧
    compile { initializerDefaults with fftSize := 1 } = .coreResult (.fftTooSmall 1) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem multiplier_source_witnesses :
    normalizedMultipliers { initializerDefaults with multSpec := [] } = [2, 2] ∧
    normalizedMultipliers { initializerDefaults with multSpec := [1] } = [1, 1] ∧
    normalizedMultipliers { initializerDefaults with multSpec := [0, 1, -9] } = [0, 1] ∧
    BiplexCoreFamily.multiplierStopIndex [-1, 1] = some 0 := by decide

/-- One concrete accepted circuit for each numerical and handshake mode. -/
def numericConfig (mode : NumericMode) (async : Bool) : Config :=
  configurationOf (numericParameters mode async) (small_numeric_modes_live mode async)

theorem numeric_config_source (mode : NumericMode) (async : Bool) :
    (numericConfig mode async).source = numericParameters mode async :=
  configurationOf_source _ _

/-- Every live mode has exactly the component width requested at the splitter. -/
theorem numeric_widths_aligned (mode : NumericMode) (async : Bool) :
    Casper.BiRealUnscr4x.effectiveWidth
      (unscrParameters (numericConfig mode async).source) =
        outputComponentWidth (numericConfig mode async).source := by
  rw [numeric_config_source]
  cases mode <;> rfl

theorem numeric_fields_fit (mode : NumericMode) (async : Bool)
    (port : OutputPort (numericConfig mode async)) :
    fieldFits (numericConfig mode async) (groupOf port) :=
  all_fields_fit_of_aligned_width _ (numeric_widths_aligned mode async) port

/-- This is the accepted core's concrete coefficient-data environment, not a
correct-output assumption. Special twiddle modes retain their own arithmetic. -/
def numericEnvironment (mode : NumericMode) (async : Bool) :
    Environment (numericConfig mode async) :=
  BiplexCoreFamily.zeroCoefficientEnvironment (numericConfig mode async).core.stages

/-- Nonconstant numerical ports with a simultaneous initial sync and enable.
Each represented input component is normalized by the actual packing model. -/
def continuousInput : Inputs := fun time =>
  { sync := decide (time = 0), shift := 0,
    data := fun port => time + port + 1, enable := true }

theorem continuous_input_service : RootService continuousInput :=
  continuously_enabled_service continuousInput (fun _ => rfl)

/-- Actual parent words, with exact unsigned widths and bounds, on every
public port in all six numerical/handshake classes and at every clock. This
word-presence fact is separate from valid and admitted-event identity. -/
theorem numeric_modes_output_presence (mode : NumericMode) (async : Bool)
    (time : Nat) (port : OutputPort (numericConfig mode async)) :
    ∃ word : Casper.HW.TV,
      (run (numericConfig mode async) (numericEnvironment mode async)
        continuousInput time).data port = .ok (some word) ∧
      word.ty = { w := 2 * (numericConfig mode async).outputWidth } ∧
      word.bits < 2 ^ (2 * (numericConfig mode async).outputWidth) :=
  fitting_output_produces_word _ _ _ time port (numeric_fields_fit mode async port)

/-- These legal executions also have admitted, arbitrarily late core-output
ancestry on every public port after fill. This does not equate total word
presence with original-root ancestry or repair the core's absent-word policy. -/
theorem numeric_modes_productive (mode : NumericMode) (async : Bool) (cutoff : Nat) :
    let c := numericConfig mode async
    let environment := numericEnvironment mode async
    ∃ fill, ∀ time, fill ≤ time → ∀ port : OutputPort c,
      ∃ event : PublicEvent, ∃ word : Casper.HW.TV,
        publicIdentity c environment continuousInput port time = some event ∧
        Casper.BiRealUnscr4x.Progress.PairAfter cutoff event.child.component.pair ∧
        Casper.BiRealUnscr4x.Identity.Admitted c.unscr
          (unscrInput c environment continuousInput) event.child.component.pair ∧
        (run c environment continuousInput time).data port = .ok (some word) ∧
        word.ty = { w := 2 * c.outputWidth } ∧ word.bits < 2 ^ (2 * c.outputWidth) := by
  dsimp only
  obtain ⟨fill, delivered⟩ := eventual_public_ancestry (numericConfig mode async)
    (numericEnvironment mode async) continuousInput continuous_input_service cutoff
  refine ⟨fill, ?_⟩
  intro time late port
  obtain ⟨event, identity, after, admitted, _⟩ :=
    delivered time late port (numeric_fields_fit mode async port)
  obtain ⟨word, value, metadata, bounded⟩ :=
    numeric_modes_output_presence mode async time port
  exact ⟨event, word, identity, after, admitted, value, metadata, bounded⟩

theorem numeric_modes_valid_delivery (mode : NumericMode) (async : Bool) (event : Nat) :
    (run (numericConfig mode async) (numericEnvironment mode async) continuousInput
      (event + validLatency (numericConfig mode async) (numericEnvironment mode async))).valid =
        if async then some true else none := by
  rw [source_valid_delivery, numeric_config_source]
  rfl

/-- A sync pulse at the disabled clock makes the control witness sensitive to
an implementation that incorrectly treats sync as an enable. -/
def singleStall (pause : Nat) : Inputs := fun time =>
  { continuousInput time with sync := decide (time = pause), enable := decide (time ≠ pause) }

theorem single_stall_service (pause : Nat) : RootService (singleStall pause) := by
  refine ⟨pause + 1, ?_⟩
  intro time late
  simp [singleStall, show time ≠ pause by omega]

/-- One disabled root event produces false valid at exactly its delivery
clock; its immediately following enabled event produces true valid. No long
numeric trace is reduced to obtain this distinguishing execution witness. -/
theorem single_stall_valid_witness (mode : NumericMode) (pause : Nat) :
    let c := numericConfig mode true
    let environment := numericEnvironment mode true
    (run c environment (singleStall pause)
      (pause + validLatency c environment)).valid = some false ∧
    (run c environment (singleStall pause)
      (pause + 1 + validLatency c environment)).valid = some true := by
  dsimp only
  constructor
  · rw [source_valid_delivery, numeric_config_source]
    simp [numericParameters, singleStall]
  · rw [source_valid_delivery, numeric_config_source]
    simp [numericParameters, singleStall]

/-- Group one has unequal imaginary fields on pol5 and pol7. -/
theorem numbered_imaginary_swap_witness :
    let input := fun port : Nat => if port = 5 then 1 else if port = 7 then 2 else 0
    let even := (Packing.pairWord 2 input false 1).bits
    let odd := (Packing.pairWord 2 input true 1).bits
    (even / 4, even % 4) = (0, 1) ∧ (odd / 4, odd % 4) = (0, 2) ∧
    (even % 4, odd % 4) ≠ (2, 1) := by decide +kernel

def cappedFixedParams : Parameters :=
  { numericParameters .fixed false with inputBitWidth := 4, bitgrowth := true, maxBits := 3 }

def cappedSingleParams : Parameters :=
  { numericParameters .single false with bitgrowth := true, maxBits := 18 }

def cappedSingleConfig : Config := configurationOf cappedSingleParams (by decide +kernel)

def firstStageOf (c : Config) : FftStageNFamily.Config :=
  c.core.stages[0]'(Nat.lt_of_lt_of_le (by decide : 0 < 2) c.core.at_least_two_stages)

def firstStageInput (c : Config) (input : Inputs) : Nat → FftStageNFamily.Input :=
  BiplexCoreFamily.connect c.core.source.async (fun t => (input t).shift)
    (BiplexCoreFamily.seedValues c.core.source (coreInput c input))

theorem capped_fixed_refused :
    compile cappedFixedParams = .coreResult (.sourceFailure 0 .maxBitsBelowInput) := by rfl

def mismatchedConfig : Config :=
  configurationOf (mismatchedFloatParams false) (mismatched_float_live false)

/-- The odd input at clock zero is (single 2.0, zero). The quiet NaN on
the even imaginary port and subsequent odd imaginary ports exercises the
accepted floating arithmetic's special-value branch. -/
def mismatchInput : Inputs := fun t =>
  { sync := decide (t = 0)
    data := fun port => if port = 2 then 0x40000000
      else if port = 1 ∨ (port = 3 ∧ t ≠ 0) then 0x7fc00000 else 0 }

theorem capped_single_first_delay_exact :
    let c := cappedSingleConfig
    let bus := inputBuses c mismatchInput 0 true
    let stage := firstStageOf c
    let seed := BiplexCoreFamily.seedValues c.core.source (coreInput c mismatchInput) 0
    compile cappedSingleParams = .live c ∧
    bus = ⟨{ w := 64 }, 0x4000000000000000⟩ ∧ seed.minus = some ⟨64, bus.bits⟩ ∧
    BiplexCoreFamily.stageWidth (coreParameters cappedSingleParams) 0 = 32 ∧
    stage.busWidth = 64 ∧ firstDelayWidthFits cappedSingleParams ∧
    FftStageNFamily.firstBuffer stage (firstStageInput c mismatchInput) 2 =
      ⟨bus.bits, some ⟨0, true⟩⟩ := by
  refine ⟨configurationOf_compiles cappedSingleParams (by decide +kernel), ?_⟩
  unfold firstDelayWidthFits
  decide +kernel

def mismatchExecution : Wires mismatchedConfig :=
  execute mismatchedConfig (BiplexCoreFamily.zeroCoefficientEnvironment mismatchedConfig.core.stages)
    mismatchInput

def mismatchFirstStage : FftStageNFamily.Config :=
  firstStageOf mismatchedConfig

def mismatchStageInput : Nat → FftStageNFamily.Input :=
  firstStageInput mismatchedConfig mismatchInput

/-- The original clock-zero odd token arrives with its full payload. -/
theorem composed_input_width_exact :
    let bus := mismatchExecution.buses 0 true
    bus = ⟨{ w := 64 }, 0x4000000000000000⟩ ∧
    (BiplexCoreFamily.seedValues mismatchedConfig.core.source mismatchExecution.coreInputs 0).minus =
      some ⟨64, bus.bits⟩ ∧
    FftStageNFamily.effectiveBram mismatchFirstStage.source = false ∧
    mismatchFirstStage.busWidth = 64 ∧
    FftStageNFamily.firstBuffer mismatchFirstStage mismatchStageInput 2 =
      ⟨bus.bits, some ⟨0, true⟩⟩ := by
  decide +kernel

def mismatchPort : OutputPort mismatchedConfig := ⟨2, by decide +kernel⟩

theorem composed_output_width_exact (time : Nat) :
    mismatchedConfig.unscr.mirror.totalWidth = 64 ∧
    ∃ bits, ((mismatchExecution.unscr.outputs time).data 2).value = .ok bits ∧
      (mismatchExecution.outputs time).data mismatchPort = .ok (some ⟨{ w := 64 }, bits⟩) := by
  have hw : mismatchedConfig.unscr.mirror.totalWidth = 64 := by decide +kernel
  obtain ⟨bits, sample, bound⟩ := live_unscr_outputs_ok mismatchedConfig
    (BiplexCoreFamily.zeroCoefficientEnvironment mismatchedConfig.core.stages) mismatchInput time 2
  rw [hw] at bound
  refine ⟨hw, bits, sample, ?_⟩
  change sliceValue mismatchedConfig 0 (((mismatchExecution.unscr.outputs time).data 2).value) = _
  rw [show ((mismatchExecution.unscr.outputs time).data 2).value = .ok bits from sample]
  have ho : mismatchedConfig.outputWidth = 32 := by decide +kernel
  simp [sliceValue, childWord, hw, ho, Packing.extract_specification, Packing.fieldSpecification, Except.map]
  exact bound

/-- Two maximum positive three-bit operands overflow the fixed conversion.
The public port carries an optional packed flag word from the final core stage. -/
def overflowExecution : Wires synchronousConfig :=
  execute synchronousConfig (BiplexCoreFamily.zeroCoefficientEnvironment synchronousConfig.core.stages)
    (fun t => { sync := decide (t = 0), data := fun _ => 3 })

theorem composed_overflow_transition :
    (overflowExecution.outputs 0).overflow = some ⟨1, 0⟩ ∧
    (overflowExecution.outputs 14).overflow = some ⟨1, 1⟩ := by
  decide +kernel

def twoGroupDspParams : Parameters :=
  { numericParameters .fixed true with nInputs := 2, dsp48Adders := true, addLatency := 2 }

def twoGroupDspConfig : Config := configurationOf twoGroupDspParams (by decide +kernel)

def secondGroupPort : OutputPort twoGroupDspConfig := ⟨4, by decide +kernel⟩

theorem two_group_dsp_execution (event : Nat) :
    let c := twoGroupDspConfig
    let env := BiplexCoreFamily.zeroCoefficientEnvironment c.core.stages
    c.lanes = 2 ∧ c.core.source.dsp48Adders = true ∧
      (run c env continuousInput (event + validLatency c env)).valid = some true ∧
      ∃ word : Casper.HW.TV, (run c env continuousInput event).data secondGroupPort =
        .ok (some word) ∧ word.ty = { w := 2 * c.outputWidth } ∧ word.bits < 2 ^ (2 * c.outputWidth) := by
  dsimp only
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · rw [source_valid_delivery, twoGroupDspConfig, configurationOf_source]
    rfl
  · exact fitting_output_produces_word _ _ _ _ _
      (fixed_fields_fit twoGroupDspConfig (by decide +kernel) secondGroupPort)


theorem wrapper_overflow_lanes (c : Config) (environment : Environment c)
    (input : Inputs) (time : Nat) (word : BiplexCoreFamily.PackedWord)
    (present : (run c environment input time).overflow = some word) :
    word.width = c.lanes := by
  have h := BiplexCoreFamily.public_overflow_lane_count c.core environment
    (coreInput c input) time word present
  rw [(configured_children c).1] at h
  exact h

end Casper.Blocks.FftBiplexReal4x
