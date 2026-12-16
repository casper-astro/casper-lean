import CasperLean.Blocks.FftFamilyWitnesses

/-!
Root-event productivity of the actual accepted core cascade.  A finite
enable startup is allowed at every stage.  The proof uses the first buffer
and the lower commutator output: after that buffer fills, either mux choice
has a fresh originating input.  Both butterfly outputs retain that operand
in their payload-independent lineage.  Numeric presence at every stage
prevents a missing internal word from being mistaken for an input event.
-/
namespace Casper.FftFamily
namespace CoreService

open Blocks.FftStageNFamily

/-- At least one genuine root event occurs in this arithmetic tree.  Storage
startup and absent-word completion never satisfy this relation. -/
def FreshLineage (threshold : Nat) : Blocks.BiplexCoreFamily.Lineage → Prop
  | .input clock _ => threshold ≤ clock
  | .startup => False
  | .absentWire _ _ => False
  | .arithmetic _ _ _ a real imag =>
      FreshLineage threshold a ∨ FreshLineage threshold real ∨ FreshLineage threshold imag

/-- This finite condition inspects only resolved primitive arithmetic policy
and multiplier capacities.  It contains no circuit-output hypothesis. -/
def TotalCore : List Blocks.BiplexCoreFamily.StageConfig → Prop
  | [] => True
  | stage :: rest => FftDirectFamily.TotalChild stage.butterfly ∧ TotalCore rest

instance totalCoreDecidable (stages : List Blocks.BiplexCoreFamily.StageConfig) :
    Decidable (TotalCore stages) := by
  induction stages with
  | nil => exact isTrue True.intro
  | cons stage rest ih =>
      letI := ih
      unfold TotalCore
      infer_instance

theorem suffix_admission_lookup (enable : Nat → Bool) (start : Nat)
    (service : ∀ time, start ≤ time → enable time = true) (count index : Nat)
    (inside : index < count) :
    (admissionHistory id enable (start + count))[index]? =
      some (start + count - 1 - index) := by
  induction count generalizing index with
  | zero => omega
  | succ count ih =>
      rw [show start + (count + 1) = (start + count) + 1 by omega,
        admission_history_step, service (start + count) (by omega)]
      simp only [↓reduceIte]
      cases index with
      | zero => simp
      | succ index =>
          change (admissionHistory id enable (start + count))[index]? =
            some (start + count + 1 - 1 - (index + 1))
          have delivered := ih index (by omega)
          simpa only [show start + count - 1 - index =
            start + count + 1 - 1 - (index + 1) by omega] using delivered

theorem queue_suffix_service (depth event : Nat) (positive : 0 < depth)
    (enable : Nat → Bool) (service : ∀ time, event ≤ time → enable time = true) :
    QueueService enable depth event (event + depth) := by
  refine ⟨positive, ?_⟩
  have delivered := suffix_admission_lookup enable event service depth (depth - 1) (by omega)
  simpa only [show event + depth - 1 - (depth - 1) = event by omega] using delivered

theorem suffix_phase_length (enable : Nat → Bool) (start : Nat)
    (service : ∀ time, start ≤ time → enable time = true) (count : Nat) :
    (phaseEvents (fun _ => false) enable (start + count)).length =
      (phaseEvents (fun _ => false) enable start).length + count := by
  induction count with
  | zero => simp
  | succ count ih =>
      rw [show start + (count + 1) = (start + count) + 1 by omega]
      simp only [phaseEvents, Bool.false_eq_true, ite_false,
        service (start + count) (by omega), ite_true, List.length_cons, ih]
      omega

/-- The RAM counter has no reset input.  After any finite enable startup,
every accepted event is the last writer when its address returns one depth
later, independently of all values stored before the startup boundary. -/
theorem ram_suffix_service (depth fan event : Nat) (positive : 0 < depth)
    (enable : Nat → Bool) (service : ∀ time, event ≤ time → enable time = true) :
    RamService depth fan enable event (event + fan + depth) := by
  let base := (phaseEvents (fun _ => false) enable event).length
  have address : ∀ time, event + fan ≤ time →
      clockSpec fan
        (fun clock => (phaseEvents (fun _ => false) enable clock).length % depth) 0 time =
        (base + (time - fan - event)) % depth := by
    intro time after
    have active : fan ≤ time := by omega
    simp only [clockSpec, ButterflyDirectFamily.clockSpecification, active, ite_true]
    have history := suffix_phase_length enable event service (time - fan - event)
    rw [show event + (time - fan - event) = time - fan by omega] at history
    rw [history]
  have write : ∀ time, event + fan ≤ time → clockSpec fan enable false time = true := by
    intro time after
    simp only [clockSpec, ButterflyDirectFamily.clockSpecification,
      show fan ≤ time by omega, ite_true]
    exact service _ (by omega)
  unfold RamService
  dsimp only
  apply last_writer_latest _ _ _ (event + fan)
  · exact write _ (by omega)
  · rw [address (event + fan) (by omega), address (event + fan + depth) (by omega)]
    simp only [show event + fan - fan - event = 0 by omega,
      show event + fan + depth - fan - event = depth by omega,
      Nat.add_zero, Nat.add_mod_right]
  · omega
  · intro time lower upper
    rw [address time (by omega), address (event + fan + depth) (by omega)]
    rw [show event + fan + depth - fan - event = depth by omega, Nat.add_mod_right]
    exact mod_shift_ne depth base (time - fan - event) (by omega) (by omega)

theorem clock_enabled_suffix (latency start : Nat) (enable : Nat → Bool)
    (service : ∀ time, start ≤ time → enable time = true) (time : Nat)
    (after : start + latency ≤ time) : clockSpec latency enable false time = true := by
  simp only [clockSpec, ButterflyDirectFamily.clockSpecification,
    show latency ≤ time by omega, ite_true]
  exact service _ (by omega)

theorem front_enable_suffix (stage : Config) (input : Nat → Blocks.FftStageNFamily.Input)
    (start : Nat) (service : ∀ time, start ≤ time → inputEnable stage input time = true)
    (time : Nat) (after : start + stage.fan + stage.bram ≤ time) :
    frontEnableSpec stage input time = true := by
  cases async : stage.source.async with
  | false => simp [frontEnableSpec, async]
  | true =>
      simp only [frontEnableSpec, async, ite_true]
      exact clock_enabled_suffix (stage.fan + stage.bram) start
        (inputEnable stage input) service time (by omega)

/-- Every late first-buffer output names a genuine accepted input.  The
register queue and read-before-write RAM cases preserve their own delays. -/
theorem first_buffer_fresh_origin (stage : Config)
    (input : Nat → Blocks.FftStageNFamily.Input) (start time : Nat)
    (service : ∀ clock, start ≤ clock → inputEnable stage input clock = true)
    (after : start + stage.fan + stage.bram + stage.depth ≤ time) :
    ∃ origin, (firstBufferSpec stage input time).origin = some origin ∧ start ≤ origin.clock := by
  cases storage : effectiveBram stage.source with
  | false =>
      let event := time - (stage.fan + stage.depth)
      have eventAfter : start ≤ event := by dsimp [event]; omega
      have arrive : event + stage.fan + stage.depth = time := by dsimp [event]; omega
      have serviced : Blocks.BiplexCoreFamily.FirstBufferService stage input event time := by
        simp only [Blocks.BiplexCoreFamily.FirstBufferService, storage,
          Bool.false_eq_true, ite_false]
        rw [← arrive]
        exact queue_suffix_service stage.depth (event + stage.fan) stage.positiveDepth
          (frontEnableSpec stage input) (by
            intro clock clockAfter
            exact front_enable_suffix stage input start service clock (by dsimp [event] at *; omega))
      exact ⟨⟨event, true⟩,
        Blocks.BiplexCoreFamily.first_buffer_service_progress stage input event time serviced,
        eventAfter⟩
  | true =>
      let event := time - (stage.fan + stage.depth + stage.bram)
      have eventAfter : start ≤ event := by dsimp [event]; omega
      have arrive : event + stage.fan + stage.depth + stage.bram = time := by dsimp [event]; omega
      have serviced : Blocks.BiplexCoreFamily.FirstBufferService stage input event time := by
        simp only [Blocks.BiplexCoreFamily.FirstBufferService, storage, ite_true]
        refine ⟨event + stage.fan + stage.depth, arrive.symm, ?_⟩
        exact ram_suffix_service stage.depth stage.fan event stage.positiveDepth
          (inputEnable stage input) (fun clock clockAfter => service clock (by omega))
      exact ⟨⟨event, true⟩,
        Blocks.BiplexCoreFamily.first_buffer_service_progress stage input event time serviced,
        eventAfter⟩

def lowerFreshLatency (stage : Config) : Nat :=
  stage.fan + stage.bram + stage.depth + stage.mux

theorem lower_fresh_origin (stage : Config) (policy : Policy)
    (input : Nat → Blocks.FftStageNFamily.Input) (start time : Nat)
    (service : ∀ clock, start ≤ clock → inputEnable stage input clock = true)
    (after : start + lowerFreshLatency stage ≤ time) :
    ∃ origin, (lowerSpec stage policy input time).origin = some origin ∧ start ≤ origin.clock := by
  let sample := time - stage.mux
  have sampleAfter : start + stage.fan + stage.bram + stage.depth ≤ sample := by
    dsimp [sample, lowerFreshLatency] at *
    omega
  have arrive : sample + stage.mux = time := by
    dsimp [sample, lowerFreshLatency] at *
    omega
  rw [← arrive, lowerSpec, service_clock_spec_delivery]
  cases selected : selectedUpper policy (phaseSpec stage input sample) with
  | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact first_buffer_fresh_origin stage input start sample service sampleAfter
  | true =>
      simp only [ite_true]
      let event := sample - (stage.fan + stage.bram)
      have eventAfter : start ≤ event := by dsimp [event]; omega
      have delivered := Blocks.BiplexCoreFamily.direct_service_progress stage input event
      rw [show event + (stage.fan + stage.bram) = sample by dsimp [event]; omega] at delivered
      exact ⟨⟨event, false⟩, delivered, eventAfter⟩

def frontBFreshLatency (stage : Config) : Nat :=
  lowerFreshLatency stage + (stage.fan + stage.bram)

theorem front_b_fresh_origin (stage : Config) (policy : Policy)
    (input : Nat → Blocks.FftStageNFamily.Input) (start time : Nat)
    (service : ∀ clock, start ≤ clock → inputEnable stage input clock = true)
    (after : start + frontBFreshLatency stage ≤ time) :
    ∃ origin, ((frontSpecification stage policy input).b time).origin = some origin ∧
      start ≤ origin.clock := by
  let sample := time - (stage.fan + stage.bram)
  have sampleAfter : start + lowerFreshLatency stage ≤ sample := by
    dsimp [sample, frontBFreshLatency] at *
    omega
  have arrive : sample + (stage.fan + stage.bram) = time := by
    dsimp [sample, frontBFreshLatency] at *
    omega
  change (∃ origin,
    (clockSpec (stage.fan + stage.bram) (lowerSpec stage policy input) zeroToken time).origin =
      some origin ∧ start ≤ origin.clock)
  rw [← arrive, service_clock_spec_delivery]
  exact lower_fresh_origin stage policy input start sample service sampleAfter

def FreshSuffix (threshold : Nat) (trace : CoreTrace) : Prop :=
  ∃ start, ∀ time, start ≤ time → ∀ second,
    (Blocks.BiplexCoreFamily.selectedWord (trace.values time) second).isSome = true ∧
      FreshLineage threshold (trace.lineage time second)

def EnabledSuffix (async : Bool) (trace : CoreTrace) : Prop :=
  async = true → ∃ start, ∀ time, start ≤ time → (trace.values time).valid = some (some true)

theorem stage_numeric_present (stage : Config) (policy : Policy)
    (coefficients : CoefficientData stage) (total : FftDirectFamily.TotalChild stage.butterfly)
    (input : Nat → Blocks.FftStageNFamily.Input) (event : Nat) :
    (Blocks.FftStageNFamily.execute stage policy coefficients input
      (event + arithmeticLatency stage coefficients)).plus.isSome = true ∧
    (Blocks.FftStageNFamily.execute stage policy coefficients input
      (event + arithmeticLatency stage coefficients)).minus.isSome = true := by
  obtain ⟨plus, minus, hp, hm⟩ := FftDirectFamily.child_outputs_present stage.butterfly total
    coefficients (butterflyInput (executeFront stage policy input)) event
  have plusPresent : (Blocks.FftStageNFamily.execute stage policy coefficients input
      (event + arithmeticLatency stage coefficients)).plus = some plus := by
    simpa only [Blocks.FftStageNFamily.execute, observe, arithmeticLatency,
      Nat.add_assoc] using hp
  have minusPresent : (Blocks.FftStageNFamily.execute stage policy coefficients input
      (event + arithmeticLatency stage coefficients)).minus = some minus := by
    simpa only [Blocks.FftStageNFamily.execute, observe, arithmeticLatency,
      Nat.add_assoc] using hm
  constructor
  · simp only [plusPresent, Option.isSome_some]
  · simp only [minusPresent, Option.isSome_some]

theorem connected_enable_suffix (stage : Config) (async : Bool)
    (aligned : stage.source.async = async) (shift : Nat → Nat) (previous : CoreTrace)
    (upstream : EnabledSuffix async previous) :
    ∃ start, ∀ time, start ≤ time →
      inputEnable stage (Blocks.BiplexCoreFamily.connect async shift previous.values) time = true := by
  cases async with
  | false =>
      refine ⟨0, ?_⟩
      intro time _
      simp only [inputEnable, aligned, Bool.false_eq_true, ite_false]
  | true =>
      obtain ⟨start, service⟩ := upstream rfl
      refine ⟨start, ?_⟩
      intro time after
      simp only [inputEnable, aligned, ite_true, Blocks.BiplexCoreFamily.connect,
        service time after, Option.getD_some]

theorem stage_enabled_suffix (stage : Config) (policy : Policy)
    (coefficients : CoefficientData stage) (async : Bool)
    (aligned : stage.source.async = async) (shift : Nat → Nat) (previous : CoreTrace)
    (upstream : EnabledSuffix async previous) :
    EnabledSuffix async
      (Blocks.BiplexCoreFamily.executeStage stage policy coefficients async shift previous) := by
  intro active
  obtain ⟨start, service⟩ := upstream active
  refine ⟨start + coreStageControlLatency stage coefficients, ?_⟩
  intro time after
  let event := time - coreStageControlLatency stage coefficients
  have eventAfter : start ≤ event := by dsimp [event]; omega
  have delivered := core_stage_valid_delivery stage policy coefficients
    (Blocks.BiplexCoreFamily.connect async shift previous.values) (aligned.trans active) event
  rw [show event + coreStageControlLatency stage coefficients = time by dsimp [event]; omega] at delivered
  simpa only [Blocks.BiplexCoreFamily.executeStage, Blocks.BiplexCoreFamily.connect,
    active, ite_true, service event eventAfter, Option.getD_some] using delivered

theorem stage_fresh_suffix (stage : Config) (policy : Policy)
    (coefficients : CoefficientData stage) (async : Bool)
    (aligned : stage.source.async = async) (total : FftDirectFamily.TotalChild stage.butterfly)
    (shift : Nat → Nat) (previous : CoreTrace) (threshold : Nat)
    (fresh : FreshSuffix threshold previous) (upstream : EnabledSuffix async previous) :
    FreshSuffix threshold
      (Blocks.BiplexCoreFamily.executeStage stage policy coefficients async shift previous) := by
  obtain ⟨knownAfter, known⟩ := fresh
  obtain ⟨enabledAfter, enabled⟩ := connected_enable_suffix stage async aligned shift previous upstream
  let start := max knownAfter enabledAfter
  let input := Blocks.BiplexCoreFamily.connect async shift previous.values
  refine ⟨start + frontBFreshLatency stage + arithmeticLatency stage coefficients, ?_⟩
  intro time after second
  let event := time - arithmeticLatency stage coefficients
  have eventAfter : start + frontBFreshLatency stage ≤ event := by dsimp [event]; omega
  have deliveredAt : event + arithmeticLatency stage coefficients = time := by dsimp [event]; omega
  have numeric := stage_numeric_present stage policy coefficients total input event
  rw [deliveredAt] at numeric
  obtain ⟨origin, originAt, freshOrigin⟩ := front_b_fresh_origin stage policy input start event
    (fun clock after => enabled clock (le_trans (Nat.le_max_right _ _) after)) eventAfter
  have prior := known origin.clock (le_trans (Nat.le_max_left _ _) freshOrigin) origin.secondInput
  constructor
  · cases second with
    | false =>
        simpa only [Blocks.BiplexCoreFamily.executeStage,
          Blocks.BiplexCoreFamily.selectedWord, Bool.false_eq_true, ite_false, input] using numeric.1
    | true =>
        simpa only [Blocks.BiplexCoreFamily.executeStage,
          Blocks.BiplexCoreFamily.selectedWord, ite_true, input] using numeric.2
  · change FreshLineage threshold
      (Blocks.BiplexCoreFamily.stageLineage stage policy coefficients input previous time second)
    rw [← deliveredAt, Blocks.BiplexCoreFamily.stage_lineage_delivery, originAt]
    apply Or.inr
    apply Or.inl
    simpa only [Blocks.BiplexCoreFamily.resolveOrigin, prior.1, ite_true] using prior.2

theorem cascade_fresh_suffix {stages : List Blocks.BiplexCoreFamily.StageConfig}
    (environment : Blocks.BiplexCoreFamily.Environment stages) (async : Bool)
    (aligned : ∀ stage ∈ stages, stage.source.async = async) (total : TotalCore stages)
    (shift : Nat → Nat) (previous : CoreTrace) (threshold : Nat)
    (fresh : FreshSuffix threshold previous) (upstream : EnabledSuffix async previous) :
    FreshSuffix threshold (Blocks.BiplexCoreFamily.cascade environment async shift previous) ∧
      EnabledSuffix async (Blocks.BiplexCoreFamily.cascade environment async shift previous) := by
  revert aligned total previous
  induction environment with
  | nil =>
      intro _ _ previous fresh upstream
      exact ⟨fresh, upstream⟩
  | @cons stage rest policy coefficients tail ih =>
      intro aligned total previous fresh upstream
      have stageAligned := aligned stage (by simp)
      have nextFresh := stage_fresh_suffix stage policy coefficients async stageAligned total.1
        shift previous threshold fresh upstream
      have nextEnabled := stage_enabled_suffix stage policy coefficients async stageAligned
        shift previous upstream
      exact ih (fun next member => aligned next (by simp [member])) total.2
        (Blocks.BiplexCoreFamily.executeStage stage policy coefficients async shift previous)
        nextFresh nextEnabled

end CoreService

/-- Every sufficiently late core word contains a root event at or after any
chosen threshold.  This is a theorem about actual arithmetic ancestry and
actual numerical presence, not merely later output timestamps.  The static
arithmetic test and eventual root enable service are the only premises. -/
theorem core_fresh_suffix (network : Network) (env : Environment network)
    (input : Nat → Input) (total : CoreService.TotalCore network.core.stages)
    (start : Nat) (service : ∀ time, start ≤ time → (input time).enable = true)
    (threshold : Nat) :
    CoreService.FreshSuffix threshold (coreTrace network env input) := by
  have source := Blocks.BiplexCoreFamily.resolve_source _ _ network.coreReady
  let seed := Blocks.BiplexCoreFamily.seedTrace network.core.source (coreInput network.source input)
  have fresh : CoreService.FreshSuffix threshold seed := by
    refine ⟨threshold, ?_⟩
    intro time after second
    constructor
    · cases second <;> rfl
    · exact after
  have enabled : CoreService.EnabledSuffix network.core.source.async seed := by
    intro active
    have parentAsync : network.source.async = true := by
      simpa only [source, coreParameters] using active
    refine ⟨start, ?_⟩
    intro time after
    simp only [seed, Blocks.BiplexCoreFamily.seedTrace, Blocks.BiplexCoreFamily.seedValues,
      coreInput, active, parentAsync, ite_true, service time after]
  exact (CoreService.cascade_fresh_suffix
    (Blocks.BiplexCoreFamily.normalizeEnvironment network.core.source.nInputs.toNat env.core)
    network.core.source.async (fun stage member => network.core.stage_async stage member)
    total (fun time => (coreInput network.source input time).shift) seed threshold fresh enabled).1

/-- All exhibited operational arithmetic classes satisfy the finite core
condition; therefore the root-freshness theorem has concrete inhabitants. -/
private theorem witness_core_total_keep (geometry : WitnessGeometry)
    (asynchronous twoStreams : Bool) :
    CoreService.TotalCore (witnessCore .keep geometry asynchronous twoStreams).stages := by
  cases geometry <;> cases asynchronous <;> cases twoStreams <;> decide +kernel

private theorem witness_core_total_half (geometry : WitnessGeometry)
    (asynchronous twoStreams : Bool) :
    CoreService.TotalCore (witnessCore .half geometry asynchronous twoStreams).stages := by
  cases geometry <;> cases asynchronous <;> cases twoStreams <;> decide +kernel

private theorem witness_core_total_dynamic (geometry : WitnessGeometry)
    (asynchronous twoStreams : Bool) :
    CoreService.TotalCore (witnessCore .dynamic geometry asynchronous twoStreams).stages := by
  cases geometry <;> cases asynchronous <;> cases twoStreams <;> decide +kernel

private theorem witness_core_total_grow (geometry : WitnessGeometry)
    (asynchronous twoStreams : Bool) :
    CoreService.TotalCore (witnessCore .grow geometry asynchronous twoStreams).stages := by
  cases geometry <;> cases asynchronous <;> cases twoStreams <;> decide +kernel

private theorem witness_core_total_saturate (geometry : WitnessGeometry)
    (asynchronous twoStreams : Bool) :
    CoreService.TotalCore (witnessCore .saturate geometry asynchronous twoStreams).stages := by
  cases geometry <;> cases asynchronous <;> cases twoStreams <;> decide +kernel

private theorem witness_core_total_roundInf (geometry : WitnessGeometry)
    (asynchronous twoStreams : Bool) :
    CoreService.TotalCore (witnessCore .roundInf geometry asynchronous twoStreams).stages := by
  cases geometry <;> cases asynchronous <;> cases twoStreams <;> decide +kernel

theorem witness_core_total (mode : WitnessArithmetic) (geometry : WitnessGeometry)
    (asynchronous twoStreams : Bool) :
    CoreService.TotalCore (witnessCore mode geometry asynchronous twoStreams).stages := by
  cases mode with
  | keep => exact witness_core_total_keep geometry asynchronous twoStreams
  | half => exact witness_core_total_half geometry asynchronous twoStreams
  | dynamic => exact witness_core_total_dynamic geometry asynchronous twoStreams
  | grow => exact witness_core_total_grow geometry asynchronous twoStreams
  | saturate => exact witness_core_total_saturate geometry asynchronous twoStreams
  | roundInf => exact witness_core_total_roundInf geometry asynchronous twoStreams

theorem witness_core_fresh_suffix (mode : WitnessArithmetic) (geometry : WitnessGeometry)
    (asynchronous unscramble twoStreams : Bool)
    (env : Environment (witnessNetwork mode geometry asynchronous unscramble twoStreams))
    (input : Nat → Input) (start threshold : Nat)
    (service : ∀ time, start ≤ time → (input time).enable = true) :
    CoreService.FreshSuffix threshold
      (coreTrace (witnessNetwork mode geometry asynchronous unscramble twoStreams) env input) := by
  exact core_fresh_suffix _ env input (witness_core_total mode geometry asynchronous twoStreams)
    start service threshold

end Casper.FftFamily
