import CasperLean.Blocks.PureToneGen

/-! Clock scheduling, source specializations and nonvacuity for PureToneGen.

Periodic offsets are resolved first-hit times. A surrounding simulation must
resolve its starting index/offset before supplying this model. Inherited hits,
continuous observations, and major-step observations are distinct environmental
services. They are not imaginary input ports on the CASPER subsystem.
-/

namespace CasperLean.PureToneGen

structure Service where
  startTime : Expr
  inheritedHits : List Expr
  continuousObservations : List Expr
  majorStepObservations : List Expr
  deriving DecidableEq, Repr

def emptyService : Service := ⟨zero, [], [], []⟩

/-- Executable clock semantics. Constant sample time produces only its initial hit. -/
def scheduledTimes (clock : Clock) (service : Service) (budget : Nat) : List Expr :=
  match clock with
  | .periodic period offset => periodicTimes period offset budget
  | .constant => if budget = 0 then [] else [service.startTime]
  | .inherited => service.inheritedHits.take budget
  | .continuous => service.continuousObservations.take budget
  | .fixedInMinorStep => service.majorStepObservations.take budget

def scheduledRun {width : Nat} (circuit : Circuit width) (service : Service)
    (budget : Nat) : State width × List (Event width) :=
  run circuit (scheduledTimes circuit.clock service budget)

def chronological (environment : Nat → ℝ) (timestamps : List Expr) : Prop :=
  timestamps.Pairwise (fun first second => first.denote environment ≤ second.denote environment)

/-- Clock legality constrains scheduling, never the desired sine output behavior. -/
def LegalService (environment : Nat → ℝ) (clock : Clock) (service : Service) : Prop :=
  match clock with
  | .periodic period _ => 0 < period.denote environment
  | .constant => True
  | .inherited => chronological environment service.inheritedHits
  | .continuous => chronological environment service.continuousObservations
  | .fixedInMinorStep => chronological environment service.majorStepObservations

theorem scheduled_run_correct {width : Nat} (circuit : Circuit width)
    (environment : Nat → ℝ) (service : Service) (budget : Nat) :
    (scheduledRun circuit service budget).2.map (Event.denote environment) =
      specification circuit environment (scheduledTimes circuit.clock service budget) :=
  run_correct circuit environment _

theorem scheduled_timing {width : Nat} (circuit : Circuit width)
    (service : Service) (budget : Nat) :
    (scheduledRun circuit service budget).2.map Event.timestamp =
      scheduledTimes circuit.clock service budget := run_stamps circuit _

theorem scheduled_count {width : Nat} (circuit : Circuit width)
    (service : Service) (budget : Nat) :
    (scheduledRun circuit service budget).2.length =
      match circuit.clock with
      | .periodic _ _ => budget
      | .constant => if budget = 0 then 0 else 1
      | .inherited => min budget service.inheritedHits.length
      | .continuous => min budget service.continuousObservations.length
      | .fixedInMinorStep => min budget service.majorStepObservations.length := by
  rw [scheduledRun, run_length]
  cases clockEq : circuit.clock with
  | periodic period offset => simp [scheduledTimes, clockEq, periodicTimes_length]
  | constant =>
      by_cases empty : budget = 0 <;> simp [scheduledTimes, clockEq, empty]
  | inherited => simp [scheduledTimes, clockEq]
  | continuous => simp [scheduledTimes, clockEq]
  | fixedInMinorStep => simp [scheduledTimes, clockEq]

theorem periodic_time_denote (environment : Nat → ℝ) (period offset : Expr) (index : Nat) :
    (periodicTime period offset index).denote environment =
      offset.denote environment + (index : ℝ) * period.denote environment := by
  simp [periodicTime, Expr.denote]

theorem periodic_time_strict (environment : Nat → ℝ) (period offset : Expr)
    (periodPositive : 0 < period.denote environment) (first second : Nat)
    (ordered : first < second) :
    (periodicTime period offset first).denote environment <
      (periodicTime period offset second).denote environment := by
  rw [periodic_time_denote, periodic_time_denote]
  have orderReal : (first : ℝ) < (second : ℝ) := by exact_mod_cast ordered
  exact (add_lt_add_iff_left _).mpr (mul_lt_mul_of_pos_right orderReal periodPositive)

theorem periodic_time_delta (environment : Nat → ℝ) (period offset : Expr) (index : Nat) :
    (periodicTime period offset (index + 1)).denote environment -
      (periodicTime period offset index).denote environment = period.denote environment := by
  simp only [periodic_time_denote, Nat.cast_add, Nat.cast_one]
  ring

theorem constant_initial_only {width : Nat} (circuit : Circuit width)
    (clockIsConstant : circuit.clock = .constant) (service : Service) (budget : Nat) :
    scheduledRun circuit service (budget + 1) = run circuit [service.startTime] := by
  simp [scheduledRun, scheduledTimes, clockIsConstant]

theorem constant_no_further_events {width : Nat} (circuit : Circuit width)
    (clockIsConstant : circuit.clock = .constant) (service : Service) (first second : Nat) :
    scheduledRun circuit service (first + 1) = scheduledRun circuit service (second + 1) := by
  rw [constant_initial_only circuit clockIsConstant,
    constant_initial_only circuit clockIsConstant]

theorem clock_zero_budget {width : Nat} (circuit : Circuit width) (service : Service) :
    scheduledRun circuit service 0 = (initialState width, []) := by
  cases clockEq : circuit.clock <;>
    simp [scheduledRun, scheduledTimes, clockEq, periodicTimes, eventIds, run, runFrom]

theorem specificationFrom_enumerated {width : Nat} (circuit : Circuit width)
    (environment : Nat → ℝ) (timestampAt : Nat → Expr) (first count : Nat) :
    specificationFrom circuit environment first ((eventIds first count).map timestampAt) =
      (eventIds first count).map
        (fun index => specifiedEvent circuit environment index (timestampAt index)) := by
  induction count generalizing first with
  | zero => rfl
  | succ count ih => simp [eventIds, specificationFrom, ih]

noncomputable def sourceSample {width : Nat} (environment : Nat → ℝ)
    (demux fftChannels : Expr) (toneChannels : Fin width → Expr) (index : Nat) :
    SemanticEvent width :=
  { identity := index
    timestamp := (index : ℝ) / demux.denote environment
    payload := fun lane => (9 / 10 : ℝ) * Real.sin
      (Real.pi * (toneChannels lane).denote environment * (index : ℝ) /
        fftChannels.denote environment) }

/-- Actual scheduled execution, specialized to the source mask expression, all lanes. -/
theorem source_scheduled_run_correct {width : Nat} (environment : Nat → ℝ)
    (demux fftChannels : Expr) (toneChannels : Fin width → Expr)
    (demuxPositive : 0 < demux.denote environment)
    (_fftChannelsNonzero : fftChannels.denote environment ≠ 0)
    (service : Service) (count : Nat) :
    (scheduledRun
      (buildVector demux fftChannels toneChannels (.periodic (sourcePeriod demux) zero))
      service count).2.map (Event.denote environment) =
      (eventIds 0 count).map (sourceSample environment demux fftChannels toneChannels) := by
  rw [scheduled_run_correct]
  change specificationFrom _ environment 0
    ((eventIds 0 count).map (periodicTime (sourcePeriod demux) zero)) = _
  rw [specificationFrom_enumerated]
  apply List.map_congr_left
  intro index _
  apply SemanticEvent.ext
  · rfl
  · simp [specifiedEvent, sourceSample, periodicTime, sourcePeriod, Expr.denote, zero, one,
      div_eq_mul_inv]
  · funext lane
    dsimp [specifiedEvent, sourceSample, buildVector, sourceFrequency]
    rw [periodic_time_denote]
    simp only [denote_zero, sourcePeriod, Expr.denote, denote_one, zero_add]
    rw [show (index : ℝ) * (1 / demux.denote environment) =
        (index : ℝ) / demux.denote environment by ring]
    rw [scalar_sample_phase _ _ _ _ (ne_of_gt demuxPositive)]

theorem runFrom_frequency_eq {width : Nat} (first second : Circuit width)
    (sameFrequency : first.frequency = second.frequency)
    (state : State width) (timestamps : List Expr) :
    runFrom first state timestamps = runFrom second state timestamps := by
  induction timestamps generalizing state with
  | nil => rfl
  | cons timestamp rest ih =>
      have advanceEq : advance first state timestamp = advance second state timestamp := by
        simp only [advance, sameFrequency]
      simp only [runFrom, tick, advanceEq, ih]

theorem run_frequency_eq {width : Nat} (first second : Circuit width)
    (sameFrequency : first.frequency = second.frequency) (timestamps : List Expr) :
    run first timestamps = run second timestamps :=
  runFrom_frequency_eq first second sameFrequency (initialState width) timestamps

theorem source_scalar_scheduled_run_correct (environment : Nat → ℝ)
    (demux fftChannels toneChannel : Expr)
    (demuxPositive : 0 < demux.denote environment)
    (fftChannelsNonzero : fftChannels.denote environment ≠ 0)
    (service : Service) (count : Nat) :
    (scheduledRun
      (buildScalar demux fftChannels toneChannel (.periodic (sourcePeriod demux) zero))
      service count).2.map (Event.denote environment) =
      (eventIds 0 count).map
        (sourceSample environment demux fftChannels (fun _ : Fin 1 => toneChannel)) := by
  have vector := source_scheduled_run_correct environment demux fftChannels
    (fun _ : Fin 1 => toneChannel) demuxPositive fftChannelsNonzero service count
  change (run (buildScalar demux fftChannels toneChannel
    (.periodic (sourcePeriod demux) zero)) (periodicTimes (sourcePeriod demux) zero count)).2.map
    (Event.denote environment) = _
  rw [run_frequency_eq
    (buildScalar demux fftChannels toneChannel (.periodic (sourcePeriod demux) zero))
    (buildVector demux fftChannels (fun _ : Fin 1 => toneChannel)
      (.periodic (sourcePeriod demux) zero)) rfl]
  exact vector

theorem productive_positive_witness (environment : Nat → ℝ)
    (demux fftChannels toneChannel : Expr)
    (demuxPositive : 0 < demux.denote environment)
    (_fftChannelsNonzero : fftChannels.denote environment ≠ 0) (count : Nat) :
    LegalService environment (.periodic (sourcePeriod demux) zero) emptyService ∧
    (scheduledRun
      (buildScalar demux fftChannels toneChannel (.periodic (sourcePeriod demux) zero))
      emptyService count).2.length = count := by
  constructor
  · simpa [LegalService, sourcePeriod, Expr.denote] using
      positive_scalar_period (demux.denote environment) demuxPositive
  · rw [scheduled_count]
    rfl

def productiveService : Service :=
  { startTime := one, inheritedHits := [zero, one]
    continuousObservations := [zero, one], majorStepObservations := [zero, one] }

/-- Each environment-serviced clock class has a legal two-observation execution. -/
theorem productive_resolved_clock_witness (environment : Nat → ℝ) :
    LegalService environment .inherited productiveService ∧
    LegalService environment .continuous productiveService ∧
    LegalService environment .fixedInMinorStep productiveService ∧
    (scheduledTimes .inherited productiveService 2).length = 2 ∧
    (scheduledTimes .continuous productiveService 2).length = 2 ∧
    (scheduledTimes .fixedInMinorStep productiveService 2).length = 2 ∧
    (scheduledTimes .constant productiveService 2).length = 1 := by
  norm_num [LegalService, chronological, productiveService, scheduledTimes]

theorem source_constant_run (environment : Nat → ℝ) (fftChannels toneChannel : Expr)
    (_fftChannelsNonzero : fftChannels.denote environment ≠ 0)
    (service : Service) (budget : Nat) :
    (scheduledRun (buildScalar zero fftChannels toneChannel .constant)
      service (budget + 1)).2.map (Event.denote environment) =
      [⟨0, service.startTime.denote environment, fun _ => 0⟩] := by
  rw [scheduled_run_correct]
  simp [buildScalar, scheduledTimes, specification, specificationFrom,
    specifiedEvent, sourceFrequency, Expr.denote, zero]

/-- All real lane vectors have an explicit parameter environment representation. -/
noncomputable def vectorEnvironment {width : Nat} (values : Fin width → ℝ) (index : Nat) : ℝ :=
  if inside : index < width then values ⟨index, inside⟩ else 0

theorem resolved_vector_representation {width : Nat} (values : Fin width → ℝ)
    (lane : Fin width) :
    (Expr.parameter lane.val).denote (vectorEnvironment values) = values lane := by
  simp [Expr.denote, vectorEnvironment, lane.isLt]

theorem specificationFrom_bound {width : Nat} (circuit : Circuit width)
    (environment : Nat → ℝ) (identity : Nat) (timestamps : List Expr)
    (event : SemanticEvent width) (member : event ∈ specificationFrom circuit environment identity timestamps)
    (lane : Fin width) : |event.payload lane| ≤ (9 / 10 : ℝ) := by
  induction timestamps generalizing identity with
  | nil => simp [specificationFrom] at member
  | cons timestamp rest ih =>
      simp only [specificationFrom, List.mem_cons] at member
      rcases member with equal | member
      · subst event
        exact output_bound circuit environment identity timestamp lane
      · exact ih (identity + 1) member

theorem run_output_bound {width : Nat} (circuit : Circuit width)
    (environment : Nat → ℝ) (timestamps : List Expr) (event : Event width)
    (member : event ∈ (run circuit timestamps).2) (lane : Fin width) :
    |(event.payload lane).denote environment| ≤ (9 / 10 : ℝ) := by
  have semanticMember : event.denote environment ∈ specification circuit environment timestamps := by
    rw [← run_correct]
    exact List.mem_map.mpr ⟨event, member, rfl⟩
  exact specificationFrom_bound circuit environment 0 timestamps
    (event.denote environment) semanticMember lane

def quarterTurnCircuit : Circuit 1 :=
  buildScalar one (.integer 2) one (.periodic one zero)

/-- The first nonzero-time hit is emitted immediately, at the literal pi frequency. -/
theorem actual_run_quarter_turn (environment : Nat → ℝ) :
    (run quarterTurnCircuit [one]).2.map (Event.denote environment) =
      [⟨0, 1, fun _ => (9 / 10 : ℝ)⟩] := by
  rw [run_correct]
  norm_num [specification, specificationFrom, specifiedEvent, quarterTurnCircuit,
    buildScalar, sourceFrequency, Expr.denote, one, Real.sin_pi_div_two]

def signedVectorCircuit : Circuit 2 :=
  buildVector one (.integer 2) (fun lane => if lane.val = 0 then one else .integer (-1))
    (.periodic one zero)

/-- Opposite signed lanes preserve their identity and sign at the first hit. -/
theorem actual_run_signed_vector (environment : Nat → ℝ) :
    (run signedVectorCircuit [one]).2.map (Event.denote environment) =
      [⟨0, 1, fun lane => if lane.val = 0 then (9 / 10 : ℝ) else -(9 / 10 : ℝ)⟩] := by
  rw [run_correct]
  simp only [specification, specificationFrom, List.cons.injEq, and_true]
  apply SemanticEvent.ext
  · rfl
  · simp [specifiedEvent, Expr.denote, one]
  · funext lane
    by_cases first : lane.val = 0
    · have firstLane : lane = 0 := Fin.ext first
      norm_num [specifiedEvent, signedVectorCircuit, buildVector, sourceFrequency,
        first, firstLane, Expr.denote, one, Real.sin_pi_div_two]
    · have angle : (Real.pi / 2) * (-1) * 1 = -(Real.pi / 2) := by ring
      have otherLane : lane ≠ 0 := fun equal => first (by simp [equal])
      norm_num [specifiedEvent, signedVectorCircuit, buildVector, sourceFrequency,
        first, otherLane, Expr.denote, one, angle, Real.sin_neg, Real.sin_pi_div_two]

end CasperLean.PureToneGen
