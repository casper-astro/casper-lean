import CasperLean.Core.Ports
import CasperLean.Mathlib
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# `casper_library_sources/pure_tone_gen`

The pinned library contains a Simulink time-based Sin source, amplitude 0.9,
zero bias/phase, connected directly to Out1. It has no input or control ports.
This module gives a computable symbolic rotation interpreter and proves its
exact-real interpretation against an independent sine-wave specification.
Neither raw MATLAB evaluation nor binary64/vendor execution is a Lean theorem.
In particular division in the denotation is totalized Real division; the
source-specialization theorems explicitly require the relevant denominators.
-/

namespace CasperLean.PureToneGen

/-- Finite symbolic arithmetic. Parameters may denote any real numbers. -/
inductive Expr where
  | integer (value : Int)
  | parameter (index : Nat)
  | pi
  | add (left right : Expr)
  | sub (left right : Expr)
  | mul (left right : Expr)
  | div (left right : Expr)
  | sin (argument : Expr)
  | cos (argument : Expr)
  deriving DecidableEq, Repr

/-- Exact mathematical interpretation, separate from executable syntax. -/
noncomputable def Expr.denote (environment : Nat → ℝ) : Expr → ℝ
  | .integer value => value
  | .parameter index => environment index
  | .pi => Real.pi
  | .add left right => left.denote environment + right.denote environment
  | .sub left right => left.denote environment - right.denote environment
  | .mul left right => left.denote environment * right.denote environment
  | .div left right => left.denote environment / right.denote environment
  | .sin argument => Real.sin (argument.denote environment)
  | .cos argument => Real.cos (argument.denote environment)

def zero : Expr := .integer 0
def one : Expr := .integer 1
def amplitude : Expr := .div (.integer 9) (.integer 10)

@[simp] theorem denote_zero (environment : Nat → ℝ) :
    zero.denote environment = 0 := by simp [zero, Expr.denote]

@[simp] theorem denote_one (environment : Nat → ℝ) :
    one.denote environment = 1 := by simp [one, Expr.denote]

@[simp] theorem denote_amplitude (environment : Nat → ℝ) :
    amplitude.denote environment = (9 / 10 : ℝ) := by
  norm_num [amplitude, Expr.denote]

/-- Resolved sample-time modes. A periodic clock retains its offset. -/
inductive Clock where
  | periodic (period offset : Expr)
  | inherited
  | constant
  | continuous
  | fixedInMinorStep
  deriving DecidableEq, Repr

/-- One output port can carry a scalar or a one-dimensional real vector. -/
inductive OutputShape : Nat → Type where
  | scalar : OutputShape 1
  | vector (width : Nat) : OutputShape width

structure Circuit (width : Nat) where
  frequency : Fin width → Expr
  clock : Clock
  shape : OutputShape width

/-- The source has exactly these two nodes and this one direct wire. -/
structure Structure where
  sourceSID : Nat
  outputSID : Nat
  sourceName : String
  outputName : String
  sourcePrimitive : String
  outputPrimitive : String
  inputPorts : Nat
  outputPorts : Nat
  sourceOutputPort : Nat
  destinationInputPort : Nat
  timeBased : Bool
  simulationTime : Bool
  vectorParameters1D : Bool
  gain : Expr
  bias : Expr
  phase : Expr
  deriving DecidableEq, Repr

def circuitStructure : Structure :=
  { sourceSID := 28168, outputSID := 28169
    sourceName := "Sine Wave", outputName := "Out1"
    sourcePrimitive := "Sin", outputPrimitive := "Outport"
    inputPorts := 0, outputPorts := 1
    sourceOutputPort := 1, destinationInputPort := 1
    timeBased := true, simulationTime := true, vectorParameters1D := true
    gain := amplitude, bias := zero, phase := zero }

/-- Literal MATLAB operator order: `(d * pi / N) * k`. -/
def sourceFrequency (demux fftChannels toneChannel : Expr) : Expr :=
  .mul (.div (.mul demux .pi) fftChannels) toneChannel

/-- Literal syntax only; `1/0` is MATLAB Inf, not Real zero. -/
def sourcePeriod (demux : Expr) : Expr := .div one demux

def buildVector {width : Nat} (demux fftChannels : Expr)
    (toneChannels : Fin width → Expr) (clock : Clock) : Circuit width :=
  { frequency := fun i => sourceFrequency demux fftChannels (toneChannels i)
    clock := clock, shape := .vector width }

def buildScalar (demux fftChannels toneChannel : Expr) (clock : Clock) : Circuit 1 :=
  { frequency := fun _ => sourceFrequency demux fftChannels toneChannel
    clock := clock, shape := .scalar }

def defaultCircuit : Circuit 1 :=
  buildScalar (.integer 8) (.integer 1024) (.integer 3)
    (.periodic (sourcePeriod (.integer 8)) zero)

theorem generated_structure :
    circuitStructure.sourceSID = 28168 ∧ circuitStructure.outputSID = 28169 ∧
    circuitStructure.sourceName = "Sine Wave" ∧ circuitStructure.outputName = "Out1" ∧
    circuitStructure.inputPorts = 0 ∧ circuitStructure.outputPorts = 1 ∧
    circuitStructure.sourcePrimitive = "Sin" ∧
    circuitStructure.outputPrimitive = "Outport" ∧
    circuitStructure.sourceOutputPort = 1 ∧
    circuitStructure.destinationInputPort = 1 ∧
    circuitStructure.gain = amplitude ∧ circuitStructure.bias = zero ∧
    circuitStructure.phase = zero ∧ circuitStructure.timeBased = true ∧
    circuitStructure.simulationTime = true ∧
    circuitStructure.vectorParameters1D = true := by decide

theorem clock_coverage (clock : Clock) :
    (∃ period offset, clock = .periodic period offset) ∨
    clock = .inherited ∨ clock = .constant ∨ clock = .continuous ∨
    clock = .fixedInMinorStep := by
  cases clock <;> simp

theorem shape_coverage {width : Nat} (shape : OutputShape width) :
    (width = 1) ∨ shape = .vector width := by
  cases shape
  · exact Or.inl rfl
  · exact Or.inr rfl

structure Oscillator where
  sine : Expr
  cosine : Expr
  deriving DecidableEq, Repr

def initialOscillator : Oscillator :=
  ⟨.sin circuitStructure.phase, .cos circuitStructure.phase⟩

/-- Exact symbolic version of the time-based discrete Sin rotation recurrence. -/
def rotate (frequency previousTime currentTime : Expr) (state : Oscillator) : Oscillator :=
  let delta := Expr.mul frequency (.sub currentTime previousTime)
  { sine := .add (.mul state.sine (.cos delta)) (.mul state.cosine (.sin delta))
    cosine := .sub (.mul state.cosine (.cos delta)) (.mul state.sine (.sin delta)) }

structure State (width : Nat) where
  previousTime : Expr
  nextEvent : Nat
  oscillator : Fin width → Oscillator

def initialState (width : Nat) : State width :=
  { previousTime := zero, nextEvent := 0, oscillator := fun _ => initialOscillator }

structure Event (width : Nat) where
  identity : Nat
  timestamp : Expr
  payload : Fin width → Expr

def Event.payloadList {width : Nat} (event : Event width) : List Expr :=
  List.ofFn event.payload

@[ext] structure SemanticEvent (width : Nat) where
  identity : Nat
  timestamp : ℝ
  payload : Fin width → ℝ

noncomputable def Event.denote {width : Nat} (environment : Nat → ℝ)
    (event : Event width) : SemanticEvent width :=
  { identity := event.identity
    timestamp := event.timestamp.denote environment
    payload := fun i => (event.payload i).denote environment }

def advance {width : Nat} (circuit : Circuit width) (state : State width)
    (timestamp : Expr) : State width :=
  { previousTime := timestamp
    nextEvent := state.nextEvent + 1
    oscillator := fun i =>
      rotate (circuit.frequency i) state.previousTime timestamp (state.oscillator i) }

/-- The two represented primitive nodes; the sole wire feeds Sin directly to Out1. -/
inductive Node where
  | sine
  | outport
  deriving DecidableEq, Repr

def wireSource : Node := .sine

def sourceValue {width : Nat} (state : State width) : Fin width → Expr :=
  fun i => .add (.mul circuitStructure.gain (state.oscillator i).sine) circuitStructure.bias

/-- Evaluate the zero-latency wire and Outport; neither changes a sample or its lane. -/
def nodeValue {width : Nat} (state : State width) : Node → (Fin width → Expr)
  | .sine => sourceValue state
  | .outport => match wireSource with
    | .sine => sourceValue state
    | .outport => fun _ => zero

def emit {width : Nat} (identity : Nat) (state : State width) : Event width :=
  { identity := identity, timestamp := state.previousTime
    payload := nodeValue state .outport }

theorem outport_reads_source {width : Nat} (state : State width) :
    nodeValue state .outport = nodeValue state .sine := rfl

theorem represented_graph_composition {width : Nat} (identity : Nat)
    (state : State width) (lane : Fin width) :
    (emit identity state).payload lane =
      .add (.mul circuitStructure.gain (state.oscillator lane).sine) circuitStructure.bias ∧
    (emit identity state).identity = identity ∧
    (emit identity state).timestamp = state.previousTime := by
  exact ⟨rfl, rfl, rfl⟩

/-- Process one serviced simulation-time observation, including the first hit. -/
def tick {width : Nat} (circuit : Circuit width) (state : State width)
    (timestamp : Expr) : State width × Event width :=
  let next := advance circuit state timestamp
  (next, emit state.nextEvent next)

/-- A finite execution; its prefixes are consistent for unbounded operation. -/
def runFrom {width : Nat} (circuit : Circuit width) (state : State width) :
    List Expr → State width × List (Event width)
  | [] => (state, [])
  | timestamp :: rest =>
      let next := tick circuit state timestamp
      let tail := runFrom circuit next.1 rest
      (tail.1, next.2 :: tail.2)

def run {width : Nat} (circuit : Circuit width) (timestamps : List Expr) :
    State width × List (Event width) :=
  runFrom circuit (initialState width) timestamps

/-- Independent public contract: a closed-form sine at absolute simulation time. -/
noncomputable def specifiedEvent {width : Nat} (circuit : Circuit width)
    (environment : Nat → ℝ) (identity : Nat) (timestamp : Expr) : SemanticEvent width :=
  { identity := identity
    timestamp := timestamp.denote environment
    payload := fun i => (9 / 10 : ℝ) *
      Real.sin ((circuit.frequency i).denote environment * timestamp.denote environment) }

noncomputable def specificationFrom {width : Nat} (circuit : Circuit width)
    (environment : Nat → ℝ) (identity : Nat) : List Expr → List (SemanticEvent width)
  | [] => []
  | timestamp :: rest => specifiedEvent circuit environment identity timestamp ::
      specificationFrom circuit environment (identity + 1) rest

noncomputable def specification {width : Nat} (circuit : Circuit width)
    (environment : Nat → ℝ) (timestamps : List Expr) : List (SemanticEvent width) :=
  specificationFrom circuit environment 0 timestamps

def StateInvariant {width : Nat} (circuit : Circuit width)
    (environment : Nat → ℝ) (state : State width) : Prop :=
  ∀ i,
    (state.oscillator i).sine.denote environment =
      Real.sin ((circuit.frequency i).denote environment * state.previousTime.denote environment) ∧
    (state.oscillator i).cosine.denote environment =
      Real.cos ((circuit.frequency i).denote environment * state.previousTime.denote environment)

theorem initial_invariant {width : Nat} (circuit : Circuit width)
    (environment : Nat → ℝ) : StateInvariant circuit environment (initialState width) := by
  intro i
  simp [initialState, initialOscillator, circuitStructure, Expr.denote, zero]

theorem rotate_correct (environment : Nat → ℝ) (frequency previousTime currentTime : Expr)
    (state : Oscillator) (angle : ℝ)
    (hs : state.sine.denote environment = Real.sin angle)
    (hc : state.cosine.denote environment = Real.cos angle) :
    (rotate frequency previousTime currentTime state).sine.denote environment =
        Real.sin (angle + frequency.denote environment *
          (currentTime.denote environment - previousTime.denote environment)) ∧
    (rotate frequency previousTime currentTime state).cosine.denote environment =
        Real.cos (angle + frequency.denote environment *
          (currentTime.denote environment - previousTime.denote environment)) := by
  simp [rotate, Expr.denote, hs, hc, Real.sin_add, Real.cos_add]

theorem advance_invariant {width : Nat} (circuit : Circuit width)
    (environment : Nat → ℝ) (state : State width) (timestamp : Expr)
    (invariant : StateInvariant circuit environment state) :
    StateInvariant circuit environment (advance circuit state timestamp) := by
  intro i
  have h := rotate_correct environment (circuit.frequency i) state.previousTime timestamp
    (state.oscillator i)
    ((circuit.frequency i).denote environment * state.previousTime.denote environment)
    (invariant i).1 (invariant i).2
  have angle :
      (circuit.frequency i).denote environment * state.previousTime.denote environment +
        (circuit.frequency i).denote environment *
          (timestamp.denote environment - state.previousTime.denote environment) =
      (circuit.frequency i).denote environment * timestamp.denote environment := by ring
  simpa only [advance, angle] using h

theorem tick_correct {width : Nat} (circuit : Circuit width)
    (environment : Nat → ℝ) (state : State width) (timestamp : Expr)
    (invariant : StateInvariant circuit environment state) :
    (tick circuit state timestamp).2.denote environment =
      specifiedEvent circuit environment state.nextEvent timestamp := by
  have next := advance_invariant circuit environment state timestamp invariant
  apply SemanticEvent.ext
  · rfl
  · rfl
  · funext i
    simp only [tick, emit, nodeValue, wireSource, sourceValue, Event.denote, specifiedEvent,
      circuitStructure, Expr.denote, denote_amplitude, denote_zero, add_zero]
    rw [(next i).1]
    rfl

theorem runFrom_correct {width : Nat} (circuit : Circuit width)
    (environment : Nat → ℝ) (state : State width) (timestamps : List Expr)
    (invariant : StateInvariant circuit environment state) :
    ((runFrom circuit state timestamps).2.map (Event.denote environment) =
      specificationFrom circuit environment state.nextEvent timestamps) ∧
    StateInvariant circuit environment (runFrom circuit state timestamps).1 := by
  induction timestamps generalizing state with
  | nil => exact ⟨rfl, invariant⟩
  | cons timestamp rest ih =>
      have next := advance_invariant circuit environment state timestamp invariant
      have tail := ih (advance circuit state timestamp) next
      constructor
      · simp only [runFrom, tick, List.map_cons, specificationFrom]
        rw [show (emit state.nextEvent (advance circuit state timestamp)).denote environment =
            specifiedEvent circuit environment state.nextEvent timestamp from
          tick_correct circuit environment state timestamp invariant]
        simpa only [advance] using congrArg
          (fun xs => specifiedEvent circuit environment state.nextEvent timestamp :: xs) tail.1
      · exact tail.2

/-- Complete values, absolute times and event identities for every finite history. -/
theorem run_correct {width : Nat} (circuit : Circuit width)
    (environment : Nat → ℝ) (timestamps : List Expr) :
    (run circuit timestamps).2.map (Event.denote environment) =
      specification circuit environment timestamps :=
  (runFrom_correct circuit environment (initialState width) timestamps
    (initial_invariant circuit environment)).1

/-- Internal sine and cosine state are proved, not assumed child contracts. -/
theorem run_state_correct {width : Nat} (circuit : Circuit width)
    (environment : Nat → ℝ) (timestamps : List Expr) :
    StateInvariant circuit environment (run circuit timestamps).1 :=
  (runFrom_correct circuit environment (initialState width) timestamps
    (initial_invariant circuit environment)).2

def eventIds (first : Nat) : Nat → List Nat
  | 0 => []
  | count + 1 => first :: eventIds (first + 1) count

theorem runFrom_length {width : Nat} (circuit : Circuit width)
    (state : State width) (timestamps : List Expr) :
    (runFrom circuit state timestamps).2.length = timestamps.length := by
  induction timestamps generalizing state with
  | nil => rfl
  | cons timestamp rest ih => simp [runFrom, ih]

theorem run_length {width : Nat} (circuit : Circuit width) (timestamps : List Expr) :
    (run circuit timestamps).2.length = timestamps.length :=
  runFrom_length circuit (initialState width) timestamps

theorem runFrom_nextEvent {width : Nat} (circuit : Circuit width)
    (state : State width) (timestamps : List Expr) :
    (runFrom circuit state timestamps).1.nextEvent = state.nextEvent + timestamps.length := by
  induction timestamps generalizing state with
  | nil => simp [runFrom]
  | cons timestamp rest ih =>
      simpa [runFrom, tick, advance, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        ih (advance circuit state timestamp)

theorem run_nextEvent {width : Nat} (circuit : Circuit width) (timestamps : List Expr) :
    (run circuit timestamps).1.nextEvent = timestamps.length := by
  simpa [run, initialState] using runFrom_nextEvent circuit (initialState width) timestamps

theorem runFrom_ids {width : Nat} (circuit : Circuit width)
    (state : State width) (timestamps : List Expr) :
    (runFrom circuit state timestamps).2.map Event.identity =
      eventIds state.nextEvent timestamps.length := by
  induction timestamps generalizing state with
  | nil => rfl
  | cons timestamp rest ih => simp [runFrom, tick, emit, advance, eventIds, ih]

theorem run_ids {width : Nat} (circuit : Circuit width) (timestamps : List Expr) :
    (run circuit timestamps).2.map Event.identity = eventIds 0 timestamps.length :=
  runFrom_ids circuit (initialState width) timestamps

theorem eventIds_bounds {first count event : Nat} (member : event ∈ eventIds first count) :
    first ≤ event ∧ event < first + count := by
  induction count generalizing first with
  | zero => simp [eventIds] at member
  | succ count ih =>
      simp only [eventIds, List.mem_cons] at member
      rcases member with equal | member
      · omega
      · have bounds := ih member
        omega

theorem eventIds_nodup (first count : Nat) : (eventIds first count).Nodup := by
  induction count generalizing first with
  | zero => simp [eventIds]
  | succ count ih =>
      rw [eventIds, List.nodup_cons]
      constructor
      · intro member
        have bounds := eventIds_bounds member
        omega
      · exact ih (first + 1)

theorem eventIds_ordered (first count : Nat) : (eventIds first count).Pairwise (· < ·) := by
  induction count generalizing first with
  | zero => simp [eventIds]
  | succ count ih =>
      rw [eventIds, List.pairwise_cons]
      constructor
      · intro event member
        have bounds := eventIds_bounds member
        omega
      · exact ih (first + 1)

theorem run_no_duplicates {width : Nat} (circuit : Circuit width) (timestamps : List Expr) :
    ((run circuit timestamps).2.map Event.identity).Nodup := by
  rw [run_ids]
  exact eventIds_nodup 0 timestamps.length

theorem run_ordered {width : Nat} (circuit : Circuit width) (timestamps : List Expr) :
    ((run circuit timestamps).2.map Event.identity).Pairwise (· < ·) := by
  rw [run_ids]
  exact eventIds_ordered 0 timestamps.length

theorem runFrom_stamps {width : Nat} (circuit : Circuit width)
    (state : State width) (timestamps : List Expr) :
    (runFrom circuit state timestamps).2.map Event.timestamp = timestamps := by
  induction timestamps generalizing state with
  | nil => rfl
  | cons timestamp rest ih => simp [runFrom, tick, emit, advance, ih]

theorem run_stamps {width : Nat} (circuit : Circuit width) (timestamps : List Expr) :
    (run circuit timestamps).2.map Event.timestamp = timestamps :=
  runFrom_stamps circuit (initialState width) timestamps

theorem run_output_shape {width : Nat} (event : Event width) :
    event.payloadList.length = width := by simp [Event.payloadList]

theorem runFrom_append {width : Nat} (circuit : Circuit width) (state : State width)
    (first second : List Expr) :
    runFrom circuit state (first ++ second) =
      let pre := runFrom circuit state first
      let suffix := runFrom circuit pre.1 second
      (suffix.1, pre.2 ++ suffix.2) := by
  induction first generalizing state with
  | nil => rfl
  | cons timestamp rest ih => simp [runFrom, ih]

/-- Arbitrary finite prefixes extend without rewriting an already emitted event. -/
theorem run_append {width : Nat} (circuit : Circuit width) (first second : List Expr) :
    run circuit (first ++ second) =
      let pre := run circuit first
      let suffix := runFrom circuit pre.1 second
      (suffix.1, pre.2 ++ suffix.2) :=
  runFrom_append circuit (initialState width) first second

theorem prefix_consistency {width : Nat} (circuit : Circuit width) (first second : List Expr) :
    ∃ suffix, (run circuit (first ++ second)).2 = (run circuit first).2 ++ suffix := by
  refine ⟨(runFrom circuit (run circuit first).1 second).2, ?_⟩
  rw [run_append]

/-- Source production needs a serviced observation; there is no output backpressure. -/
theorem progress {width : Nat} (circuit : Circuit width) (timestamps : List Expr)
    (serviced : timestamps ≠ []) : (run circuit timestamps).2 ≠ [] := by
  intro empty
  have length := run_length circuit timestamps
  rw [empty] at length
  exact serviced (List.length_eq_zero_iff.mp length.symm)

theorem output_bound {width : Nat} (circuit : Circuit width) (environment : Nat → ℝ)
    (identity : Nat) (timestamp : Expr) (lane : Fin width) :
    |(specifiedEvent circuit environment identity timestamp).payload lane| ≤ (9 / 10 : ℝ) := by
  dsimp [specifiedEvent]
  rw [abs_mul]
  have h := Real.abs_sin_le_one
    ((circuit.frequency lane).denote environment * timestamp.denote environment)
  have positive : (0 : ℝ) ≤ 9 / 10 := by norm_num
  rw [abs_of_nonneg positive]
  simpa using mul_le_mul_of_nonneg_left h positive

/-- Between serviced hits the discrete interpreter holds its last state/output. -/
theorem held_output_correct {width : Nat} (circuit : Circuit width)
    (environment : Nat → ℝ) (timestamps : List Expr) (lane : Fin width) :
    ((emit (run circuit timestamps).1.nextEvent (run circuit timestamps).1).payload lane).denote
      environment = (9 / 10 : ℝ) * Real.sin
        ((circuit.frequency lane).denote environment *
          (run circuit timestamps).1.previousTime.denote environment) := by
  simp only [emit, nodeValue, wireSource, sourceValue, circuitStructure, Expr.denote,
    denote_amplitude, denote_zero, add_zero]
  rw [(run_state_correct circuit environment timestamps lane).1]

theorem eventIds_length (first count : Nat) : (eventIds first count).length = count := by
  induction count generalizing first with
  | zero => rfl
  | succ count ih => simp [eventIds, ih]

def periodicTime (period offset : Expr) (index : Nat) : Expr :=
  .add offset (.mul (.integer (Int.ofNat index)) period)

def periodicTimes (period offset : Expr) (count : Nat) : List Expr :=
  (eventIds 0 count).map (periodicTime period offset)

theorem periodicTimes_length (period offset : Expr) (count : Nat) :
    (periodicTimes period offset count).length = count := by
  simp [periodicTimes, eventIds_length]

theorem productive_periodic_witness {width : Nat} (circuit : Circuit width)
    (period offset : Expr) (count : Nat) :
    (run circuit (periodicTimes period offset count)).2.length = count := by
  rw [run_length, periodicTimes_length]

theorem productive_other_clock_witness {width : Nat} (circuit : Circuit width)
    (timestamp : Expr) :
    (run circuit [timestamp]).2.length = 1 ∧
      (run circuit [timestamp]).2.map Event.timestamp = [timestamp] := by
  simp [run_length, run_stamps]

/-- The finite-real scalar demultiplex parameter is never silently made natural. -/
theorem source_scalar_partition (demux : ℝ) :
    demux = 0 ∨ demux = -1 ∨ 0 < demux ∨ (demux < 0 ∧ demux ≠ -1) := by
  by_cases zeroCase : demux = 0
  · exact Or.inl zeroCase
  by_cases inheritedCase : demux = -1
  · exact Or.inr (Or.inl inheritedCase)
  rcases lt_or_gt_of_ne zeroCase with negative | positive
  · exact Or.inr (Or.inr (Or.inr ⟨negative, inheritedCase⟩))
  · exact Or.inr (Or.inr (Or.inl positive))

theorem positive_scalar_period (demux : ℝ) (positive : 0 < demux) :
    0 < 1 / demux := one_div_pos.mpr positive

theorem inherited_scalar_period : (1 : ℝ) / (-1) = -1 := by norm_num

theorem invalid_scalar_period (demux : ℝ) (negative : demux < 0)
    (notInherited : demux ≠ -1) : 1 / demux < 0 ∧ (1 / demux : ℝ) ≠ -1 := by
  constructor
  · exact one_div_neg.mpr negative
  · intro equal
    have nonzero : demux ≠ 0 := ne_of_lt negative
    have multiplied := congrArg (fun x : ℝ => x * demux) equal
    field_simp [nonzero] at multiplied
    apply notInherited
    linarith

/-- No mask positivity/integrality validation is imposed on FFT/tone numbers. -/
theorem scalar_sample_phase (demux fftChannels toneChannel sample : ℝ)
    (demuxNonzero : demux ≠ 0) :
    ((demux * Real.pi / fftChannels) * toneChannel) * (sample / demux) =
      Real.pi * toneChannel * sample / fftChannels := by
  by_cases fftZero : fftChannels = 0
  · simp [fftZero]
  · field_simp [demuxNonzero, fftZero]
    <;> ring

theorem source_sample_contract (environment : Nat → ℝ)
    (demux fftChannels toneChannel : Expr) (sample : Nat)
    (demuxNonzero : demux.denote environment ≠ 0)
    (_fftChannelsNonzero : fftChannels.denote environment ≠ 0) :
    (specifiedEvent
      (buildScalar demux fftChannels toneChannel
        (.periodic (sourcePeriod demux) zero)) environment sample
      (.div (.integer (Int.ofNat sample)) demux)).payload ⟨0, by decide⟩ =
    (9 / 10 : ℝ) * Real.sin
      (Real.pi * toneChannel.denote environment * (sample : ℝ) /
        fftChannels.denote environment) := by
  dsimp [specifiedEvent, buildScalar, sourceFrequency, Expr.denote]
  rw [scalar_sample_phase _ _ _ _ demuxNonzero]
  simp

theorem constant_dc (environment : Nat → ℝ) (fftChannels toneChannel timestamp : Expr)
    (identity : Nat) (_fftChannelsNonzero : fftChannels.denote environment ≠ 0) :
    (specifiedEvent (buildScalar zero fftChannels toneChannel .constant)
      environment identity timestamp).payload ⟨0, by decide⟩ = 0 := by
  simp [specifiedEvent, buildScalar, sourceFrequency, Expr.denote, zero]

theorem zero_tone (environment : Nat → ℝ) (demux fftChannels timestamp : Expr)
    (identity : Nat) (clock : Clock) (_fftChannelsNonzero : fftChannels.denote environment ≠ 0) :
    (specifiedEvent (buildScalar demux fftChannels zero clock)
      environment identity timestamp).payload ⟨0, by decide⟩ = 0 := by
  simp [specifiedEvent, buildScalar, sourceFrequency, Expr.denote, zero]

theorem negative_frequency (frequency timestamp : ℝ) :
    (9 / 10 : ℝ) * Real.sin ((-frequency) * timestamp) =
      -((9 / 10 : ℝ) * Real.sin (frequency * timestamp)) := by
  rw [neg_mul, Real.sin_neg, mul_neg]

theorem startup_zero {width : Nat} (circuit : Circuit width) (environment : Nat → ℝ)
    (lane : Fin width) :
    (specifiedEvent circuit environment 0 zero).payload lane = 0 := by
  simp [specifiedEvent]

/-- A quarter-turn witness detects the literal pi factor and a one-hit latency. -/
theorem literal_pi_witness :
    (9 / 10 : ℝ) * Real.sin (Real.pi * 1 * 1 / 2) = 9 / 10 ∧
    (9 / 10 : ℝ) * Real.sin ((2 * Real.pi) * 1 * 1 / 2) = 0 := by
  constructor
  · norm_num [Real.sin_pi_div_two]
  · have h : (2 * Real.pi) * 1 * 1 / 2 = Real.pi := by ring
    rw [h, Real.sin_pi, mul_zero]

theorem nonzero_start_witness (environment : Nat → ℝ) :
    (specifiedEvent (buildScalar (.integer 1) (.integer 2) (.integer 1)
      (.periodic one (.integer 1))) environment 0 (.integer 1)).payload ⟨0, by decide⟩ =
      9 / 10 := by
  norm_num [specifiedEvent, buildScalar, sourceFrequency, Expr.denote, Real.sin_pi_div_two]

/-- Shape zero is an explicit ideal-model extension, not a native-success claim. -/
theorem empty_vector_shape (circuit : Circuit 0) (timestamps : List Expr)
    (event : Event 0) :
    event.payloadList = [] ∧ (run circuit timestamps).2.length = timestamps.length := by
  constructor
  · apply List.length_eq_zero_iff.mp
    exact run_output_shape event
  · exact run_length circuit timestamps

end CasperLean.PureToneGen

namespace CasperLean.PureToneGen
namespace Simulink
open Casper.Simulink

def inputs : Ports := empty
def outputs (ty : Casper.HW.Ty) : Ports := noSync (single ty)

def source (d f k : Expr) := buildScalar d f k (.periodic (sourcePeriod d) zero)
def stamp (d : Expr) (t : Nat) : Expr := .div (.integer (Int.ofNat t)) d

/-- The source is real-valued. Its consumer supplies the wire encoding. -/
noncomputable def block (ty : Casper.HW.Ty) (encode : ℝ → BitVec ty.w)
    (env : Nat → ℝ) (d f k : Expr) : SimulinkBlock inputs (outputs ty) :=
  ⟨fun _ t =>
    let c := source d f k
    let state := (run c ((List.range t).map (stamp d))).1
    let event := (tick c state (stamp d t)).2.denote env
    ⟨fun _ => encode (event.payload ⟨0, by decide⟩), false⟩⟩

theorem spec (ty : Casper.HW.Ty) (encode : ℝ → BitVec ty.w) (env : Nat → ℝ)
    (d f k : Expr) (hd : d.denote env ≠ 0) (hf : f.denote env ≠ 0)
    (x : Stream inputs) (t : Nat) :
    ((block ty encode env d f k).run x t).data () =
      encode (9 / 10 * Real.sin (Real.pi * k.denote env * t / f.denote env)) := by
  let c := source d f k
  let times := (List.range t).map (stamp d)
  have he := tick_correct c env _ (stamp d t) (run_state_correct c env times)
  change encode (((tick c (run c times).1 (stamp d t)).2.denote env).payload ⟨0, by decide⟩) = _
  rw [he]
  exact congrArg encode (source_sample_contract env d f k t hd hf)

end Simulink
end CasperLean.PureToneGen
