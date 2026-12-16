import CasperLean.Core.Ports
import CasperLean.Blocks.ButterflyDirectFamilyModel

/-!
The public contract is a relational network of independently specified child
arithmetic and direct clock-index formulas. It contains neither execute nor
any assumed child correctness law. Source resolution discharges every internal
configuration premise; the accepted twiddle contracts discharge their child
obligations for arbitrary input/control histories.
-/
namespace Casper.ButterflyDirectFamily

def NormalizationContract (converter : Option BusConvertFamily.Configuration)
    (input output : Option PackedWord) : Prop :=
  match converter with
  | none => output = input
  | some cv =>
      match input with
      | none => output = none
      | some word => ∃ observation, ConversionContract cv word observation ∧
          output = observation.data

def AbsentFlagContract (cv : BusConvertFamily.Configuration) (flags : Option (List Bool)) : Prop :=
  if cv.of then
    if ∀ lane ∈ cv.lanes,
        ConstantDetector lane then
      flags = some (List.replicate cv.lanes.length false)
    else flags = none
  else flags = some []

def FinalConversionContract (converter : Option BusConvertFamily.Configuration)
    (input : Option PackedWord) (output : ConvertedSample) : Prop :=
  match converter with
  | none => output.data = input ∧ output.flags = none
  | some cv =>
      match input with
      | none => output.data = none ∧ AbsentFlagContract cv output.flags
      | some word => ∃ observation, ConversionContract cv word observation ∧
          output.data = observation.data ∧ output.flags = some observation.flags

theorem normalization_contract (converter : Option BusConvertFamily.Configuration)
    (valid : ∀ cv, converter = some cv → BusConvertFamily.Valid cv)
    (input : Option PackedWord) :
    NormalizationContract converter input (normalization converter input) := by
  cases hc : converter with
  | none => rfl
  | some cv =>
      cases input with
      | none => rfl
      | some word => exact ⟨numericConvert cv word,
          numericConvert_contract cv (valid cv hc) word, rfl⟩

theorem absent_flags_contract (cv : BusConvertFamily.Configuration) :
    AbsentFlagContract cv (absentInputFlags cv) := by
  unfold AbsentFlagContract absentInputFlags
  cases ho : cv.of <;> simp [List.all_eq_true]

theorem final_conversion_contract (c : Config) (input : Option PackedWord) :
    FinalConversionContract c.converter input (finalConversion c.converter input) := by
  cases hc : c.converter with
  | none => exact ⟨rfl, rfl⟩
  | some cv =>
      cases input with
      | none => exact ⟨rfl, absent_flags_contract cv⟩
      | some word => exact ⟨numericConvert cv word,
          numericConvert_contract cv (config_converter_valid c cv hc) word, rfl, rfl⟩

/-- The mux samples the shift after the alignment delay and fanout tree. -/
def ScalingContract (c : Config) (input : Nat → Input) (t : Nat)
    (before after : Option PackedWord) : Prop :=
  if clockSpecification (selectCycles c) (fun s => (input s).shift) false t then
    NormalizationContract c.norm1 before after
  else NormalizationContract c.norm0 before after

theorem scaling_contract (c : Config) (input : Nat → Input)
    (words : Nat → Option PackedWord) (t : Nat) :
    ScalingContract c input t (words t) (scaledTrace c input words t) := by
  unfold ScalingContract scaledTrace shiftSelect
  rw [pipeline_contract]
  split
  · exact normalization_contract c.norm1 (config_norm1_valid c) (words t)
  · exact normalization_contract c.norm0 (config_norm0_valid c) (words t)

def OverflowSpecification (c : Config) (converted : Nat → ConvertedSample)
    (t : Nat) : Option PackedWord :=
  match c.converter with
  | none => some ⟨c.source.nInputs.toNat, 0⟩
  | some _ => clockSpecification 1
      (fun k => (clockSpecification (conversionCycles c)
        (fun s => (converted s).flags) (flagFill c) k).map
          (fun flags => ⟨c.source.nInputs.toNat,
            packFlags ((List.range c.source.nInputs.toNat).map fun i =>
              flags.getD (2 * i) false || flags.getD (2 * i + 1) false ||
              flags.getD (2 * c.source.nInputs.toNat + 2 * i) false ||
              flags.getD (2 * c.source.nInputs.toNat + 2 * i + 1) false)⟩))
      (some ⟨c.source.nInputs.toNat, 0⟩) t

structure StageContract (c : Config) (input : Nat → Input)
    (twiddle : Nat → TwiddleOutput) (stages : Trace) : Prop where
  twiddleIdentity : stages.twiddle = twiddle
  plus : ∀ t, BusAddsubFamily.PublicContract (plusCircuit c) (adderInputs twiddle) t
    (stages.plus t)
  minus : ∀ t, BusAddsubFamily.PublicContract (minusCircuit c) (adderInputs twiddle) t
    (stages.minus t)
  concatenation : ∀ t, stages.concatenated t =
    concatenate (plusCircuit c).outputWidth (minusCircuit c).outputWidth
      (stages.plus t).data (stages.minus t).data
  scaling : ∀ t, ScalingContract c input t (stages.concatenated t) (stages.scaled t)
  selection : ∀ t, stages.selected t =
    clockSpecification (muxCycles c) stages.scaled (normalizationFill c) t
  conversion : ∀ t, FinalConversionContract c.converter (stages.selected t)
    (stages.converted t)
  dataRegisters : ∀ t, stages.data t = clockSpecification (conversionCycles c)
    (fun s => (stages.converted s).data) (conversionFill c) t
  overflow : ∀ t, stages.overflow t = OverflowSpecification c stages.converted t

structure OutputContract (c : Config) (stages : Trace) (t : Nat) (output : Output) : Prop where
  plus : output.plus = (stages.data t).map
    (fun w => ⟨publicBusWidth c,
      (w.bits / 2 ^ (w.width - publicBusWidth c)) % 2 ^ publicBusWidth c⟩)
  minus : output.minus = (stages.data t).map
    (fun w => ⟨publicBusWidth c,
      (w.bits / 2 ^ (w.width - 2 * publicBusWidth c)) % 2 ^ publicBusWidth c⟩)
  overflow : output.overflow = stages.overflow t
  sync : output.sync = clockSpecification (controlTailCycles c)
    (fun s => (stages.twiddle s).sync) (some false) t
  valid : output.valid = if c.source.async then some
    (clockSpecification (controlTailCycles c)
      (fun s => (stages.twiddle s).valid.getD none) (some false) t) else none

def FamilyContract (c : Config) (data : TwiddleEnvironment c.twiddle)
    (input : Nat → Input) (output : Nat → Output) : Prop :=
  ∃ stages, TwiddleContract c data input stages.twiddle ∧
    StageContract c input stages.twiddle stages ∧
    ∀ t, OutputContract c stages t (output t)

theorem plus_contract (c : Config) (twiddle : Nat → TwiddleOutput) (t : Nat) :
    BusAddsubFamily.PublicContract (plusCircuit c) (adderInputs twiddle) t
      (plusTrace c twiddle t) :=
  (BusAddsubFamily.generated_circuit_contract (adderParameters c.source false)
    c.plus c.plusReady (adderInputs twiddle) t).2.2.2

theorem minus_contract (c : Config) (twiddle : Nat → TwiddleOutput) (t : Nat) :
    BusAddsubFamily.PublicContract (minusCircuit c) (adderInputs twiddle) t
      (minusTrace c twiddle t) :=
  (BusAddsubFamily.generated_circuit_contract (adderParameters c.source true)
    c.minus c.minusReady (adderInputs twiddle) t).2.2.2

theorem overflow_contract (c : Config) (converted : Nat → ConvertedSample) (t : Nat) :
    overflowTrace c converted t = OverflowSpecification c converted t := by
  cases hc : c.converter <;>
    simp only [overflowTrace, OverflowSpecification, hc, pipeline_contract]
  rfl

theorem trace_contract (c : Config) (input : Nat → Input) (twiddle : Nat → TwiddleOutput) :
    StageContract c input twiddle (traceAfterTwiddle c input twiddle) := by
  constructor
  · rfl
  · exact plus_contract c twiddle
  · exact minus_contract c twiddle
  · intro t; rfl
  · exact scaling_contract c input _
  · intro t; exact pipeline_contract _ _ _ t
  · intro t; exact final_conversion_contract c _
  · intro t; exact pipeline_contract _ _ _ t
  · exact overflow_contract c _

theorem observation_contract (c : Config) (input : Nat → Input)
    (twiddle : Nat → TwiddleOutput) (t : Nat) :
    OutputContract c (traceAfterTwiddle c input twiddle) t
      (executeAfterTwiddle c input twiddle t) := by
  constructor
  · rfl
  · rfl
  · rfl
  · exact pipeline_contract _ _ _ t
  · unfold executeAfterTwiddle publicObservation
    simp only [pipeline_contract]
    rfl

/-- Complete independent public contract for every resolved configuration,
every resolved coefficient environment and every unbounded legal input history.
Config contains only successful source/child resolver equations, never output
correctness assumptions. -/
theorem family_contract (c : Config) (data : TwiddleEnvironment c.twiddle)
    (input : Nat → Input) : FamilyContract c data input (execute c data input) := by
  exact ⟨trace c data input, executeTwiddle_contract c data input,
    trace_contract c input (executeTwiddle c data input),
    observation_contract c input (executeTwiddle c data input)⟩

theorem represented_circuit_contract (c : Config) (data : TwiddleEnvironment c.twiddle)
    (input : Nat → Input) :
    FamilyContract c data input ((compileCircuit c).execute data input) :=
  family_contract c data input

theorem resolved_family_contract (p : Parameters) (c : Config)
    (_resolved : resolve p = .ready c) (data : TwiddleEnvironment c.twiddle)
    (input : Nat → Input) : FamilyContract c data input (execute c data input) :=
  family_contract c data input

theorem plus_and_minus_are_clocked (c : Config) (twiddle : Nat → TwiddleOutput) :
    BusAddsubFamily.circuitEnable (plusCircuit c) (adderInputs twiddle) = (fun _ => true) ∧
    BusAddsubFamily.circuitEnable (minusCircuit c) (adderInputs twiddle) = (fun _ => true) := by
  constructor <;> simp [BusAddsubFamily.circuitEnable, adderInputs]

theorem adder_latencies_agree (c : Config) :
    c.minus.latency + 2 * c.minus.pipeline = adderCycles c := by
  rcases config_plus_metadata c with ⟨hp, hpp, _⟩
  rcases config_minus_metadata c with ⟨hm, hmp, _⟩
  simp [adderCycles, hp, hpp, hm, hmp]

theorem plus_delivery (c : Config) (twiddle : Nat → TwiddleOutput) (event : Nat) :
    (plusTrace c twiddle (event + adderCycles c)).data =
      BusAddsubFamily.evalBus (plusCircuit c) ((twiddle event).a, (twiddle event).b) := by
  exact BusAddsubFamily.generated_continuous_delivery (adderParameters c.source false)
    c.plus c.plusReady (adderInputs twiddle) event (plus_and_minus_are_clocked c twiddle).1

theorem minus_delivery (c : Config) (twiddle : Nat → TwiddleOutput) (event : Nat) :
    (minusTrace c twiddle (event + adderCycles c)).data =
      BusAddsubFamily.evalBus (minusCircuit c) ((twiddle event).a, (twiddle event).b) := by
  have h := BusAddsubFamily.generated_continuous_delivery (adderParameters c.source true)
    c.minus c.minusReady (adderInputs twiddle) event (plus_and_minus_are_clocked c twiddle).2
  simpa only [adder_latencies_agree c, minusTrace, minusCircuit,
    BusAddsubFamily.circuitInput, adderInputs] using h

/-- Independent relation for the numerical event selected by the two adder
operand buses. Each scalar arithmetic and converter clause is relational. -/
def SampleContract (c : Config) (shift : Bool) (a b : Option Nat)
    (result : ConvertedSample) : Prop :=
  ∃ plus minus combined scaled,
    BusAddsubFamily.BusNumericalContract (plusCircuit c) (a, b) plus ∧
    BusAddsubFamily.BusNumericalContract (minusCircuit c) (a, b) minus ∧
    combined = concatenate (plusCircuit c).outputWidth (minusCircuit c).outputWidth plus minus ∧
    NormalizationContract (if shift then c.norm1 else c.norm0) combined scaled ∧
    FinalConversionContract c.converter scaled result

def sampleConversion (c : Config) (shift : Bool) (a b : Option Nat) : ConvertedSample :=
  let combined := concatenate (plusCircuit c).outputWidth (minusCircuit c).outputWidth
    (BusAddsubFamily.evalBus (plusCircuit c) (a, b))
    (BusAddsubFamily.evalBus (minusCircuit c) (a, b))
  finalConversion c.converter
    (if shift then normalization c.norm1 combined else normalization c.norm0 combined)

theorem sample_contract (c : Config) (shift : Bool) (a b : Option Nat) :
    SampleContract c shift a b (sampleConversion c shift a b) := by
  let combined := concatenate (plusCircuit c).outputWidth (minusCircuit c).outputWidth
    (BusAddsubFamily.evalBus (plusCircuit c) (a, b))
    (BusAddsubFamily.evalBus (minusCircuit c) (a, b))
  let scaled := if shift then normalization c.norm1 combined else normalization c.norm0 combined
  refine ⟨BusAddsubFamily.evalBus (plusCircuit c) (a, b),
    BusAddsubFamily.evalBus (minusCircuit c) (a, b), combined, scaled,
    BusAddsubFamily.evalBus_contract _ _, BusAddsubFamily.evalBus_contract _ _, rfl, ?_, ?_⟩
  · cases shift with
    | false => exact normalization_contract c.norm0 (config_norm0_valid c) _
    | true => exact normalization_contract c.norm1 (config_norm1_valid c) _
  · exact final_conversion_contract c _

/-- Event data traverses both adder pipelines, the source mux, and conversion.
The selector belongs to the mux input clock event+A, including its fanout delay. -/
theorem downstream_data_delivery (c : Config) (input : Nat → Input)
    (twiddle : Nat → TwiddleOutput) (event : Nat) :
    (traceAfterTwiddle c input twiddle).data (event + dataTailCycles c) =
      (sampleConversion c (shiftSelect c input (event + adderCycles c))
        (twiddle event).a (twiddle event).b).data := by
  have ht : event + dataTailCycles c =
      (event + adderCycles c + muxCycles c) + conversionCycles c := by
    unfold dataTailCycles; omega
  change (pipeline (conversionCycles c)
    (fun t => (finalConversion c.converter
      (pipeline (muxCycles c)
        (scaledTrace c input (concatenatedTrace c (plusTrace c twiddle) (minusTrace c twiddle)))
        (normalizationFill c) t)).data)
    (conversionFill c) (event + dataTailCycles c)) = _
  rw [ht, pipeline_delivery, pipeline_delivery]
  simp only [scaledTrace, concatenatedTrace, plus_delivery, minus_delivery, sampleConversion]

theorem downstream_flag_delivery (c : Config) (cv : BusConvertFamily.Configuration)
    (hc : c.converter = some cv) (input : Nat → Input)
    (twiddle : Nat → TwiddleOutput) (event : Nat) :
    (traceAfterTwiddle c input twiddle).overflow (event + dataTailCycles c + 1) =
      (sampleConversion c (shiftSelect c input (event + adderCycles c))
        (twiddle event).a (twiddle event).b).flags.map
          (groupedOverflow c.source.nInputs.toNat) := by
  have ht : event + dataTailCycles c =
      (event + adderCycles c + muxCycles c) + conversionCycles c := by
    unfold dataTailCycles; omega
  change overflowTrace c
    (convertedTrace c (selectedTrace c input
      (concatenatedTrace c (plusTrace c twiddle) (minusTrace c twiddle))))
    (event + dataTailCycles c + 1) = _
  simp only [overflowTrace, hc, pipeline_delivery]
  rw [ht, pipeline_delivery]
  simp only [convertedTrace, selectedTrace, pipeline_delivery, scaledTrace,
    concatenatedTrace, plus_delivery, minus_delivery, sampleConversion]

theorem floating_overflow_per_input (c : Config) (hc : c.converter = none)
    (data : TwiddleEnvironment c.twiddle) (input : Nat → Input) (t : Nat) :
    (execute c data input t).overflow = some ⟨c.source.nInputs.toNat, 0⟩ := by
  simp [execute, executeAfterTwiddle, publicObservation, traceAfterTwiddle, overflowTrace, hc]

/-- Exact numeric specification at the unique downstream delivery clock.
Absent/error numerical values are retained; this theorem does not equate model
error absence with a hardware-valid signal. -/
theorem data_delivery (c : Config) (data : TwiddleEnvironment c.twiddle)
    (input : Nat → Input) (event : Nat) :
    ∃ result,
      SampleContract c
        (clockSpecification (selectCycles c) (fun s => (input s).shift) false
          (event + twiddleLatency c data + adderCycles c))
        (executeTwiddle c data input (event + twiddleLatency c data)).a
        (executeTwiddle c data input (event + twiddleLatency c data)).b result ∧
      (execute c data input
        (event + twiddleLatency c data + dataTailCycles c)).plus =
          splitPlus (publicBusWidth c) result.data ∧
      (execute c data input
        (event + twiddleLatency c data + dataTailCycles c)).minus =
          splitMinus (publicBusWidth c) result.data := by
  refine ⟨sampleConversion c
    (shiftSelect c input (event + twiddleLatency c data + adderCycles c))
    (executeTwiddle c data input (event + twiddleLatency c data)).a
    (executeTwiddle c data input (event + twiddleLatency c data)).b, ?_, ?_, ?_⟩
  · rw [← pipeline_contract]
    exact sample_contract c _ _ _
  · change splitPlus (publicBusWidth c)
      ((traceAfterTwiddle c input (executeTwiddle c data input)).data
        (event + twiddleLatency c data + dataTailCycles c)) = _
    rw [downstream_data_delivery]
  · change splitMinus (publicBusWidth c)
      ((traceAfterTwiddle c input (executeTwiddle c data input)).data
        (event + twiddleLatency c data + dataTailCycles c)) = _
    rw [downstream_data_delivery]

theorem contributors_delivery (c : Config) (twiddle : Nat → TwiddleOutput) (event : Nat) :
    contributors c twiddle (event + dataTailCycles c) =
      some ⟨event, (twiddle event).aOrigin,
        (twiddle event).bRealOrigin, (twiddle event).bImagOrigin⟩ := by
  unfold contributors
  rw [pipeline_compose, pipeline_compose]
  have hd : conversionCycles c + muxCycles c + adderCycles c = dataTailCycles c := by
    unfold dataTailCycles; omega
  rw [hd, pipeline_delivery]
  rfl

theorem no_event_loss (c : Config) (data : TwiddleEnvironment c.twiddle)
    (input : Nat → Input) (event : Nat) :
    contributors c (executeTwiddle c data input)
      (event + twiddleLatency c data + dataTailCycles c) =
        some ⟨event + twiddleLatency c data, some event, some event, some event⟩ := by
  rw [contributors_delivery]
  rcases twiddle_delivery_origins c data input event with ⟨ha, hr, hi⟩
  simp only [ha, hr, hi]

theorem contributors_clock_identity (c : Config) (twiddle : Nat → TwiddleOutput)
    (t : Nat) (event : Contributors) (h : contributors c twiddle t = some event) :
    event.twiddleClock + dataTailCycles c = t ∧
    event.a = (twiddle event.twiddleClock).aOrigin ∧
    event.bReal = (twiddle event.twiddleClock).bRealOrigin ∧
    event.bImag = (twiddle event.twiddleClock).bImagOrigin := by
  unfold contributors at h
  rw [pipeline_compose, pipeline_compose, pipeline_contract] at h
  unfold clockSpecification at h
  split at h
  next ht =>
    simp only [contributingInput, Option.some.injEq] at h
    subst event
    refine ⟨?_, rfl, rfl, rfl⟩
    dsimp only
    unfold dataTailCycles
    omega
  next ht => cases h

theorem event_identity (c : Config) (data : TwiddleEnvironment c.twiddle)
    (input : Nat → Input) (t : Nat) (origin : Contributors) (event : Nat)
    (h : contributors c (executeTwiddle c data input) t = some origin)
    (hb : origin.bReal = some event) :
    event + twiddleLatency c data + dataTailCycles c = t := by
  obtain ⟨hc, _, hr, _⟩ := contributors_clock_identity c _ t origin h
  have hh : (executeTwiddle c data input origin.twiddleClock).bRealOrigin = some event :=
    hr.symm.trans hb
  have ht := twiddleFor_origin_clock c.source c.twiddle data input origin.twiddleClock event hh
  change event + twiddleLatency c data = origin.twiddleClock at ht
  omega

theorem no_event_duplication (c : Config) (data : TwiddleEnvironment c.twiddle)
    (input : Nat → Input) (t u : Nat) (first second : Contributors) (event : Nat)
    (ht : contributors c (executeTwiddle c data input) t = some first)
    (hu : contributors c (executeTwiddle c data input) u = some second)
    (hf : first.bReal = some event) (hs : second.bReal = some event) : t = u := by
  have h1 := event_identity c data input t first event ht hf
  have h2 := event_identity c data input u second event hu hs
  omega

theorem event_ordering (c : Config) (data : TwiddleEnvironment c.twiddle)
    (input : Nat → Input) (t u : Nat) (first second : Contributors) (a b : Nat)
    (ht : contributors c (executeTwiddle c data input) t = some first)
    (hu : contributors c (executeTwiddle c data input) u = some second)
    (ha : first.bReal = some a) (hb : second.bReal = some b) : t < u ↔ a < b := by
  have h1 := event_identity c data input t first a ht ha
  have h2 := event_identity c data input u second b hu hb
  omega

theorem run_prefix (c : Config) (data : TwiddleEnvironment c.twiddle)
    (input : Nat → Input) (length : Nat) :
    run c data input (length + 1) = run c data input length ++ [execute c data input length] :=
  finiteRun_successor _ _

theorem run_length (c : Config) (data : TwiddleEnvironment c.twiddle)
    (input : Nat → Input) (length : Nat) : (run c data input length).length = length :=
  finiteRun_length _ _

theorem packFlags_bound (flags : List Bool) : packFlags flags < 2 ^ flags.length := by
  induction flags with
  | nil => decide
  | cons flag rest ih =>
      cases flag <;> simp [packFlags, Nat.pow_succ] <;> omega

theorem split_plus_shape (width : Nat) (input : Option PackedWord) (word : PackedWord)
    (h : splitPlus width input = some word) : word.width = width ∧ word.bits < 2 ^ width := by
  cases input with
  | none => cases h
  | some value =>
      simp only [splitPlus, Option.map_some, Option.some.injEq] at h
      subst word
      exact ⟨rfl, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

theorem split_minus_shape (width : Nat) (input : Option PackedWord) (word : PackedWord)
    (h : splitMinus width input = some word) : word.width = width ∧ word.bits < 2 ^ width := by
  cases input with
  | none => cases h
  | some value =>
      simp only [splitMinus, Option.map_some, Option.some.injEq] at h
      subst word
      exact ⟨rfl, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

theorem public_data_shape (c : Config) (data : TwiddleEnvironment c.twiddle)
    (input : Nat → Input) (t : Nat) (word : PackedWord) :
    ((execute c data input t).plus = some word →
      word.width = publicBusWidth c ∧ word.bits < 2 ^ publicBusWidth c) ∧
    ((execute c data input t).minus = some word →
      word.width = publicBusWidth c ∧ word.bits < 2 ^ publicBusWidth c) :=
  ⟨split_plus_shape _ _ word, split_minus_shape _ _ word⟩

theorem sideband_delivery (c : Config) (input : Nat → Input)
    (twiddle : Nat → TwiddleOutput) (event : Nat) :
    (executeAfterTwiddle c input twiddle (event + controlTailCycles c)).sync =
      (twiddle event).sync ∧
    (executeAfterTwiddle c input twiddle (event + controlTailCycles c)).valid =
      if c.source.async then some ((twiddle event).valid.getD none) else none := by
  constructor
  · exact pipeline_delivery _ _ _ _
  · cases ha : c.source.async <;>
      simp [executeAfterTwiddle, publicObservation, ha, pipeline_delivery]

theorem control_startup (c : Config) (input : Nat → Input)
    (twiddle : Nat → TwiddleOutput) (t : Nat) (h : t < controlTailCycles c) :
    (executeAfterTwiddle c input twiddle t).sync = some false ∧
    (executeAfterTwiddle c input twiddle t).valid =
      if c.source.async then some (some false) else none := by
  constructor
  · exact pipeline_startup _ _ _ _ h
  · cases ha : c.source.async <;>
      simp [executeAfterTwiddle, publicObservation, ha, pipeline_startup _ _ _ _ h]

theorem select_cycles_exact (c : Config) : selectCycles c = selectLatency c := by
  exact Nat.sub_add_cancel (Nat.min_le_left _ _)

/-- Independent per-cell specification. Incoming drivers are indexed by their
target pin in source order, beginning at one. The empty lists enumerate input
and constant cells even though no wire has those cells as a destination. -/
structure RequiredCell where
  node : Node
  inputs : List (Node × Nat)

def requiredCells (path : WiringPath) (async : Bool) : List RequiredCell :=
  [⟨.a, []⟩, ⟨.b, []⟩, ⟨.syncIn, []⟩, ⟨.shift, []⟩] ++
  (if async then [⟨.enable, []⟩] else []) ++
  [⟨.twiddle, [(.a, 1), (.b, 1), (.syncIn, 1)] ++ (if async then [(.enable, 1)] else [])⟩,
   ⟨.plus, [(.twiddle, 1), (.twiddle, 2)]⟩, ⟨.minus, [(.twiddle, 1), (.twiddle, 2)]⟩,
   ⟨.concat, [(.plus, 1), (.minus, 1)]⟩] ++
  (match path with
    | .floatPass => [⟨.terminator, [(.shift, 1)]⟩, ⟨.expand, [(.concat, 1)]⟩]
    | .staticKeep =>
        [⟨.terminator, [(.shift, 1)]⟩, ⟨.convert, [(.concat, 1)]⟩, ⟨.expand, [(.convert, 1)]⟩]
    | .staticHalf =>
        [⟨.terminator, [(.shift, 1)]⟩, ⟨.scale, [(.concat, 1)]⟩,
         ⟨.convert, [(.scale, 1)]⟩, ⟨.expand, [(.convert, 1)]⟩]
    | .dynamicDirect | .dynamicDelayed =>
        (if path = .dynamicDirect then [⟨.shiftReplicate, [(.shift, 1)]⟩]
          else [⟨.shiftDelay, [(.shift, 1)]⟩, ⟨.shiftReplicate, [(.shiftDelay, 1)]⟩]) ++
        [⟨.normalize0, [(.concat, 1)]⟩, ⟨.scale, [(.concat, 1)]⟩,
         ⟨.normalize1, [(.scale, 1)]⟩,
         ⟨.mux, [(.shiftReplicate, 1), (.normalize0, 1), (.normalize1, 1)]⟩,
         ⟨.convert, [(.mux, 1)]⟩, ⟨.expand, [(.convert, 1)]⟩]) ++
  [⟨.plusOut, [(.expand, 1)]⟩, ⟨.minusOut, [(.expand, 2)]⟩, ⟨.zero, []⟩] ++
  (if path = .floatPass then [⟨.overflowOut, [(.zero, 1)]⟩] else
    [⟨.munge, [(.convert, 2)]⟩, ⟨.relational, [(.zero, 1), (.munge, 1)]⟩,
     ⟨.overflowOut, [(.relational, 1)]⟩]) ++
  [⟨.delaySync, [(.twiddle, 3)]⟩, ⟨.syncOut, [(.delaySync, 1)]⟩] ++
  (if async then [⟨.delayValid, [(.twiddle, 4)]⟩, ⟨.validOut, [(.delayValid, 1)]⟩] else [])

def RequiredCell.drivers (cell : RequiredCell) : List Wire :=
  cell.inputs.zipIdx.map fun (fromPin, i) => ⟨fromPin.1, fromPin.2, cell.node, i + 1⟩

/-- Branch guards read directly from the parent drawing conditions. -/
def requiredPath (c : Config) : WiringPath :=
  if c.source.floating then .floatPass
  else if c.source.bitgrowth = false ∧ c.source.hardcodeShifts = false then
    if selectLatency c > effectiveFanLatency c then .dynamicDelayed else .dynamicDirect
  else if c.source.bitgrowth = false ∧ c.source.downshift = true then .staticHalf
  else .staticKeep

theorem wiring_path_source (c : Config) : wiringPath c = requiredPath c := by
  unfold wiringPath scaleMode requiredPath
  cases c.source.floating <;> cases c.source.bitgrowth <;>
    cases c.source.hardcodeShifts <;> cases c.source.downshift <;>
    simp [shiftDelayCycles, Nat.sub_pos_iff_lt]

def requiredNetlist (c : Config) : List RequiredCell :=
  requiredCells (requiredPath c) c.source.async

theorem generated_nodes_exact (c : Config) :
    (compileCircuit c).nodes = (requiredNetlist c).map RequiredCell.node := by
  change generatedNodes (wiringPath c) c.source.async = _
  unfold requiredNetlist
  rw [← wiring_path_source]
  cases wiringPath c <;> cases c.source.async <;> rfl

theorem generated_wires_exact (c : Config) :
    (compileCircuit c).wires = (requiredNetlist c).flatMap RequiredCell.drivers := by
  change generatedWires (wiringPath c) c.source.async = _
  unfold requiredNetlist
  rw [← wiring_path_source]
  cases wiringPath c <;> cases c.source.async <;> rfl

def OutputCount (async : Bool) : Node → Nat
  | .twiddle => if async then 4 else 3
  | .expand | .convert => 2
  | .plusOut | .minusOut | .overflowOut | .syncOut | .validOut | .terminator => 0
  | _ => 1

def endpointsPresent (nodes : List Node) (async : Bool) (w : Wire) : Prop :=
  w.source ∈ nodes ∧ w.destination ∈ nodes ∧
  0 < w.sourcePort ∧ w.sourcePort ≤ OutputCount async w.source ∧ 0 < w.destinationPort

instance endpointsDecidable (nodes : List Node) (async : Bool) (w : Wire) :
    Decidable (endpointsPresent nodes async w) := by
  unfold endpointsPresent
  infer_instance

theorem generated_wire_endpoints (c : Config) :
    ∀ w ∈ (compileCircuit c).wires, endpointsPresent (compileCircuit c).nodes c.source.async w := by
  change ∀ w ∈ generatedWires (wiringPath c) c.source.async,
    endpointsPresent (generatedNodes (wiringPath c) c.source.async) c.source.async w
  cases wiringPath c <;> cases c.source.async <;> decide

theorem all_inputs_driven_once (c : Config) :
    (compileCircuit c).nodes.Nodup ∧
    ((compileCircuit c).wires.map fun w => (w.destination, w.destinationPort)).Nodup ∧
    ∀ cell ∈ requiredNetlist c, ∀ w ∈ cell.drivers, w ∈ (compileCircuit c).wires := by
  refine ⟨?_, ?_, ?_⟩
  · change (generatedNodes (wiringPath c) c.source.async).Nodup
    cases wiringPath c <;> cases c.source.async <;> decide
  · change ((generatedWires (wiringPath c) c.source.async).map
      fun w => (w.destination, w.destinationPort)).Nodup
    cases wiringPath c <;> cases c.source.async <;> decide
  · intro cell hc w hw
    rw [generated_wires_exact]
    exact List.mem_flatMap.mpr ⟨cell, hc, hw⟩

def PublicDrivers (wires : List Wire) (floating async : Bool) : Prop :=
  ⟨.expand, 1, .plusOut, 1⟩ ∈ wires ∧ ⟨.expand, 2, .minusOut, 1⟩ ∈ wires ∧
  ⟨if floating then .zero else .relational, 1, .overflowOut, 1⟩ ∈ wires ∧
  ⟨.twiddle, 3, .delaySync, 1⟩ ∈ wires ∧ ⟨.delaySync, 1, .syncOut, 1⟩ ∈ wires ∧
  (async = true ↔ ⟨.enable, 1, .twiddle, 4⟩ ∈ wires) ∧
  (async = true ↔ ⟨.twiddle, 4, .delayValid, 1⟩ ∈ wires) ∧
  (async = true ↔ ⟨.delayValid, 1, .validOut, 1⟩ ∈ wires)

theorem public_output_drivers (c : Config) :
    PublicDrivers (compileCircuit c).wires c.source.floating c.source.async := by
  have hf : c.source.floating = decide (wiringPath c = .floatPass) := by
    rw [wiring_path_source]
    unfold requiredPath
    cases c.source.floating <;> simp <;> split <;> split <;> simp
  change PublicDrivers (generatedWires (wiringPath c) c.source.async) _ _
  rw [hf]
  unfold PublicDrivers
  cases wiringPath c <;> cases c.source.async <;> decide

theorem compiled_netlist_contract (c : Config) :
    (compileCircuit c).nodes = (requiredNetlist c).map RequiredCell.node ∧
    (compileCircuit c).wires = (requiredNetlist c).flatMap RequiredCell.drivers ∧
    (∀ w ∈ (compileCircuit c).wires, endpointsPresent (compileCircuit c).nodes c.source.async w) ∧
    PublicDrivers (compileCircuit c).wires c.source.floating c.source.async :=
  ⟨generated_nodes_exact c, generated_wires_exact c,
    generated_wire_endpoints c, public_output_drivers c⟩

theorem source_adder_wiring (c : Config) :
    ⟨.twiddle, 1, .plus, 1⟩ ∈ circuitWires c ∧
    ⟨.twiddle, 2, .plus, 2⟩ ∈ circuitWires c ∧
    ⟨.twiddle, 1, .minus, 1⟩ ∈ circuitWires c ∧
    ⟨.twiddle, 2, .minus, 2⟩ ∈ circuitWires c ∧
    ⟨.plus, 1, .concat, 1⟩ ∈ circuitWires c ∧
    ⟨.minus, 1, .concat, 2⟩ ∈ circuitWires c := by
  simp [circuitWires, generatedWires, arithmeticWires]

theorem dynamic_mux_wiring (c : Config) (hd : Dynamic c.source) :
    ⟨.shiftReplicate, 1, .mux, 1⟩ ∈ circuitWires c ∧
    ⟨.normalize0, 1, .mux, 2⟩ ∈ circuitWires c ∧
    ⟨.normalize1, 1, .mux, 3⟩ ∈ circuitWires c := by
  rcases hd with ⟨hf, hg, hs⟩
  by_cases he : 0 < shiftDelayCycles c <;>
    simp [circuitWires, generatedWires, normalizationWires, wiringPath, scaleMode, he, hf, hg, hs]

theorem enable_only_enters_twiddle (c : Config) (ha : c.source.async = true) :
    ⟨.enable, 1, .twiddle, 4⟩ ∈ circuitWires c ∧
    (plusCircuit c).async = false ∧ (minusCircuit c).async = false := by
  refine ⟨?_, (config_plus_metadata c).2.2.2.1, (config_minus_metadata c).2.2.2.1⟩
  exact (public_output_drivers c).2.2.2.2.2.1.mp ha

end Casper.ButterflyDirectFamily

namespace Casper.ButterflyDirectFamily
namespace Simulink
open Casper.Simulink

variable (c : Config) (data : TwiddleEnvironment c.twiddle)

def inputs : Ports :=
  let w := if c.source.floating then selectedExpWidth c.source + selectedFracWidth c.source
           else c.source.inputBitWidth
  join (bus Bool (packed (2 * c.source.nInputs.toNat * w.toNat)))
    (join (single flagTy) (bus (PLift (c.source.async = true)) flagTy))

/-- Plus/minus, overflow mask and optional valid. Also used by the stage and core. -/
def resultPorts (w ofWidth : Nat) (async : Bool) : Ports :=
  join (bus Bool (packed w))
    (join (single (packed ofWidth)) (bus (PLift (async = true)) flagTy))

def outputs := resultPorts (publicBusWidth c) (overflowPortWidth c.source).toNat c.source.async

def encode (x : Casper.Simulink.Stream (inputs c)) (t : Nat) : Input :=
  ⟨((x t).data (.inl false)).toNat, ((x t).data (.inl true)).toNat, (x t).sync,
    if h : c.source.async then (x t).data (.inr (.inr ⟨h⟩)) != 0 else true,
    (x t).data (.inr (.inl ())) != 0⟩

def decode {w ofWidth : Nat} {async : Bool} (y : Output) :
    PortFrame (resultPorts w ofWidth async) :=
  let bits := fun z : Option PackedWord => (z.map PackedWord.bits).getD 0
  ⟨fun i => BitVec.ofNat _ (Sum.elim (fun b : Bool => bits (if b then y.minus else y.plus))
    (Sum.elim (fun _ => bits y.overflow) (fun _ => (y.valid.join.getD false).toNat)) i),
    y.sync.getD false⟩

def block : SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x t => decode (execute c data (encode c x) t)⟩

theorem spec (x : Casper.Simulink.Stream (inputs c)) :
    ∃ y, FamilyContract c data (encode c x) y ∧ (block c data).run x = fun t => decode (y t) :=
  ⟨_, family_contract c data (encode c x), rfl⟩

theorem twiddle_sync (p : Parameters) (q : TwiddleConfig) (d : TwiddleEnvironment q)
    (u : Nat → Input) (t : Nat) :
    (executeTwiddleFor p q d u t).sync.getD false =
      shift (twiddleLatencyFor q d) false (fun k => (u k).sync) t := by
  have hw (l : Nat) : (executeWireTwiddle p.async l u t).sync.getD false =
      shift l false (fun k => (u k).sync) t := by
    rw [wire_twiddle_contract]
    unfold wireTwiddleSpecification shift
    split <;> rfl
  cases q with
  | passThrough => exact hw 0
  | coeffZero l | coeffOne l => exact hw l
  | general g => exact TwiddleGeneralFamily.Simulink.sync_at g d (generalInputs u) t
  | quarterTurn g =>
    change (BusMultFamily.registers (fun k => some (u k).sync)
      (TwiddleGeneralFamily.rotationLatency g) t).getD false = _
    rw [BusMultFamily.registers_clock]
    simp only [shift, twiddleLatencyFor]
    by_cases h : TwiddleGeneralFamily.rotationLatency g ≤ t <;>
      simp only [h, ↓reduceIte] <;> rfl
  | stageTwo g =>
    simp only [executeTwiddleFor, TwiddleStage2.complete_contract,
      TwiddleStage2.publicSpecification, shift, twiddleLatencyFor]
    by_cases h : g.total ≤ t <;> simp only [h, ↓reduceIte] <;> rfl

theorem sync_at (u : Nat → Input) (t : Nat) :
    (execute c data u t).sync.getD false =
      shift (twiddleLatency c data + controlTailCycles c) false (fun k => (u k).sync) t := by
  change (pipeline (controlTailCycles c) (fun k => (executeTwiddle c data u k).sync)
    (some false) t).getD false = _
  rw [pipeline_contract, ← shift_add]
  unfold clockSpecification shift
  split
  · exact twiddle_sync c.source c.twiddle data u _
  · rfl

theorem sync : SyncContract (block c data) (twiddleLatency c data + controlTailCycles c) :=
  ⟨rfl, rfl, fun x => funext (sync_at c data (encode c x))⟩

end Simulink
end Casper.ButterflyDirectFamily
