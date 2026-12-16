import CasperLean.Core.Ports
import CasperLean.Blocks.AdcSimTrace
import CasperLean.Blocks.AdcSimFixedPoint

/-!
Public parent contracts. The executable sample-state interpreter and frame
row-deletion interpreter feed the accepted of_detect_bus child interpreter.
Public specifications use independent event relations and weighted overflow sums.
Raw sampling and quantized public output values are named separately.
No Netlist.run equivalence, vendor default or physical ADC claim is assumed.
-/
namespace Casper.Blocks.AdcSim

abbrev Number := CasperLean.XpsAdcOf1.Number
abbrev Layout := CasperLean.OfDetectBus.Layout
abbrev Thresholds := CasperLean.OfDetectBus.Thresholds

structure Contribution where
  pair : Nat
  position : Nat
  firstEvent : Option Nat
  secondEvent : Option Nat
  deriving DecidableEq

structure Observation where
  count : Nat
  rawData : Nat → Trace.Sample
  overflow : Nat → Option Rat
  contributors : Nat → List Contribution

def childInput (data : Nat → Trace.Sample) (thresholds : Nat → Nat → Thresholds) :
    CasperLean.OfDetectBus.Input :=
  ⟨fun port => .lanes (data port).value, thresholds⟩

def compiledContributors (pairs : Nat) (layout : Layout) (data : Nat → Trace.Sample)
    (output : Nat) : List Contribution :=
  (CasperLean.OfDetectBus.jobs pairs layout output).map (fun job =>
    ⟨job.detector.index, job.lane, (data job.detector.first).origin,
      (data job.detector.second).origin⟩)

/-- Independent pairing identities; the specification does not inspect jobs. -/
def contributorSpec (pairs : Nat) (layout : Layout) (data : Nat → Trace.Sample)
    (output : Nat) : List Contribution :=
  (CasperLean.OfDetectBus.origins pairs layout output).map (fun origin =>
    ⟨origin.pair, origin.lane, (data origin.pair).origin,
      (data (origin.pair + pairs)).origin⟩)

def overflowCount (pairs : Nat) (layout : Layout) (data : Nat → Trace.Sample)
    (thresholds : Nat → Nat → Thresholds) (output : Nat) : Nat :=
  CasperLean.OfDetectBus.publicCount pairs layout (childInput data thresholds) output

def observeState (pairs : Nat) (layout : Layout) (thresholds : Nat → Nat → Thresholds)
    (state : Trace.State) : Observation :=
  ⟨state.clock, state.lanes,
    fun output => CasperLean.OfDetectBus.runEvent pairs layout
      (childInput state.lanes thresholds) output,
    compiledContributors pairs layout state.lanes⟩

/-- Public sample-and-hold execution after count input ticks. IC values are
already at downsampler outputs and are not run through the ADC gain/bias. -/
def execute (width : Int) (pairs : Nat) (layout : Layout)
    (input : Nat → Trace.Payload) (fill : Nat → Trace.Payload)
    (thresholds : Nat → Nat → Thresholds) (count : Nat) : Observation :=
  observeState pairs layout thresholds (Trace.run width (2 * pairs) input fill count)

def PublicContract (width : Int) (pairs : Nat) (layout : Layout)
    (input : Nat → Trace.Payload) (fill : Nat → Trace.Payload)
    (thresholds : Nat → Nat → Thresholds) (count : Nat) (observed : Observation) : Prop :=
  observed.count = count ∧
  (∀ lane, lane < 2 * pairs →
    Trace.DataContract width (2 * pairs) input fill count lane (observed.rawData lane)) ∧
  (∀ output, output < CasperLean.OfDetectBus.outputLanes layout →
    observed.overflow output = some (overflowCount pairs layout observed.rawData thresholds output : Rat) ∧
    observed.contributors output = contributorSpec pairs layout observed.rawData output)

theorem child_composition (pairs : Nat) (layout : Layout) (data : Nat → Trace.Sample)
    (thresholds : Nat → Nat → Thresholds) (output : Nat) :
    CasperLean.OfDetectBus.runEvent pairs layout (childInput data thresholds) output =
      some (overflowCount pairs layout data thresholds output : Rat) :=
  CasperLean.OfDetectBus.runEvent_contract pairs layout (childInput data thresholds) output

theorem contributor_composition (pairs : Nat) (layout : Layout)
    (data : Nat → Trace.Sample) (output : Nat) :
    compiledContributors pairs layout data output = contributorSpec pairs layout data output := by
  cases layout <;>
    simp [compiledContributors, contributorSpec, CasperLean.OfDetectBus.jobs,
      CasperLean.OfDetectBus.children, CasperLean.OfDetectBus.child,
      CasperLean.OfDetectBus.origins, CasperLean.OfDetectBus.axisLane, List.map_map]

/-- Principal complete sample-mode contract, including constructive child
refinement. Positivity and Sum layout describe the resolved public interface;
there is no assumption about produced outputs or child correctness. -/
theorem family_contract (width : Int) (pairs : Nat) (positive : 0 < pairs) (widthPositive : 0 < width)
    (layout : Layout) (supported : CasperLean.OfDetectBus.layoutSupported pairs layout)
    (input : Nat → Trace.Payload) (fill : Nat → Trace.Payload)
    (thresholds : Nat → Nat → Thresholds) (count : Nat) :
    CasperLean.OfDetectBus.configurationClass ⟨2 * (pairs : Int), width⟩ = .ready pairs ∧
    CasperLean.OfDetectBus.layoutSupported pairs layout ∧
    PublicContract width pairs layout input fill thresholds count
      (execute width pairs layout input fill thresholds count) := by
  refine ⟨CasperLean.OfDetectBus.ready_configuration pairs positive width widthPositive, supported, ?_⟩
  refine ⟨Trace.run_clock width (2 * pairs) input fill count, ?_, ?_⟩
  · intro lane _
    exact Trace.run_contract width (2 * pairs) input fill count lane
  · intro output _
    exact ⟨child_composition pairs layout _ thresholds output,
      contributor_composition pairs layout _ output⟩

theorem overflow_range (width : Int) (pairs : Nat) (layout : Layout)
    (input : Nat → Trace.Payload) (fill : Nat → Trace.Payload)
    (thresholds : Nat → Nat → Thresholds) (count output : Nat) :
    ∃ value : Nat, value ≤ CasperLean.OfDetectBus.capacity pairs layout output ∧
      (execute width pairs layout input fill thresholds count).overflow output = some (value : Rat) := by
  exact CasperLean.OfDetectBus.numerical_range pairs layout _ output

/-- No additional state, delay or Boolean reduction is inserted by the parent.
For multiple pairs the result sums pair-index weights at each position; with one pair the
resolved all-elements/axis Sum reduction is retained. -/
theorem exact_overflow (width : Int) (pairs : Nat) (layout : Layout)
    (input : Nat → Trace.Payload) (fill : Nat → Trace.Payload)
    (thresholds : Nat → Nat → Thresholds) (count output : Nat) :
    (execute width pairs layout input fill thresholds count).overflow output =
      some (overflowCount pairs layout
        (execute width pairs layout input fill thresholds count).rawData thresholds output : Rat) :=
  child_composition pairs layout _ thresholds output

theorem default_comparisons (a b : Rat) :
    CasperLean.OfDetectBus.violates CasperLean.OfDetectBus.defaultThresholds
      (.finite a) (.finite b) ↔ a < 0 ∨ 255 < a ∨ b < 0 ∨ 255 < b := Iff.rfl

theorem two_stream_reduction (width : Int) (input : Nat → Trace.Payload)
    (fill : Nat → Trace.Payload) (thresholds : Nat → Nat → Thresholds)
    (count lanes output : Nat) :
    CasperLean.OfDetectBus.layoutSupported 1 (.allElements lanes) ∧
    (execute width 1 (.allElements lanes) input fill thresholds count).overflow output =
      some (overflowCount 1 (.allElements lanes)
        (execute width 1 (.allElements lanes) input fill thresholds count).rawData thresholds output : Rat) :=
  ⟨rfl, exact_overflow width 1 _ input fill thresholds count output⟩

theorem empty_reduction (width : Int) (input : Nat → Trace.Payload)
    (fill : Nat → Trace.Payload) (thresholds : Nat → Nat → Thresholds) (count : Nat) :
    (execute width 1 (.allElements 0) input fill thresholds count).overflow 0 = some 0 := rfl

theorem productive_for_every_input (width : Int) (pairs : Nat) (layout : Layout)
    (input : Nat → Trace.Payload) (fill : Nat → Trace.Payload)
    (thresholds : Nat → Nat → Thresholds) (count output : Nat) :
    ∃ value, (execute width pairs layout input fill thresholds count).overflow output = some value := by
  exact CasperLean.OfDetectBus.total_productive pairs layout _ output

/-- Each positive stream count admits useful, indefinitely productive sampling;
the progress premise is simply provision of the counted input ticks. -/
theorem useful_operation (width : Int) (pairs : Nat) (positive : 0 < pairs) (widthPositive : 0 < width)
    (input : Nat → Trace.Payload) (fill : Nat → Trace.Payload) (event : Nat) :
    ∃ lane, lane < 2 * pairs ∧
      ((Trace.run width (2 * pairs) input fill (event + 1)).lanes lane).origin = some event := by
  obtain ⟨lane, bound, identity, _, _⟩ :=
    Trace.every_input_captured_once width (2 * pairs) (by omega) input fill event
  exact ⟨lane, bound, identity⟩

def frameData (width : Int) (n : Nat) (input : Nat → Trace.Payload)
    (row lane : Nat) : Trace.Sample :=
  let sample := Trace.frameRow width n input row lane
  ⟨some sample.event, sample.value⟩

def executeFrame (width : Int) (pairs : Nat) (layout : Layout)
    (input : Nat → Trace.Payload) (thresholds : Nat → Nat → Thresholds)
    (row : Nat) : Observation :=
  observeState pairs layout thresholds ⟨row, frameData width (2 * pairs) input row⟩

/-- Complete aligned-frame row specification; each row comprises n source
samples. The frame deletion bridge establishes this view of recursive rows.
For arbitrary chunks, Trace.frameRows retains variable per-lane lengths;
vendor shape compatibility is not inferred from this aligned specialization. -/
def FrameContract (width : Int) (pairs : Nat) (layout : Layout)
    (input : Nat → Trace.Payload) (thresholds : Nat → Nat → Thresholds)
    (row : Nat) (observed : Observation) : Prop :=
  observed.count = row ∧
  (∀ lane, lane < 2 * pairs →
    (observed.rawData lane).origin = some (row * (2 * pairs) + Source.lanePhase (2 * pairs) lane) ∧
    ∀ position, (observed.rawData lane).value position = Numeric.affineSpec width
      (input (row * (2 * pairs) + Source.lanePhase (2 * pairs) lane) position)) ∧
  (∀ output, output < CasperLean.OfDetectBus.outputLanes layout →
    observed.overflow output = some (overflowCount pairs layout observed.rawData thresholds output : Rat) ∧
    observed.contributors output = contributorSpec pairs layout observed.rawData output)

theorem frame_contract (width : Int) (pairs : Nat) (positive : 0 < pairs) (widthPositive : 0 < width)
    (layout : Layout) (supported : CasperLean.OfDetectBus.layoutSupported pairs layout)
    (input : Nat → Trace.Payload) (thresholds : Nat → Nat → Thresholds) (row : Nat) :
    CasperLean.OfDetectBus.configurationClass ⟨2 * (pairs : Int), width⟩ = .ready pairs ∧
    CasperLean.OfDetectBus.layoutSupported pairs layout ∧
    FrameContract width pairs layout input thresholds row
      (executeFrame width pairs layout input thresholds row) := by
  refine ⟨CasperLean.OfDetectBus.ready_configuration pairs positive width widthPositive, supported, rfl, ?_, ?_⟩
  · intro lane _
    exact ⟨rfl, (Trace.frameRow_contract width (2 * pairs) input row lane).2⟩
  · intro output _
    exact ⟨child_composition pairs layout _ thresholds output,
      contributor_composition pairs layout _ output⟩

/-- The aligned whole-family result is a view of the recursively executed
frame rows, with the accepted child composed on those same samples. -/
theorem frame_execution_contract (width : Int) (pairs : Nat) (positive : 0 < pairs) (widthPositive : 0 < width)
    (layout : Layout) (supported : CasperLean.OfDetectBus.layoutSupported pairs layout)
    (input : Nat → Trace.Payload) (thresholds : Nat → Nat → Thresholds) (row : Nat) :
    FrameContract width pairs layout input thresholds row
      (executeFrame width pairs layout input thresholds row) ∧
    ∀ lane, lane < 2 * pairs →
      Trace.frame width (2 * pairs) lane input (row * (2 * pairs)) (2 * pairs) =
        [Trace.frameRow width (2 * pairs) input row lane] := by
  refine ⟨(frame_contract width pairs positive widthPositive layout supported input thresholds row).2.2, ?_⟩
  intro lane _
  exact Trace.aligned_frame_bridge width (2 * pairs) (by omega) input row lane

def finiteWitness (width : Int) (value : Rat) : Nat → Trace.Payload :=
  fun _ _ => .finite (Numeric.decodeFinite width value)

def constantFill (value : Rat) : Nat → Trace.Payload := fun _ _ => .finite value

def exactThresholds (width : Int) : Nat → Nat → Thresholds :=
  fun _ _ => CasperLean.OfDetectBus.exactThresholds width

/-- A constructive finite signal exists for any output level at every width.
The theorem is quantified over every stream count and every frame row. -/
theorem parameterized_finite_witness (width : Int) (n row lane : Nat) (value : Rat) :
    (Trace.frameRow width n (finiteWitness width value) row lane).value =
      (fun _ => .finite value) := by
  funext position
  exact Numeric.affine_decoded width value

theorem configured_width_preserved :
    (executeFrame 10 1 (.allElements 1) (fun _ _ => .finite 0) (exactThresholds 10) 0).overflow 0 =
      some 0 := by decide +kernel

theorem pair_bitmask_witness :
    (executeFrame 8 2 (.elementwise 1) (fun _ _ => .finite 2) (exactThresholds 8) 0).overflow 0 =
      some 3 := by decide +kernel

theorem pair_not_sample_count_witness :
    (executeFrame 8 1 (.allElements 1) (fun _ _ => .finite 2) (exactThresholds 8) 0).overflow 0 =
      some 1 := by decide +kernel

theorem boundary_and_nan_witnesses :
    (executeFrame 8 1 (.allElements 1) (finiteWitness 8 255) (exactThresholds 8) 0).overflow 0 = some 0 ∧
    (executeFrame 8 1 (.allElements 1) (finiteWitness 8 0) (exactThresholds 8) 0).overflow 0 = some 0 ∧
    (executeFrame 8 1 (.allElements 1) (fun _ _ => .nan) (exactThresholds 8) 0).overflow 0 = some 0 ∧
    (executeFrame 8 1 (.allElements 1) (fun _ _ => .posInf) (exactThresholds 8) 0).overflow 0 = some 1 := by
  decide +kernel

theorem phase_rotation_and_hold_witness :
    ((Trace.run 8 4 (fun _ _ => .finite 0) (constantFill 17) 1).lanes 3).origin = some 0 ∧
    ((Trace.run 8 4 (fun _ _ => .finite 0) (constantFill 17) 1).lanes 0).origin = none ∧
    ((Trace.run 8 4 (fun _ _ => .finite 0) (constantFill 17) 2).lanes 0).origin = some 1 ∧
    ((Trace.run 8 4 (fun _ _ => .finite 0) (constantFill 17) 4).lanes 0).origin = some 1 := by decide

/-- Public data ports are obtained only after the per-lane quantizer. The
stored rawData continues to drive overflow, including startup IC samples. -/
def Observation.data (observed : Observation) (width : Int) (format : Numeric.LaneFormat)
    (lane : Nat) : Trace.Sample :=
  ⟨(observed.rawData lane).origin,
   fun position => Numeric.quantize width format ((observed.rawData lane).value position)⟩

def DigitalDataContract (width : Int) (format : Numeric.LaneFormat) (n : Nat)
    (input : Nat → Trace.Payload) (fill : Nat → Trace.Payload)
    (count lane : Nat) (sample : Trace.Sample) : Prop :=
  match sample.origin with
  | none => sample.value = (fun position => Numeric.quantize width format (fill lane position)) ∧
      ∀ event, event < count → event % n ≠ Source.lanePhase n lane
  | some event => event < count ∧ event % n = Source.lanePhase n lane ∧
      (∀ other, other < count → other % n = Source.lanePhase n lane → other ≤ event) ∧
      ∀ position, sample.value position = Numeric.codeSpec width format (input event position)

theorem digital_data_contract (width : Int) (pairs : Nat) (layout : Layout)
    (format : Numeric.LaneFormat) (input : Nat → Trace.Payload) (fill : Nat → Trace.Payload)
    (thresholds : Nat → Nat → Thresholds) (count lane : Nat) :
    DigitalDataContract width format (2 * pairs) input fill count lane
      ((execute width pairs layout input fill thresholds count).data width format lane) := by
  have raw := Trace.run_contract width (2 * pairs) input fill count lane
  cases identity : ((Trace.run width (2 * pairs) input fill count).lanes lane).origin with
  | none =>
      simp only [Trace.DataContract, identity] at raw
      simp only [DigitalDataContract, Observation.data, execute, observeState, identity]
      exact ⟨by rw [raw.1], raw.2⟩
  | some event =>
      simp only [Trace.DataContract, identity] at raw
      simp only [DigitalDataContract, Observation.data, execute, observeState, identity]
      refine ⟨raw.1, raw.2.1, raw.2.2.1, ?_⟩
      intro position
      rw [raw.2.2.2 position]
      rfl

theorem data_integer_sample (width : Int) (pairs : Nat) (layout : Layout)
    (format : Numeric.LaneFormat) (input : Nat → Trace.Payload) (fill : Nat → Trace.Payload)
    (thresholds : Nat → Nat → Thresholds) (count lane position : Nat)
    (ordered : ((execute width pairs layout input fill thresholds count).rawData lane).value position ≠ .nan) :
    ∃ code : Int, 0 ≤ code ∧ code ≤ (Numeric.upperRail width.toNat format : Int) ∧
      (((execute width pairs layout input fill thresholds count).data width format lane).value position) =
        .finite code :=
  Numeric.quantized_integer_sample width format _ ordered

/-- The source specialization obtains thresholds from the configured width,
while the lower-level executor retains arbitrary resolved comparator constants. -/
def executeSource (width : Int) (pairs : Nat) (layout : Layout)
    (input : Nat → Trace.Payload) (fill : Nat → Trace.Payload) (count : Nat) : Observation :=
  execute width pairs layout input fill (exactThresholds width) count

theorem digital_family_contract (width : Int) (pairs : Nat) (positive : 0 < pairs)
    (widthPositive : 0 < width) (layout : Layout)
    (supported : CasperLean.OfDetectBus.layoutSupported pairs layout)
    (format : Numeric.LaneFormat) (input : Nat → Trace.Payload) (fill : Nat → Trace.Payload)
    (count : Nat) :
    PublicContract width pairs layout input fill (exactThresholds width) count
      (executeSource width pairs layout input fill count) ∧
    ∀ lane, DigitalDataContract width format (2 * pairs) input fill count lane
      ((executeSource width pairs layout input fill count).data width format lane) :=
  ⟨(family_contract width pairs positive widthPositive layout supported input fill
      (exactThresholds width) count).2.2,
   fun lane => digital_data_contract width pairs layout format input fill (exactThresholds width) count lane⟩

theorem source_threshold_formula (width : Int) (a b : Rat) :
    CasperLean.OfDetectBus.violates (exactThresholds width 0 0) (.finite a) (.finite b) ↔
      a < 0 ∨ (2 : Rat) ^ width - 1 < a ∨ b < 0 ∨ (2 : Rat) ^ width - 1 < b := Iff.rfl

/-- Equal elementwise overflow words identify every overflowing pair. The
statement is deliberately restricted to one contribution per pair/position;
whole-frame reductions retain the separate weighted-sum contract. -/
theorem elementwise_pair_identity (width : Int) (pairs lanes output : Nat)
    (left right : Nat → Trace.Sample)
    (same : overflowCount pairs (.elementwise lanes) left (exactThresholds width) output =
      overflowCount pairs (.elementwise lanes) right (exactThresholds width) output)
    (pair : Nat) (bound : pair < pairs) :
    CasperLean.OfDetectBus.pairOverflows pairs (childInput left (exactThresholds width)) ⟨pair, output⟩ ↔
      CasperLean.OfDetectBus.pairOverflows pairs (childInput right (exactThresholds width)) ⟨pair, output⟩ :=
  CasperLean.OfDetectBus.elementwise_pair_identity pairs lanes output _ _ same pair bound

/-- Clipping affects data only; the same sample still sets the raw overflow bit. -/
theorem raw_overflow_quantized_data_witness :
    ((executeFrame 8 1 (.allElements 1) (fun _ _ => .finite 2) (exactThresholds 8) 0).data
      8 .double 0).value 0 = .finite 255 ∧
    (executeFrame 8 1 (.allElements 1) (fun _ _ => .finite 2) (exactThresholds 8) 0).overflow 0 = some 1 := by
  decide +kernel

/-- Pair identity is preserved: overflowing only the second pair produces bit 1. -/
theorem second_pair_identity_witness :
    (executeFrame 8 2 (.elementwise 1)
      (fun event _ => if event % 4 = 2 then .finite 2 else .finite 0)
      (exactThresholds 8) 0).overflow 0 = some 2 := by
  decide +kernel

/-- The final fixed-point public branch executes the source's guarded cast-back.
Only finite values are legal fixed-point lane samples; other constructors make
the adapter total without asserting that a fixed-point lane can contain them. -/
def fixedPointQuantize (width : Int) (laneType : FixedPoint.LaneType) : Number → Number
  | .finite value => .finite (FixedPoint.quantize width.toNat laneType value)
  | .negInf => .negInf
  | .posInf => .posInf
  | .nan => .nan

def Observation.fixedData (observed : Observation) (width : Int)
    (laneType : FixedPoint.LaneType) (lane : Nat) : Trace.Sample :=
  ⟨(observed.rawData lane).origin,
   fun position => fixedPointQuantize width laneType ((observed.rawData lane).value position)⟩

def FixedDataContract (width : Int) (laneType : FixedPoint.LaneType) (n : Nat)
    (input : Nat → Trace.Payload) (fill : Nat → Trace.Payload)
    (count lane : Nat) (sample : Trace.Sample) : Prop :=
  match sample.origin with
  | none => sample.value = (fun position => fixedPointQuantize width laneType (fill lane position)) ∧
      ∀ event, event < count → event % n ≠ Source.lanePhase n lane
  | some event => event < count ∧ event % n = Source.lanePhase n lane ∧
      (∀ other, other < count → other % n = Source.lanePhase n lane → other ≤ event) ∧
      ∀ position, sample.value position =
        fixedPointQuantize width laneType (Numeric.affineSpec width (input event position))

theorem fixed_data_contract (width : Int) (pairs : Nat) (layout : Layout)
    (laneType : FixedPoint.LaneType) (input : Nat → Trace.Payload) (fill : Nat → Trace.Payload)
    (thresholds : Nat → Nat → Thresholds) (count lane : Nat) :
    FixedDataContract width laneType (2 * pairs) input fill count lane
      ((execute width pairs layout input fill thresholds count).fixedData width laneType lane) := by
  have raw := Trace.run_contract width (2 * pairs) input fill count lane
  cases identity : ((Trace.run width (2 * pairs) input fill count).lanes lane).origin with
  | none =>
      simp only [Trace.DataContract, identity] at raw
      simp only [FixedDataContract, Observation.fixedData, execute, observeState, identity]
      exact ⟨by rw [raw.1], raw.2⟩
  | some event =>
      simp only [Trace.DataContract, identity] at raw
      simp only [FixedDataContract, Observation.fixedData, execute, observeState, identity]
      refine ⟨raw.1, raw.2.1, raw.2.2.1, ?_⟩
      intro position
      rw [raw.2.2.2 position]

theorem fixed_family_contract (width : Int) (pairs : Nat) (positive : 0 < pairs)
    (widthPositive : 0 < width) (layout : Layout)
    (supported : CasperLean.OfDetectBus.layoutSupported pairs layout)
    (laneType : FixedPoint.LaneType) (input : Nat → Trace.Payload) (fill : Nat → Trace.Payload)
    (count : Nat) :
    PublicContract width pairs layout input fill (exactThresholds width) count
      (executeSource width pairs layout input fill count) ∧
    ∀ lane, FixedDataContract width laneType (2 * pairs) input fill count lane
      ((executeSource width pairs layout input fill count).fixedData width laneType lane) :=
  ⟨(family_contract width pairs positive widthPositive layout supported input fill
      (exactThresholds width) count).2.2,
   fun lane => fixed_data_contract width pairs layout laneType input fill (exactThresholds width) count lane⟩

theorem fixed_quantizer_integer (width : Int) (widthPositive : 0 < width)
    (laneType : FixedPoint.LaneType) (index : Int)
    (lo : laneType.lowerIndex ≤ index) (hi : index ≤ laneType.upperIndex) :
    ∃ code : Int, 0 ≤ code ∧ code < FixedPoint.radix width.toNat ∧
      fixedPointQuantize width laneType (.finite (FixedPoint.value laneType index)) = .finite code := by
  obtain ⟨code, lower, upper, result⟩ :=
    FixedPoint.final_integer_contract width.toNat (by omega) laneType index lo hi
  exact ⟨code, lower, upper, congrArg (fun value : Rat => (.finite value : Number)) result⟩

/-- Constructive input coordinates for any legal fixed-point raw lane value.
They use the already-proved raw Gain/Bias inverse, not a predicate on the
produced public output. The corresponding startup values are direct raw ICs. -/
def fixedPointInput (width : Int) (laneType : FixedPoint.LaneType)
    (indices : Nat → Nat → Int) : Nat → Trace.Payload :=
  fun event position => .finite (Numeric.decodeFinite width (FixedPoint.value laneType (indices event position)))

def fixedPointFill (laneType : FixedPoint.LaneType)
    (indices : Nat → Nat → Int) : Nat → Trace.Payload :=
  fun lane position => .finite (FixedPoint.value laneType (indices lane position))

theorem fixedPointInput_affine (width : Int) (laneType : FixedPoint.LaneType)
    (indices : Nat → Nat → Int) (event position : Nat) :
    Numeric.affineSpec width (fixedPointInput width laneType indices event position) =
      .finite (FixedPoint.value laneType (indices event position)) := by
  unfold fixedPointInput
  rw [← Numeric.affine_contract, Numeric.affine_decoded]

/-- Every public sample in an arbitrary legal fixed-point raw history is a
bounded integer, including startup fills. Legal stored-index bounds are type
inputs; neither a successful guard nor an output equality is a premise. -/
theorem fixed_data_integer (width : Int) (widthPositive : 0 < width)
    (pairs : Nat) (layout : Layout) (laneType : FixedPoint.LaneType)
    (indices fills : Nat → Nat → Int)
    (inputBounds : ∀ event position, laneType.lowerIndex ≤ indices event position ∧
      indices event position ≤ laneType.upperIndex)
    (fillBounds : ∀ lane position, laneType.lowerIndex ≤ fills lane position ∧
      fills lane position ≤ laneType.upperIndex)
    (thresholds : Nat → Nat → Thresholds) (count lane position : Nat) :
    ∃ code : Int, 0 ≤ code ∧ code < FixedPoint.radix width.toNat ∧
      (((execute width pairs layout (fixedPointInput width laneType indices)
        (fixedPointFill laneType fills) thresholds count).fixedData width laneType lane).value position) =
        .finite code := by
  have raw := Trace.run_contract width (2 * pairs) (fixedPointInput width laneType indices)
    (fixedPointFill laneType fills) count lane
  cases identity : ((Trace.run width (2 * pairs) (fixedPointInput width laneType indices)
      (fixedPointFill laneType fills) count).lanes lane).origin with
  | none =>
      simp only [Trace.DataContract, identity] at raw
      change ∃ code : Int, 0 ≤ code ∧ code < FixedPoint.radix width.toNat ∧
        fixedPointQuantize width laneType
          (((Trace.run width (2 * pairs) (fixedPointInput width laneType indices)
            (fixedPointFill laneType fills) count).lanes lane).value position) = .finite code
      rw [raw.1]
      exact fixed_quantizer_integer width widthPositive laneType (fills lane position)
        (fillBounds lane position).1 (fillBounds lane position).2
  | some event =>
      simp only [Trace.DataContract, identity] at raw
      change ∃ code : Int, 0 ≤ code ∧ code < FixedPoint.radix width.toNat ∧
        fixedPointQuantize width laneType
          (((Trace.run width (2 * pairs) (fixedPointInput width laneType indices)
            (fixedPointFill laneType fills) count).lanes lane).value position) = .finite code
      rw [raw.2.2.2 position, fixedPointInput_affine]
      exact fixed_quantizer_integer width widthPositive laneType (indices event position)
        (inputBounds event position).1 (inputBounds event position).2

end Casper.Blocks.AdcSim

namespace Casper.Blocks.AdcSim
namespace Simulink
open Casper.Simulink

open CasperLean.OfDetectBus (inputLanes outputLanes capacity layoutSupported)

def inputs (w bp : Nat) (layout : Layout) : Ports :=
  noSync (bus (Fin (inputLanes layout)) (signedTy w bp))

def outputs (width : Int) (pairs : Nat) (layout : Layout) : Ports :=
  join (noSync (bus (Grid (2 * pairs) (inputLanes layout)) (unsignedTy width.toNat)))
    ⟨Fin (outputLanes layout), fun i => unsignedTy ((capacity pairs layout i.val).log2 + 1), false⟩

def readPins {w bp : Nat} {layout : Layout} (x : PortFrame (inputs w bp layout)) : Trace.Payload :=
  fun i => if h : i < inputLanes layout then
    .finite (((x.data ⟨i, h⟩).toInt : Rat) / 2 ^ bp) else .finite 0

/-- Each lane holds its most recent conversion. Overflow uses the
unquantized sample from the same state. -/
def frame (width : Int) (pairs : Nat) (layout : Layout) (o : Observation) :
    PortFrame (outputs width pairs layout) where
  data i := BitVec.ofInt _ (match i with
    | .inl (lane, pos) =>
      match (o.data width .fixedPointIntermediate lane.val).value pos.val with
      | .finite r => r.num
      | _ => 0
    | .inr j => ((o.overflow j.val).getD 0).num)
  pulse := false

def block (width : Int) (pairs w bp : Nat) (layout : Layout) (fill : Nat → Trace.Payload) :
    SimulinkBlock (inputs w bp layout) (outputs width pairs layout) :=
  ⟨fun x t => frame width pairs layout
    (executeSource width pairs layout (readPins ∘ x) fill (t + 1))⟩

theorem spec (width : Int) (pairs w bp : Nat) (layout : Layout) (fill : Nat → Trace.Payload)
    (hp : 0 < pairs) (hw : 0 < width) (hs : layoutSupported pairs layout)
    (x : Stream (inputs w bp layout)) (t : Nat) :
    ∃ o, (block width pairs w bp layout fill).run x t = frame width pairs layout o ∧
      PublicContract width pairs layout (readPins ∘ x) fill (exactThresholds width) (t + 1) o ∧
      ∀ lane, DigitalDataContract width .fixedPointIntermediate (2 * pairs) (readPins ∘ x) fill
        (t + 1) lane (o.data width .fixedPointIntermediate lane) :=
  ⟨_, rfl, digital_family_contract width pairs hp hw layout hs .fixedPointIntermediate
    (readPins ∘ x) fill (t + 1)⟩

end Simulink
end Casper.Blocks.AdcSim
