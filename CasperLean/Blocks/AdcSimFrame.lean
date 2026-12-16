import CasperLean.Blocks.AdcSimContract
import CasperLean.Blocks.AdcSimFrameTrace

/-!
Complete aligned frame matrices. The executable cells are read from the
recursive row-deletion interpreter, then the accepted overflow child runs on
the entire resolved matrix. A cell carries its own input event and channel;
one event identity is not reused for an entire multirow frame.
-/
namespace Casper.Blocks.AdcSim.Frame

structure CellIdentity where
  event : Nat
  channel : Nat
  deriving DecidableEq

structure Cell where
  identity : CellIdentity
  value : Number
  deriving DecidableEq

abbrev Matrix := Nat → Nat → Option Cell

/-- Row-major normalized matrix coordinates. `none` is an out-of-shape query,
not a physical validity signal. The public matrix has rows*channels cells. -/
def cellExec (width : Int) (n : Nat) (input : Nat → Trace.Payload)
    (first rows channels lane position : Nat) : Option Cell :=
  if position < rows * channels then
    ((Trace.frame width n lane input (first * n) (rows * n))[position / channels]?).map
      (fun sample => ⟨⟨sample.event, position % channels⟩, sample.value (position % channels)⟩)
  else none

/-- Independent original-event and affine-value specification. This does not
call the frame interpreter, a list lookup, or the overflow implementation. -/
def cellSpec (width : Int) (n : Nat) (input : Nat → Trace.Payload)
    (first rows channels lane position : Nat) : Option Cell :=
  if position < rows * channels then
    some ⟨⟨(first + position / channels) * n + Source.lanePhase n lane,
      position % channels⟩,
      Numeric.affineSpec width
        (input ((first + position / channels) * n + Source.lanePhase n lane)
          (position % channels))⟩
  else none

theorem cell_contract (width : Int) (n : Nat) (positive : 0 < n)
    (input : Nat → Trace.Payload) (first rows channels lane position : Nat) :
    cellExec width n input first rows channels lane position =
      cellSpec width n input first rows channels lane position := by
  by_cases inside : position < rows * channels
  · have channelsPositive : 0 < channels := by
      cases channels with
      | zero => simp at inside
      | succ channels => omega
    have rowBound : position / channels < rows :=
      (Nat.div_lt_iff_lt_mul channelsPositive).2 inside
    simp only [cellExec, cellSpec, inside, ↓reduceIte]
    rw [FrameTrace.aligned_rows_lookup width n positive input first rows lane
      (position / channels) rowBound]
    simp [Trace.frameRow, Numeric.affine_contract]
  · simp [cellExec, cellSpec, inside]

theorem matrix_contract (width : Int) (n : Nat) (positive : 0 < n)
    (input : Nat → Trace.Payload) (first rows channels : Nat) :
    cellExec width n input first rows channels = cellSpec width n input first rows channels := by
  funext lane position
  exact cell_contract width n positive input first rows channels lane position

theorem cell_origin (width : Int) (n : Nat) (positive : 0 < n)
    (input : Nat → Trace.Payload) (first rows channels lane position : Nat)
    (inside : position < rows * channels) :
    (cellExec width n input first rows channels lane position).map Cell.identity =
      some ⟨(first + position / channels) * n + Source.lanePhase n lane,
        position % channels⟩ := by
  rw [cell_contract width n positive]
  simp [cellSpec, inside]

/-- Distinct public cells cannot represent the same original event/channel,
even when every payload value is equal. -/
theorem cell_identity_injective (width : Int) (n : Nat) (positive : 0 < n)
    (input : Nat → Trace.Payload) (first rows channels laneA laneB positionA positionB : Nat)
    (laneBoundA : laneA < n) (laneBoundB : laneB < n)
    (boundA : positionA < rows * channels) (boundB : positionB < rows * channels)
    (same : (cellExec width n input first rows channels laneA positionA).map Cell.identity =
      (cellExec width n input first rows channels laneB positionB).map Cell.identity) :
    laneA = laneB ∧ positionA = positionB := by
  rw [cell_origin width n positive input first rows channels laneA positionA boundA,
    cell_origin width n positive input first rows channels laneB positionB boundB] at same
  have identity := Option.some.inj same
  have eventEqual := congrArg CellIdentity.event identity
  have channelEqual := congrArg CellIdentity.channel identity
  change positionA % channels = positionB % channels at channelEqual
  obtain ⟨groupEqual, laneEqual⟩ :=
    Trace.frameRow_unique n positive (first + positionA / channels)
      (first + positionB / channels) laneA laneB laneBoundA laneBoundB eventEqual
  have rowEqual : positionA / channels = positionB / channels := Nat.add_left_cancel groupEqual
  refine ⟨laneEqual, ?_⟩
  calc
    positionA = channels * (positionA / channels) + positionA % channels :=
      (Nat.div_add_mod positionA channels).symm
    _ = channels * (positionB / channels) + positionB % channels := by rw [rowEqual, channelEqual]
    _ = positionB := Nat.div_add_mod positionB channels

/-- Every input row/phase/channel in a complete frame appears in an actual
executed output cell. Row, phase and channel bounds describe all input cells. -/
theorem every_input_cell_delivered (width : Int) (n : Nat) (positive : 0 < n)
    (input : Nat → Trace.Payload) (first rows channels row phase channel : Nat)
    (rowBound : row < rows) (phaseBound : phase < n) (channelBound : channel < channels) :
    ∃ lane position, lane < n ∧ position < rows * channels ∧
      cellExec width n input first rows channels lane position =
        some ⟨⟨(first + row) * n + phase, channel⟩,
          Numeric.affineSpec width (input ((first + row) * n + phase) channel)⟩ := by
  obtain ⟨lane, laneBound, selected, _⟩ := Source.phase_partition n phase positive phaseBound
  have channelsPositive : 0 < channels := by omega
  have positionBound : row * channels + channel < rows * channels :=
    CasperLean.OfDetectBus.radix_bound row channels channel rows rowBound channelBound
  refine ⟨lane, row * channels + channel, laneBound, positionBound, ?_⟩
  rw [cell_contract width n positive]
  simp [cellSpec, positionBound,
    CasperLean.OfDetectBus.radix_div row channels channel channelsPositive channelBound,
    CasperLean.OfDetectBus.radix_mod row channels channel channelBound, selected]

/-- Selected source events increase strictly with frame row. Together with
cell_origin this is an ordering claim about the executable matrix cells. -/
theorem selected_rows_strict (n : Nat) (positive : 0 < n) (first lane rowA rowB : Nat)
    (ordered : rowA < rowB) :
    (first + rowA) * n + Source.lanePhase n lane <
      (first + rowB) * n + Source.lanePhase n lane := by
  have bound := CasperLean.OfDetectBus.radix_bound (first + rowA) n
    (Source.lanePhase n lane) (first + rowB) (by omega)
    (Source.phase_bound n lane positive)
  omega

theorem zero_rows_no_cells (width : Int) (n : Nat) (input : Nat → Trace.Payload)
    (first channels lane position : Nat) :
    cellExec width n input first 0 channels lane position = none := by simp [cellExec]

theorem zero_channels_no_cells (width : Int) (n : Nat) (input : Nat → Trace.Payload)
    (first rows lane position : Nat) :
    cellExec width n input first rows 0 lane position = none := by simp [cellExec]

/-- Missing cells have a total mathematical extension for interpreter queries.
The compatible public layout never reads one of these out-of-shape cells. -/
def cellValue : Option Cell → Number
  | some cell => cell.value
  | none => .nan

def childInput (data : Matrix) (thresholds : Nat → Nat → Thresholds) :
    CasperLean.OfDetectBus.Input :=
  ⟨fun lane => .lanes (fun position => cellValue (data lane position)), thresholds⟩

structure Contribution where
  pair : Nat
  position : Nat
  first : Option CellIdentity
  second : Option CellIdentity
  deriving DecidableEq

def compiledContributors (pairs : Nat) (layout : Layout) (data : Matrix)
    (output : Nat) : List Contribution :=
  (CasperLean.OfDetectBus.jobs pairs layout output).map (fun job =>
    ⟨job.detector.index, job.lane, (data job.detector.first job.lane).map Cell.identity,
      (data job.detector.second job.lane).map Cell.identity⟩)

/-- Independent contributor ordering uses pair/position origins, not jobs. -/
def contributorSpec (pairs : Nat) (layout : Layout) (data : Matrix)
    (output : Nat) : List Contribution :=
  (CasperLean.OfDetectBus.origins pairs layout output).map (fun origin =>
    ⟨origin.pair, origin.lane, (data origin.pair origin.lane).map Cell.identity,
      (data (origin.pair + pairs) origin.lane).map Cell.identity⟩)

theorem contributor_composition (pairs : Nat) (layout : Layout) (data : Matrix) (output : Nat) :
    compiledContributors pairs layout data output = contributorSpec pairs layout data output := by
  cases layout <;>
    simp [compiledContributors, contributorSpec, CasperLean.OfDetectBus.jobs,
      CasperLean.OfDetectBus.children, CasperLean.OfDetectBus.child,
      CasperLean.OfDetectBus.origins, CasperLean.OfDetectBus.axisLane,
      List.map_map, Function.comp_def]

def compatible (pairs rows channels : Nat) (layout : Layout) : Prop :=
  CasperLean.OfDetectBus.layoutSupported pairs layout ∧
    CasperLean.OfDetectBus.inputLanes layout = rows * channels

structure Observation where
  firstGroup : Nat
  rows : Nat
  channels : Nat
  rawData : Matrix
  overflow : Nat → Option Rat
  contributors : Nat → List Contribution

/-- Execute the entire frame through the child once. In particular a one-input
Sum may reduce across multiple frame rows as well as across channels. -/
def execute (width : Int) (pairs : Nat) (layout : Layout)
    (input : Nat → Trace.Payload) (thresholds : Nat → Nat → Thresholds)
    (first rows channels : Nat) : Observation :=
  let data := cellExec width (2 * pairs) input first rows channels
  ⟨first, rows, channels, data,
    fun output => CasperLean.OfDetectBus.runEvent pairs layout (childInput data thresholds) output,
    compiledContributors pairs layout data⟩

/-- Every numerical and identity clause is stated using the independent cell
formula and child cardinality specification. No interpreter occurs here. -/
def PublicContract (width : Int) (pairs : Nat) (layout : Layout)
    (input : Nat → Trace.Payload) (thresholds : Nat → Nat → Thresholds)
    (first rows channels : Nat) (observed : Observation) : Prop :=
  observed.firstGroup = first ∧ observed.rows = rows ∧ observed.channels = channels ∧
  (∀ lane position, observed.rawData lane position =
    cellSpec width (2 * pairs) input first rows channels lane position) ∧
  (∀ output, output < CasperLean.OfDetectBus.outputLanes layout →
    observed.overflow output = some (CasperLean.OfDetectBus.publicCount pairs layout
      (childInput (cellSpec width (2 * pairs) input first rows channels) thresholds) output : Rat) ∧
    observed.contributors output = contributorSpec pairs layout
      (cellSpec width (2 * pairs) input first rows channels) output)

/-- Complete multirow matrix contract, including exact recursive frame
execution and the full child reduction. There is no positive-row/channel
premise; zero dimensions have their explicit shape and empty-reduction meaning. -/
theorem family_contract (width : Int) (pairs : Nat) (positive : 0 < pairs) (widthPositive : 0 < width)
    (rows channels : Nat) (layout : Layout) (shape : compatible pairs rows channels layout)
    (input : Nat → Trace.Payload) (thresholds : Nat → Nat → Thresholds)
    (first : Nat) :
    CasperLean.OfDetectBus.configurationClass ⟨2 * (pairs : Int), width⟩ = .ready pairs ∧
    compatible pairs rows channels layout ∧
    PublicContract width pairs layout input thresholds first rows channels
      (execute width pairs layout input thresholds first rows channels) := by
  refine ⟨CasperLean.OfDetectBus.ready_configuration pairs positive width widthPositive, shape, ?_⟩
  have cells := matrix_contract width (2 * pairs) (by omega) input first rows channels
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · intro lane position
    exact cell_contract width (2 * pairs) (by omega) input first rows channels lane position
  · intro output _
    constructor
    · change CasperLean.OfDetectBus.runEvent pairs layout
        (childInput (cellExec width (2 * pairs) input first rows channels) thresholds) output = _
      rw [cells]
      exact CasperLean.OfDetectBus.runEvent_contract pairs layout _ output
    · change compiledContributors pairs layout
        (cellExec width (2 * pairs) input first rows channels) output = _
      rw [cells]
      exact contributor_composition pairs layout _ output

/-- Every public child contribution reads two valid cells of the represented
frame matrix. Shape agreement is checked against the entire rows*channels. -/
theorem contributing_cells_present (width : Int) (pairs : Nat) (positive : 0 < pairs) (widthPositive : 0 < width)
    (rows channels : Nat) (layout : Layout) (shape : compatible pairs rows channels layout)
    (input : Nat → Trace.Payload) (first output : Nat)
    (outputBound : output < CasperLean.OfDetectBus.outputLanes layout)
    (origin : CasperLean.OfDetectBus.Origin)
    (member : origin ∈ CasperLean.OfDetectBus.origins pairs layout output) :
    (cellExec width (2 * pairs) input first rows channels origin.pair origin.lane).map Cell.identity =
      some ⟨(first + origin.lane / channels) * (2 * pairs) +
        Source.lanePhase (2 * pairs) origin.pair, origin.lane % channels⟩ ∧
    (cellExec width (2 * pairs) input first rows channels (origin.pair + pairs) origin.lane).map
      Cell.identity = some ⟨(first + origin.lane / channels) * (2 * pairs) +
        Source.lanePhase (2 * pairs) (origin.pair + pairs), origin.lane % channels⟩ := by
  have bounds := CasperLean.OfDetectBus.origin_bounded pairs layout output origin
    shape.1 outputBound member
  have inside : origin.lane < rows * channels := by simpa [shape.2] using bounds.2
  exact ⟨cell_origin width (2 * pairs) (by omega) input first rows channels _ _ inside,
    cell_origin width (2 * pairs) (by omega) input first rows channels _ _ inside⟩

/-- Every input pair/coordinate contributes to exactly one public output,
covering elementwise and single-input dimensional reductions alike. -/
theorem contributor_partition (pairs rows channels : Nat) (layout : Layout)
    (shape : compatible pairs rows channels layout) (pair position : Nat)
    (pairBound : pair < pairs) (positionBound : position < rows * channels) :
    ∃ output, output < CasperLean.OfDetectBus.outputLanes layout ∧
      CasperLean.OfDetectBus.Origin.mk pair position ∈ CasperLean.OfDetectBus.origins pairs layout output ∧
      ∀ other, other < CasperLean.OfDetectBus.outputLanes layout →
        CasperLean.OfDetectBus.Origin.mk pair position ∈ CasperLean.OfDetectBus.origins pairs layout other →
          other = output := by
  apply CasperLean.OfDetectBus.contributor_partition pairs layout ⟨pair, position⟩ shape.1 pairBound
  simpa [shape.2] using positionBound

theorem no_duplicate_contributors (pairs : Nat) (layout : Layout) (data : Matrix) (output : Nat)
    (bound : output < CasperLean.OfDetectBus.outputLanes layout) :
    (compiledContributors pairs layout data output).Nodup := by
  rw [contributor_composition]
  unfold contributorSpec
  apply List.Pairwise.map _ ?_ (CasperLean.OfDetectBus.origins_nodup pairs layout output bound)
  intro a b different same
  apply different
  have pairEqual := congrArg Contribution.pair same
  have positionEqual := congrArg Contribution.position same
  cases a
  cases b
  simp only at pairEqual positionEqual
  cases pairEqual
  cases positionEqual
  rfl

theorem overflow_range (width : Int) (pairs : Nat) (layout : Layout)
    (input : Nat → Trace.Payload) (thresholds : Nat → Nat → Thresholds)
    (first rows channels output : Nat) :
    ∃ value : Nat, value ≤ CasperLean.OfDetectBus.capacity pairs layout output ∧
      (execute width pairs layout input thresholds first rows channels).overflow output = some (value : Rat) :=
  CasperLean.OfDetectBus.numerical_range pairs layout _ output

theorem total_productive (width : Int) (pairs : Nat) (layout : Layout)
    (input : Nat → Trace.Payload) (thresholds : Nat → Nat → Thresholds)
    (first rows channels output : Nat) :
    ∃ value, (execute width pairs layout input thresholds first rows channels).overflow output = some value :=
  CasperLean.OfDetectBus.total_productive pairs layout _ output

/-- A compatible layout exists for every positive stream-pair count and every
matrix size, including zero rows/channels. No output assumption is required. -/
theorem compatible_witness (pairs rows channels : Nat) (positive : 0 < pairs) :
    ∃ layout, compatible pairs rows channels layout := by
  by_cases one : pairs = 1
  · refine ⟨.allElements (rows * channels), ?_⟩
    exact ⟨one, rfl⟩
  · refine ⟨.elementwise (rows * channels), ?_⟩
    exact ⟨by change 2 ≤ pairs; omega, rfl⟩

theorem all_elements_shape (rows channels : Nat) :
    compatible 1 rows channels (.allElements (rows * channels)) := ⟨rfl, rfl⟩

theorem row_axis_shape (rows channels : Nat) :
    compatible 1 rows channels (.axis 1 rows channels) := by
  constructor
  · rfl
  · simp [CasperLean.OfDetectBus.inputLanes]

theorem channel_axis_shape (rows channels : Nat) :
    compatible 1 rows channels (.axis rows channels 1) := by
  constructor
  · rfl
  · simp [CasperLean.OfDetectBus.inputLanes]

theorem finite_cell_witness (width : Int) (n : Nat) (positive : 0 < n)
    (first rows channels lane position : Nat) (value : Rat)
    (inside : position < rows * channels) :
    (cellExec width n (finiteWitness width value) first rows channels lane position).map Cell.value =
      some (.finite value) := by
  rw [cell_contract width n positive]
  simp [cellSpec, inside, finiteWitness, ← Numeric.affine_contract, Numeric.affine_decoded]

/-- Constructive compatible full-frame operation at every positive width and
positive pair count. Every existing cell can attain the chosen finite value;
zero extents are still admitted and have no falsely invented source cells. -/
theorem useful_operation (width : Int) (pairs rows channels : Nat) (positive : 0 < pairs)
    (widthPositive : 0 < width) (first : Nat) (value : Rat) :
    ∃ layout, compatible pairs rows channels layout ∧
      PublicContract width pairs layout (finiteWitness width value) (exactThresholds width)
        first rows channels
        (execute width pairs layout (finiteWitness width value) (exactThresholds width) first rows channels) ∧
      ∀ lane position, position < rows * channels →
        ((execute width pairs layout (finiteWitness width value) (exactThresholds width)
          first rows channels).rawData lane position).map Cell.value = some (.finite value) := by
  obtain ⟨layout, shape⟩ := compatible_witness pairs rows channels positive
  refine ⟨layout, shape,
    (family_contract width pairs positive widthPositive rows channels layout shape
      (finiteWitness width value) (exactThresholds width) first).2.2, ?_⟩
  intro lane position inside
  exact finite_cell_witness width (2 * pairs) (by omega) first rows channels lane position value inside

theorem empty_all_elements (width : Int) (input : Nat → Trace.Payload)
    (thresholds : Nat → Nat → Thresholds) (first : Nat) :
    (execute width 1 (.allElements 0) input thresholds first 0 0).overflow 0 = some 0 := rfl

/-- Two overflowing output rows are summed in one frame result. The old
single-row API gives one for each row and is a different specialization. -/
theorem multirow_all_bad_witness :
    (execute 8 1 (.allElements 2) (fun _ _ => .finite 2) (exactThresholds 8) 0 2 1).overflow 0 = some 2 ∧
    (executeFrame 8 1 (.allElements 1) (fun _ _ => .finite 2) (exactThresholds 8) 0).overflow 0 = some 1 := by
  decide +kernel

/-- Mixed rows distinguish the row-reducing Sum from channel reduction. -/
theorem multirow_mixed_axis_witness :
    (execute 8 1 (.allElements 2)
      (fun event _ => if event < 2 then .finite 0 else .finite 2) (exactThresholds 8) 0 2 1).overflow 0 = some 1 ∧
    (execute 8 1 (.axis 1 2 1)
      (fun event _ => if event < 2 then .finite 0 else .finite 2) (exactThresholds 8) 0 2 1).overflow 0 = some 1 ∧
    (execute 8 1 (.axis 2 1 1)
      (fun event _ => if event < 2 then .finite 0 else .finite 2) (exactThresholds 8) 0 2 1).overflow 0 = some 0 ∧
    (execute 8 1 (.axis 2 1 1)
      (fun event _ => if event < 2 then .finite 0 else .finite 2) (exactThresholds 8) 0 2 1).overflow 1 = some 1 := by
  decide +kernel

/-- Quantize each present public output cell without changing event/channel
identity or shape. Raw matrices remain the input to the overflow child. -/
def Observation.data (observed : Observation) (width : Int) (format : Numeric.LaneFormat) : Matrix :=
  fun lane position => (observed.rawData lane position).map
    (fun cell => ⟨cell.identity, Numeric.quantize width format cell.value⟩)

theorem digital_cells_contract (width : Int) (pairs : Nat) (positive : 0 < pairs)
    (format : Numeric.LaneFormat) (layout : Layout) (input : Nat → Trace.Payload)
    (thresholds : Nat → Nat → Thresholds) (first rows channels lane position : Nat) :
    (execute width pairs layout input thresholds first rows channels).data width format lane position =
      (cellSpec width (2 * pairs) input first rows channels lane position).map
        (fun cell => ⟨cell.identity, Numeric.quantize width format cell.value⟩) := by
  unfold Observation.data
  change (cellExec width (2 * pairs) input first rows channels lane position).map _ = _
  rw [cell_contract width (2 * pairs) (by omega)]

theorem digital_family_contract (width : Int) (pairs : Nat) (positive : 0 < pairs)
    (widthPositive : 0 < width) (format : Numeric.LaneFormat)
    (rows channels : Nat) (layout : Layout) (shape : compatible pairs rows channels layout)
    (input : Nat → Trace.Payload) (first : Nat) :
    PublicContract width pairs layout input (exactThresholds width) first rows channels
      (execute width pairs layout input (exactThresholds width) first rows channels) ∧
    ∀ lane position,
      (execute width pairs layout input (exactThresholds width) first rows channels).data width format lane position =
        (cellSpec width (2 * pairs) input first rows channels lane position).map
          (fun cell => ⟨cell.identity, Numeric.quantize width format cell.value⟩) :=
  ⟨(family_contract width pairs positive widthPositive rows channels layout shape input
      (exactThresholds width) first).2.2,
    fun lane position => digital_cells_contract width pairs positive format layout input
      (exactThresholds width) first rows channels lane position⟩

theorem finite_data_cell (width : Int) (pairs : Nat) (positive : 0 < pairs)
    (format : Numeric.LaneFormat) (layout : Layout) (input : Nat → Nat → Rat)
    (thresholds : Nat → Nat → Thresholds) (first rows channels lane position : Nat)
    (inside : position < rows * channels) :
    ∃ code : Int, 0 ≤ code ∧ code ≤ (Numeric.adcRail width.toNat : Int) ∧
      ((execute width pairs layout (fun e p => .finite (input e p)) thresholds
        first rows channels).data width format lane position).map Cell.value = some (.finite code) := by
  rw [digital_cells_contract width pairs positive]
  simp only [cellSpec, inside, ↓reduceIte, Numeric.affineSpec, Option.map_some]
  obtain ⟨code, lo, hi, result⟩ := Numeric.code_in_adc_range width format
    (.finite ((2 : Rat) ^ (width - 1) *
      (input ((first + position / channels) * (2 * pairs) + Source.lanePhase (2 * pairs) lane)
        (position % channels) + 1))) (by intro h; cases h)
  exact ⟨code, lo, hi, congrArg some result⟩

/-- Final fixed-point public matrix, including the guard and optional cast-back. -/
def Observation.fixedData (observed : Observation) (width : Int)
    (laneType : FixedPoint.LaneType) : Matrix :=
  fun lane position => (observed.rawData lane position).map
    (fun cell => ⟨cell.identity, fixedPointQuantize width laneType cell.value⟩)

theorem fixed_cells_contract (width : Int) (pairs : Nat) (positive : 0 < pairs)
    (laneType : FixedPoint.LaneType) (layout : Layout) (input : Nat → Trace.Payload)
    (thresholds : Nat → Nat → Thresholds) (first rows channels lane position : Nat) :
    (execute width pairs layout input thresholds first rows channels).fixedData width laneType lane position =
      (cellSpec width (2 * pairs) input first rows channels lane position).map
        (fun cell => ⟨cell.identity, fixedPointQuantize width laneType cell.value⟩) := by
  unfold Observation.fixedData
  change (cellExec width (2 * pairs) input first rows channels lane position).map _ = _
  rw [cell_contract width (2 * pairs) (by omega)]

theorem fixed_family_contract (width : Int) (pairs : Nat) (positive : 0 < pairs)
    (widthPositive : 0 < width) (laneType : FixedPoint.LaneType)
    (rows channels : Nat) (layout : Layout) (shape : compatible pairs rows channels layout)
    (input : Nat → Trace.Payload) (first : Nat) :
    PublicContract width pairs layout input (exactThresholds width) first rows channels
      (execute width pairs layout input (exactThresholds width) first rows channels) ∧
    ∀ lane position,
      (execute width pairs layout input (exactThresholds width) first rows channels).fixedData width laneType lane position =
        (cellSpec width (2 * pairs) input first rows channels lane position).map
          (fun cell => ⟨cell.identity, fixedPointQuantize width laneType cell.value⟩) :=
  ⟨(family_contract width pairs positive widthPositive rows channels layout shape input
      (exactThresholds width) first).2.2,
    fun lane position => fixed_cells_contract width pairs positive laneType layout input
      (exactThresholds width) first rows channels lane position⟩

/-- Every present fixed-point cell, for arbitrary legal raw lane coordinates,
keeps an integer ADC code after the actual optional cast-back. -/
theorem fixed_data_cell_integer (width : Int) (pairs : Nat) (positive : 0 < pairs)
    (widthPositive : 0 < width) (laneType : FixedPoint.LaneType) (indices : Nat → Nat → Int)
    (inputBounds : ∀ event position, laneType.lowerIndex ≤ indices event position ∧
      indices event position ≤ laneType.upperIndex)
    (layout : Layout) (thresholds : Nat → Nat → Thresholds)
    (first rows channels lane position : Nat) (inside : position < rows * channels) :
    ∃ code : Int, 0 ≤ code ∧ code < FixedPoint.radix width.toNat ∧
      ((execute width pairs layout (fixedPointInput width laneType indices) thresholds
        first rows channels).fixedData width laneType lane position).map Cell.value = some (.finite code) := by
  rw [fixed_cells_contract width pairs positive]
  simp only [cellSpec, inside, ↓reduceIte, Option.map_some, fixedPointInput_affine]
  obtain ⟨code, lo, hi, result⟩ := fixed_quantizer_integer width widthPositive laneType
    (indices ((first + position / channels) * (2 * pairs) + Source.lanePhase (2 * pairs) lane)
      (position % channels)) (inputBounds _ _).1 (inputBounds _ _).2
  exact ⟨code, lo, hi, congrArg some result⟩

end Casper.Blocks.AdcSim.Frame
