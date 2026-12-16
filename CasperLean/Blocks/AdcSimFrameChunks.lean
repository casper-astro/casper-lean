import CasperLean.Blocks.AdcSimContract
import CasperLean.Blocks.AdcSimFrameTrace

/-!
Complete arbitrary contiguous frame chunks. Absolute source indices preserve
downsampler phase across chunk boundaries. Each output port keeps its actual
selected row count. A resolved scalar may expand into the common child shape;
the expansion is admitted only for one actual source cell. The accepted child
Sum executes once on the entire frame, including dimensional reductions.
-/
namespace Casper.Blocks.AdcSim.FrameChunks

def inputEvents (start count : Nat) : List Nat :=
  (List.range count).map (fun offset => start + offset)

/-- Independent source-event selection, with no interpreter call. -/
def selectedEvents (n lane start count : Nat) : List Nat :=
  (inputEvents start count).filter (fun event => event % n == Source.lanePhase n lane)

def geometry (n start count channels lane : Nat) : Nat :=
  (selectedEvents n lane start count).length * channels

structure CellIdentity where
  event : Nat
  channel : Nat
  deriving DecidableEq

structure Cell where
  identity : CellIdentity
  value : Number
  deriving DecidableEq

abbrev Matrix := Nat → Nat → Option Cell

/-- Row-major cells are read from the actual recursively executed frame.
The guard retains zero channel dimensions and out-of-shape queries explicitly.
An absent mathematical cell is not a source validity signal. -/
def cellExec (width : Int) (n : Nat) (input : Nat → Trace.Payload)
    (start count channels lane position : Nat) : Option Cell :=
  if position < (Trace.frame width n lane input start count).length * channels then
    ((Trace.frame width n lane input start count)[position / channels]?).map
      (fun sample =>
        ⟨⟨sample.event, position % channels⟩, sample.value (position % channels)⟩)
  else none

/-- Independent selected-event lookup and affine formula. The specification
does not call the frame interpreter or the numerical primitive interpreter. -/
def cellSpec (width : Int) (n : Nat) (input : Nat → Trace.Payload)
    (start count channels lane position : Nat) : Option Cell :=
  if position < (selectedEvents n lane start count).length * channels then
    ((selectedEvents n lane start count)[position / channels]?).map
      (fun event => ⟨⟨event, position % channels⟩,
        Numeric.affineSpec width (input event (position % channels))⟩)
  else none

theorem selected_rows_contract (width : Int) (n : Nat) (input : Nat → Trace.Payload)
    (start count lane : Nat) :
    Trace.frame width n lane input start count =
      (selectedEvents n lane start count).map (fun event =>
        Trace.FrameSample.mk event (fun channel => Numeric.affineSpec width (input event channel))) :=
  Trace.frameRows_contract width n lane input (inputEvents start count)

theorem row_events (width : Int) (n : Nat) (input : Nat → Trace.Payload)
    (start count lane : Nat) :
    (Trace.frame width n lane input start count).map Trace.FrameSample.event =
      selectedEvents n lane start count :=
  Trace.frame_identity width n lane input (inputEvents start count)

theorem frame_length (width : Int) (n : Nat) (input : Nat → Trace.Payload)
    (start count lane : Nat) :
    (Trace.frame width n lane input start count).length =
      (selectedEvents n lane start count).length := by
  have lengths := congrArg List.length (row_events width n input start count lane)
  simpa using lengths

theorem cell_contract (width : Int) (n : Nat) (input : Nat → Trace.Payload)
    (start count channels lane position : Nat) :
    cellExec width n input start count channels lane position =
      cellSpec width n input start count channels lane position := by
  by_cases inside : position < (selectedEvents n lane start count).length * channels
  · simp only [cellExec, cellSpec, selected_rows_contract, List.length_map,
      inside, ↓reduceIte, List.getElem?_map]
    cases (selectedEvents n lane start count)[position / channels]? <;> rfl
  · simp only [cellExec, cellSpec, selected_rows_contract, List.length_map,
      inside, ↓reduceIte]

theorem matrix_contract (width : Int) (n : Nat) (input : Nat → Trace.Payload)
    (start count channels : Nat) :
    cellExec width n input start count channels = cellSpec width n input start count channels := by
  funext lane position
  exact cell_contract width n input start count channels lane position

theorem selected_member (n lane start count event : Nat) :
    event ∈ selectedEvents n lane start count ↔
      event ∈ inputEvents start count ∧ event % n = Source.lanePhase n lane := by
  simp [selectedEvents]

theorem input_event_bounds (start count event : Nat)
    (member : event ∈ inputEvents start count) : start ≤ event ∧ event < start + count := by
  obtain ⟨offset, offsetMember, identity⟩ := List.mem_map.mp member
  have offsetBound := List.mem_range.mp offsetMember
  omega

theorem selected_event_bounds (n lane start count event : Nat)
    (member : event ∈ selectedEvents n lane start count) :
    start ≤ event ∧ event < start + count :=
  input_event_bounds start count event ((selected_member n lane start count event).1 member).1

theorem input_events_strict (start count : Nat) :
    (inputEvents start count).Pairwise (fun a b => a < b) := by
  unfold inputEvents
  rw [← List.range'_eq_map_range]
  exact List.pairwise_lt_range'

theorem selected_events_strict (n lane start count : Nat) :
    (selectedEvents n lane start count).Pairwise (fun a b => a < b) :=
  (input_events_strict start count).filter _

theorem selected_events_nodup (n lane start count : Nat) :
    (selectedEvents n lane start count).Nodup :=
  (selected_events_strict n lane start count).imp Nat.ne_of_lt

theorem executed_events_strict (width : Int) (n : Nat) (input : Nat → Trace.Payload)
    (start count lane : Nat) :
    ((Trace.frame width n lane input start count).map Trace.FrameSample.event).Pairwise
      (fun a b => a < b) := by
  rw [row_events]
  exact selected_events_strict n lane start count

theorem executed_events_nodup (width : Int) (n : Nat) (input : Nat → Trace.Payload)
    (start count lane : Nat) :
    ((Trace.frame width n lane input start count).map Trace.FrameSample.event).Nodup := by
  rw [row_events]
  exact selected_events_nodup n lane start count

/-- Every input row belongs to exactly one public downsampler before any
intentional scalar expansion at the child interface. -/
theorem selected_partition (n : Nat) (positive : 0 < n) (start count event : Nat)
    (member : event ∈ inputEvents start count) :
    ∃ lane, lane < n ∧ event ∈ selectedEvents n lane start count ∧
      ∀ other, other < n → event ∈ selectedEvents n other start count → other = lane := by
  obtain ⟨lane, bound, phase, _⟩ :=
    Source.phase_partition n (event % n) positive (Nat.mod_lt event positive)
  refine ⟨lane, bound, (selected_member n lane start count event).2 ⟨member, phase.symm⟩, ?_⟩
  intro other otherBound otherMember
  have otherPhase := ((selected_member n other start count event).1 otherMember).2
  exact Source.phase_injective n other lane otherBound bound (otherPhase.symm.trans phase.symm)

/-- A valid local coordinate has a selected event, a valid source channel,
and an actual executed cell with the independent numerical value. -/
theorem cell_present (width : Int) (n : Nat) (input : Nat → Trace.Payload)
    (start count channels lane position : Nat)
    (inside : position < geometry n start count channels lane) :
    ∃ event, event ∈ selectedEvents n lane start count ∧ position % channels < channels ∧
      cellExec width n input start count channels lane position =
        some ⟨⟨event, position % channels⟩,
          Numeric.affineSpec width (input event (position % channels))⟩ := by
  have inside' : position < (selectedEvents n lane start count).length * channels := inside
  have channelsPositive : 0 < channels := by
    cases channels with
    | zero => simp at inside'
    | succ channels => omega
  have rowBound : position / channels < (selectedEvents n lane start count).length :=
    (Nat.div_lt_iff_lt_mul channelsPositive).2 inside'
  let event := (selectedEvents n lane start count)[position / channels]'rowBound
  have lookup : (selectedEvents n lane start count)[position / channels]? = some event :=
    List.getElem?_eq_getElem rowBound
  refine ⟨event, List.mem_of_getElem? lookup, Nat.mod_lt position channelsPositive, ?_⟩
  rw [cell_contract]
  simp [cellSpec, inside', lookup]

/-- Every input event/channel is present in the executed, unexpanded output
frames even when different public lanes have different output row counts. -/
theorem every_input_cell_delivered (width : Int) (n : Nat) (positive : 0 < n)
    (input : Nat → Trace.Payload) (start count channels event channel : Nat)
    (member : event ∈ inputEvents start count) (channelBound : channel < channels) :
    ∃ lane position, lane < n ∧ position < geometry n start count channels lane ∧
      cellExec width n input start count channels lane position =
        some ⟨⟨event, channel⟩, Numeric.affineSpec width (input event channel)⟩ := by
  obtain ⟨lane, laneBound, selected, _⟩ := selected_partition n positive start count event member
  obtain ⟨row, lookup⟩ := List.mem_iff_getElem?.1 selected
  have rowBound := (List.getElem?_eq_some_iff.1 lookup).1
  have channelsPositive : 0 < channels := by omega
  have positionBound : row * channels + channel < (selectedEvents n lane start count).length * channels :=
    CasperLean.OfDetectBus.radix_bound row channels channel
      (selectedEvents n lane start count).length rowBound channelBound
  refine ⟨lane, row * channels + channel, laneBound, positionBound, ?_⟩
  rw [cell_contract]
  simp [cellSpec, positionBound,
    CasperLean.OfDetectBus.radix_div row channels channel channelsPositive channelBound,
    CasperLean.OfDetectBus.radix_mod row channels channel channelBound, lookup]

/-- Geometry is resolved from input dimensions and independent phase selection.
A scalar flag requires exactly one actual cell. A vector flag requires the
target width. A nonunit target has a vector anchor among the source ports. -/
def compatible (pairs channels start count : Nat) (layout : Layout) (scalar : Nat → Bool) : Prop :=
  CasperLean.OfDetectBus.layoutSupported pairs layout ∧
  (∀ lane, lane < 2 * pairs →
    if scalar lane then geometry (2 * pairs) start count channels lane = 1
    else geometry (2 * pairs) start count channels lane = CasperLean.OfDetectBus.inputLanes layout) ∧
  (CasperLean.OfDetectBus.inputLanes layout = 1 ∨
    ∃ lane, lane < 2 * pairs ∧ scalar lane = false)

def sourcePosition (scalar : Nat → Bool) (lane position : Nat) : Nat :=
  if scalar lane then 0 else position

def resolvedCell (data : Matrix) (scalar : Nat → Bool) (lane position : Nat) : Option Cell :=
  data lane (sourcePosition scalar lane position)

def cellValue : Option Cell → Number
  | some cell => cell.value
  | none => .nan

def childInput (data : Matrix) (scalar : Nat → Bool)
    (thresholds : Nat → Nat → Thresholds) : CasperLean.OfDetectBus.Input :=
  ⟨fun lane => if scalar lane then .scalar (cellValue (data lane 0))
    else .lanes (fun position => cellValue (data lane position)), thresholds⟩

theorem child_sample (data : Matrix) (scalar : Nat → Bool)
    (thresholds : Nat → Nat → Thresholds) (lane position : Nat) :
    CasperLean.OfDetectBus.sample (childInput data scalar thresholds) lane position =
      cellValue (resolvedCell data scalar lane position) := by
  cases marked : scalar lane <;>
    simp [childInput, CasperLean.OfDetectBus.sample, CasperLean.OfDetectBus.atLane,
      resolvedCell, sourcePosition, marked]

theorem resolved_position_bound (pairs channels start count : Nat) (layout : Layout)
    (scalar : Nat → Bool) (shape : compatible pairs channels start count layout scalar)
    (lane position : Nat) (laneBound : lane < 2 * pairs)
    (positionBound : position < CasperLean.OfDetectBus.inputLanes layout) :
    sourcePosition scalar lane position < geometry (2 * pairs) start count channels lane := by
  have portShape := shape.2.1 lane laneBound
  cases marked : scalar lane with
  | false =>
      have size : geometry (2 * pairs) start count channels lane =
          CasperLean.OfDetectBus.inputLanes layout := by simpa [marked] using portShape
      simpa [sourcePosition, marked, size] using positionBound
  | true =>
      have size : geometry (2 * pairs) start count channels lane = 1 :=
        by simpa [marked] using portShape
      simp [sourcePosition, marked, size]

/-- Every child read in a compatible public shape is a real source cell.
The scalar case repeats coordinate zero deliberately, preserving its identity. -/
theorem resolved_cell_present (width : Int) (pairs channels start count : Nat)
    (layout : Layout) (scalar : Nat → Bool)
    (shape : compatible pairs channels start count layout scalar)
    (input : Nat → Trace.Payload) (lane position : Nat) (laneBound : lane < 2 * pairs)
    (positionBound : position < CasperLean.OfDetectBus.inputLanes layout) :
    ∃ event, event ∈ selectedEvents (2 * pairs) lane start count ∧
      sourcePosition scalar lane position % channels < channels ∧
      resolvedCell (cellExec width (2 * pairs) input start count channels) scalar lane position =
        some ⟨⟨event, sourcePosition scalar lane position % channels⟩,
          Numeric.affineSpec width (input event (sourcePosition scalar lane position % channels))⟩ :=
  cell_present width (2 * pairs) input start count channels lane
    (sourcePosition scalar lane position)
    (resolved_position_bound pairs channels start count layout scalar shape lane position
      laneBound positionBound)

structure Contribution where
  pair : Nat
  position : Nat
  first : Option CellIdentity
  second : Option CellIdentity
  deriving DecidableEq

def compiledContributors (pairs : Nat) (layout : Layout) (data : Matrix)
    (scalar : Nat → Bool) (output : Nat) : List Contribution :=
  (CasperLean.OfDetectBus.jobs pairs layout output).map (fun job =>
    ⟨job.detector.index, job.lane,
      (resolvedCell data scalar job.detector.first job.lane).map Cell.identity,
      (resolvedCell data scalar job.detector.second job.lane).map Cell.identity⟩)

def contributorSpec (pairs : Nat) (layout : Layout) (data : Matrix)
    (scalar : Nat → Bool) (output : Nat) : List Contribution :=
  (CasperLean.OfDetectBus.origins pairs layout output).map (fun origin =>
    ⟨origin.pair, origin.lane,
      (resolvedCell data scalar origin.pair origin.lane).map Cell.identity,
      (resolvedCell data scalar (origin.pair + pairs) origin.lane).map Cell.identity⟩)

theorem contributor_composition (pairs : Nat) (layout : Layout) (data : Matrix)
    (scalar : Nat → Bool) (output : Nat) :
    compiledContributors pairs layout data scalar output =
      contributorSpec pairs layout data scalar output := by
  cases layout <;>
    simp [compiledContributors, contributorSpec, CasperLean.OfDetectBus.jobs,
      CasperLean.OfDetectBus.children, CasperLean.OfDetectBus.child,
      CasperLean.OfDetectBus.origins, CasperLean.OfDetectBus.axisLane,
      List.map_map, Function.comp_def]

structure Observation where
  start : Nat
  count : Nat
  channels : Nat
  rawData : Matrix
  overflow : Nat → Option Rat
  contributors : Nat → List Contribution

/-- One invocation represents one complete frame, not one output row. -/
def execute (width : Int) (pairs : Nat) (layout : Layout)
    (input : Nat → Trace.Payload) (thresholds : Nat → Nat → Thresholds)
    (start count channels : Nat) (scalar : Nat → Bool) : Observation :=
  let data := cellExec width (2 * pairs) input start count channels
  ⟨start, count, channels, data,
    fun output => CasperLean.OfDetectBus.runEvent pairs layout (childInput data scalar thresholds) output,
    compiledContributors pairs layout data scalar⟩

def ValidResolvedCells (width : Int) (pairs : Nat) (layout : Layout)
    (input : Nat → Trace.Payload) (start count channels : Nat) (scalar : Nat → Bool)
    (data : Matrix) : Prop :=
  ∀ lane, lane < 2 * pairs → ∀ position, position < CasperLean.OfDetectBus.inputLanes layout →
    ∃ event, event ∈ selectedEvents (2 * pairs) lane start count ∧
      sourcePosition scalar lane position % channels < channels ∧
      resolvedCell data scalar lane position =
        some ⟨⟨event, sourcePosition scalar lane position % channels⟩,
          Numeric.affineSpec width (input event (sourcePosition scalar lane position % channels))⟩

def PublicContract (width : Int) (pairs : Nat) (layout : Layout)
    (input : Nat → Trace.Payload) (thresholds : Nat → Nat → Thresholds)
    (start count channels : Nat) (scalar : Nat → Bool) (observed : Observation) : Prop :=
  observed.start = start ∧ observed.count = count ∧ observed.channels = channels ∧
  (∀ lane position, observed.rawData lane position =
    cellSpec width (2 * pairs) input start count channels lane position) ∧
  ValidResolvedCells width pairs layout input start count channels scalar observed.rawData ∧
  (∀ output, output < CasperLean.OfDetectBus.outputLanes layout →
    observed.overflow output = some (CasperLean.OfDetectBus.publicCount pairs layout
      (childInput (cellSpec width (2 * pairs) input start count channels) scalar thresholds) output : Rat) ∧
    observed.contributors output = contributorSpec pairs layout
      (cellSpec width (2 * pairs) input start count channels) scalar output)

/-- Complete arbitrary-chunk family contract with source-geometric shape and
scalar-expansion hypotheses. No hypothesis assumes produced values, child
correctness, frame divisibility, or agreement with an execution result. -/
theorem family_contract (width : Int) (pairs : Nat) (positive : 0 < pairs) (widthPositive : 0 < width)
    (layout : Layout) (start count channels : Nat) (scalar : Nat → Bool)
    (shape : compatible pairs channels start count layout scalar)
    (input : Nat → Trace.Payload) (thresholds : Nat → Nat → Thresholds) :
    CasperLean.OfDetectBus.configurationClass ⟨2 * (pairs : Int), width⟩ = .ready pairs ∧
    compatible pairs channels start count layout scalar ∧
    PublicContract width pairs layout input thresholds start count channels scalar
      (execute width pairs layout input thresholds start count channels scalar) := by
  refine ⟨CasperLean.OfDetectBus.ready_configuration pairs positive width widthPositive, shape, ?_⟩
  have cells := matrix_contract width (2 * pairs) input start count channels
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro lane position
    exact cell_contract width (2 * pairs) input start count channels lane position
  · intro lane laneBound position positionBound
    exact resolved_cell_present width pairs channels start count layout scalar shape input
      lane position laneBound positionBound
  · intro output _
    constructor
    · change CasperLean.OfDetectBus.runEvent pairs layout
        (childInput (cellExec width (2 * pairs) input start count channels) scalar thresholds) output = _
      rw [cells]
      exact CasperLean.OfDetectBus.runEvent_contract pairs layout _ output
    · change compiledContributors pairs layout
        (cellExec width (2 * pairs) input start count channels) scalar output = _
      rw [cells]
      exact contributor_composition pairs layout _ scalar output

/-- All actual child contributors read present cells, including expanded
scalar ports and multidimensional Sum layouts. -/
theorem contributing_cells_present (width : Int) (pairs channels start count : Nat)
    (layout : Layout) (scalar : Nat → Bool)
    (shape : compatible pairs channels start count layout scalar)
    (input : Nat → Trace.Payload) (output : Nat)
    (outputBound : output < CasperLean.OfDetectBus.outputLanes layout)
    (origin : CasperLean.OfDetectBus.Origin)
    (member : origin ∈ CasperLean.OfDetectBus.origins pairs layout output) :
    (∃ cell, resolvedCell (cellExec width (2 * pairs) input start count channels)
      scalar origin.pair origin.lane = some cell) ∧
    (∃ cell, resolvedCell (cellExec width (2 * pairs) input start count channels)
      scalar (origin.pair + pairs) origin.lane = some cell) := by
  have bounds := CasperLean.OfDetectBus.origin_bounded pairs layout output origin
    shape.1 outputBound member
  obtain ⟨first, _, _, firstCell⟩ :=
    resolved_cell_present width pairs channels start count layout scalar shape input
      origin.pair origin.lane (by omega) bounds.2
  obtain ⟨second, _, _, secondCell⟩ :=
    resolved_cell_present width pairs channels start count layout scalar shape input
      (origin.pair + pairs) origin.lane (by omega) bounds.2
  exact ⟨⟨_, firstCell⟩, ⟨_, secondCell⟩⟩

/-- Job identities remain distinct even when scalar expansion deliberately
repeats a source-cell identity at several resolved positions. -/
theorem no_duplicate_contributors (pairs : Nat) (layout : Layout) (data : Matrix)
    (scalar : Nat → Bool) (output : Nat)
    (bound : output < CasperLean.OfDetectBus.outputLanes layout) :
    (compiledContributors pairs layout data scalar output).Nodup := by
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
    (start count channels : Nat) (scalar : Nat → Bool) (output : Nat) :
    ∃ value : Nat, value ≤ CasperLean.OfDetectBus.capacity pairs layout output ∧
      (execute width pairs layout input thresholds start count channels scalar).overflow output =
        some (value : Rat) :=
  CasperLean.OfDetectBus.numerical_range pairs layout _ output

theorem productive_for_every_input (width : Int) (pairs : Nat) (layout : Layout)
    (input : Nat → Trace.Payload) (thresholds : Nat → Nat → Thresholds)
    (start count channels : Nat) (scalar : Nat → Bool) (output : Nat) :
    ∃ value, (execute width pairs layout input thresholds start count channels scalar).overflow output =
      some value :=
  CasperLean.OfDetectBus.total_productive pairs layout _ output

/-- Complete aligned frames are a constructive subclass of the arbitrary
chunk geometry, for every row and channel count, including zero extents. -/
theorem aligned_geometry (n : Nat) (positive : 0 < n) (first rows channels lane : Nat) :
    geometry n (first * n) (rows * n) channels lane = rows * channels := by
  have rowsLength : (selectedEvents n lane (first * n) (rows * n)).length = rows := by
    simpa only [frame_length] using
      FrameTrace.aligned_rows_length (0 : Int) n positive (fun _ _ => .finite 0) first rows lane
  simp [geometry, rowsLength]

theorem aligned_compatible (pairs rows channels first : Nat) (positive : 0 < pairs)
    (layout : Layout) (supported : CasperLean.OfDetectBus.layoutSupported pairs layout)
    (size : CasperLean.OfDetectBus.inputLanes layout = rows * channels) :
    compatible pairs channels (first * (2 * pairs)) (rows * (2 * pairs)) layout (fun _ => false) := by
  refine ⟨supported, ?_, Or.inr ⟨0, by omega, rfl⟩⟩
  intro lane _
  simpa [aligned_geometry (2 * pairs) (by omega)] using size.symm

theorem empty_chunk_cells (width : Int) (n : Nat) (input : Nat → Trace.Payload)
    (start channels lane position : Nat) :
    cellExec width n input start 0 channels lane position = none := by
  simp [cellExec, Trace.frame, Trace.frameRows]

theorem zero_channels_no_cells (width : Int) (n : Nat) (input : Nat → Trace.Payload)
    (start count lane position : Nat) :
    cellExec width n input start count 0 lane position = none := by simp [cellExec]

def irregularScalar : Nat → Bool := fun lane => lane == 0

def irregularInput : Nat → Trace.Payload :=
  fun event _ => if event = 2 then .finite 1 else .finite (-1)

/-- Three input rows at factor two yield one scalar on lane zero and two rows
on lane one. This legitimate expansion is not restricted to aligned chunks. -/
theorem irregular_shape : compatible 1 1 0 3 (.allElements 2) irregularScalar := by
  refine ⟨rfl, ?_, Or.inr ⟨1, by decide, by decide⟩⟩
  intro lane bound
  have alternatives : lane = 0 ∨ lane = 1 := by omega
  rcases alternatives with identity | identity <;> subst lane <;> decide

/-- One scalar identity is intentionally reused for both child coordinates;
the second port keeps its two distinct event identities and the Sum returns
one overflow count for the entire three-row input frame. -/
theorem irregular_scalar_expansion_witness :
    (execute 8 1 (.allElements 2) irregularInput (exactThresholds 8) 0 3 1 irregularScalar).overflow 0 =
      some 1 ∧
    (execute 8 1 (.allElements 2) irregularInput (exactThresholds 8) 0 3 1 irregularScalar).contributors 0 =
      [⟨0, 0, some ⟨1, 0⟩, some ⟨0, 0⟩⟩,
       ⟨0, 1, some ⟨1, 0⟩, some ⟨2, 0⟩⟩] := by
  decide +kernel

/-- Quantization preserves each irregular frame's shape and source identity.
The scalar-expansion rule is still applied only when feeding the overflow child. -/
def Observation.data (observed : Observation) (width : Int) (format : Numeric.LaneFormat) : Matrix :=
  fun lane position => (observed.rawData lane position).map
    (fun cell => ⟨cell.identity, Numeric.quantize width format cell.value⟩)

theorem digital_cells_contract (width : Int) (pairs : Nat)
    (format : Numeric.LaneFormat) (layout : Layout) (input : Nat → Trace.Payload)
    (thresholds : Nat → Nat → Thresholds) (start count channels lane position : Nat)
    (scalar : Nat → Bool) :
    (execute width pairs layout input thresholds start count channels scalar).data width format lane position =
      (cellSpec width (2 * pairs) input start count channels lane position).map
        (fun cell => ⟨cell.identity, Numeric.quantize width format cell.value⟩) := by
  unfold Observation.data
  change (cellExec width (2 * pairs) input start count channels lane position).map _ = _
  rw [cell_contract]

theorem digital_family_contract (width : Int) (pairs : Nat) (positive : 0 < pairs)
    (widthPositive : 0 < width) (format : Numeric.LaneFormat)
    (layout : Layout) (start count channels : Nat) (scalar : Nat → Bool)
    (shape : compatible pairs channels start count layout scalar)
    (input : Nat → Trace.Payload) :
    PublicContract width pairs layout input (exactThresholds width) start count channels scalar
      (execute width pairs layout input (exactThresholds width) start count channels scalar) ∧
    ∀ lane position,
      (execute width pairs layout input (exactThresholds width) start count channels scalar).data width format lane position =
        (cellSpec width (2 * pairs) input start count channels lane position).map
          (fun cell => ⟨cell.identity, Numeric.quantize width format cell.value⟩) :=
  ⟨(family_contract width pairs positive widthPositive layout start count channels scalar shape input
      (exactThresholds width)).2.2,
    fun lane position => digital_cells_contract width pairs format layout input
      (exactThresholds width) start count channels lane position scalar⟩

def Observation.fixedData (observed : Observation) (width : Int)
    (laneType : FixedPoint.LaneType) : Matrix :=
  fun lane position => (observed.rawData lane position).map
    (fun cell => ⟨cell.identity, fixedPointQuantize width laneType cell.value⟩)

theorem fixed_cells_contract (width : Int) (pairs : Nat)
    (laneType : FixedPoint.LaneType) (layout : Layout) (input : Nat → Trace.Payload)
    (thresholds : Nat → Nat → Thresholds) (start count channels lane position : Nat)
    (scalar : Nat → Bool) :
    (execute width pairs layout input thresholds start count channels scalar).fixedData width laneType lane position =
      (cellSpec width (2 * pairs) input start count channels lane position).map
        (fun cell => ⟨cell.identity, fixedPointQuantize width laneType cell.value⟩) := by
  unfold Observation.fixedData
  change (cellExec width (2 * pairs) input start count channels lane position).map _ = _
  rw [cell_contract]

theorem fixed_family_contract (width : Int) (pairs : Nat) (positive : 0 < pairs)
    (widthPositive : 0 < width) (laneType : FixedPoint.LaneType)
    (layout : Layout) (start count channels : Nat) (scalar : Nat → Bool)
    (shape : compatible pairs channels start count layout scalar)
    (input : Nat → Trace.Payload) :
    PublicContract width pairs layout input (exactThresholds width) start count channels scalar
      (execute width pairs layout input (exactThresholds width) start count channels scalar) ∧
    ∀ lane position,
      (execute width pairs layout input (exactThresholds width) start count channels scalar).fixedData width laneType lane position =
        (cellSpec width (2 * pairs) input start count channels lane position).map
          (fun cell => ⟨cell.identity, fixedPointQuantize width laneType cell.value⟩) :=
  ⟨(family_contract width pairs positive widthPositive layout start count channels scalar shape input
      (exactThresholds width)).2.2,
    fun lane position => fixed_cells_contract width pairs laneType layout input
      (exactThresholds width) start count channels lane position scalar⟩

end Casper.Blocks.AdcSim.FrameChunks
