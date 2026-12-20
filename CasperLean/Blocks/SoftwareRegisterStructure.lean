import CasperLean.Blocks.SoftwareRegisterConfig

/-!
# Source-directed software-register drawing plan

The plan describes the resolved child primitives and indexed field wiring of
`swreg_init`; it is a typed reduced drawing, not a claim that MATLAB or the
vendor library has executed.  The To-direction `cast_gw` Convert latency of one
is an ASSUMPTION: `swreg_init` re-adds `cast_gw` from `xbsIndex_r4/Convert`
without passing `latency`, so the value is the vendor library default.  It is
supported only by the stored SLX instance (`latency` = 1) and the source comment
"+1 hardcoded for the cast" (`swreg_init.m:140`); vendor resolution is external.

At the fixed pin the From `Reinterpret` receives the corresponding signed or
unsigned popup string. Signed simulation fields select the signed RWV converter;
the following stored-integer conversion wraps rather than saturates. The To
simulation outport is explicitly the one-based field index. Symbolic child
delays refer to the register mask's resolved `io_delay` value.
Raw MATLAB evaluation, graph cleanup and vendor execution remain external.
-/

namespace Casper.SoftwareRegister

structure LayoutEntry where
  index : Nat
  field : Field
  lowBit : Nat
  deriving DecidableEq

/-- First mask field is most significant; its offset is the width of its suffix. -/
def layoutFrom (start : Nat) : List Field → List LayoutEntry
  | [] => []
  | f :: fs => ⟨start, f, totalWidth fs⟩ :: layoutFrom (start + 1) fs

def layout (c : Config) : List LayoutEntry := layoutFrom 0 c.fields

@[simp] theorem layoutFrom_nil (start : Nat) : layoutFrom start [] = [] := rfl

@[simp] theorem layoutFrom_cons (start : Nat) (f : Field) (fs : List Field) :
    layoutFrom start (f :: fs) =
      ⟨start, f, totalWidth fs⟩ :: layoutFrom (start + 1) fs := rfl

theorem layout_length (start : Nat) (fs : List Field) :
    (layoutFrom start fs).length = fs.length := by
  induction fs generalizing start with
  | nil => rfl
  | cons f fs ih => simp [layoutFrom, ih]

theorem layout_fields_preserved (start : Nat) (fs : List Field) :
    (layoutFrom start fs).map (·.field) = fs := by
  induction fs generalizing start with
  | nil => rfl
  | cons f fs ih => simp [layoutFrom, ih]

theorem layout_index_range (start : Nat) (fs : List Field) (l : LayoutEntry)
    (h : l ∈ layoutFrom start fs) : start ≤ l.index ∧ l.index < start + fs.length := by
  induction fs generalizing start with
  | nil => simp [layoutFrom] at h
  | cons f fs ih =>
      simp only [layoutFrom, List.mem_cons] at h
      rcases h with rfl | h
      · simp
      · have hr := ih (start + 1) h
        simp only [List.length_cons]
        omega

theorem layout_slice_bound (start : Nat) (fs : List Field) (l : LayoutEntry)
    (h : l ∈ layoutFrom start fs) : l.lowBit + l.field.width ≤ totalWidth fs := by
  induction fs generalizing start with
  | nil => simp [layoutFrom] at h
  | cons f fs ih =>
      simp only [layoutFrom, List.mem_cons] at h
      rcases h with rfl | h
      · simp [totalWidth]; omega
      · have hr := ih (start + 1) h
        simp only [totalWidth_cons]
        omega

/-- Every suffix lane lies strictly below the preceding lane's first bit when it is nonempty. -/
theorem suffix_below_head (start : Nat) (f : Field) (fs : List Field) (l : LayoutEntry)
    (h : l ∈ layoutFrom (start + 1) fs) :
    l.lowBit + l.field.width ≤ (⟨start, f, totalWidth fs⟩ : LayoutEntry).lowBit := by
  exact layout_slice_bound (start + 1) fs l h

/-- Index tags remain unique even if two raw field names or payloads coincide. -/
theorem layout_index_unique (start : Nat) (fs : List Field) (a b : LayoutEntry)
    (ha : a ∈ layoutFrom start fs) (hb : b ∈ layoutFrom start fs)
    (heq : a.index = b.index) : a = b := by
  induction fs generalizing start with
  | nil => simp [layoutFrom] at ha
  | cons f fs ih =>
      simp only [layoutFrom, List.mem_cons] at ha hb
      rcases ha with rfl | ha
      · rcases hb with rfl | hb
        · rfl
        · have h := layout_index_range (start + 1) fs b hb
          simp only at heq
          omega
      · rcases hb with rfl | hb
        · have h := layout_index_range (start + 1) fs a ha
          simp only at heq
          omega
        · exact ih (start + 1) ha hb

theorem legal_slices_fit_32 (c : Config) (hc : c.Legal) (l : LayoutEntry)
    (h : l ∈ layout c) : l.lowBit + l.field.width ≤ 32 := by
  have hslice := layout_slice_bound 0 c.fields l h
  have htotal := legal_width_bound c hc
  omega

inductive Primitive where
  | fieldInput (port : Nat)
  | fieldOutput (port : Nat)
  | assertion (format : Field)
  | reinterpret (arith : Arith) (binPoint : Int)
  /-- Legacy raw-code primitive, retained as an interpreter input but never
  emitted by the fixed source plan. -/
  | reinterpretRawCode (rawArithCode : Nat) (binPoint : Int)
  | concatenate (inputs : Nat)
  | delay (latency : Nat)
  | convertUnsigned32 (latency : Nat)
  | gatewayOut (hdlPort : Bool)
  | gatewayInUnsigned32 (samplePeriod : String)
  | terminator
  | initConstant (lowBit : Nat)
  | convertSimulationUnsigned (width : Nat) (binPoint : Int)
  | convertSimulationSigned (width : Nat) (binPoint : Int)
  | storedUnsignedInteger (width : Nat) (saturates : Bool)
  | shiftGain (bits : Nat)
  | sumUnsigned32 (inputs : Nat)
  | slice (width lowBit : Nat) (booleanOutput : Bool)
  deriving DecidableEq

structure LanePlan where
  label : LayoutEntry
  hardware : List Primitive
  simulation : List Primitive
  /-- The exact explicitly requested source outport number, not a vendor-resolved number. -/
  declaredOutputPort : Option Nat
  deriving DecidableEq

/-- The repaired numeric-code test selects signed conversion exactly for code 1. -/
def simulationConversion (arith : Arith) (width : Nat) (binPoint : Int) : Primitive :=
  if arith = .signed then .convertSimulationSigned width binPoint
  else .convertSimulationUnsigned width binPoint

theorem simulation_signed_conversion_is_signed (width : Nat) (binPoint : Int) :
    simulationConversion .signed width binPoint =
      .convertSimulationSigned width binPoint := rfl

theorem simulation_unsigned_conversion_is_unsigned (width : Nat) (binPoint : Int) :
    simulationConversion .unsigned width binPoint =
      .convertSimulationUnsigned width binPoint := rfl

theorem simulation_conversion_preserves_signedness (a : Arith) (width : Nat) (binPoint : Int) :
    (simulationConversion a width binPoint = .convertSimulationSigned width binPoint) ↔
      a = .signed := by
  cases a <;> simp [simulationConversion]

/-- `SaturateOnIntegerOverflow = off` for the stored-integer conversion. -/
def storedConversionSaturates : Bool := false

theorem stored_conversion_wraps : storedConversionSaturates = false := rfl

/-- The raw numeric mask type code (`arith_types` entry) for a resolved field. -/
def arithCode : Arith → Nat
  | .unsigned => 0
  | .signed => 1
  | .boolean => 2

@[simp] theorem arithCode_unsigned : arithCode .unsigned = 0 := rfl
@[simp] theorem arithCode_signed : arithCode .signed = 1 := rfl
@[simp] theorem arithCode_boolean : arithCode .boolean = 2 := rfl

/-- The fixed source resolves the numeric code before passing the popup value.
This helper is emitted only for non-Boolean fields. -/
def fromReinterpret (arith : Arith) (binPoint : Int) : Primitive :=
  .reinterpret arith binPoint

theorem from_signed_reinterpret_is_typed (binPoint : Int) :
    fromReinterpret .signed binPoint = .reinterpret .signed binPoint := rfl

theorem from_unsigned_reinterpret_is_typed (binPoint : Int) :
    fromReinterpret .unsigned binPoint = .reinterpret .unsigned binPoint := rfl

theorem from_reinterpret_is_never_raw (a : Arith) (code : Nat) (binPoint p : Int) :
    fromReinterpret a binPoint ≠ .reinterpretRawCode code p := by
  simp [fromReinterpret]

def lanePlan (c : Config) (l : LayoutEntry) : LanePlan :=
  match c.direction with
  | .toProcessor =>
      { label := l
        hardware := [.fieldInput (l.index + 1), .assertion l.field,
          .reinterpret .unsigned 0]
        simulation := if c.simPort then
          [.delay (c.ioDelay + 1), .gatewayOut false, .fieldOutput (l.index + 1)] else []
        declaredOutputPort := if c.simPort then some (l.index + 1) else none }
  | .fromProcessor =>
      { label := l
        hardware := [.slice l.field.width l.lowBit (decide (l.field.arith = .boolean))] ++
          (if l.field.arith = .boolean then [] else
            [fromReinterpret l.field.arith l.field.binPoint]) ++
          [.fieldOutput (l.index + 1)]
        simulation :=
          [if c.simPort then .fieldInput (l.index + 1) else .initConstant l.lowBit,
           simulationConversion l.field.arith l.field.width l.field.binPoint,
           .storedUnsignedInteger l.field.width storedConversionSaturates, .shiftGain l.lowBit]
        declaredOutputPort := some (l.index + 1) }

def sharedPlan (c : Config) : List Primitive :=
  match c.direction with
  | .toProcessor =>
      (if 1 < c.fields.length then [.concatenate c.fields.length] else []) ++
      [.delay c.ioDelay, .convertUnsigned32 1, .gatewayOut true, .terminator]
  | .fromProcessor =>
      (if 1 < c.fields.length then [.sumUnsigned32 c.fields.length] else []) ++
      [.gatewayInUnsigned32 c.samplePeriod, .delay c.ioDelay]

structure DrawingPlan where
  shared : List Primitive
  lanes : List LanePlan
  deriving DecidableEq

def sourcePlan (c : Config) : DrawingPlan :=
  ⟨sharedPlan c, (layout c).map (lanePlan c)⟩

theorem sourcePlan_lane_count (c : Config) : (sourcePlan c).lanes.length = c.fields.length := by
  simp [sourcePlan, layout, layout_length]

theorem sourcePlan_lane_labels (c : Config) :
    (sourcePlan c).lanes.map (·.label) = layout c := by
  simp only [sourcePlan, List.map_map]
  have h : (fun l => (lanePlan c l).label) = id := by
    funext l
    cases hd : c.direction <;> simp [lanePlan, hd]
  change List.map (fun l => (lanePlan c l).label) (layout c) = layout c
  rw [h, List.map_id]

theorem sourcePlan_field_order (c : Config) :
    ((sourcePlan c).lanes.map (·.label)).map (·.field) = c.fields := by
  rw [sourcePlan_lane_labels]
  exact layout_fields_preserved 0 c.fields

theorem to_source_assert_reinterpret (c : Config) (l : LayoutEntry)
    (hd : c.direction = .toProcessor) :
    (lanePlan c l).hardware =
      [.fieldInput (l.index + 1), .assertion l.field, .reinterpret .unsigned 0] := by
  simp [lanePlan, hd]

theorem from_boolean_has_no_reinterpret (c : Config) (l : LayoutEntry)
    (hd : c.direction = .fromProcessor) (hb : l.field.arith = .boolean) :
    (lanePlan c l).hardware =
      [.slice l.field.width l.lowBit true, .fieldOutput (l.index + 1)] := by
  simp [lanePlan, hd, hb]

theorem from_numeric_reinterpret (c : Config) (l : LayoutEntry)
    (hd : c.direction = .fromProcessor) (hb : l.field.arith ≠ .boolean) :
    (lanePlan c l).hardware =
      [.slice l.field.width l.lowBit false,
       .reinterpret l.field.arith l.field.binPoint,
       .fieldOutput (l.index + 1)] := by
  simp [lanePlan, hd, hb, fromReinterpret]

/-- Every non-Boolean From lane receives its own signedness and binary point. -/
theorem from_reinterpret_format_preserved (c : Config) (l : LayoutEntry)
    (hd : c.direction = .fromProcessor) (hb : l.field.arith ≠ .boolean) :
    .reinterpret l.field.arith l.field.binPoint ∈ (lanePlan c l).hardware := by
  simp [lanePlan, hd, hb, fromReinterpret]

/-- No fixed From lane passes an integer to the vendor popup. -/
theorem from_hardware_has_no_raw_reinterpret (c : Config) (l : LayoutEntry)
    (hd : c.direction = .fromProcessor) (code : Nat) (p : Int) :
    Primitive.reinterpretRawCode code p ∉ (lanePlan c l).hardware := by
  by_cases hb : l.field.arith = .boolean <;> simp [lanePlan, hd, hb, fromReinterpret]

theorem to_sim_delay_aligned (c : Config) (l : LayoutEntry)
    (hd : c.direction = .toProcessor) (hs : c.simPort = true) :
    (lanePlan c l).simulation =
      [.delay (c.ioDelay + 1), .gatewayOut false, .fieldOutput (l.index + 1)] := by
  simp [lanePlan, hd, hs]

theorem to_sim_disabled (c : Config) (l : LayoutEntry)
    (hd : c.direction = .toProcessor) (hs : c.simPort = false) :
    (lanePlan c l).simulation = [] ∧ (lanePlan c l).declaredOutputPort = none := by
  simp [lanePlan, hd, hs]

theorem to_source_indexed_outport (c : Config) (l : LayoutEntry)
    (hd : c.direction = .toProcessor) (hs : c.simPort = true) :
    (lanePlan c l).declaredOutputPort = some (l.index + 1) := by
  simp [lanePlan, hd, hs]

theorem to_source_distinct_outports (c : Config) (a b : LayoutEntry)
    (hd : c.direction = .toProcessor) (hs : c.simPort = true)
    (ha : a ∈ layout c) (hb : b ∈ layout c) (hne : a ≠ b) :
    (lanePlan c a).declaredOutputPort ≠ (lanePlan c b).declaredOutputPort := by
  rw [to_source_indexed_outport c a hd hs, to_source_indexed_outport c b hd hs]
  intro heq
  have hi : a.index = b.index := by simpa using heq
  exact hne (layout_index_unique 0 c.fields a b ha hb hi)

theorem from_sim_disabled_uses_init (c : Config) (l : LayoutEntry)
    (hd : c.direction = .fromProcessor) (hs : c.simPort = false) :
    (lanePlan c l).simulation =
      [.initConstant l.lowBit, simulationConversion l.field.arith l.field.width l.field.binPoint,
       .storedUnsignedInteger l.field.width storedConversionSaturates, .shiftGain l.lowBit] := by
  simp [lanePlan, hd, hs, simulationConversion]

theorem from_sim_enabled_port_order (c : Config) (l : LayoutEntry)
    (hd : c.direction = .fromProcessor) (hs : c.simPort = true) :
    (lanePlan c l).simulation =
      [.fieldInput (l.index + 1), simulationConversion l.field.arith l.field.width l.field.binPoint,
       .storedUnsignedInteger l.field.width storedConversionSaturates, .shiftGain l.lowBit] := by
  simp [lanePlan, hd, hs, simulationConversion]

theorem to_shared_single (c : Config) (hd : c.direction = .toProcessor)
    (hn : c.fields.length ≤ 1) : sharedPlan c =
      [.delay c.ioDelay, .convertUnsigned32 1, .gatewayOut true, .terminator] := by
  have h : ¬ 1 < c.fields.length := by omega
  simp [sharedPlan, hd, h]

theorem to_shared_multiple (c : Config) (hd : c.direction = .toProcessor)
    (hn : 1 < c.fields.length) : sharedPlan c =
      [.concatenate c.fields.length, .delay c.ioDelay,
       .convertUnsigned32 1, .gatewayOut true, .terminator] := by
  simp [sharedPlan, hd, hn]

theorem from_shared_single (c : Config) (hd : c.direction = .fromProcessor)
    (hn : c.fields.length ≤ 1) : sharedPlan c =
      [.gatewayInUnsigned32 c.samplePeriod, .delay c.ioDelay] := by
  have h : ¬ 1 < c.fields.length := by omega
  simp [sharedPlan, hd, h]

theorem from_shared_multiple (c : Config) (hd : c.direction = .fromProcessor)
    (hn : 1 < c.fields.length) : sharedPlan c =
      [.sumUnsigned32 c.fields.length, .gatewayInUnsigned32 c.samplePeriod, .delay c.ioDelay] := by
  simp [sharedPlan, hd, hn]

structure Interface where
  fieldInputs : Nat
  fieldOutputs : Nat
  simulationInputs : Nat
  simulationOutputs : Nat
  processorInputWidth : Option Nat
  processorOutputWidth : Option Nat
  enable : Bool
  reset : Bool
  valid : Bool
  ready : Bool
  deriving DecidableEq

/-- Pre-cleanup declared port types.  In the empty-field case a declared gateway
type does not imply a driven/observed value: the public runtime returns absence,
and actual cleanup of the disconnected source graph remains external. -/
def publicInterface (c : Config) : Interface :=
  match c.direction with
  | .toProcessor =>
      ⟨c.fields.length, 0, 0, if c.simPort then c.fields.length else 0,
        none, some 32, false, false, false, false⟩
  | .fromProcessor =>
      ⟨0, c.fields.length, if c.simPort then c.fields.length else 0, 0,
        some 32, none, false, false, false, false⟩

theorem no_public_flow_control (c : Config) :
    (publicInterface c).enable = false ∧ (publicInterface c).reset = false ∧
    (publicInterface c).valid = false ∧ (publicInterface c).ready = false := by
  cases hd : c.direction <;> simp [publicInterface, hd]

theorem public_interface_partition (c : Config) :
    (c.direction = .toProcessor ∧
      (publicInterface c).fieldInputs = c.fields.length ∧
      (publicInterface c).fieldOutputs = 0 ∧
      (publicInterface c).processorOutputWidth = some 32 ∧
      (publicInterface c).processorInputWidth = none) ∨
    (c.direction = .fromProcessor ∧
      (publicInterface c).fieldInputs = 0 ∧
      (publicInterface c).fieldOutputs = c.fields.length ∧
      (publicInterface c).processorOutputWidth = none ∧
      (publicInterface c).processorInputWidth = some 32) := by
  cases h : c.direction <;> simp [publicInterface, h]

theorem empty_field_interface (c : Config) (h : c.fields = []) :
    (publicInterface c).fieldInputs = 0 ∧ (publicInterface c).fieldOutputs = 0 ∧
    (publicInterface c).simulationInputs = 0 ∧ (publicInterface c).simulationOutputs = 0 := by
  cases hd : c.direction <;> cases hs : c.simPort <;> simp [publicInterface, hd, hs, h]

theorem empty_source_plan_has_no_lanes (c : Config) (h : c.fields = []) :
    (sourcePlan c).lanes = [] := by simp [sourcePlan, layout, h]

theorem show_format_does_not_change_drawing (c : Config) (b : Bool) :
    sourcePlan { c with showFormat := b } = sourcePlan c := by
  cases c with
  | mk fs d delay sim display period init => cases d <;> rfl

theorem init_value_does_not_change_drawing (c : Config) (s : String) :
    sourcePlan { c with initVal := s } = sourcePlan c := by
  cases c with
  | mk fs d delay sim display period init => cases d <;> rfl

theorem sample_period_is_only_gateway_metadata (c : Config) (s : String)
    (hd : c.direction = .toProcessor) :
    sourcePlan { c with samplePeriod := s } = sourcePlan c := by
  cases c with
  | mk fs d delay sim display period init => cases hd; rfl

/-! The complete pre-cleanup generated graph. Nodes retain every primitive
parameter; wires include every internal edge and all joins between lanes,
simulation branches, shared concatenation/sum, gateways and public outputs.
The independent specifications below spell out the directional topology rather
than assuming that a list of primitives is connected. -/

inductive GraphScope where
  | shared
  | hardware (field : Nat)
  | simulation (field : Nat)
  deriving DecidableEq

abbrev GraphNode := GraphScope × Nat × Primitive
abbrev GraphWire := (GraphScope × Nat) × (GraphScope × Nat) × Nat

def numberedPrimitives (scope : GraphScope) : Nat → List Primitive → List GraphNode
  | _, [] => []
  | index, p :: ps => (scope, index, p) :: numberedPrimitives scope (index + 1) ps

def consecutiveWires (scope : GraphScope) : Nat → List Primitive → List GraphWire
  | index, _ :: next :: rest =>
      ((scope, index), (scope, index + 1), 1) ::
        consecutiveWires scope (index + 1) (next :: rest)
  | _, _ => []

def generatedLaneNodes (c : Config) (l : LayoutEntry) : List GraphNode :=
  numberedPrimitives (.hardware l.index) 0 (lanePlan c l).hardware ++
    numberedPrimitives (.simulation l.index) 0 (lanePlan c l).simulation

def laneBoundaryWires (c : Config) (l : LayoutEntry) : List GraphWire :=
  match c.direction with
  | .toProcessor =>
      [((.hardware l.index, (lanePlan c l).hardware.length - 1), (.shared, 0),
        if 1 < c.fields.length then l.index + 1 else 1)] ++
      (if c.simPort then [((.hardware l.index, 0), (.simulation l.index, 0), 1)] else [])
  | .fromProcessor =>
      [((.shared, (sharedPlan c).length - 1), (.hardware l.index, 0), 1),
       ((.simulation l.index, (lanePlan c l).simulation.length - 1), (.shared, 0),
        if 1 < c.fields.length then l.index + 1 else 1)]

def generatedLaneWires (c : Config) (l : LayoutEntry) : List GraphWire :=
  consecutiveWires (.hardware l.index) 0 (lanePlan c l).hardware ++
    consecutiveWires (.simulation l.index) 0 (lanePlan c l).simulation ++
    laneBoundaryWires c l

def generatedNodes (c : Config) : List GraphNode :=
  numberedPrimitives .shared 0 (sharedPlan c) ++ (layout c).flatMap (generatedLaneNodes c)

def generatedWires (c : Config) : List GraphWire :=
  consecutiveWires .shared 0 (sharedPlan c) ++ (layout c).flatMap (generatedLaneWires c)

def specifiedLaneNodes (c : Config) (l : LayoutEntry) : List GraphNode :=
  match c.direction with
  | .toProcessor =>
      [(.hardware l.index, 0, .fieldInput (l.index + 1)),
       (.hardware l.index, 1, .assertion l.field),
       (.hardware l.index, 2, .reinterpret .unsigned 0)] ++
      (if c.simPort then
        [(.simulation l.index, 0, .delay (c.ioDelay + 1)),
         (.simulation l.index, 1, .gatewayOut false),
         (.simulation l.index, 2, .fieldOutput (l.index + 1))] else [])
  | .fromProcessor =>
      [(.hardware l.index, 0, .slice l.field.width l.lowBit
        (decide (l.field.arith = .boolean)))] ++
      (if l.field.arith = .boolean then
        [(.hardware l.index, 1, .fieldOutput (l.index + 1))]
       else
        [(.hardware l.index, 1, .reinterpret l.field.arith l.field.binPoint),
         (.hardware l.index, 2, .fieldOutput (l.index + 1))]) ++
      [(.simulation l.index, 0, if c.simPort then .fieldInput (l.index + 1) else .initConstant l.lowBit),
       (.simulation l.index, 1, simulationConversion l.field.arith l.field.width l.field.binPoint),
       (.simulation l.index, 2, .storedUnsignedInteger l.field.width false),
       (.simulation l.index, 3, .shiftGain l.lowBit)]

def specifiedLaneWires (c : Config) (l : LayoutEntry) : List GraphWire :=
  match c.direction with
  | .toProcessor =>
      [((.hardware l.index, 0), (.hardware l.index, 1), 1),
       ((.hardware l.index, 1), (.hardware l.index, 2), 1)] ++
      (if c.simPort then
        [((.simulation l.index, 0), (.simulation l.index, 1), 1),
         ((.simulation l.index, 1), (.simulation l.index, 2), 1)] else []) ++
      [((.hardware l.index, 2), (.shared, 0),
        if 1 < c.fields.length then l.index + 1 else 1)] ++
      (if c.simPort then [((.hardware l.index, 0), (.simulation l.index, 0), 1)] else [])
  | .fromProcessor =>
      [((.hardware l.index, 0), (.hardware l.index, 1), 1)] ++
      (if l.field.arith = .boolean then [] else
        [((.hardware l.index, 1), (.hardware l.index, 2), 1)]) ++
      [((.simulation l.index, 0), (.simulation l.index, 1), 1),
       ((.simulation l.index, 1), (.simulation l.index, 2), 1),
       ((.simulation l.index, 2), (.simulation l.index, 3), 1),
       ((.shared, if 1 < c.fields.length then 2 else 1), (.hardware l.index, 0), 1),
       ((.simulation l.index, 3), (.shared, 0),
        if 1 < c.fields.length then l.index + 1 else 1)]

def specifiedSharedNodes (c : Config) : List GraphNode :=
  match c.direction with
  | .toProcessor =>
      if 1 < c.fields.length then
        [(.shared, 0, .concatenate c.fields.length), (.shared, 1, .delay c.ioDelay),
         (.shared, 2, .convertUnsigned32 1), (.shared, 3, .gatewayOut true),
         (.shared, 4, .terminator)]
      else
        [(.shared, 0, .delay c.ioDelay), (.shared, 1, .convertUnsigned32 1),
         (.shared, 2, .gatewayOut true), (.shared, 3, .terminator)]
  | .fromProcessor =>
      if 1 < c.fields.length then
        [(.shared, 0, .sumUnsigned32 c.fields.length),
         (.shared, 1, .gatewayInUnsigned32 c.samplePeriod), (.shared, 2, .delay c.ioDelay)]
      else
        [(.shared, 0, .gatewayInUnsigned32 c.samplePeriod), (.shared, 1, .delay c.ioDelay)]

def specifiedSharedWires (c : Config) : List GraphWire :=
  match c.direction with
  | .toProcessor =>
      [((.shared, 0), (.shared, 1), 1), ((.shared, 1), (.shared, 2), 1),
       ((.shared, 2), (.shared, 3), 1)] ++
      (if 1 < c.fields.length then [((.shared, 3), (.shared, 4), 1)] else [])
  | .fromProcessor =>
      [((.shared, 0), (.shared, 1), 1)] ++
      (if 1 < c.fields.length then [((.shared, 1), (.shared, 2), 1)] else [])

theorem generated_lane_nodes_complete (c : Config) (l : LayoutEntry) :
    generatedLaneNodes c l = specifiedLaneNodes c l := by
  cases hd : c.direction <;> cases hs : c.simPort <;> cases ha : l.field.arith <;>
    simp [generatedLaneNodes, specifiedLaneNodes, lanePlan, numberedPrimitives,
      hd, hs, ha, fromReinterpret, storedConversionSaturates]

theorem generated_lane_wires_complete (c : Config) (l : LayoutEntry) :
    generatedLaneWires c l = specifiedLaneWires c l := by
  cases hd : c.direction <;> cases hs : c.simPort <;> cases ha : l.field.arith <;>
    by_cases hm : 1 < c.fields.length <;>
    simp [generatedLaneWires, specifiedLaneWires, laneBoundaryWires, lanePlan,
      consecutiveWires, sharedPlan, hd, hs, ha, hm, fromReinterpret]

theorem generated_shared_nodes_complete (c : Config) :
    numberedPrimitives .shared 0 (sharedPlan c) = specifiedSharedNodes c := by
  cases hd : c.direction <;> by_cases hm : 1 < c.fields.length <;>
    simp [numberedPrimitives, sharedPlan, specifiedSharedNodes, hd, hm]

theorem generated_shared_wires_complete (c : Config) :
    consecutiveWires .shared 0 (sharedPlan c) = specifiedSharedWires c := by
  cases hd : c.direction <;> by_cases hm : 1 < c.fields.length <;>
    simp [consecutiveWires, sharedPlan, specifiedSharedWires, hd, hm]

/-- G1: equality covers every generated node, parameter and wire, including
public output nodes, assertions and cross-path joins. No connectivity premise. -/
theorem generated_graph_complete (c : Config) :
    generatedNodes c = specifiedSharedNodes c ++ (layout c).flatMap (specifiedLaneNodes c) ∧
    generatedWires c = specifiedSharedWires c ++ (layout c).flatMap (specifiedLaneWires c) := by
  have hn : generatedLaneNodes c = specifiedLaneNodes c :=
    funext (generated_lane_nodes_complete c)
  have hw : generatedLaneWires c = specifiedLaneWires c :=
    funext (generated_lane_wires_complete c)
  simp [generatedNodes, generatedWires, generated_shared_nodes_complete,
    generated_shared_wires_complete, hn, hw]

end Casper.SoftwareRegister
