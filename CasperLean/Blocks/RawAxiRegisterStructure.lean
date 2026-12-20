import CasperLean.Blocks.RawAxiRegisterConfig
import CasperLean.Blocks.RawAxiRegisterModel

/-!
Source-shaped construction plans before Simulink cleanup. These are structured
descriptions of requested nodes, parameters and routes, not a MATLAB interpreter
or a claim that the vendor accepts every integer mask-check result. In particular,
empty plans expose the missing field driver. Unspecified vendor defaults stay
external; the repaired SI conversion explicitly disables overflow saturation.
-/
namespace Casper.Blocks.RawAxiRegister.Structure

structure SourceField where
  name : String
  width : Int
  binPt : Int
  kind : Kind
  deriving DecidableEq

def kindCode : Kind → Int
  | .unsigned => 0
  | .signed => 1
  | .boolean => 2

def kindName : Kind → String
  | .unsigned => "Unsigned"
  | .signed => "Signed  (2's comp)"
  | .boolean => "Boolean"

def ofFormat (f : Format) : SourceField :=
  ⟨f.name, Int.ofNat f.width, f.binPt, f.kind⟩

def totalWidth (fields : List SourceField) : Int :=
  (fields.map SourceField.width).sum

theorem total_width_cons (f : SourceField) (fs : List SourceField) :
    totalWidth (f :: fs) = f.width + totalWidth fs := by
  simp [totalWidth]

theorem kind_code_in_range (kind : Kind) :
    0 ≤ kindCode kind ∧ kindCode kind ≤ 2 := by
  cases kind <;> decide

theorem runtime_format_bridge (f : Format) :
    (ofFormat f).name = f.name ∧
      (ofFormat f).width = Int.ofNat f.width ∧
      (ofFormat f).binPt = f.binPt ∧ (ofFormat f).kind = f.kind := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Nat conversion is available only with explicit nonnegative-width evidence. -/
def representedFormat (f : SourceField) (_nonnegative : 0 ≤ f.width) : Format :=
  ⟨f.name, f.width.toNat, f.binPt, f.kind⟩

theorem represented_format_exact (f : SourceField) (nonnegative : 0 ≤ f.width) :
    ofFormat (representedFormat f nonnegative) = f := by
  cases f with
  | mk name width binPt kind =>
    cases width with
    | ofNat n => rfl
    | negSucc n => simp at nonnegative

theorem format_representable_iff (f : SourceField) :
    (∃ runtime : Format, ofFormat runtime = f) ↔ 0 ≤ f.width := by
  constructor
  · rintro ⟨runtime, rfl⟩
    simp [ofFormat]
  · intro h
    exact ⟨representedFormat f h, represented_format_exact f h⟩

/-- Negative widths, now rejected by the mask, cannot enter the Nat runtime model. -/
theorem negative_width_not_representable (f : SourceField) (negative : f.width < 0) :
    ¬ ∃ runtime : Format, ofFormat runtime = f := by
  rw [format_representable_iff]
  omega

def representedFormats : (fields : List SourceField) →
    (∀ f ∈ fields, 0 ≤ f.width) → List Format
  | [], _ => []
  | f :: fs, h => representedFormat f (h f (by simp)) ::
      representedFormats fs (fun other ho => h other (by simp [ho]))

theorem represented_formats_exact (fields : List SourceField) :
    ∀ h : (∀ f ∈ fields, 0 ≤ f.width),
      (representedFormats fields h).map ofFormat = fields := by
  induction fields with
  | nil => intro h; rfl
  | cons f fs ih =>
      intro h
      simp only [representedFormats, List.map_cons]
      rw [represented_format_exact, ih]

theorem formats_representable_iff (fields : List SourceField) :
    (∃ runtime : List Format, runtime.map ofFormat = fields) ↔
      ∀ f ∈ fields, 0 ≤ f.width := by
  constructor
  · rintro ⟨runtime, rfl⟩ f hf
    obtain ⟨format, _, rfl⟩ := List.mem_map.mp hf
    simp [ofFormat]
  · intro h
    exact ⟨representedFormats fields h, represented_formats_exact fields h⟩

structure ToLanePlan where
  field : SourceField
  inputPort : Nat
  assertType : String
  reinterpretUnsigned : Bool
  reinterpretBinPt : Int
  concatPin : Option Nat
  simOutputPort : Option Nat
  simulationDelayParser : Option String
  simulationDelayAddend : Option Int
  simulationDelayExpression : Option String
  hardwareRoute : List String
  simulationRoute : List String
  deriving DecidableEq

def makeToLane (n index : Nat) (sim : Bool) (f : SourceField) : ToLanePlan :=
  { field := f
    inputPort := index
    assertType := kindName f.kind
    reinterpretUnsigned := true
    reinterpretBinPt := 0
    concatPin := if 1 < n then some index else none
    simOutputPort := if sim then some index else none
    simulationDelayParser := if sim then some "double" else none
    simulationDelayAddend := if sim then some 1 else none
    simulationDelayExpression := if sim then
      some "1+double(io_delay)" else none
    hardwareRoute := ["out_" ++ f.name, "assert_" ++ f.name, "reint" ++ toString index,
      if 1 < n then "concatenate" else "io_delay"]
    simulationRoute := if sim then
      ["out_" ++ f.name, "sim_out_" ++ f.name ++ "_sim_delay",
        "sim_out_" ++ f.name ++ "_gw", "sim_out_" ++ f.name] else [] }

def buildToLanes (n : Nat) (sim : Bool) : Nat → List SourceField → List ToLanePlan
  | _, [] => []
  | index, f :: fs => makeToLane n index sim f :: buildToLanes n sim (index + 1) fs

/-- Declarative source route/parameter clauses, independent of the planner. -/
def ToLaneContract (n index : Nat) (sim : Bool) (f : SourceField) (p : ToLanePlan) : Prop :=
  p.field = f ∧ p.inputPort = index ∧ p.assertType = kindName f.kind ∧
  p.reinterpretUnsigned = true ∧ p.reinterpretBinPt = 0 ∧
  p.concatPin = (if 1 < n then some index else none) ∧
  p.simOutputPort = (if sim then some index else none) ∧
  p.simulationDelayParser = (if sim then some "double" else none) ∧
  p.simulationDelayAddend = (if sim then some 1 else none) ∧
  p.simulationDelayExpression = (if sim then
    some "1+double(io_delay)" else none) ∧
  p.hardwareRoute = ["out_" ++ f.name, "assert_" ++ f.name, "reint" ++ toString index,
    if 1 < n then "concatenate" else "io_delay"] ∧
  p.simulationRoute = (if sim then
    ["out_" ++ f.name, "sim_out_" ++ f.name ++ "_sim_delay",
      "sim_out_" ++ f.name ++ "_gw", "sim_out_" ++ f.name] else [])

inductive ToStructure (n : Nat) (sim : Bool) :
    Nat → List SourceField → List ToLanePlan → Prop where
  | empty (index : Nat) : ToStructure n sim index [] []
  | field {index : Nat} {f : SourceField} {fs : List SourceField}
      {p : ToLanePlan} {ps : List ToLanePlan} :
      ToLaneContract n index sim f p → ToStructure n sim (index + 1) fs ps →
      ToStructure n sim index (f :: fs) (p :: ps)

theorem to_lane_contract (n index : Nat) (sim : Bool) (f : SourceField) :
    ToLaneContract n index sim f (makeToLane n index sim f) := by
  simp [ToLaneContract, makeToLane]

theorem to_structure_contract (n index : Nat) (sim : Bool) (fields : List SourceField) :
    ToStructure n sim index fields (buildToLanes n sim index fields) := by
  induction fields generalizing index with
  | nil => exact .empty index
  | cons f fs ih => exact .field (to_lane_contract n index sim f) (ih (index + 1))

theorem to_lane_count (n index : Nat) (sim : Bool) (fields : List SourceField) :
    (buildToLanes n sim index fields).length = fields.length := by
  induction fields generalizing index with
  | nil => rfl
  | cons f fs ih => simp [buildToLanes, ih]

/-- Each simulation outport preserves the matching input field index. -/
theorem to_simulation_port_matches_input (n index : Nat) (fields : List SourceField)
    (p : ToLanePlan) (h : p ∈ buildToLanes n true index fields) :
    p.simOutputPort = some p.inputPort := by
  induction fields generalizing index with
  | nil => simp [buildToLanes] at h
  | cons f fs ih =>
      simp only [buildToLanes, List.mem_cons] at h
      rcases h with rfl | h
      · simp [makeToLane]
      · exact ih (index + 1) h

structure FromLanePlan where
  field : SourceField
  outputPort : Nat
  sliceOffset : Int
  sliceMode : String
  booleanOutput : Bool
  reinterpretType : Option String
  reinterpretBinPt : Option Int
  simulationInputPort : Option Nat
  simulationInitLowBit : Option Int
  simulationConversionSigned : Bool
  simulationRWVType : String
  simulationRWVMode : String
  simulationSIType : String
  simulationSIMode : String
  simulationLockScale : Bool
  simulationQuantization : Option String
  simulationOverflow : Option String
  gainExponent : Int
  simulationRoute : List String
  hardwareRoute : List String
  deriving DecidableEq

def makeFromLane (index : Nat) (sim : Bool) (remaining : Int) (f : SourceField) :
    FromLanePlan :=
  { field := f
    outputPort := index
    sliceOffset := remaining - f.width
    sliceMode := "Lower Bit Location + Width"
    booleanOutput := decide (f.kind = .boolean)
    reinterpretType := if f.kind = .boolean then none else some (kindName f.kind)
    reinterpretBinPt := if f.kind = .boolean then none else some f.binPt
    simulationInputPort := if sim then some index else none
    simulationInitLowBit := if sim then none else some (remaining - f.width)
    simulationConversionSigned := decide (f.kind = .signed)
    simulationRWVType := "fixdt('" ++ (if f.kind = .signed then "sfix" else "ufix") ++
      toString f.width ++ "_En" ++ toString f.binPt ++ "')"
    simulationRWVMode := "Real World Value (RWV)"
    simulationSIType := "fixdt('ufix" ++ toString f.width ++ "_En0')"
    simulationSIMode := "Stored Integer (SI)"
    simulationLockScale := true
    simulationQuantization := none
    simulationOverflow := some "off"
    gainExponent := remaining - f.width
    simulationRoute := ["sim_" ++ toString index, "convert1_" ++ toString index,
      "convert2_" ++ toString index, "gain_" ++ toString index]
    hardwareRoute := if f.kind = .boolean then
      ["io_delay", "slice_" ++ f.name, "in_" ++ f.name]
      else ["io_delay", "slice_" ++ f.name, "reint" ++ toString index, "in_" ++ f.name] }

/-- The executable planner decrements a running integer total as the source does. -/
def buildFromLanes (sim : Bool) : Nat → Int → List SourceField → List FromLanePlan
  | _, _, [] => []
  | index, remaining, f :: fs =>
      makeFromLane index sim remaining f ::
        buildFromLanes sim (index + 1) (remaining - f.width) fs

/-- The independent layout gives each field the sum of all following widths. -/
def FromLaneContract (index : Nat) (sim : Bool) (f : SourceField)
    (suffix : List SourceField) (p : FromLanePlan) : Prop :=
  p.field = f ∧ p.outputPort = index ∧ p.sliceOffset = totalWidth suffix ∧
  p.sliceMode = "Lower Bit Location + Width" ∧
  p.booleanOutput = (decide (f.kind = .boolean)) ∧
  p.reinterpretType = (if f.kind = .boolean then none else some (kindName f.kind)) ∧
  p.reinterpretBinPt = (if f.kind = .boolean then none else some f.binPt) ∧
  p.simulationInputPort = (if sim then some index else none) ∧
  p.simulationInitLowBit = (if sim then none else some (totalWidth suffix)) ∧
  p.simulationConversionSigned = decide (f.kind = .signed) ∧
  p.simulationRWVType = "fixdt('" ++ (if f.kind = .signed then "sfix" else "ufix") ++
      toString f.width ++ "_En" ++ toString f.binPt ++ "')" ∧
  p.simulationRWVMode = "Real World Value (RWV)" ∧
  p.simulationSIType = "fixdt('ufix" ++ toString f.width ++ "_En0')" ∧
  p.simulationSIMode = "Stored Integer (SI)" ∧
  p.simulationLockScale = true ∧
  p.simulationQuantization = none ∧ p.simulationOverflow = some "off" ∧
  p.gainExponent = totalWidth suffix ∧
  p.simulationRoute = ["sim_" ++ toString index, "convert1_" ++ toString index,
    "convert2_" ++ toString index, "gain_" ++ toString index] ∧
  p.hardwareRoute = (if f.kind = .boolean then
    ["io_delay", "slice_" ++ f.name, "in_" ++ f.name]
    else ["io_delay", "slice_" ++ f.name, "reint" ++ toString index, "in_" ++ f.name])

inductive FromStructure (sim : Bool) :
    Nat → List SourceField → List FromLanePlan → Prop where
  | empty (index : Nat) : FromStructure sim index [] []
  | field {index : Nat} {f : SourceField} {fs : List SourceField}
      {p : FromLanePlan} {ps : List FromLanePlan} :
      FromLaneContract index sim f fs p → FromStructure sim (index + 1) fs ps →
      FromStructure sim index (f :: fs) (p :: ps)

theorem from_lane_contract (index : Nat) (sim : Bool) (f : SourceField)
    (suffix : List SourceField) :
    FromLaneContract index sim f suffix (makeFromLane index sim (totalWidth (f :: suffix)) f) := by
  have h : f.width + totalWidth suffix - f.width = totalWidth suffix := by omega
  simp [FromLaneContract, makeFromLane, total_width_cons, h]

theorem from_structure_contract (index : Nat) (sim : Bool) (fields : List SourceField) :
    FromStructure sim index fields (buildFromLanes sim index (totalWidth fields) fields) := by
  induction fields generalizing index with
  | nil => exact .empty index
  | cons f fs ih =>
      have hoff : totalWidth (f :: fs) - f.width = totalWidth fs := by
        rw [total_width_cons]
        omega
      change FromStructure sim index (f :: fs)
        (makeFromLane index sim (totalWidth (f :: fs)) f ::
          buildFromLanes sim (index + 1) (totalWidth (f :: fs) - f.width) fs)
      rw [hoff]
      exact .field (from_lane_contract index sim f fs) (ih (index + 1))

theorem from_lane_count (index : Nat) (sim : Bool) (remaining : Int)
    (fields : List SourceField) :
    (buildFromLanes sim index remaining fields).length = fields.length := by
  induction fields generalizing index remaining with
  | nil => rfl
  | cons f fs ih => simp [buildFromLanes, ih]

theorem simulation_delay_uses_mask_value (n index : Nat) (f : SourceField) :
    (makeToLane n index true f).simulationDelayParser = some "double" ∧
    (makeToLane n index true f).simulationDelayAddend = some 1 ∧
    (makeToLane n index true f).simulationDelayExpression =
      some "1+double(io_delay)" := by
  exact ⟨rfl, rfl, rfl⟩

/-- Signed fields use signed RWV conversion and a valid signed popup string;
    the second conversion preserves unsigned stored bits with wrapping enabled. -/
theorem signed_plan_preserves_signed_conversion (index : Nat) (sim : Bool)
    (remaining width binPt : Int) (name : String) :
    (makeFromLane index sim remaining ⟨name, width, binPt, .signed⟩).simulationRWVType =
      "fixdt('sfix" ++ toString width ++ "_En" ++ toString binPt ++ "')" ∧
    (makeFromLane index sim remaining ⟨name, width, binPt, .signed⟩).simulationConversionSigned = true ∧
    (makeFromLane index sim remaining ⟨name, width, binPt, .signed⟩).reinterpretType =
      some "Signed  (2's comp)" ∧
    (makeFromLane index sim remaining ⟨name, width, binPt, .signed⟩).simulationOverflow =
      some "off" := by
  simp [makeFromLane, kindName, String.append_assoc]

theorem reinterpret_popup_contract (index : Nat) (sim : Bool)
    (remaining : Int) (f : SourceField) :
    (makeFromLane index sim remaining f).reinterpretType =
      (if f.kind = .boolean then none else some (kindName f.kind)) := rfl

/-- Quantization is still a vendor default. The SI conversion's overflow
    policy is now explicitly non-saturating, while RWV defaults remain external. -/
theorem simulation_conversion_parameters (index : Nat) (sim : Bool)
    (remaining : Int) (f : SourceField) :
    (makeFromLane index sim remaining f).simulationQuantization = none ∧
    (makeFromLane index sim remaining f).simulationOverflow = some "off" := by
  exact ⟨rfl, rfl⟩

/-- Only source-specified cast parameters; missing keys stay missing. -/
def castParameters : List (String × String) :=
  [("arith_type", "Unsigned"), ("n_bits", "32"), ("bin_pt", "0")]

def castParameterNames : List String := castParameters.map Prod.fst

theorem cast_defaults_unset :
    "latency" ∉ castParameterNames ∧ "quantization" ∉ castParameterNames ∧
      "overflow" ∉ castParameterNames ∧ "en" ∉ castParameterNames := by
  decide

def toCommonRoute : List String := ["io_delay", "cast_gw", "user_data_in", "sim_out"]
def fromCommonRoute : List String := ["user_data_out", "io_delay"]

structure ControlPlan where
  direction : Config.Direction
  fieldCount : Nat
  concatPresent : Bool
  simAddPresent : Bool
  gatewaySuffix : String
  gatewayPeriod : Option String
  simulationInputCount : Nat
  simulationOutputCount : Nat
  noFieldDriver : Bool
  ioDelayExpression : String
  initEvaluations : Nat
  formatShown : Bool
  deriving DecidableEq

def controlPlan (c : Config.Controls) (n : Nat) : ControlPlan :=
  if c.ioDir = "To Processor" then
    ⟨.toProcessor, n, decide (1 < n), false, "_user_data_in", none, 0,
      if Config.simEnabled c.simPort then n else 0, decide (n = 0), "io_delay",
      0, Config.formatEnabled c.showFormat⟩
  else
    ⟨.fromProcessor, n, false, decide (1 < n), "_user_data_out", some c.samplePeriod,
      if Config.simEnabled c.simPort then n else 0, 0, decide (n = 0), "io_delay",
      0, Config.formatEnabled c.showFormat⟩

def ControlContract (c : Config.Controls) (n : Nat) (p : ControlPlan) : Prop :=
  p.fieldCount = n ∧ p.ioDelayExpression = "io_delay" ∧
  p.noFieldDriver = decide (n = 0) ∧ p.formatShown = Config.formatEnabled c.showFormat ∧
  (c.ioDir = "To Processor" →
    p.direction = .toProcessor ∧ p.concatPresent = decide (1 < n) ∧
    p.simAddPresent = false ∧ p.gatewaySuffix = "_user_data_in" ∧
    p.gatewayPeriod = none ∧ p.simulationInputCount = 0 ∧
    p.simulationOutputCount = (if Config.simEnabled c.simPort then n else 0) ∧
    p.initEvaluations = 0) ∧
  (c.ioDir ≠ "To Processor" →
    p.direction = .fromProcessor ∧ p.concatPresent = false ∧
    p.simAddPresent = decide (1 < n) ∧ p.gatewaySuffix = "_user_data_out" ∧
    p.gatewayPeriod = some c.samplePeriod ∧ p.simulationOutputCount = 0 ∧
    p.simulationInputCount = (if Config.simEnabled c.simPort then n else 0) ∧
    p.initEvaluations = 0)

theorem control_plan_contract (c : Config.Controls) (n : Nat) :
    ControlContract c n (controlPlan c n) := by
  by_cases h : c.ioDir = "To Processor"
  · simp [ControlContract, controlPlan, h]
  · simp [ControlContract, controlPlan, h]

theorem empty_has_no_field_driver (c : Config.Controls) :
    (controlPlan c 0).noFieldDriver = true := by
  by_cases h : c.ioDir = "To Processor" <;> simp [controlPlan, h]

theorem zero_one_many_partition (n : Nat) : n = 0 ∨ n = 1 ∨ 1 < n := by
  omega

theorem singleton_has_no_join (c : Config.Controls) :
    (controlPlan c 1).concatPresent = false ∧ (controlPlan c 1).simAddPresent = false := by
  by_cases h : c.ioDir = "To Processor" <;> simp [controlPlan, h]

def rawOfFields (fields : List SourceField) (c : Config.Controls) : Config.Raw :=
  { names := fields.map SourceField.name
    widths := fields.map SourceField.width
    types := fields.map (fun f => kindCode f.kind)
    bins := fields.map SourceField.binPt
    controls := c }

def resolvedOfFields (fields : List SourceField) (c : Config.Controls) : Config.Resolved :=
  { names := fields.map SourceField.name
    widths := fields.map SourceField.width
    types := fields.map (fun f => kindCode f.kind)
    bins := fields.map SourceField.binPt
    controls := c }

/-- Resolved legal field domain introduced by the repaired mask check. -/
def LegalFields (fields : List SourceField) : Prop :=
  ∀ f ∈ fields, 0 < f.width ∧ (f.kind = .boolean → f.width = 1)

theorem fields_widths_valid (fields : List SourceField) (legal : LegalFields fields) :
    Config.WidthsValid (fields.map SourceField.width) (fields.map (fun f => kindCode f.kind)) := by
  induction fields with
  | nil => trivial
  | cons f fs ih =>
      have hf := legal f (by simp)
      have ht : LegalFields fs := by
        intro g hg
        exact legal g (by simp [hg])
      refine ⟨hf.1, ?_, ih ht⟩
      intro hk
      have he : f.kind = .boolean := by
        cases hkind : f.kind <;> simp_all [kindCode]
      exact hf.2 he

/-- The source-shaped fields satisfy all resolved width, type and length checks. -/
theorem fields_mask_bridge (fields : List SourceField) (c : Config.Controls)
    (fits : totalWidth fields ≤ 32) (legal : LegalFields fields) :
    Config.Accepted (rawOfFields fields c) (resolvedOfFields fields c) := by
  refine ⟨rfl, rfl, Or.inr ⟨?_, rfl⟩, Or.inr ⟨?_, rfl⟩,
    Or.inr ⟨?_, rfl⟩, ?_, fields_widths_valid fields legal, fits⟩
  · simp [rawOfFields]
  · simp [rawOfFields]
  · simp [rawOfFields]
  · intro t ht
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp ht
    exact kind_code_in_range f.kind

theorem fields_validate (fields : List SourceField) (c : Config.Controls)
    (fits : totalWidth fields ≤ 32) (legal : LegalFields fields) :
    Config.validate (rawOfFields fields c) = .ok (resolvedOfFields fields c) :=
  (Config.validate_contract _ _).mpr (fields_mask_bridge fields c fits legal)


/-! Complete requested node/wire graph before Simulink cleanup. Gateway names
are computed from the block path. Graph records describe requested constructors
and their port endpoints; MATLAB handle aliasing, name acceptance and cleanup
execution remain external. The relations below enumerate every generated node
and edge independently from the generator functions. -/

inductive NodeKind where
  | inport | outport | constant | delay | convert | assertion | reinterpret
  | concat | gatewayIn | gatewayOut | terminator | rwvConvert | siConvert
  | gain | adder | slice
  deriving DecidableEq

structure GraphNode where
  name : String
  kind : NodeKind
  publicPort : Option Nat := none
  deriving DecidableEq

structure Wire where
  source : String
  sourcePort : Nat
  target : String
  targetPort : Nat
  deriving DecidableEq

structure Graph where
  nodes : List GraphNode
  wires : List Wire
  deriving DecidableEq

def gatewayName (block suffix : String) : String := block.replace "/" "_" ++ suffix

def commonName (block name : String) : String :=
  if name = "user_data_in" then gatewayName block "_user_data_in"
  else if name = "user_data_out" then gatewayName block "_user_data_out"
  else name

def routeWires : List String → List Wire
  | a :: b :: rest => ⟨a, 1, b, 1⟩ :: routeWires (b :: rest)
  | _ => []

def toSimulationNodes (sim : Bool) : Nat → List SourceField → List GraphNode
  | _, [] => []
  | index, f :: fs =>
      if sim then
        ⟨"sim_out_" ++ f.name ++ "_sim_delay", .delay, none⟩ ::
        ⟨"sim_out_" ++ f.name ++ "_gw", .gatewayOut, none⟩ ::
        ⟨"sim_out_" ++ f.name, .outport, some index⟩ ::
        toSimulationNodes sim (index + 1) fs
      else []

def toSimulationWires (sim : Bool) : Nat → List SourceField → List Wire
  | _, [] => []
  | index, f :: fs =>
      if sim then
        ⟨"sim_out_" ++ f.name ++ "_sim_delay", 1, "sim_out_" ++ f.name ++ "_gw", 1⟩ ::
        ⟨"sim_out_" ++ f.name ++ "_gw", 1, "sim_out_" ++ f.name, 1⟩ ::
        toSimulationWires sim (index + 1) fs
      else []

def toHardwareNodes : Nat → List SourceField → List GraphNode
  | _, [] => []
  | index, f :: fs =>
      ⟨"out_" ++ f.name, .inport, some index⟩ ::
      ⟨"assert_" ++ f.name, .assertion, none⟩ ::
      ⟨"reint" ++ toString index, .reinterpret, none⟩ :: toHardwareNodes (index + 1) fs

def toHardwareWires (n : Nat) (sim : Bool) : Nat → List SourceField → List Wire
  | _, [] => []
  | index, f :: fs =>
      (if sim then
        [⟨"out_" ++ f.name, 1, "sim_out_" ++ f.name ++ "_sim_delay", 1⟩] else []) ++
      [⟨"out_" ++ f.name, 1, "assert_" ++ f.name, 1⟩,
       ⟨"assert_" ++ f.name, 1, "reint" ++ toString index, 1⟩,
       if 1 < n then ⟨"reint" ++ toString index, 1, "concatenate", index⟩
       else ⟨"reint" ++ toString index, 1, "io_delay", 1⟩] ++
      toHardwareWires n sim (index + 1) fs

inductive ToSimulationGraph : Bool → Nat → List SourceField →
    List GraphNode → List Wire → Prop where
  | nil (sim : Bool) (index : Nat) : ToSimulationGraph sim index [] [] []
  | disabled (index : Nat) (f : SourceField) (fs : List SourceField) :
      ToSimulationGraph false index (f :: fs) [] []
  | field {index : Nat} {f : SourceField} {fs : List SourceField}
      {nodes : List GraphNode} {wires : List Wire} :
      ToSimulationGraph true (index + 1) fs nodes wires →
      ToSimulationGraph true index (f :: fs)
        (⟨"sim_out_" ++ f.name ++ "_sim_delay", .delay, none⟩ ::
         ⟨"sim_out_" ++ f.name ++ "_gw", .gatewayOut, none⟩ ::
         ⟨"sim_out_" ++ f.name, .outport, some index⟩ :: nodes)
        (⟨"sim_out_" ++ f.name ++ "_sim_delay", 1, "sim_out_" ++ f.name ++ "_gw", 1⟩ ::
         ⟨"sim_out_" ++ f.name ++ "_gw", 1, "sim_out_" ++ f.name, 1⟩ :: wires)

inductive ToHardwareGraph (n : Nat) (sim : Bool) : Nat → List SourceField →
    List GraphNode → List Wire → Prop where
  | nil (index : Nat) : ToHardwareGraph n sim index [] [] []
  | field {index : Nat} {f : SourceField} {fs : List SourceField}
      {nodes : List GraphNode} {wires : List Wire} :
      ToHardwareGraph n sim (index + 1) fs nodes wires →
      ToHardwareGraph n sim index (f :: fs)
        (⟨"out_" ++ f.name, .inport, some index⟩ ::
         ⟨"assert_" ++ f.name, .assertion, none⟩ ::
         ⟨"reint" ++ toString index, .reinterpret, none⟩ :: nodes)
        ((if sim then
           [⟨"out_" ++ f.name, 1, "sim_out_" ++ f.name ++ "_sim_delay", 1⟩] else []) ++
         [⟨"out_" ++ f.name, 1, "assert_" ++ f.name, 1⟩,
          ⟨"assert_" ++ f.name, 1, "reint" ++ toString index, 1⟩,
          if 1 < n then ⟨"reint" ++ toString index, 1, "concatenate", index⟩
          else ⟨"reint" ++ toString index, 1, "io_delay", 1⟩] ++ wires)

def generatedToGraph (block : String) (sim : Bool) (fields : List SourceField) : Graph :=
  { nodes := [⟨"io_delay", .delay, none⟩, ⟨"cast_gw", .convert, none⟩] ++
      (if 1 < fields.length then [⟨"concatenate", .concat, none⟩] else []) ++
      [⟨gatewayName block "_user_data_in", .gatewayOut, none⟩] ++
      toSimulationNodes sim 1 fields ++ [⟨"sim_out", .terminator, none⟩] ++
      toHardwareNodes 1 fields
    wires := (if 1 < fields.length then [⟨"concatenate", 1, "io_delay", 1⟩] else []) ++
      toSimulationWires sim 1 fields ++
      routeWires (toCommonRoute.map (commonName block)) ++
      toHardwareWires fields.length sim 1 fields }

/-- Exact complete graph relation, including common paths and public outputs. -/
def ToGraphContract (block : String) (sim : Bool) (fields : List SourceField)
    (graph : Graph) : Prop :=
  ∃ simulationNodes simulationWires hardwareNodes hardwareWires,
    ToSimulationGraph sim 1 fields simulationNodes simulationWires ∧
    ToHardwareGraph fields.length sim 1 fields hardwareNodes hardwareWires ∧
    graph.nodes = [⟨"io_delay", .delay, none⟩, ⟨"cast_gw", .convert, none⟩] ++
      (if 1 < fields.length then [⟨"concatenate", .concat, none⟩] else []) ++
      [⟨gatewayName block "_user_data_in", .gatewayOut, none⟩] ++
      simulationNodes ++ [⟨"sim_out", .terminator, none⟩] ++ hardwareNodes ∧
    graph.wires = (if 1 < fields.length then [⟨"concatenate", 1, "io_delay", 1⟩] else []) ++
      simulationWires ++
      [⟨"io_delay", 1, "cast_gw", 1⟩,
       ⟨"cast_gw", 1, gatewayName block "_user_data_in", 1⟩,
       ⟨gatewayName block "_user_data_in", 1, "sim_out", 1⟩] ++ hardwareWires

theorem to_simulation_graph (sim : Bool) (index : Nat) (fields : List SourceField) :
    ToSimulationGraph sim index fields
      (toSimulationNodes sim index fields) (toSimulationWires sim index fields) := by
  induction fields generalizing index with
  | nil => exact .nil sim index
  | cons f fs ih =>
      cases sim with
      | false => exact .disabled index f fs
      | true => exact .field (ih (index + 1))

theorem to_hardware_graph (n : Nat) (sim : Bool) (index : Nat) (fields : List SourceField) :
    ToHardwareGraph n sim index fields
      (toHardwareNodes index fields) (toHardwareWires n sim index fields) := by
  induction fields generalizing index with
  | nil => exact .nil index
  | cons f fs ih => exact .field (ih (index + 1))

theorem generated_to_graph_contract (block : String) (sim : Bool) (fields : List SourceField) :
    ToGraphContract block sim fields (generatedToGraph block sim fields) := by
  refine ⟨toSimulationNodes sim 1 fields, toSimulationWires sim 1 fields,
    toHardwareNodes 1 fields, toHardwareWires fields.length sim 1 fields,
    to_simulation_graph sim 1 fields, to_hardware_graph fields.length sim 1 fields,
    rfl, ?_⟩
  simp [generatedToGraph, toCommonRoute, commonName, routeWires]

def fromFieldNodes (sim : Bool) : Nat → List SourceField → List GraphNode
  | _, [] => []
  | index, f :: fs =>
      [⟨"sim_" ++ toString index, if sim then .inport else .constant,
          if sim then some index else none⟩,
       ⟨"convert1_" ++ toString index, .rwvConvert, none⟩,
       ⟨"convert2_" ++ toString index, .siConvert, none⟩,
       ⟨"gain_" ++ toString index, .gain, none⟩,
       ⟨"slice_" ++ f.name, .slice, none⟩] ++
      (if f.kind = .boolean then [] else [⟨"reint" ++ toString index, .reinterpret, none⟩]) ++
      [⟨"in_" ++ f.name, .outport, some index⟩] ++ fromFieldNodes sim (index + 1) fs

def fromFieldWires (block : String) (n : Nat) : Nat → List SourceField → List Wire
  | _, [] => []
  | index, f :: fs =>
      [⟨"sim_" ++ toString index, 1, "convert1_" ++ toString index, 1⟩,
       ⟨"convert1_" ++ toString index, 1, "convert2_" ++ toString index, 1⟩,
       ⟨"convert2_" ++ toString index, 1, "gain_" ++ toString index, 1⟩,
       if 1 < n then ⟨"gain_" ++ toString index, 1, "sim_add", index⟩
       else ⟨"gain_" ++ toString index, 1, gatewayName block "_user_data_out", 1⟩,
       ⟨"io_delay", 1, "slice_" ++ f.name, 1⟩] ++
      (if f.kind = .boolean then [⟨"slice_" ++ f.name, 1, "in_" ++ f.name, 1⟩]
       else [⟨"slice_" ++ f.name, 1, "reint" ++ toString index, 1⟩,
         ⟨"reint" ++ toString index, 1, "in_" ++ f.name, 1⟩]) ++
      fromFieldWires block n (index + 1) fs

inductive FromFieldGraph (block : String) (n : Nat) (sim : Bool) :
    Nat → List SourceField → List GraphNode → List Wire → Prop where
  | nil (index : Nat) : FromFieldGraph block n sim index [] [] []
  | field {index : Nat} {f : SourceField} {fs : List SourceField}
      {nodes : List GraphNode} {wires : List Wire} :
      FromFieldGraph block n sim (index + 1) fs nodes wires →
      FromFieldGraph block n sim index (f :: fs)
        ([⟨"sim_" ++ toString index, if sim then .inport else .constant,
            if sim then some index else none⟩,
         ⟨"convert1_" ++ toString index, .rwvConvert, none⟩,
         ⟨"convert2_" ++ toString index, .siConvert, none⟩,
         ⟨"gain_" ++ toString index, .gain, none⟩,
         ⟨"slice_" ++ f.name, .slice, none⟩] ++
        (if f.kind = .boolean then [] else [⟨"reint" ++ toString index, .reinterpret, none⟩]) ++
        [⟨"in_" ++ f.name, .outport, some index⟩] ++ nodes)
        ([⟨"sim_" ++ toString index, 1, "convert1_" ++ toString index, 1⟩,
          ⟨"convert1_" ++ toString index, 1, "convert2_" ++ toString index, 1⟩,
          ⟨"convert2_" ++ toString index, 1, "gain_" ++ toString index, 1⟩,
          if 1 < n then ⟨"gain_" ++ toString index, 1, "sim_add", index⟩
          else ⟨"gain_" ++ toString index, 1, gatewayName block "_user_data_out", 1⟩,
          ⟨"io_delay", 1, "slice_" ++ f.name, 1⟩] ++
         (if f.kind = .boolean then [⟨"slice_" ++ f.name, 1, "in_" ++ f.name, 1⟩]
          else [⟨"slice_" ++ f.name, 1, "reint" ++ toString index, 1⟩,
            ⟨"reint" ++ toString index, 1, "in_" ++ f.name, 1⟩]) ++ wires)

def generatedFromGraph (block : String) (sim : Bool) (fields : List SourceField) : Graph :=
  { nodes := [⟨gatewayName block "_user_data_out", .gatewayIn, none⟩,
      ⟨"io_delay", .delay, none⟩] ++
      (if 1 < fields.length then [⟨"sim_add", .adder, none⟩] else []) ++
      fromFieldNodes sim 1 fields
    wires := routeWires (fromCommonRoute.map (commonName block)) ++
      (if 1 < fields.length then [⟨"sim_add", 1, gatewayName block "_user_data_out", 1⟩]
       else []) ++ fromFieldWires block fields.length 1 fields }

def FromGraphContract (block : String) (sim : Bool) (fields : List SourceField)
    (graph : Graph) : Prop :=
  ∃ fieldNodes fieldWires,
    FromFieldGraph block fields.length sim 1 fields fieldNodes fieldWires ∧
    graph.nodes = [⟨gatewayName block "_user_data_out", .gatewayIn, none⟩,
      ⟨"io_delay", .delay, none⟩] ++
      (if 1 < fields.length then [⟨"sim_add", .adder, none⟩] else []) ++ fieldNodes ∧
    graph.wires = [⟨gatewayName block "_user_data_out", 1, "io_delay", 1⟩] ++
      (if 1 < fields.length then [⟨"sim_add", 1, gatewayName block "_user_data_out", 1⟩]
       else []) ++ fieldWires

theorem from_field_graph (block : String) (n : Nat) (sim : Bool) (index : Nat)
    (fields : List SourceField) :
    FromFieldGraph block n sim index fields
      (fromFieldNodes sim index fields) (fromFieldWires block n index fields) := by
  induction fields generalizing index with
  | nil => exact .nil index
  | cons f fs ih => exact .field (ih (index + 1))

theorem generated_from_graph_contract (block : String) (sim : Bool) (fields : List SourceField) :
    FromGraphContract block sim fields (generatedFromGraph block sim fields) := by
  refine ⟨fromFieldNodes sim 1 fields, fromFieldWires block fields.length 1 fields,
    from_field_graph block fields.length sim 1 fields, rfl, ?_⟩
  simp [generatedFromGraph, fromCommonRoute, commonName, routeWires]

def generatedGraph (block : String) (controls : Config.Controls)
    (fields : List SourceField) : Graph :=
  if controls.ioDir = "To Processor" then
    generatedToGraph block (Config.simEnabled controls.simPort) fields
  else generatedFromGraph block (Config.simEnabled controls.simPort) fields

def GeneratedGraphContract (block : String) (controls : Config.Controls)
    (fields : List SourceField) (graph : Graph) : Prop :=
  if controls.ioDir = "To Processor" then
    ToGraphContract block (Config.simEnabled controls.simPort) fields graph
  else FromGraphContract block (Config.simEnabled controls.simPort) fields graph

theorem generated_graph_contract (block : String) (controls : Config.Controls)
    (fields : List SourceField) :
    GeneratedGraphContract block controls fields (generatedGraph block controls fields) := by
  by_cases hd : controls.ioDir = "To Processor"
  · simpa [GeneratedGraphContract, generatedGraph, hd] using
      generated_to_graph_contract block (Config.simEnabled controls.simPort) fields
  · simpa [GeneratedGraphContract, generatedGraph, hd] using
      generated_from_graph_contract block (Config.simEnabled controls.simPort) fields

theorem generated_nodes_nonempty (block : String) (controls : Config.Controls)
    (fields : List SourceField) : (generatedGraph block controls fields).nodes ≠ [] := by
  by_cases hd : controls.ioDir = "To Processor"
  · simp [generatedGraph, hd, generatedToGraph]
  · simp [generatedGraph, hd, generatedFromGraph]

theorem generated_wires_nonempty (block : String) (controls : Config.Controls)
    (fields : List SourceField) : (generatedGraph block controls fields).wires ≠ [] := by
  by_cases hd : controls.ioDir = "To Processor"
  · simp [generatedGraph, hd, generatedToGraph, toCommonRoute, commonName, routeWires]
  · simp [generatedGraph, hd, generatedFromGraph, fromCommonRoute, commonName, routeWires]

/-- Source field index is independent of its name and data format. -/
theorem to_lane_index (n index : Nat) (sim : Bool) (fields : List SourceField)
    (offset : Nat) (p : ToLanePlan)
    (h : (buildToLanes n sim index fields)[offset]? = some p) :
    p.inputPort = index + offset ∧
      p.simOutputPort = (if sim then some (index + offset) else none) := by
  induction fields generalizing index offset with
  | nil => simp [buildToLanes] at h
  | cons f fs ih =>
      cases offset with
      | zero =>
          simp only [buildToLanes, List.getElem?_cons_zero, Option.some.injEq] at h
          subst p
          simp [makeToLane]
      | succ offset =>
          simp only [buildToLanes, List.getElem?_cons_succ] at h
          have ht := ih (index + 1) offset h
          simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ht

theorem simulation_ports_distinct (n index : Nat) (fields : List SourceField)
    (a b : Nat) (pa pb : ToLanePlan)
    (ha : (buildToLanes n true index fields)[a]? = some pa)
    (hb : (buildToLanes n true index fields)[b]? = some pb)
    (same : pa.simOutputPort = pb.simOutputPort) : a = b := by
  have hpa := (to_lane_index n index true fields a pa ha).2
  have hpb := (to_lane_index n index true fields b pb hb).2
  simp only [ite_true] at hpa hpb
  rw [hpa, hpb] at same
  have he := Option.some.inj same
  omega

/- Resolved helper lifecycle. This models guard state and callback stages, not
MATLAB handle allocation or Simulink connection execution. -/
def beginRedraw (handle : Nat) (active : List Nat) : Bool × List Nat :=
  if handle ∈ active then (false, active) else (true, active ++ [handle])

def releaseRedraw (handle : Nat) (active : List Nat) : List Nat :=
  active.filter (fun current => current != handle)

theorem reentrant_redraw_preserves_state (handle : Nat) (active : List Nat)
    (h : handle ∈ active) : beginRedraw handle active = (false, active) := by
  simp [beginRedraw, h]

theorem fresh_redraw_records_handle (handle : Nat) (active : List Nat)
    (h : handle ∉ active) : beginRedraw handle active = (true, active ++ [handle]) := by
  simp [beginRedraw, h]

theorem redraw_release_contract (handle current : Nat) (active : List Nat) :
    current ∈ releaseRedraw handle active ↔ current ∈ active ∧ current ≠ handle := by
  simp [releaseRedraw]

inductive InitializerStage where
  | validateFields | munge | removeChildren | deleteLines | saveConsumers
  | drawTo | drawFrom | clean | restoreConsumers
  deriving DecidableEq

/-- Normal successful callback stages after resolving the guard. Exception
    paths and concrete Simulink handle mutations are not modeled here. -/
def initializerStages (alreadyActive : Bool) (controls : Config.Controls) : List InitializerStage :=
  if alreadyActive then [] else
    [.validateFields, .munge, .removeChildren, .deleteLines] ++
    (if controls.ioDir = "To Processor" then
       (if Config.simEnabled controls.simPort then [.saveConsumers] else []) ++ [.drawTo]
     else [.drawFrom]) ++ [.clean] ++
    (if controls.ioDir = "To Processor" ∧ Config.simEnabled controls.simPort then
       [.restoreConsumers] else [])

theorem initializer_validation_before_edit (controls : Config.Controls) :
    (initializerStages false controls).take 4 =
      [.validateFields, .munge, .removeChildren, .deleteLines] := by
  simp [initializerStages]

theorem initializer_reentry_no_edits (controls : Config.Controls) :
    initializerStages true controls = [] := rfl

theorem restored_consumers_exactly_when_enabled (controls : Config.Controls) :
    InitializerStage.restoreConsumers ∈ initializerStages false controls ↔
      controls.ioDir = "To Processor" ∧ Config.simEnabled controls.simPort = true := by
  by_cases hd : controls.ioDir = "To Processor"
  · cases hs : Config.simEnabled controls.simPort <;> simp [initializerStages, hd, hs]
  · simp [initializerStages, hd]

end Casper.Blocks.RawAxiRegister.Structure
