import CasperLean.Core.Ports
import CasperLean.Blocks.OfDetectBusContract

/-! Fixed initializer projection. Validation precedes the cache check. Raw
non-scalar, complex and nonfinite edits are rejected; the drawing generator is
used only for positive even stream counts and positive integer widths. -/
namespace CasperLean.OfDetectBus

def sourceRevision : String := "399af2dbf3766648359443b6389f79f72bb1368b"
def sourceCatalog : String := "xps_library/ADCs/of_detect_bus"
def sourceSid : String := "258:335"
def sourceSnapshot : String := include_str "../../certificates/sources/of_detect_bus/graph.json"

def pairCount (parameters : Parameters) : Nat := (parameters.nStreams / 2).toNat

inductive SumRequest where
  | emptyNumeric
  | pluses (count : Nat)
  deriving DecidableEq, Repr

structure PlannedPorts where
  pair : Nat
  firstPort : Nat
  secondPortTwice : Int
  deriving DecidableEq, Repr

def plannedPorts (parameters : Parameters) (index : Nat) : PlannedPorts :=
  ⟨index, index + 1, 2 * (index : Int) + parameters.nStreams + 2⟩

structure Plan where
  childCount : Nat
  sumRequest : SumRequest
  portRequests : List PlannedPorts
  childParameters : List XpsAdcOf1.Parameters
  deriving DecidableEq, Repr

/-- Internal drawing plan. Invalid edits never reach it through initializePlan. -/
def plan (parameters : Parameters) : Plan :=
  ⟨pairCount parameters,
   if pairCount parameters = 0 then .emptyNumeric else .pluses (pairCount parameters),
   (List.range (pairCount parameters)).map (plannedPorts parameters),
   (List.range (pairCount parameters)).map (fun index : Nat => ⟨parameters.bit_width, (index : Int)⟩)⟩

inductive ConfigurationClass where
  | invalidStreams
  | invalidWidth
  | ready (pairs : Nat)
  deriving DecidableEq, Repr

def configurationClass (parameters : Parameters) : ConfigurationClass :=
  if parameters.nStreams < 2 ∨ parameters.nStreams % 2 ≠ 0 then .invalidStreams
  else if parameters.bit_width ≤ 0 then .invalidWidth
  else .ready (pairCount parameters)

theorem configuration_coverage (parameters : Parameters) :
    ((parameters.nStreams < 2 ∨ parameters.nStreams % 2 ≠ 0) ∧
      configurationClass parameters = .invalidStreams) ∨
    (2 ≤ parameters.nStreams ∧ parameters.nStreams % 2 = 0 ∧ parameters.bit_width ≤ 0 ∧
      configurationClass parameters = .invalidWidth) ∨
    (2 ≤ parameters.nStreams ∧ parameters.nStreams % 2 = 0 ∧ 0 < parameters.bit_width ∧
      configurationClass parameters = .ready (pairCount parameters)) := by
  by_cases bad : parameters.nStreams < 2 ∨ parameters.nStreams % 2 ≠ 0
  · exact Or.inl ⟨bad, by simp [configurationClass, bad]⟩
  · by_cases width : parameters.bit_width ≤ 0
    · exact Or.inr (Or.inl ⟨by omega, by omega, width, by simp [configurationClass, bad, width]⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega, by omega, by simp [configurationClass, bad, width]⟩)

theorem pairCount_even (pairs : Nat) (width : Int) :
    pairCount ⟨2 * (pairs : Int), width⟩ = pairs := by
  change ((2 * (pairs : Int)) / 2).toNat = pairs
  omega

theorem ready_configuration (pairs : Nat) (positive : 0 < pairs) (width : Int)
    (widthPositive : 0 < width) :
    configurationClass ⟨2 * (pairs : Int), width⟩ = .ready pairs := by
  have hbad : ¬ (2 * (pairs : Int) < 2 ∨ (2 * (pairs : Int)) % 2 ≠ 0) := by omega
  simp only [configurationClass, hbad, ite_false, show ¬ width ≤ 0 by omega,
    pairCount_even]

theorem ready_iff_positive_even (parameters : Parameters) :
    configurationClass parameters = .ready (pairCount parameters) ↔
      (∃ pairs : Nat, 0 < pairs ∧ parameters.nStreams = 2 * (pairs : Int)) ∧
      0 < parameters.bit_width := by
  constructor
  · intro h
    have goodStreams : ¬ (parameters.nStreams < 2 ∨ parameters.nStreams % 2 ≠ 0) := by
      intro bad
      simp [configurationClass, bad] at h
    have goodWidth : ¬ parameters.bit_width ≤ 0 := by
      intro bad
      simp [configurationClass, goodStreams, bad] at h
    refine ⟨⟨pairCount parameters, ?_, ?_⟩, by omega⟩ <;> unfold pairCount <;> omega
  · rintro ⟨⟨pairs, positive, hn⟩, widthPositive⟩
    cases parameters with
    | mk streams width =>
      simp only at hn widthPositive
      subst streams
      rw [pairCount_even]
      exact ready_configuration pairs positive width widthPositive

theorem odd_inputs_rejected (parameters : Parameters)
    (odd : parameters.nStreams % 2 = 1) :
    configurationClass parameters = .invalidStreams := by
  simp [configurationClass, show parameters.nStreams % 2 ≠ 0 by omega]

theorem even_second_ports (pairs index : Nat) (width : Int) :
    (plannedPorts ⟨2 * (pairs : Int), width⟩ index).firstPort = index + 1 ∧
    (plannedPorts ⟨2 * (pairs : Int), width⟩ index).secondPortTwice =
      2 * ((index + pairs + 1 : Nat) : Int) := by
  constructor
  · rfl
  · change 2 * (index : Int) + 2 * (pairs : Int) + 2 =
      2 * ((index + pairs + 1 : Nat) : Int)
    omega

theorem generated_plan (pairs : Nat) (positive : 0 < pairs) (width : Int) :
    (plan ⟨2 * (pairs : Int), width⟩).childCount = pairs ∧
    (plan ⟨2 * (pairs : Int), width⟩).sumRequest = .pluses pairs ∧
    (plan ⟨2 * (pairs : Int), width⟩).portRequests.length = pairs ∧
    (plan ⟨2 * (pairs : Int), width⟩).childParameters =
      (List.range pairs).map (fun index : Nat => XpsAdcOf1.Parameters.mk width (index : Int)) ∧
    ∀ index, index < pairs →
      (plannedPorts ⟨2 * (pairs : Int), width⟩ index).firstPort = index + 1 ∧
      (plannedPorts ⟨2 * (pairs :Int), width⟩ index).secondPortTwice =
        2 * ((index + pairs + 1 : Nat) : Int) := by
  simp only [plan, pairCount_even]
  have nonzero : pairs ≠ 0 := by omega
  simp only [nonzero, ↓reduceIte, List.length_map, List.length_range, true_and]
  intro index _
  exact even_second_ports pairs index width

theorem width_and_pair_parameters (width : Int) (pairs index : Nat) :
    (configuredChild width pairs index).n_adc_bits = width ∧
    (configuredChild width pairs index).bit_num = index ∧
    (configuredChild width pairs index).first = index ∧
    (configuredChild width pairs index).second = index + pairs := by
  simp [configuredChild, child]

/-- The fixed width and pair index resolve to the accepted child's exact
configuration, including the binary gain. -/
theorem exact_child_configuration (width : Int) (index : Nat) :
    childConfiguration (exactThresholds width) index =
      XpsAdcOf1.resolveExact ⟨width, (index : Int)⟩ := by
  simp [childConfiguration, exactThresholds, XpsAdcOf1.resolveExact,
    Rat.zpow_natCast, Rat.natCast_pow]

theorem configured_child_execution (width : Int) (pairs index lane : Nat) (input : Input) :
    evaluateChild (withWidth width input) ⟨configuredChild width pairs index, lane⟩ =
      XpsAdcOf1.runEvent (XpsAdcOf1.resolveExact ⟨width, (index : Int)⟩)
        ⟨sample input index lane, sample input (index + pairs) lane⟩ := by
  simp only [evaluateChild, withWidth, configuredChild, child]
  rw [exact_child_configuration]
  rfl

/-- Exact arithmetic specialization uses the propagated width for both ports.
Low-level runEvent retains arbitrary resolved comparator constants. -/
def runFamily (parameters : Parameters) (layout : Layout) (input : Input)
    (output : Nat) : Option Rat :=
  match configurationClass parameters with
  | .ready pairs => runEvent pairs layout (withWidth parameters.bit_width input) output
  | _ => none

theorem runFamily_contract (pairs : Nat) (positive : 0 < pairs) (width : Int)
    (widthPositive : 0 < width) (layout : Layout) (input : Input) (output : Nat) :
    runFamily ⟨2 * (pairs : Int), width⟩ layout input output =
      some (publicCount pairs layout (withWidth width input) output : Rat) := by
  simp only [runFamily, ready_configuration pairs positive width widthPositive, runEvent_contract]

theorem width_threshold_contract (width : Int) (input : Input) (pair lane : Nat) :
    (withWidth width input).thresholds pair lane =
      ⟨.finite 0, .finite ((2 : Rat) ^ width - 1),
       .finite 0, .finite ((2 : Rat) ^ width - 1)⟩ ∧
    sample (withWidth width input) pair lane = sample input pair lane := by
  exact ⟨rfl, rfl⟩

theorem supported_family_contract (pairs : Nat) (positive : 0 < pairs) (width : Int)
    (widthPositive : 0 < width) (layout : Layout) (supported : layoutSupported pairs layout)
    (input : Input) (output : Nat) (publicOutput : output < outputLanes layout) :
    configurationClass ⟨2 * (pairs : Int), width⟩ = .ready pairs ∧
    layoutSupported pairs layout ∧ output < outputLanes layout ∧
    runFamily ⟨2 * (pairs : Int), width⟩ layout input output =
      some (publicCount pairs layout (withWidth width input) output : Rat) ∧
    publicCount pairs layout (withWidth width input) output ≤ capacity pairs layout output ∧
    (jobs pairs layout output).map jobOrigin = origins pairs layout output := by
  exact ⟨ready_configuration pairs positive width widthPositive, supported, publicOutput,
    runFamily_contract pairs positive width widthPositive layout input output,
    count_bound pairs layout (withWidth width input) output, jobs_origins pairs layout output⟩

inductive InitializerResult where
  | streamValidationError
  | widthValidationError
  | emptyValueError
  | cached
  | maskTypeError
  | rebuild (attempt : Plan)
  deriving DecidableEq, Repr

/-- The stream and width validations run even on a cache hit. Helper empty-value
checks, cache return, mask type, invalidation and drawing follow in that order. -/
def initializePlan (parameters : Parameters) (emptyValidationFailed cacheMatches maskMatches : Bool) :
    InitializerResult :=
  match configurationClass parameters with
  | .invalidStreams => .streamValidationError
  | .invalidWidth => .widthValidationError
  | .ready _ =>
      if emptyValidationFailed then .emptyValueError
      else if cacheMatches then .cached
      else if maskMatches then .rebuild (plan parameters)
      else .maskTypeError

theorem initializer_priority (parameters : Parameters) (e c m : Bool) :
    initializePlan parameters e c m =
      match configurationClass parameters with
      | .invalidStreams => .streamValidationError
      | .invalidWidth => .widthValidationError
      | .ready _ => match e, c, m with
        | true, _, _ => .emptyValueError
        | false, true, _ => .cached
        | false, false, false => .maskTypeError
        | false, false, true => .rebuild (plan parameters) := by
  cases h : configurationClass parameters <;>
    cases e <;> cases c <;> cases m <;> simp [initializePlan, h]

theorem odd_rejected_before_cache (parameters : Parameters)
    (odd : parameters.nStreams % 2 = 1) (e c m : Bool) :
    initializePlan parameters e c m = .streamValidationError := by
  simp [initializePlan, odd_inputs_rejected parameters odd]

structure CacheState where
  valid : Bool
  drawingVersion : Nat
  snapshotVersion : Nat
  deriving DecidableEq, Repr

def cacheCompatible (state : CacheState) (parametersMatch : Bool) : Bool :=
  state.valid && decide (state.drawingVersion = 2) &&
    decide (state.snapshotVersion = 3) && parametersMatch

def beginRedraw (state : CacheState) : CacheState := { state with valid := false }

def finishRedraw (state : CacheState) (succeeded : Bool) : CacheState :=
  if succeeded then ⟨true, 2, 3⟩ else beginRedraw state

theorem legacy_drawing_cache_misses (state : CacheState) (h : state.drawingVersion ≠ 2)
    (matched : Bool) : cacheCompatible state matched = false := by
  simp [cacheCompatible, h]

theorem failed_redraw_invalidates (state : CacheState) :
    (finishRedraw state false).valid = false ∧
    (beginRedraw state).drawingVersion = state.drawingVersion := by
  simp [finishRedraw, beginRedraw]

/-- Raw MATLAB argument classes; finite scalar rationals expose integrality
without treating non-integer ports as a successful construction. -/
inductive RawEdit where
  | scalar (value : Number)
  | nonnumeric
  | nonscalar
  | complex
  deriving DecidableEq, Repr

def rawStreamsValid : RawEdit → Bool
  | .scalar (.finite q) => decide (q.den = 1 ∧ 2 ≤ q.num ∧ q.num % 2 = 0)
  | _ => false

def rawWidthValid : RawEdit → Bool
  | .scalar (.finite q) => decide (q.den = 1 ∧ 0 < q.num)
  | _ => false

def decodeRaw (streams width : RawEdit) : Option Parameters :=
  match streams, width with
  | .scalar (.finite n), .scalar (.finite w) =>
      if rawStreamsValid streams && rawWidthValid width then some ⟨n.num, w.num⟩ else none
  | _, _ => none

theorem raw_argument_rejection :
    (∀ width, decodeRaw .nonnumeric width = none ∧ decodeRaw .nonscalar width = none ∧
      decodeRaw .complex width = none ∧ decodeRaw (.scalar .nan) width = none ∧
      decodeRaw (.scalar .posInf) width = none ∧ decodeRaw (.scalar .negInf) width = none) ∧
    (∀ streams, decodeRaw streams .nonnumeric = none ∧ decodeRaw streams .nonscalar = none ∧
      decodeRaw streams .complex = none ∧ decodeRaw streams (.scalar .nan) = none) := by
  constructor
  · intro width; simp [decodeRaw]
  · intro streams; cases streams with
    | scalar n => cases n <;> simp [decodeRaw]
    | _ => simp [decodeRaw]

theorem decoded_arguments_legal (n w : Rat) (p : Parameters)
    (h : decodeRaw (.scalar (.finite n)) (.scalar (.finite w)) = some p) :
    n.den = 1 ∧ w.den = 1 ∧ 2 ≤ p.nStreams ∧ p.nStreams % 2 = 0 ∧ 0 < p.bit_width := by
  simp only [decodeRaw, rawStreamsValid, rawWidthValid, Bool.and_eq_true,
    decide_eq_true_eq] at h
  split at h
  · rename_i valid
    cases Option.some.inj h
    exact ⟨valid.1.1, valid.2.1, valid.1.2.1, valid.1.2.2, valid.2.2⟩
  · contradiction

def nodeName : NodeId → String
  | .inlet index => "s" ++ toString index
  | .detector index => "of" ++ toString index
  | .adder => "Add"
  | .outlet => "overflow"

def namedWiring (pairs : Nat) : List (String × Nat × String × Nat) :=
  (wiring pairs).map (fun edge => (nodeName edge.source, 1, nodeName edge.destination, edge.port))

def defaultSourceWiring : List (String × Nat × String × Nat) :=
  [("s0", 1, "of0", 1), ("s4", 1, "of0", 2), ("of0", 1, "Add", 1),
   ("s1", 1, "of1", 1), ("s5", 1, "of1", 2), ("of1", 1, "Add", 2),
   ("s2", 1, "of2", 1), ("s6", 1, "of2", 2), ("of2", 1, "Add", 3),
   ("s3", 1, "of3", 1), ("s7", 1, "of3", 2), ("of3", 1, "Add", 4),
   ("Add", 1, "overflow", 1)]

theorem source_wiring : namedWiring 4 = defaultSourceWiring := by decide

theorem source_defaults : libraryDefaults = ⟨8, 8⟩ ∧
    plan libraryDefaults = ⟨4, .pluses 4,
      [⟨0, 1, 10⟩, ⟨1, 2, 12⟩, ⟨2, 3, 14⟩, ⟨3, 4, 16⟩],
      [⟨8, 0⟩, ⟨8, 1⟩, ⟨8, 2⟩, ⟨8, 3⟩]⟩ := by
  decide

def sourceExpected : String := "[[\"catalog_entry\",\"xps_library/ADCs/of_detect_bus\"],[\"source_revision\",\"399af2dbf3766648359443b6389f79f72bb1368b\"],[\"bus\",\"of_detect_bus\",\"258:335\",\"system_258_335\"],[\"mask_parameter\",\"nStreams\",\"8\"],[\"mask_parameter\",\"bit_width\",\"8\"],[\"child_parameter\",\"bit_num\",\"0\"],[\"child_parameter\",\"n_adc_bits\",\"8\"],[\"bus_input\",\"s0\",\"258:335:1\",\"vendor-default-1\"],[\"bus_input\",\"s1\",\"258:335:2\",\"2\"],[\"bus_input\",\"s2\",\"258:335:3\",\"3\"],[\"bus_input\",\"s3\",\"258:335:4\",\"4\"],[\"bus_input\",\"s4\",\"258:335:5\",\"5\"],[\"bus_input\",\"s5\",\"258:335:6\",\"6\"],[\"bus_input\",\"s6\",\"258:335:7\",\"7\"],[\"bus_input\",\"s7\",\"258:335:8\",\"8\"],[\"bus_child\",\"of0\",\"258:335:10\",\"$bdroot/ADCs/of1\",\"0\",\"8\"],[\"bus_child\",\"of1\",\"258:335:15\",\"$bdroot/ADCs/of1\",\"0\",\"8\"],[\"bus_child\",\"of2\",\"258:335:16\",\"$bdroot/ADCs/of1\",\"0\",\"8\"],[\"bus_child\",\"of3\",\"258:335:17\",\"$bdroot/ADCs/of1\",\"0\",\"8\"],[\"sum\",\"Add\",\"258:335:9\",\"++++\",\"rectangular\"],[\"bus_output\",\"overflow\",\"258:335:14\",\"vendor-default-1\"],[\"bus_wire\",\"Add\",\"1\",\"overflow\",\"1\"],[\"bus_wire\",\"of0\",\"1\",\"Add\",\"1\"],[\"bus_wire\",\"of1\",\"1\",\"Add\",\"2\"],[\"bus_wire\",\"of2\",\"1\",\"Add\",\"3\"],[\"bus_wire\",\"of3\",\"1\",\"Add\",\"4\"],[\"bus_wire\",\"s0\",\"1\",\"of0\",\"1\"],[\"bus_wire\",\"s1\",\"1\",\"of1\",\"1\"],[\"bus_wire\",\"s2\",\"1\",\"of2\",\"1\"],[\"bus_wire\",\"s3\",\"1\",\"of3\",\"1\"],[\"bus_wire\",\"s4\",\"1\",\"of0\",\"2\"],[\"bus_wire\",\"s5\",\"1\",\"of1\",\"2\"],[\"bus_wire\",\"s6\",\"1\",\"of2\",\"2\"],[\"bus_wire\",\"s7\",\"1\",\"of3\",\"2\"],[\"child_comparator\",\"Compare\\nTo Constant1\",\"328\",\">\",\"2^n_adc_bits-1\",\"boolean\"],[\"child_comparator\",\"Compare\\nTo Constant2\",\"329\",\">\",\"2^n_adc_bits-1\",\"boolean\"],[\"child_comparator\",\"Compare\\nTo Constant6\",\"330\",\"<\",\"0\",\"boolean\"],[\"child_comparator\",\"Compare\\nTo Constant7\",\"331\",\"<\",\"0\",\"boolean\"],[\"child_gain\",\"Gain\",\"332\",\"2^(bit_num)\"],[\"child_logic\",\"Logical\\nOperator1\",\"333\",\"OR\",\"4\",\"boolean\"],[\"child_wire\",\"Compare\\nTo Constant1\",\"1\",\"Logical\\nOperator1\",\"2\"],[\"child_wire\",\"Compare\\nTo Constant2\",\"1\",\"Logical\\nOperator1\",\"4\"],[\"child_wire\",\"Compare\\nTo Constant6\",\"1\",\"Logical\\nOperator1\",\"1\"],[\"child_wire\",\"Compare\\nTo Constant7\",\"1\",\"Logical\\nOperator1\",\"3\"],[\"child_wire\",\"Gain\",\"1\",\"of\",\"1\"],[\"child_wire\",\"Logical\\nOperator1\",\"1\",\"Gain\",\"1\"],[\"child_wire\",\"s0\",\"1\",\"Compare\\nTo Constant1\",\"1\"],[\"child_wire\",\"s0\",\"1\",\"Compare\\nTo Constant6\",\"1\"],[\"child_wire\",\"s1\",\"1\",\"Compare\\nTo Constant2\",\"1\"],[\"child_wire\",\"s1\",\"1\",\"Compare\\nTo Constant7\",\"1\"],[\"drawing_version\",\"2\"],[\"stream_guard\",\"finite real numeric scalar, even integer >= 2\"],[\"width_guard\",\"finite real numeric scalar, positive integer\"],[\"generated_child_parameter\",\"0\",\"8\",\"0\"],[\"generated_child_parameter\",\"1\",\"8\",\"1\"],[\"generated_child_parameter\",\"2\",\"8\",\"2\"],[\"generated_child_parameter\",\"3\",\"8\",\"3\"]]\n"

theorem source_snapshot : sourceSnapshot = sourceExpected := rfl

/-- Kernel bridge from the sealed exact snapshot and independently checked
source wiring table to the generated Lean circuit. XML/MATLAB execution is
explicitly outside this theorem. -/
theorem source_graph_correspondence : sourceSnapshot = sourceExpected ∧
    namedWiring 4 = defaultSourceWiring ∧
    childConfiguration defaultThresholds = XpsAdcOf1.resolveExact XpsAdcOf1.libraryDefaults := by
  exact ⟨source_snapshot, source_wiring, child_defaults⟩

end CasperLean.OfDetectBus

namespace CasperLean.OfDetectBus
namespace Simulink
open Casper.Simulink

def inputs (pairs w bp : Nat) (layout : Layout) : Ports :=
  bus (Grid (2 * pairs) (inputLanes layout)) (signedTy w bp)

def outputs (pairs : Nat) (layout : Layout) : Ports :=
  ⟨Fin (outputLanes layout), fun i => unsignedTy ((capacity pairs layout i.val).log2 + 1), true⟩

def readPins {pairs w bp : Nat} {layout : Layout}
    (x : PortFrame (inputs pairs w bp layout)) : Input :=
  defaultInput fun port => .lanes fun lane =>
    if h : port < 2 * pairs then
      if k : lane < inputLanes layout then
        .finite (((x.data (⟨port, h⟩, ⟨lane, k⟩)).toInt : Rat) / 2 ^ bp)
      else .finite 0
    else .finite 0

def encode (n : Nat) (value : Option Rat) : BitVec n :=
  BitVec.ofInt n (value.getD 0).num

def block (pairs w bp : Nat) (width : Int) (layout : Layout) :
    SimulinkBlock (inputs pairs w bp layout) (outputs pairs layout) :=
  ⟨fun x t => ⟨fun i => encode _
    (runFamily ⟨2 * (pairs : Int), width⟩ layout (readPins (x t)) i.val), (x t).sync⟩⟩

theorem spec (pairs w bp : Nat) (width : Int) (layout : Layout)
    (hp : 0 < pairs) (hw : 0 < width) (hs : layoutSupported pairs layout)
    (x : Stream (inputs pairs w bp layout)) (t : Nat) (i : Fin (outputLanes layout)) :
    ((block pairs w bp width layout).run x t).data i =
      encode _ (some (publicCount pairs layout (withWidth width (readPins (x t))) i.val : Rat)) :=
  congrArg (encode ((outputs pairs layout).ty i).w)
    (supported_family_contract pairs hp width hw layout hs (readPins (x t)) i.val i.isLt).2.2.2.1

theorem sync (pairs w bp : Nat) (width : Int) (layout : Layout) :
    SyncContract (block pairs w bp width layout) 0 :=
  ⟨rfl, rfl, fun _ => rfl⟩

end Simulink
end CasperLean.OfDetectBus
