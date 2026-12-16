import CasperLean.Blocks.BusAddsubFamilyConfig
import CasperLean.Blocks.BusAddsubFamilyArithmetic
import CasperLean.Blocks.BusAddsubFamilyHistory
import CasperLean.Blocks.BusAddsubFamilyPacking

/-! A typed represented-circuit interpreter for the complete resolved family.
This is a distinct executable semantics, not the repository's historical
`Netlist.run`. Its state is the explicit register machine in FamilyHistory;
its child arithmetic and packing are executable and proved in family modules.
The graph below renders the same routing/configuration records consumed by the
interpreter. Source graph correspondence is scoped to generated configurations:
their invariants make a disabled pipeline's effective latency zero. -/
namespace Casper.BusAddsubFamily

def fixedFormat (f : Field) : FixedFormat :=
  ⟨f.width, f.arithmeticType == 1, f.binaryPoint⟩

def laneArithmetic (c : Config) (lane : Lane) : ArithmeticConfig :=
  if c.floatingPoint then
    .floating ⟨lane.a.width - c.fractionWidth, c.fractionWidth⟩ lane.subtract
  else .fixed ⟨fixedFormat lane.a, fixedFormat lane.b, fixedFormat lane.out,
    lane.subtract, if lane.nearestAway then .nearestAway else .truncate,
    if lane.overflowMode = 0 then .wrap else if lane.overflowMode = 1 then .saturate else .flag⟩

structure LaneNode where
  aSource : Nat
  bSource : Nat
  arithmetic : ArithmeticConfig
  deriving DecidableEq, Repr

structure Circuit where
  aWidths : List Nat
  bWidths : List Nat
  lanes : List LaneNode
  latency : Nat
  pipeline : Nat
  pipelineEnabled : Bool
  misc : Bool
  async : Bool
  floatingPoint : Bool
  implementation : String
  deriving DecidableEq, Repr

def compileCircuit (c : Config) : Circuit :=
  ⟨c.aFields.map Field.width, c.bFields.map Field.width,
    c.lanes.map (fun lane => ⟨lane.aSource, lane.bSource, laneArithmetic c lane⟩),
    c.latency, c.pipeline, c.pipelineEnabled, c.misc, c.async,
    c.floatingPoint, c.implementation⟩

def Circuit.outWidths (c : Circuit) : List Nat := c.lanes.map fun l => arithmeticWidth l.arithmetic
def Circuit.outputWidth (c : Circuit) : Nat := Packing.width c.outWidths

inductive Node
  | sampleA | sampleB | holdA | holdB
  | a | b | misci | en | pipeA | pipeB | aExpand | bExpand
  | addsub (i : Nat) | reintA (i : Nat) | reintB (i : Nat) | reintOut (i : Nat)
  | dmisc | den | bussify | pipeOut | dout | misco | dvalid
  deriving DecidableEq, Repr

def nodeName : Node → String
  | .sampleA => "a_sample" | .sampleB => "b_sample"
  | .holdA => "a_hold" | .holdB => "b_hold"
  | .a => "a" | .b => "b" | .misci => "misci" | .en => "en"
  | .pipeA => "pipe_a_in" | .pipeB => "pipe_b_in"
  | .aExpand => "a_debus" | .bExpand => "b_debus"
  | .addsub i => "addsub" ++ toString (i + 1)
  | .reintA i => "reintp_a" ++ toString (i + 1)
  | .reintB i => "reintp_b" ++ toString (i + 1)
  | .reintOut i => "reintp_out" ++ toString (i + 1)
  | .dmisc => "dmisc" | .den => "den" | .bussify => "op_bussify"
  | .pipeOut => "pipeline_out" | .dout => "dout" | .misco => "misco" | .dvalid => "dvalid"

structure Wire where
  source : Node
  sourcePort : Nat
  destination : Node
  destinationPort : Nat
  deriving DecidableEq, Repr

def inputPorts (c : Circuit) : List (Node × Nat) :=
  [(.a, 1), (.b, 2)] ++ (if c.misc then [(.misci, 3)] else []) ++
    (if c.async then [(.en, if c.misc then 4 else 3)] else [])

def outputPorts (c : Circuit) : List (Node × Nat) :=
  [(.dout, 1)] ++ (if c.misc then [(.misco, 2)] else []) ++
    (if c.async then [(.dvalid, if c.misc then 3 else 2)] else [])

def laneNodes (c : Circuit) (i : Nat) : List Node :=
  [.addsub i] ++ if c.floatingPoint then [.reintA i, .reintB i, .reintOut i] else []

def circuitNodes (c : Circuit) : List Node :=
  (inputPorts c).map Prod.fst ++
  (if c.async then [.sampleA, .holdA, .sampleB, .holdB] else []) ++
  (if c.pipelineEnabled then [.pipeA, .pipeB] else []) ++ [.aExpand, .bExpand] ++
  (List.range c.lanes.length).flatMap (laneNodes c) ++
  (if c.misc then [.dmisc] else []) ++ (if c.async then [.den] else []) ++
  [.bussify] ++ (if c.pipelineEnabled then [.pipeOut] else []) ++ (outputPorts c).map Prod.fst

def laneWires (c : Circuit) (i : Nat) (lane : LaneNode) : List Wire :=
  (if c.floatingPoint then
    [⟨.aExpand, lane.aSource + 1, .reintA i, 1⟩,
     ⟨.bExpand, lane.bSource + 1, .reintB i, 1⟩,
     ⟨.reintA i, 1, .addsub i, 1⟩, ⟨.reintB i, 1, .addsub i, 2⟩,
     ⟨.addsub i, 1, .reintOut i, 1⟩, ⟨.reintOut i, 1, .bussify, i + 1⟩]
   else
    [⟨.aExpand, lane.aSource + 1, .addsub i, 1⟩,
     ⟨.bExpand, lane.bSource + 1, .addsub i, 2⟩,
     ⟨.addsub i, 1, .bussify, i + 1⟩])

def holdWires (input reg mux : Node) : List Wire :=
  [⟨input, 1, reg, 1⟩, ⟨.en, 1, reg, 2⟩, ⟨.en, 1, mux, 1⟩,
   ⟨reg, 1, mux, 2⟩, ⟨input, 1, mux, 3⟩]

def circuitWires (c : Circuit) : List Wire :=
  let srcA := if c.async then Node.sampleA else Node.a
  let srcB := if c.async then Node.sampleB else Node.b
  (if c.async then holdWires .a .holdA .sampleA ++ holdWires .b .holdB .sampleB else []) ++
  (if c.pipelineEnabled then
    [⟨srcA, 1, .pipeA, 1⟩, ⟨.pipeA, 1, .aExpand, 1⟩,
     ⟨srcB, 1, .pipeB, 1⟩, ⟨.pipeB, 1, .bExpand, 1⟩]
   else [⟨srcA, 1, .aExpand, 1⟩, ⟨srcB, 1, .bExpand, 1⟩]) ++
  ((List.range c.lanes.length).flatMap fun i =>
    match c.lanes[i]? with | some lane => laneWires c i lane | none => []) ++
  (if c.misc then [⟨.misci, 1, .dmisc, 1⟩, ⟨.dmisc, 1, .misco, 1⟩] else []) ++
  (if c.async then [⟨.en, 1, .den, 1⟩, ⟨.den, 1, .dvalid, 1⟩] else []) ++
  (if c.pipelineEnabled then [⟨.bussify, 1, .pipeOut, 1⟩, ⟨.pipeOut, 1, .dout, 1⟩]
   else [⟨.bussify, 1, .dout, 1⟩])

/-- Mathematical packed-field extraction is shared data interpretation, not
an assumption that either the arithmetic or register circuit is correct. -/
def fieldWord (widths : List Nat) (bus index : Nat) : Nat :=
  (Packing.unpack widths bus).getD index 0

def evalLane (c : Circuit) (lane : LaneNode) (a b : Nat) : Option Nat :=
  arithmeticEval lane.arithmetic (fieldWord c.aWidths a lane.aSource)
    (fieldWord c.bWidths b lane.bSource)

def evalBus (c : Circuit) (input : Option Nat × Option Nat) : Option Nat := do
  let a ← input.1
  let b ← input.2
  let words ← Packing.collect (c.lanes.map fun lane => evalLane c lane a b)
  pure (Packing.pack c.outWidths words)

/-- Independent per-lane numerical clauses; no evalLane/evalBus occurs here. -/
def LaneResults (c : Circuit) (a b : Nat) : List LaneNode → List (Option Nat) → Prop
  | [], [] => True
  | lane :: lanes, word :: words =>
      ArithmeticContract lane.arithmetic (fieldWord c.aWidths a lane.aSource)
        (fieldWord c.bWidths b lane.bSource) word ∧ LaneResults c a b lanes words
  | _, _ => False

def LaneResultsContract (c : Circuit) (a b : Nat) (results : List (Option Nat)) : Prop :=
  LaneResults c a b c.lanes results

/-- All lane results, including per-sample Flag-as-error failures, and the
public packed result. Packing is a shared encoding function whose independent
MSB/LSB round-trip contract is proved in FamilyPacking. -/
def BusNumericalContract (c : Circuit) (input : Option Nat × Option Nat)
    (result : Option Nat) : Prop :=
  match input with
  | (some a, some b) => ∃ lanes,
      LaneResultsContract c a b lanes ∧
      result = (Packing.collect lanes).map (Packing.pack c.outWidths)
  | _ => result = none

theorem lane_results_map (c : Circuit) (a b : Nat) (lanes : List LaneNode) :
    LaneResults c a b lanes (lanes.map fun lane => evalLane c lane a b) := by
  induction lanes with
  | nil => trivial
  | cons lane rest ih => exact ⟨arithmeticEval_contract _ _ _, ih⟩

theorem lane_results_contract (c : Circuit) (a b : Nat) :
    LaneResultsContract c a b (c.lanes.map fun lane => evalLane c lane a b) :=
  lane_results_map _ _ _ _

theorem evalBus_contract (c : Circuit) (input : Option Nat × Option Nat) :
    BusNumericalContract c input (evalBus c input) := by
  rcases input with ⟨a, b⟩
  cases a with
  | none => rfl
  | some a =>
    cases b with
    | none => rfl
    | some b =>
      refine ⟨_, lane_results_contract c a b, ?_⟩
      cases h : Packing.collect (c.lanes.map fun lane => evalLane c lane a b) <;> simp [evalBus, h]

structure Inputs where
  a : History.Stream (Option Nat)
  b : History.Stream (Option Nat)
  misc : History.Stream (Option Nat)
  enable : History.Stream Bool

structure Outputs where
  data : Option Nat
  misc : Option Nat
  valid : Option Bool
  deriving DecidableEq, Repr

def circuitEnable (c : Circuit) (i : Inputs) : History.Stream Bool :=
  if c.async then i.enable else fun _ => true

def circuitInput (i : Inputs) : History.Stream (Option Nat × Option Nat) := fun t => (i.a t, i.b t)

def totalDelay (c : Circuit) : Nat := c.latency + 2 * c.pipeline

def heldInput (c : Circuit) (i : Inputs) :=
  History.hold (some 0, some 0) (circuitEnable c i) (circuitInput i)

def execute (c : Circuit) (i : Inputs) (t : Nat) : Outputs :=
  ⟨History.compose c.pipeline c.latency (some 0, some 0) (some 0)
     (evalBus c) (fun _ => true) (heldInput c i) t,
   if c.misc then History.misc (totalDelay c) (some 0) i.misc t else none,
   if c.async then some (History.dvalid (totalDelay c) i.enable t) else none⟩

/-- Full public specification. The arithmetic trace is constrained at *every*
clock by the independent scalar numerical contracts. Its delivery is defined
by independent event-history selection, never by the executable state machine.
No child-correctness/refinement assumption is a premise of execute_contract. -/
structure PublicContract (c : Circuit) (i : Inputs) (t : Nat) (out : Outputs) : Prop where
  data : ∃ arithmeticTrace : History.Stream (Option Nat),
    (∀ s, BusNumericalContract c
      (History.clockSpec c.pipeline (some 0, some 0)
        (History.holdSpec (some 0, some 0) (circuitEnable c i) (circuitInput i)) s)
      (arithmeticTrace s)) ∧
    out.data = History.clockSpec c.pipeline (some 0)
      (History.clockSpec c.latency (some 0) arithmeticTrace) t
  misc : out.misc = if c.misc then History.clockSpec (c.latency + 2*c.pipeline) (some 0) i.misc t else none
  valid : out.valid = if c.async then
    some (History.clockSpec (c.latency + 2*c.pipeline) false i.enable t) else none

theorem execute_contract (c : Circuit) (i : Inputs) (t : Nat) :
    PublicContract c i t (execute c i t) := by
  constructor
  · refine ⟨fun s => evalBus c
      (History.clock c.pipeline (some 0, some 0) (heldInput c i) s), ?_, ?_⟩
    · intro s
      have h : heldInput c i = History.holdSpec (some 0, some 0) (circuitEnable c i)
          (circuitInput i) := funext (History.hold_correct _ _ _)
      simp only [History.clock_correct, h]
      exact evalBus_contract _ _
    · change History.clock _ _ (History.clock _ _ _) _ = _
      rw [History.clock_correct]
      congr 1
      exact funext (History.clock_correct _ _ _)
  · simp only [execute, History.misc, History.clock_correct, totalDelay]
  · simp only [execute, History.dvalid, History.clock_correct, totalDelay]

/-- Every successful resolved configuration receives the same complete,
assumption-free represented-circuit contract. The hypothesis identifies an
actual initializer outcome; it contains no output or correctness assumption. -/
theorem generated_contract (raw : Params) (c : Config)
    (_generated : resolveConfig raw = .generated c) (i : Inputs) (t : Nat) :
    PublicContract (compileCircuit c) i t (execute (compileCircuit c) i t) :=
  execute_contract _ _ _

theorem compile_lane_count (c : Config) : (compileCircuit c).lanes.length = c.lanes.length := by
  simp [compileCircuit]

theorem compile_input_widths (c : Config) :
    (compileCircuit c).aWidths = c.aFields.map Field.width ∧
    (compileCircuit c).bWidths = c.bFields.map Field.width := ⟨rfl, rfl⟩

theorem compile_lane_routing (c : Config) (lane : Lane) (h : lane ∈ c.lanes) :
    (⟨lane.aSource, lane.bSource, laneArithmetic c lane⟩ : LaneNode) ∈
      (compileCircuit c).lanes := by
  exact List.mem_map.mpr ⟨lane, h, rfl⟩

theorem compiled_controls (c : Config) :
    (compileCircuit c).latency = c.latency ∧
    (compileCircuit c).pipeline = c.pipeline ∧
    (compileCircuit c).pipelineEnabled = c.pipelineEnabled ∧
    (compileCircuit c).misc = c.misc ∧ (compileCircuit c).async = c.async :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem input_port_count (c : Circuit) :
    (inputPorts c).length = 2 + (if c.misc then 1 else 0) + (if c.async then 1 else 0) := by
  cases hm : c.misc <;> cases ha : c.async <;> simp [inputPorts, hm, ha]

theorem output_port_count (c : Circuit) :
    (outputPorts c).length = 1 + (if c.misc then 1 else 0) + (if c.async then 1 else 0) := by
  cases hm : c.misc <;> cases ha : c.async <;> simp [outputPorts, hm, ha]

theorem addsub_free_runs (c : Circuit) (i : Nat) (lane : LaneNode) :
    ⟨.en, 1, .addsub i, 3⟩ ∉ laneWires c i lane := by
  cases h : c.floatingPoint <;> simp [laneWires, h]

theorem fixed_lane_wiring (c : Circuit) (i : Nat) (lane : LaneNode)
    (hf : c.floatingPoint = false) :
    ⟨.aExpand, lane.aSource + 1, .addsub i, 1⟩ ∈ laneWires c i lane ∧
    ⟨.bExpand, lane.bSource + 1, .addsub i, 2⟩ ∈ laneWires c i lane := by
  simp [laneWires, hf]

theorem floating_lane_wiring (c : Circuit) (i : Nat) (lane : LaneNode)
    (hf : c.floatingPoint = true) :
    ⟨.reintA i, 1, .addsub i, 1⟩ ∈ laneWires c i lane ∧
    ⟨.reintB i, 1, .addsub i, 2⟩ ∈ laneWires c i lane ∧
    ⟨.reintOut i, 1, .bussify, i + 1⟩ ∈ laneWires c i lane := by
  simp [laneWires, hf]

def arithmeticState (c : Circuit) (i : Inputs) (t : Nat) :
    History.Registers (Option Nat) c.latency :=
  History.state c.latency (some 0) (fun _ => true)
    (fun s => evalBus c (History.clock c.pipeline (some 0, some 0) (heldInput c i) s)) t

theorem arithmetic_state_contract (c : Circuit) (i : Inputs) (t : Nat) (stage : Fin c.latency) :
    arithmeticState c i t stage =
      ((History.eventTimes (fun _ => true) t).map fun s =>
        evalBus c (History.clockSpec c.pipeline (some 0, some 0) (heldInput c i) s)).getD
        stage.val (some 0) := by
  rw [arithmeticState, History.state_history]
  simp only [History.clock_correct]

theorem arithmetic_initial_state (c : Circuit) (i : Inputs) (stage : Fin c.latency) :
    arithmeticState c i 0 stage = some 0 := rfl

/-- Hold and delay the ghost indices exactly like the operand words. -/
def dataOrigin (c : Circuit) (i : Inputs) : History.Stream (Option Nat) :=
  History.run c.pipeline c.latency none (fun _ => true)
    (History.hold none (circuitEnable c i) some)

theorem data_origin_contract (c : Circuit) (i : Inputs) (t : Nat) :
    dataOrigin c i t = if c.latency + 2*c.pipeline ≤ t then
      (History.eventTimes (circuitEnable c i) (t - (c.latency + 2*c.pipeline) + 1))[0]?
    else none := by
  rw [dataOrigin, History.run_always_enabled, Nat.add_comm, History.clockSpec]
  split
  · rw [History.hold_correct, History.holdSpec, History.getD_map_some]
  · rfl

theorem no_runtime_operation_selector (c : Circuit) (i j : Inputs)
    (ha : i.a = j.a) (hb : i.b = j.b) (hm : i.misc = j.misc) (he : i.enable = j.enable) :
    execute c i = execute c j := by
  cases i; cases j; cases ha; cases hb; cases hm; cases he; rfl


/-! The cleaned drawing. Port numbers in both levels are one-based. Vectors
are resolved mask values, before external num2str rendering. The source
creates two unused input casts per fixed lane and removes them in clean_blocks. -/
inductive Setting where
  | literal (s : String)
  | number (n : Int)
  | vector (v : List Int)
  deriving DecidableEq, Repr

abbrev Settings := List (String × Setting)

structure Block where
  name : String
  source : String
  settings : Settings
  deriving DecidableEq, Repr

structure Connection where
  src : String
  srcPort : Nat
  dst : String
  dstPort : Nat
  deriving DecidableEq, Repr

structure Drawing where
  blocks : List Block
  wires : List Connection
  deriving DecidableEq, Repr

def joinDrawing (x y : Drawing) : Drawing :=
  ⟨x.blocks ++ y.blocks, x.wires ++ y.wires⟩

def castBlock (name kind : String) (bp : Int) : Block :=
  ⟨name, "xbsIndex_r4/Reinterpret",
    [("force_arith_type", .literal "on"), ("arith_type", .literal kind),
     ("force_bin_pt", .literal "on"), ("bin_pt", .number bp)]⟩

def portBlock (name : String) (input : Bool) (port : Nat) : Block :=
  ⟨name, if input then "built-in/inport" else "built-in/outport", [("Port", .number port)]⟩

def registers (prev : String) (index : Nat) : Nat → Drawing
  | 0 => ⟨[], [⟨prev, 1, "q", 1⟩]⟩
  | n+1 =>
    let name := "Register" ++ toString index
    joinDrawing ⟨[⟨name, "xbsIndex_r4/Register",
      [("en", .literal "off"), ("init", .number 0), ("rst", .literal "off")]⟩],
      [⟨prev,1,name,1⟩]⟩ (registers name (index+1) n)

def pipelineDrawing (n : Nat) : Drawing :=
  joinDrawing ⟨[portBlock "d" true 1, portBlock "q" false 1], []⟩ (registers "d" 0 n)

def createInputs (many : Bool) (port : Nat) : Nat → Drawing
  | 0 => ⟨[], []⟩
  | n+1 =>
    let src := "in" ++ toString port
    let cast := "reinterpret" ++ toString port
    joinDrawing ⟨[portBlock src true port, castBlock cast "Unsigned" 0],
      [⟨src,1,cast,1⟩, if many then ⟨cast,1,"concatenate",port⟩ else ⟨cast,1,"bus_out",1⟩]⟩
      (createInputs many (port+1) n)

def createDrawing (count : Nat) : Drawing :=
  joinDrawing ⟨[portBlock "bus_out" false 1] ++
    (if count > 1 then [⟨"concatenate", "xbsIndex_r4/Concat",
      [("num_inputs", .number count)]⟩] else []),
    if count > 1 then [⟨"concatenate",1,"bus_out",1⟩] else []⟩
    (createInputs (decide (count > 1)) 1 count)

def expandOutputs (count port offset : Nat) : List Field → Drawing
  | [] => ⟨[], []⟩
  | f :: fs =>
    let k := fs.length + 1
    let slice := "slice" ++ toString k
    let cast := "reinterpret" ++ toString k
    let dst := (if k = count then "msb_" else "") ++ (if k = 1 then "lsb_" else "") ++
      "out" ++ toString k
    let boolean := f.arithmeticType == 2
    let step : Drawing := ⟨[⟨slice, "xbsIndex_r4/Slice",
      [("boolean_output", .literal (if boolean then "on" else "off")), ("nbits", .number f.width),
       ("mode", .literal "Upper Bit Location + Width"), ("base1", .literal "MSB of Input"),
       ("bit1", .number (-(offset : Int)))]⟩] ++
      (if boolean then [] else [castBlock cast
        (if f.arithmeticType = 1 then "Signed  (2's comp)" else "Unsigned") f.binaryPoint]) ++
      [portBlock dst false port],
      [⟨"bus_in",1,slice,1⟩] ++
        (if boolean then [⟨slice,1,dst,1⟩] else [⟨slice,1,cast,1⟩, ⟨cast,1,dst,1⟩])⟩
    if f.arithmeticType = 9 then expandOutputs count port (offset+f.width) fs
    else joinDrawing step (expandOutputs count (port+1) (offset+f.width) fs)

def expandDrawing (fs : List Field) : Drawing :=
  joinDrawing ⟨[portBlock "bus_in" true 1], []⟩ (expandOutputs fs.length 1 0 fs)

def expansion (name : String) (fs : List Field) : Block :=
  ⟨name, "casper_library_flow_control/bus_expand",
    [("mode", .literal "divisions of arbitrary size"),
     ("outputWidth", .vector (fs.map fun f => f.width)),
     ("outputBinaryPt", .vector (fs.map Field.binaryPoint)),
     ("outputArithmeticType", .vector (fs.map Field.arithmeticType)),
     ("show_format", .literal "on"), ("outputToWorkspace", .literal "off"),
     ("variablePrefix", .literal ""), ("outputToModelAsWell", .literal "on")]⟩

def addSettings (c : Config) (l : Lane) : Settings :=
  [("mode", .literal (if l.subtract then "Subtraction" else "Addition")),
   ("latency", .number c.latency), ("en", .literal "off"),
   ("precision", .literal (if c.floatingPoint then "Full" else "User defined")),
   ("n_bits", .number l.out.width), ("bin_pt", .number l.out.binaryPoint),
   ("arith_type", .literal (if l.out.arithmeticType = 1 then "Signed" else "Unsigned")),
   ("quantization", .literal (if l.nearestAway then "Round  (unbiased: +/- Inf)" else "Truncate")),
   ("overflow", .literal (if l.overflowMode = 0 then "Wrap" else
     if l.overflowMode = 1 then "Saturate" else "Flag as error")),
   ("pipelined", .literal "on"),
   ("use_behavioral_HDL", .literal (if c.implementation = "behavioral HDL" then "on" else "off")),
   ("hw_selection", .literal (if c.implementation = "DSP48 core" then "DSP48" else "Fabric"))]

def blockFor (c : Config) (node : Node) : Block :=
  let name := nodeName node
  match node with
  | .a => portBlock name true 1
  | .b => portBlock name true 2
  | .misci => portBlock name true 3
  | .en => portBlock name true (if c.misc then 4 else 3)
  | .dout => portBlock name false 1
  | .misco => portBlock name false 2
  | .dvalid => portBlock name false (if c.misc then 3 else 2)
  | .sampleA | .sampleB =>
    ⟨name, "xbsIndex_r4/Mux", [("inputs", .number 2), ("latency", .number 0)]⟩
  | .holdA | .holdB =>
    ⟨name, "xbsIndex_r4/Register", [("en", .literal "on"), ("rst", .literal "off")]⟩
  | .pipeA | .pipeB | .pipeOut => ⟨name, "casper_library_delays/pipeline",
    [("ShowName", .literal "off"), ("csp_latency", .number c.pipeline)]⟩
  | .aExpand => expansion name c.aFields
  | .bExpand => expansion name c.bFields
  | .reintA _ | .reintB _ => castBlock name "Floating-point" c.fractionWidth
  | .reintOut _ => castBlock name "Unsigned" 0
  | .dmisc | .den => ⟨name, "xbsIndex_r4/Delay", [("latency", .number (c.latency + 2*c.pipeline))]⟩
  | .bussify => ⟨name, "casper_library_flow_control/bus_create", [("inputNum", .number c.lanes.length)]⟩
  | .addsub i => ⟨name, "xbsIndex_r4/AddSub", (c.lanes[i]?.map (addSettings c)).getD []⟩

def children (c : Config) : List (Node × Drawing) :=
  (if c.pipelineEnabled then [(.pipeA, pipelineDrawing c.pipeline), (.pipeB, pipelineDrawing c.pipeline)]
    else []) ++ [(.aExpand, expandDrawing c.aFields), (.bExpand, expandDrawing c.bFields),
      (.bussify, createDrawing c.lanes.length)] ++
    (if c.pipelineEnabled then [(.pipeOut, pipelineDrawing c.pipeline)] else [])

def render (c : Config) : Drawing × List (Node × Drawing) :=
  let net := compileCircuit c
  (⟨(circuitNodes net).map (blockFor c), (circuitWires net).map fun w =>
    ⟨nodeName w.source, w.sourcePort, nodeName w.destination, w.destinationPort⟩⟩, children c)

theorem rendered_addsub (c : Config) (i : Nat) (l : Lane) (h : c.lanes[i]? = some l) :
    blockFor c (.addsub i) =
      ⟨"addsub" ++ toString (i+1), "xbsIndex_r4/AddSub", addSettings c l⟩ := by
  simp [blockFor, nodeName, h]

theorem discard_advances_offset (count port offset w : Nat) (bp : Int) (fs : List Field) :
    expandOutputs count port offset (⟨w,bp,9⟩ :: fs) =
      expandOutputs count port (offset+w) fs := by rw [expandOutputs]; rfl

theorem pipeline_chain_count (src : String) (i n : Nat) :
    (registers src i n).blocks.length = n ∧ (registers src i n).wires.length = n+1 := by
  induction n generalizing src i with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    simp [registers, joinDrawing, (ih _ _).1, (ih _ _).2, Nat.add_comm]

/-! Exact production equations for the resolved model. -/
theorem fixedFormat_exact (f : Field) :
    fixedFormat f = (
      ⟨f.width, f.arithmeticType == 1, f.binaryPoint⟩) := rfl

theorem laneArithmetic_exact (c : Config) (lane : Lane) :
    laneArithmetic c lane = (
      if c.floatingPoint then
        .floating ⟨lane.a.width - c.fractionWidth, c.fractionWidth⟩ lane.subtract
      else .fixed ⟨fixedFormat lane.a, fixedFormat lane.b, fixedFormat lane.out,
        lane.subtract, if lane.nearestAway then .nearestAway else .truncate,
        if lane.overflowMode = 0 then .wrap else if lane.overflowMode = 1 then .saturate else .flag⟩) := rfl

theorem compileCircuit_exact (c : Config) :
    compileCircuit c = (
      ⟨c.aFields.map Field.width, c.bFields.map Field.width,
        c.lanes.map (fun lane => ⟨lane.aSource, lane.bSource, laneArithmetic c lane⟩),
        c.latency, c.pipeline, c.pipelineEnabled, c.misc, c.async,
        c.floatingPoint, c.implementation⟩) := rfl

theorem nodeName_exact (subject : Node) :
    nodeName subject = (
      match subject with
      | .sampleA => "a_sample" | .sampleB => "b_sample"
      | .holdA => "a_hold" | .holdB => "b_hold"
      | .a => "a" | .b => "b" | .misci => "misci" | .en => "en"
      | .pipeA => "pipe_a_in" | .pipeB => "pipe_b_in"
      | .aExpand => "a_debus" | .bExpand => "b_debus"
      | .addsub i => "addsub" ++ toString (i + 1)
      | .reintA i => "reintp_a" ++ toString (i + 1)
      | .reintB i => "reintp_b" ++ toString (i + 1)
      | .reintOut i => "reintp_out" ++ toString (i + 1)
      | .dmisc => "dmisc" | .den => "den" | .bussify => "op_bussify"
      | .pipeOut => "pipeline_out" | .dout => "dout" | .misco => "misco" | .dvalid => "dvalid") := by cases subject <;> rfl

theorem inputPorts_exact (c : Circuit) :
    inputPorts c = (
      [(.a, 1), (.b, 2)] ++ (if c.misc then [(.misci, 3)] else []) ++
        (if c.async then [(.en, if c.misc then 4 else 3)] else [])) := rfl

theorem outputPorts_exact (c : Circuit) :
    outputPorts c = (
      [(.dout, 1)] ++ (if c.misc then [(.misco, 2)] else []) ++
        (if c.async then [(.dvalid, if c.misc then 3 else 2)] else [])) := rfl

theorem laneNodes_exact (c : Circuit) (i : Nat) :
    laneNodes c i = (
      [.addsub i] ++ if c.floatingPoint then [.reintA i, .reintB i, .reintOut i] else []) := rfl

theorem circuitNodes_exact (c : Circuit) :
    circuitNodes c = (
      (inputPorts c).map Prod.fst ++
      (if c.async then [.sampleA, .holdA, .sampleB, .holdB] else []) ++
      (if c.pipelineEnabled then [.pipeA, .pipeB] else []) ++ [.aExpand, .bExpand] ++
      (List.range c.lanes.length).flatMap (laneNodes c) ++
      (if c.misc then [.dmisc] else []) ++ (if c.async then [.den] else []) ++
      [.bussify] ++ (if c.pipelineEnabled then [.pipeOut] else []) ++ (outputPorts c).map Prod.fst) := rfl

theorem laneWires_exact (c : Circuit) (i : Nat) (lane : LaneNode) :
    laneWires c i lane = (
      (if c.floatingPoint then
        [⟨.aExpand, lane.aSource + 1, .reintA i, 1⟩,
         ⟨.bExpand, lane.bSource + 1, .reintB i, 1⟩,
         ⟨.reintA i, 1, .addsub i, 1⟩, ⟨.reintB i, 1, .addsub i, 2⟩,
         ⟨.addsub i, 1, .reintOut i, 1⟩, ⟨.reintOut i, 1, .bussify, i + 1⟩]
       else
        [⟨.aExpand, lane.aSource + 1, .addsub i, 1⟩,
         ⟨.bExpand, lane.bSource + 1, .addsub i, 2⟩,
         ⟨.addsub i, 1, .bussify, i + 1⟩])) := rfl

theorem holdWires_exact (input reg mux : Node) :
    holdWires input reg mux = (
      [⟨input, 1, reg, 1⟩, ⟨.en, 1, reg, 2⟩, ⟨.en, 1, mux, 1⟩,
       ⟨reg, 1, mux, 2⟩, ⟨input, 1, mux, 3⟩]) := rfl

theorem circuitWires_exact (c : Circuit) :
    circuitWires c = (
      let srcA := if c.async then Node.sampleA else Node.a
      let srcB := if c.async then Node.sampleB else Node.b
      (if c.async then holdWires .a .holdA .sampleA ++ holdWires .b .holdB .sampleB else []) ++
      (if c.pipelineEnabled then
        [⟨srcA, 1, .pipeA, 1⟩, ⟨.pipeA, 1, .aExpand, 1⟩,
         ⟨srcB, 1, .pipeB, 1⟩, ⟨.pipeB, 1, .bExpand, 1⟩]
       else [⟨srcA, 1, .aExpand, 1⟩, ⟨srcB, 1, .bExpand, 1⟩]) ++
      ((List.range c.lanes.length).flatMap fun i =>
        match c.lanes[i]? with | some lane => laneWires c i lane | none => []) ++
      (if c.misc then [⟨.misci, 1, .dmisc, 1⟩, ⟨.dmisc, 1, .misco, 1⟩] else []) ++
      (if c.async then [⟨.en, 1, .den, 1⟩, ⟨.den, 1, .dvalid, 1⟩] else []) ++
      (if c.pipelineEnabled then [⟨.bussify, 1, .pipeOut, 1⟩, ⟨.pipeOut, 1, .dout, 1⟩]
       else [⟨.bussify, 1, .dout, 1⟩])) := rfl

theorem circuitEnable_exact (c : Circuit) (i : Inputs) :
    circuitEnable c i = (
      if c.async then i.enable else fun _ => true) := rfl

theorem totalDelay_exact (c : Circuit) :
    totalDelay c = (
      c.latency + 2 * c.pipeline) := rfl

theorem heldInput_exact (c : Circuit) (i : Inputs) :
    heldInput c i = (
      History.hold (some 0, some 0) (circuitEnable c i) (circuitInput i)) := rfl

theorem execute_exact (c : Circuit) (i : Inputs) (t : Nat) :
    execute c i t = (
      ⟨History.compose c.pipeline c.latency (some 0, some 0) (some 0)
         (evalBus c) (fun _ => true) (heldInput c i) t,
       if c.misc then History.misc (totalDelay c) (some 0) i.misc t else none,
       if c.async then some (History.dvalid (totalDelay c) i.enable t) else none⟩) := rfl

theorem dataOrigin_exact (c : Circuit) (i : Inputs) :
    dataOrigin c i = (
      History.run c.pipeline c.latency none (fun _ => true)
        (History.hold none (circuitEnable c i) some)) := rfl

theorem joinDrawing_exact (x y : Drawing) :
    joinDrawing x y = (
      ⟨x.blocks ++ y.blocks, x.wires ++ y.wires⟩) := rfl

theorem castBlock_exact (name kind : String) (bp : Int) :
    castBlock name kind bp = (
      ⟨name, "xbsIndex_r4/Reinterpret",
        [("force_arith_type", .literal "on"), ("arith_type", .literal kind),
         ("force_bin_pt", .literal "on"), ("bin_pt", .number bp)]⟩) := rfl

theorem portBlock_exact (name : String) (input : Bool) (port : Nat) :
    portBlock name input port = (
      ⟨name, if input then "built-in/inport" else "built-in/outport", [("Port", .number port)]⟩) := rfl

theorem pipelineDrawing_exact (n : Nat) :
    pipelineDrawing n = (
      joinDrawing ⟨[portBlock "d" true 1, portBlock "q" false 1], []⟩ (registers "d" 0 n)) := rfl

theorem createDrawing_exact (count : Nat) :
    createDrawing count = (
      joinDrawing ⟨[portBlock "bus_out" false 1] ++
        (if count > 1 then [⟨"concatenate", "xbsIndex_r4/Concat",
          [("num_inputs", .number count)]⟩] else []),
        if count > 1 then [⟨"concatenate",1,"bus_out",1⟩] else []⟩
        (createInputs (decide (count > 1)) 1 count)) := rfl

theorem expandDrawing_exact (fs : List Field) :
    expandDrawing fs = (
      joinDrawing ⟨[portBlock "bus_in" true 1], []⟩ (expandOutputs fs.length 1 0 fs)) := rfl

theorem expansion_exact (name : String) (fs : List Field) :
    expansion name fs = (
      ⟨name, "casper_library_flow_control/bus_expand",
        [("mode", .literal "divisions of arbitrary size"),
         ("outputWidth", .vector (fs.map fun f => f.width)),
         ("outputBinaryPt", .vector (fs.map Field.binaryPoint)),
         ("outputArithmeticType", .vector (fs.map Field.arithmeticType)),
         ("show_format", .literal "on"), ("outputToWorkspace", .literal "off"),
         ("variablePrefix", .literal ""), ("outputToModelAsWell", .literal "on")]⟩) := rfl

theorem addSettings_exact (c : Config) (l : Lane) :
    addSettings c l = (
      [("mode", .literal (if l.subtract then "Subtraction" else "Addition")),
       ("latency", .number c.latency), ("en", .literal "off"),
       ("precision", .literal (if c.floatingPoint then "Full" else "User defined")),
       ("n_bits", .number l.out.width), ("bin_pt", .number l.out.binaryPoint),
       ("arith_type", .literal (if l.out.arithmeticType = 1 then "Signed" else "Unsigned")),
       ("quantization", .literal (if l.nearestAway then "Round  (unbiased: +/- Inf)" else "Truncate")),
       ("overflow", .literal (if l.overflowMode = 0 then "Wrap" else
         if l.overflowMode = 1 then "Saturate" else "Flag as error")),
       ("pipelined", .literal "on"),
       ("use_behavioral_HDL", .literal (if c.implementation = "behavioral HDL" then "on" else "off")),
       ("hw_selection", .literal (if c.implementation = "DSP48 core" then "DSP48" else "Fabric"))]) := rfl

theorem blockFor_exact (c : Config) (node : Node) :
    blockFor c node = (
      let name := nodeName node
      match node with
      | .a => portBlock name true 1
      | .b => portBlock name true 2
      | .misci => portBlock name true 3
      | .en => portBlock name true (if c.misc then 4 else 3)
      | .dout => portBlock name false 1
      | .misco => portBlock name false 2
      | .dvalid => portBlock name false (if c.misc then 3 else 2)
      | .sampleA | .sampleB =>
        ⟨name, "xbsIndex_r4/Mux", [("inputs", .number 2), ("latency", .number 0)]⟩
      | .holdA | .holdB =>
        ⟨name, "xbsIndex_r4/Register", [("en", .literal "on"), ("rst", .literal "off")]⟩
      | .pipeA | .pipeB | .pipeOut => ⟨name, "casper_library_delays/pipeline",
        [("ShowName", .literal "off"), ("csp_latency", .number c.pipeline)]⟩
      | .aExpand => expansion name c.aFields
      | .bExpand => expansion name c.bFields
      | .reintA _ | .reintB _ => castBlock name "Floating-point" c.fractionWidth
      | .reintOut _ => castBlock name "Unsigned" 0
      | .dmisc | .den => ⟨name, "xbsIndex_r4/Delay", [("latency", .number (c.latency + 2*c.pipeline))]⟩
      | .bussify => ⟨name, "casper_library_flow_control/bus_create", [("inputNum", .number c.lanes.length)]⟩
      | .addsub i => ⟨name, "xbsIndex_r4/AddSub", (c.lanes[i]?.map (addSettings c)).getD []⟩) := rfl

theorem children_exact (c : Config) :
    children c = (
      (if c.pipelineEnabled then [(.pipeA, pipelineDrawing c.pipeline), (.pipeB, pipelineDrawing c.pipeline)]
        else []) ++ [(.aExpand, expandDrawing c.aFields), (.bExpand, expandDrawing c.bFields),
          (.bussify, createDrawing c.lanes.length)] ++
        (if c.pipelineEnabled then [(.pipeOut, pipelineDrawing c.pipeline)] else [])) := rfl

theorem render_exact (c : Config) :
    render c = (
      let net := compileCircuit c
      (⟨(circuitNodes net).map (blockFor c), (circuitWires net).map fun w =>
        ⟨nodeName w.source, w.sourcePort, nodeName w.destination, w.destinationPort⟩⟩, children c)) := rfl

theorem registers_base (prev : String) (index : Nat)  :
    registers prev index 0 = (
      ⟨[], [⟨prev, 1, "q", 1⟩]⟩) := by rw [registers]

theorem registers_step (prev : String) (index : Nat) (n : Nat) :
    registers prev index (n+1) = (
      let name := "Register" ++ toString index
      joinDrawing ⟨[⟨name, "xbsIndex_r4/Register",
        [("en", .literal "off"), ("init", .number 0), ("rst", .literal "off")]⟩],
        [⟨prev,1,name,1⟩]⟩ (registers name (index+1) n)) := by rw [registers]

theorem createInputs_base (many : Bool) (port : Nat)  :
    createInputs many port 0 = (
      ⟨[], []⟩) := by rw [createInputs]

theorem createInputs_step (many : Bool) (port : Nat) (n : Nat) :
    createInputs many port (n+1) = (
      let src := "in" ++ toString port
      let cast := "reinterpret" ++ toString port
      joinDrawing ⟨[portBlock src true port, castBlock cast "Unsigned" 0],
        [⟨src,1,cast,1⟩, if many then ⟨cast,1,"concatenate",port⟩ else ⟨cast,1,"bus_out",1⟩]⟩
        (createInputs many (port+1) n)) := by rw [createInputs]

theorem expandOutputs_base (count port offset : Nat)  :
    expandOutputs count port offset [] = (
      ⟨[], []⟩) := by rw [expandOutputs]

theorem expandOutputs_step (count port offset : Nat) (f : Field) (fs : List Field) :
    expandOutputs count port offset (f :: fs) = (
      let k := fs.length + 1
      let slice := "slice" ++ toString k
      let cast := "reinterpret" ++ toString k
      let dst := (if k = count then "msb_" else "") ++ (if k = 1 then "lsb_" else "") ++
        "out" ++ toString k
      let boolean := f.arithmeticType == 2
      let step : Drawing := ⟨[⟨slice, "xbsIndex_r4/Slice",
        [("boolean_output", .literal (if boolean then "on" else "off")), ("nbits", .number f.width),
         ("mode", .literal "Upper Bit Location + Width"), ("base1", .literal "MSB of Input"),
         ("bit1", .number (-(offset : Int)))]⟩] ++
        (if boolean then [] else [castBlock cast
          (if f.arithmeticType = 1 then "Signed  (2's comp)" else "Unsigned") f.binaryPoint]) ++
        [portBlock dst false port],
        [⟨"bus_in",1,slice,1⟩] ++
          (if boolean then [⟨slice,1,dst,1⟩] else [⟨slice,1,cast,1⟩, ⟨cast,1,dst,1⟩])⟩
      if f.arithmeticType = 9 then expandOutputs count port (offset+f.width) fs
      else joinDrawing step (expandOutputs count (port+1) (offset+f.width) fs)) := by rw [expandOutputs]

end Casper.BusAddsubFamily
