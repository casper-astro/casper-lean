import CasperLean.Core.Ports
import CasperLean.Blocks.PfbCoeffGenRuntime

/-!
# Executable lowering of the represented source graph

The compiler below consumes the generated node list, complete ordered wire list,
and primitive parameters. It checks the supported canonical wiring and reads the
counter width, pipeline lengths, controls, and actual ROM expression vectors.
Its resulting plan drives the register/counter/ROM interpreter. Thus changing a
wire or a primitive setting cannot silently leave the graph execution theorem
unchanged. Equality with MATLAB or vendor execution is a separate boundary.

The compiler supports this block family's canonical graph layout, including all
its parameter values. It is not an interpreter for arbitrary reordered graphs.
-/

namespace Casper.PfbCoeffGen.Bridge

open _root_.Casper.PfbCoeffGen.Runtime

structure Graph where
  nodes : List SourceNode
  wires : List SourceWire
  parameters : SourceNode → Option PrimitiveParameters
  blocks : List Child

def graphFor (c : Config) (p : Period) : Graph :=
  ⟨sourceNodes c, sourceWires c, primitiveParameters c p, children c⟩

def sourceGraph (c : Config) : Graph := graphFor c .checkbox

def expectedNodes (taps : Nat) : List SourceNode :=
  [.din, .sync, .dout, .syncOut, .coeff, .syncDelay, .counter, .dataDelay] ++
    (if taps > 1 then [.concat, .register] else [.register]) ++
    (List.range taps).flatMap (fun tap =>
      [.fanDelay tap, .rom tap, .reinterpret tap])

def expectedWires (taps : Nat) : List SourceWire :=
  [((.din, 1), (.dataDelay, 1)),
   ((.dataDelay, 1), (.dout, 1)),
   ((.sync, 1), (.counter, 1)),
   ((.sync, 1), (.syncDelay, 1)),
   ((.syncDelay, 1), (.syncOut, 1))] ++
    (if taps > 1 then [((.concat,1),(.register,1))] else []) ++
    [((.register, 1), (.coeff, 1))] ++
    (List.range taps).flatMap (fun tap =>
      [((.counter, 1), (.fanDelay tap, 1)),
       ((.fanDelay tap, 1), (.rom tap, 1)),
       ((.rom tap, 1), (.reinterpret tap, 1)),
       ((.reinterpret tap, 1), if taps = 1 then (.register,1) else (.concat, tap + 1))])

theorem dynamic_nodes_flatMap (taps : Nat) :
    dynamicSourceNodes taps = (List.range taps).flatMap (fun tap =>
      [SourceNode.fanDelay tap, .rom tap, .reinterpret tap]) := by
  induction taps with
  | zero => rfl
  | succ taps ih =>
    simp [dynamicSourceNodes, List.range_succ, List.flatMap_append, ih]

theorem dynamic_wires_flatMap (total taps : Nat) :
    dynamicSourceWires total taps = (List.range taps).flatMap (fun tap =>
      [((SourceNode.counter, 1), (SourceNode.fanDelay tap, 1)),
       ((.fanDelay tap, 1), (.rom tap, 1)),
       ((.rom tap, 1), (.reinterpret tap, 1)),
       ((.reinterpret tap, 1), if total = 1 then (.register,1) else (.concat, tap + 1))]) := by
  induction taps with
  | zero => rfl
  | succ taps ih =>
    simp [dynamicSourceWires, List.range_succ, List.flatMap_append, ih]

theorem source_nodes_match (c : Config) : sourceNodes c = expectedNodes c.taps := by
  by_cases h : c.taps > 1 <;>
    simp [sourceNodes, staticSourceNodes, expectedNodes, dynamic_nodes_flatMap, h]

theorem source_wires_match (c : Config) : sourceWires c = expectedWires c.taps := by
  simp [sourceWires, staticSourceWires, expectedWires, dynamic_wires_flatMap]

theorem single_tap_route (c : Config) (h : c.taps = 1) :
    .concat ∉ (sourceGraph c).nodes ∧
    ((SourceNode.reinterpret 0,1), (SourceNode.register,1)) ∈ (sourceGraph c).wires := by
  simp only [sourceGraph, graphFor, source_nodes_match, source_wires_match, h]
  decide

/-- Independent block inventory, in generator order, including the deferred
call arguments and the expression strings assigned to the delay masks. -/
def expectedChild (c : Config) : SourceNode → Child
  | .din => ⟨"din", "built-in/inport", (235,28,265,42), none, none⟩
  | .sync => ⟨"sync", "built-in/inport", (15,93,45,107), none, none⟩
  | .dout => ⟨"dout", "built-in/outport", (360,28,390,42), none, none⟩
  | .syncOut => ⟨"sync_out", "built-in/outport", (130,28,160,42), none, none⟩
  | .coeff => ⟨"coeff", "built-in/outport", (500,343,530,357), none, none⟩
  | .syncDelay => ⟨"Delay", "xbsIndex_r4/Delay", (65,12,110,58),
      some "double(bram_latency)+1+double(fan_latency)", none⟩
  | .counter => ⟨"Counter", "xbsIndex_r4/Counter", (65,75,115,125), none, none⟩
  | .dataDelay => ⟨"Delay1", "xbsIndex_r4/Delay", (290,12,335,58),
      some "double(bram_latency)+1+double(fan_latency)", none⟩
  | .concat => ⟨"Concat", "xbsIndex_r4/Concat", (360,97,415,643), none, none⟩
  | .register => ⟨"Register", "xbsIndex_r4/Register", (435,325,480,375), none, none⟩
  | .fanDelay i => ⟨"fan_delay" ++ toString (i+1), "xbsIndex_r4/Delay",
      (150,i*65+74,180,i*65+126), some "double(fan_latency)", none⟩
  | .rom i => ⟨"ROM" ++ toString (i+1), "xbsIndex_r4/ROM",
      (200,i*65+74,250,i*65+126), some "double(bram_latency)",
      some ⟨c.pfbSize, c.taps, c.window, c.nInputs, c.lane, c.fwidthNumerator,
        c.fwidthDenominator, i+1, if c.debug then "true" else "false"⟩⟩
  | .reinterpret i => ⟨"Reinterpret" ++ toString (i+1), "xbsIndex_r4/Reinterpret",
      (270,i*65+84,310,i*65+116), none, none⟩

theorem child_matches (c : Config) (node : SourceNode) :
    child c node = expectedChild c node := by
  cases node <;> simp [child, expectedChild, Nat.mul_comm]

def expectedParameters (c : Config) (mode : Period) : SourceNode → Option PrimitiveParameters
  | .din => some (.port true 1)
  | .sync => some (.port true 2)
  | .dout => some (.port false 1)
  | .syncOut => some (.port false 2)
  | .coeff => some (.port false 3)
  | .syncDelay | .dataDelay => some (.delay (c.fan+c.bram+1) false false)
  | .counter => some (.freeRunningCounter (c.pfbSize-c.nInputs) 0 1 true false
      .unsigned "Up" false 0 (if mode = .checkbox then "on" else "Explicit") "1")
  | .concat => if c.taps > 1 then some (.concat c.taps) else none
  | .register => some (.register 0 false false)
  | .fanDelay _ => some (.delay c.fan false false)
  | .rom tap => some (.rom (2^(c.pfbSize-c.nInputs)) c.width (if c.debug then 0 else c.width-1)
      c.bram 0 (if c.debug then .unsigned else .signedTwosComplement) c.distributed false false
      ((List.range c.depth).map (coefficientExpr c tap)) "on")
  | .reinterpret _ => some (.reinterpret .unsigned 0 "on" "on")

theorem parameters_match (c : Config) (mode : Period) (n : SourceNode) :
    primitiveParameters c mode n = expectedParameters c mode n := by
  cases n <;> try rfl
  · cases mode <;> rfl
  · exact (source_tap_pipeline c mode _).2.1

def conforms (c : Config) (mode : Period) (g : Graph) : Prop :=
  g.nodes = expectedNodes c.taps ∧ g.wires = expectedWires c.taps ∧
  g.blocks = (expectedNodes c.taps).map (expectedChild c) ∧
  ∀ n ∈ .concat :: expectedNodes c.taps, g.parameters n = expectedParameters c mode n

instance (c : Config) (p : Period) (g : Graph) : Decidable (conforms c p g) := by
  unfold conforms
  infer_instance

theorem graph_exact (c : Config) (p : Period) : conforms c p (graphFor c p) := by
  refine ⟨source_nodes_match c, source_wires_match c, ?_, fun n _ => parameters_match c p n⟩
  simp only [graphFor, children_nodes, source_nodes_match, funext (child_matches c)]

structure TapPlan where
  sourceTap : Nat
  fanLatency : Nat
  romLatency : Nat
  initialVector : List CoeffExpr
  deriving DecidableEq, Repr

structure Plan where
  counterWidth : Nat
  dataLatency : Nat
  syncLatency : Nat
  taps : List TapPlan
  deriving DecidableEq, Repr

/-- Reinterpret is admitted only when it preserves every ROM bit and changes
the interpretation to unsigned integer. Unsupported enable/reset settings,
initial values, widths, metadata or ROM depth fail during elaboration. -/
def compileTap (c : Config) (g : Graph) (tap : Nat) : Option TapPlan :=
  match g.parameters (.fanDelay tap), g.parameters (.rom tap),
      g.parameters (.reinterpret tap) with
  | some (.delay fan false false),
      some (.rom depth width bp bram 0 arithmetic distributed false false vector "on"),
      some (.reinterpret .unsigned 0 "on" "on") =>
    if depth = c.depth ∧ width = c.width ∧ vector.length = depth ∧
        bp = sourceBinPoint c ∧ arithmetic = sourceArithmetic c ∧
        fan = c.fan ∧ bram = c.bram ∧ distributed = c.distributed ∧
        vector = (List.range c.depth).map (coefficientExpr c tap) then
      some ⟨tap, fan, bram, vector⟩
    else none
  | _, _, _ => none

def compileTaps (c : Config) (g : Graph) : List Nat → Option (List TapPlan)
  | [] => some []
  | tap :: taps => do
      let first ← compileTap c g tap
      let rest ← compileTaps c g taps
      pure (first :: rest)

/-- The checker includes every modeled parameter, also on ports, and checks
the absence of Concat in the bypass case. The lowering reads the delays and
ROM vectors from the checked graph. -/
def compileFor (c : Config) (p : Period) (g : Graph) : Option Plan :=
  if conforms c p g then
    match g.parameters .counter, g.parameters .dataDelay, g.parameters .syncDelay with
    | some (.freeRunningCounter bits 0 1 true false .unsigned "Up" false 0 _ "1"),
        some (.delay dataLatency false false), some (.delay syncLatency false false) => do
        let tapPlans ← compileTaps c g (List.range c.taps)
        pure ⟨bits, dataLatency, syncLatency, tapPlans⟩
    | _, _, _ => none
  else none

def compileGraph (c : Config) (g : Graph) : Option Plan := compileFor c .checkbox g

def canonicalTapPlan (c : Config) (tap : Nat) : TapPlan :=
  ⟨tap, c.fan, c.bram, helperCoefficients c tap⟩

def canonicalPlan (c : Config) : Plan :=
  ⟨c.pfbSize - c.nInputs, c.latency, c.latency,
    (List.range c.taps).map (canonicalTapPlan c)⟩

theorem compile_tap_for (c : Config) (p : Period) (tap : Nat) :
    compileTap c (graphFor c p) tap = some (canonicalTapPlan c tap) := by
  simp [compileTap, graphFor, primitiveParameters, canonicalTapPlan,
    helper_coefficients_independent_spec]

theorem compile_source_tap (c : Config) (tap : Nat) :
    compileTap c (sourceGraph c) tap = some (canonicalTapPlan c tap) :=
  compile_tap_for c .checkbox tap

theorem compile_taps_for (c : Config) (p : Period) (taps : List Nat) :
    compileTaps c (graphFor c p) taps = some (taps.map (canonicalTapPlan c)) := by
  induction taps with
  | nil => rfl
  | cons tap taps ih => simp [compileTaps, compile_tap_for, ih]

theorem compile_source_taps (c : Config) (taps : List Nat) :
    compileTaps c (sourceGraph c) taps = some (taps.map (canonicalTapPlan c)) :=
  compile_taps_for c .checkbox taps

theorem compile_for_period (c : Config) (p : Period) :
    compileFor c p (graphFor c p) = some (canonicalPlan c) := by
  rw [compileFor, ite_eq_left (graph_exact c p)]
  change (do
    let plans ← compileTaps c (graphFor c p) (List.range c.taps)
    pure (Plan.mk (c.pfbSize-c.nInputs) c.latency c.latency plans)) = _
  rw [compile_taps_for]
  rfl

theorem compile_source_graph (c : Config) :
    compileGraph c (sourceGraph c) = some (canonicalPlan c) :=
  compile_for_period c .checkbox

theorem reject_nonconforming (c : Config) (p : Period) (g : Graph)
    (h : ¬ conforms c p g) : compileFor c p g = none := by
  rw [compileFor, ite_eq_right h]

theorem reject_wrong_wires (c : Config) (g : Graph)
    (h : g.wires ≠ expectedWires c.taps) : compileGraph c g = none :=
  reject_nonconforming c .checkbox g (fun ok => h ok.2.1)

theorem reject_wrong_nodes (c : Config) (g : Graph)
    (h : g.nodes ≠ expectedNodes c.taps) : compileGraph c g = none :=
  reject_nonconforming c .checkbox g (fun ok => h ok.1)

theorem reject_wrong_children (c : Config) (p : Period) (g : Graph)
    (h : g.blocks ≠ (expectedNodes c.taps).map (expectedChild c)) : compileFor c p g = none :=
  reject_nonconforming c p g (fun ok => h ok.2.2.1)

theorem reject_wrong_parameter (c : Config) (p : Period) (g : Graph) (n : SourceNode)
    (hn : n ∈ .concat :: expectedNodes c.taps)
    (h : g.parameters n ≠ expectedParameters c p n) : compileFor c p g = none :=
  reject_nonconforming c p g (fun ok => h (ok.2.2.2 n hn))

theorem missing_wiring_rejected (c : Config) :
    compileGraph c { sourceGraph c with wires := [] } = none := by
  apply reject_wrong_wires
  simp [expectedWires]

theorem graph_counter (c : Config) (m : CounterMask) (d : Option CounterMask)
    (cache : Option Period) :
    let p := periodMode cache d (fun _ => m)
    let g := graphFor c p
    g.parameters .counter = some (.freeRunningCounter (c.pfbSize-c.nInputs)
      0 1 true false .unsigned "Up" false 0 (if p = .checkbox then "on" else "Explicit") "1") ∧
    compileFor c p g = some (canonicalPlan c) :=
  ⟨parameters_match c _ .counter, compile_for_period c _⟩

/-- An extracted ROM reads the extracted finite initialization vector. -/
def planROMRead (c : Config) (convert : CoeffExpr → BitVec c.width)
    (tap : TapPlan) (address : Nat) : BitVec c.width :=
  ((tap.initialVector.map convert)[address]?).getD 0

def planTapOutput (c : Config) (p : Plan)
    (convert : CoeffExpr → BitVec c.width) (sync : Nat → Bool)
    (tap : TapPlan) : Nat → BitVec c.width :=
  delay 0 tap.romLatency (fun t => planROMRead c convert tap
    (delay 0 tap.fanLatency (counter (2 ^ p.counterWidth) sync) t))

/-- Executes the elaborated plan, using its extracted delays, counter modulus,
tap ordering and initialization vectors, rather than rereading the Config. -/
def runPlan (c : Config) (p : Plan) (convert : CoeffExpr → BitVec c.width)
    (initial : α) (din : Nat → α) (sync : Nat → Bool) (t : Nat) : Output c α :=
  ⟨delay initial p.dataLatency din t,
   delay false p.syncLatency sync t,
   register 0 (fun tick => packed c
     (p.taps.map (fun tap => planTapOutput c p convert sync tap tick))) t⟩

theorem canonical_tap_execution (c : Config)
    (convert : CoeffExpr → BitVec c.width) (sync : Nat → Bool) (tap t : Nat) :
    planTapOutput c (canonicalPlan c) convert sync (canonicalTapPlan c tap) t =
      romOutput c (compiledROM c convert) sync tap t := by
  rfl

/-- Lowered-plan execution agrees with independently implemented finite-list
ROM compilation and primitive composition, for every clock and history. -/
theorem canonical_plan_execution (c : Config)
    (convert : CoeffExpr → BitVec c.width) (initial : α)
    (din : Nat → α) (sync : Nat → Bool) (t : Nat) :
    runPlan c (canonicalPlan c) convert initial din sync t =
      compiledRun c convert initial din sync t := by
  simp [runPlan, canonicalPlan, compiledRun, run, coefficientOutput,
    planTapOutput, canonicalTapPlan, planROMRead, compiledROM, romOutput,
    Config.depth, List.map_map, Function.comp_def]

def executeGraph (c : Config) (g : Graph)
    (convert : CoeffExpr → BitVec c.width) (initial : α)
    (din : Nat → α) (sync : Nat → Bool) (t : Nat) : Option (Output c α) :=
  (compileGraph c g).map (fun p => runPlan c p convert initial din sync t)

/-- Principal graph-to-contract result. It covers executable graph elaboration,
actual finite helper vectors, primitive composition, and the independent public
history specification. The external expression-to-word provider is explicit. -/
theorem execute_source_refines_publicSpec (c : Config)
    (convert : CoeffExpr → BitVec c.width) (initial : α)
    (din : Nat → α) (sync : Nat → Bool) (t : Nat) :
    executeGraph c (sourceGraph c) convert initial din sync t =
      some (publicSpec c (resolvedROM c convert) initial din sync t) := by
  rw [executeGraph, compile_source_graph]
  simp only [Option.map_some]
  rw [canonical_plan_execution, compiled_run_eq_publicSpec]

/-! ## Exact integer debug conversion through the compiled graph -/

/-- A converter is exact on representable debug integers when the source
expression `rational n 1`, for every `n < 2^W`, becomes the `W`-bit word whose
unsigned value is `n`. Out-of-range values and normal-mode floating
coefficients are not constrained by this predicate. -/
def ExactOnRepresentable (c : Config) (convert : CoeffExpr → BitVec c.width) : Prop :=
  ∀ n : Nat, n < 2 ^ c.width → (convert (.rational (n : Int) 1)).toNat = n

/-- Concrete exact integer debug converter: an integer `rational n 1` becomes
`n mod 2^W`; every other expression (absent in debug mode) becomes zero. -/
def debugConvert (c : Config) : CoeffExpr → BitVec c.width
  | .rational n d => if d = 1 then BitVec.ofNat c.width n.toNat else 0
  | _ => 0

theorem debugConvert_exact (c : Config) : ExactOnRepresentable c (debugConvert c) := by
  intro n hn
  simp [debugConvert, Nat.mod_eq_of_lt hn]

/-- Principal debug-mode graph theorem. For valid geometry with every helper
index in range (`T * N < 2^W`) and any converter exact on representable
integers, the actual compiled source graph delivers, at clock `t + L`, the
unsigned word `a*N + r*S + k + 1` for every tap `a`, where `r` is the
independently specified address of clock `t`. No ROM contents are supplied
separately from the graph. -/
theorem execute_source_debug_exact (c : Config) (hv : c.Valid)
    (hdebug : c.debug = true) (convert : CoeffExpr → BitVec c.width)
    (hexact : ExactOnRepresentable c convert)
    (hrange : c.taps * c.points < 2 ^ c.width)
    (initial : α) (din : Nat → α) (sync : Nat → Bool) (t : Nat) :
    (executeGraph c (sourceGraph c) convert initial din sync (t + c.latency)).map
        (fun o => (unpackWords c.width c.taps o.coeff.toNat).map BitVec.toNat) =
      some ((List.range c.taps).map (fun tap =>
        coeffIndex c tap (addressSpec c.depth sync t) + 1)) := by
  rw [executeGraph, compile_source_graph]
  simp only [Option.map_some, Option.some.injEq]
  rw [canonical_plan_execution, compiled_source_delivery, List.map_map]
  apply List.map_congr_left
  intro tap hmem
  have htap : tap < c.taps := List.mem_range.mp hmem
  have haddr := address_spec_in_range c sync t
  have hbound := coefficient_global_bound c hv tap _ htap haddr
  simp only [Function.comp_apply, debug_expression c hdebug]
  exact hexact _ (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hbound) hrange)

/-- The same theorem for the concrete integer converter `debugConvert`. -/
theorem execute_source_debugConvert (c : Config) (hv : c.Valid)
    (hdebug : c.debug = true) (hrange : c.taps * c.points < 2 ^ c.width)
    (initial : α) (din : Nat → α) (sync : Nat → Bool) (t : Nat) :
    (executeGraph c (sourceGraph c) (debugConvert c) initial din sync
        (t + c.latency)).map
        (fun o => (unpackWords c.width c.taps o.coeff.toNat).map BitVec.toNat) =
      some ((List.range c.taps).map (fun tap =>
        coeffIndex c tap (addressSpec c.depth sync t) + 1)) :=
  execute_source_debug_exact c hv hdebug (debugConvert c) (debugConvert_exact c)
    hrange initial din sync t

/-- Default debug geometry through the compiled graph: address zero delivers
the exact helper words `1, 5, 9, 13` at clock 4, for every exact converter. -/
theorem compiled_debug_default_words (convert : CoeffExpr → BitVec debugDefaults.width)
    (hexact : ExactOnRepresentable debugDefaults convert)
    (initial : α) (din : Nat → α) :
    (executeGraph debugDefaults (sourceGraph debugDefaults) convert initial din
        (fun _ => false) 4).map
        (fun o => (unpackWords debugDefaults.width debugDefaults.taps
          o.coeff.toNat).map BitVec.toNat) = some [1, 5, 9, 13] := by
  have h := execute_source_debug_exact debugDefaults (by decide) rfl convert hexact
    (by decide) initial din (fun _ => false) 0
  have hl : debugDefaults.latency = 4 := by decide
  have hw : (List.range debugDefaults.taps).map (fun tap =>
      coeffIndex debugDefaults tap (addressSpec debugDefaults.depth (fun _ => false) 0) + 1) =
      [1, 5, 9, 13] := by decide
  rw [hl, Nat.zero_add, hw] at h
  exact h

/-- Default debug packing and delivery derived through the compiled graph with
the concrete exact converter: the delivered bus at clock 4 is `0x0105090d`,
startup clock 2 is zero, and data/sync of clock 0 emerge at clock 4. -/
theorem compiled_debug_default_packing :
    (executeGraph debugDefaults (sourceGraph debugDefaults) (debugConvert debugDefaults)
        (0 : Nat) (fun t => t + 1) (fun _ => false) 4).map
        (fun o => (o.dout, o.syncOut, o.coeff.toNat)) = some (1, false, 0x0105090d) ∧
    (executeGraph debugDefaults (sourceGraph debugDefaults) (debugConvert debugDefaults)
        (0 : Nat) (fun t => t + 1) (fun _ => false) 2).map
        (fun o => o.coeff.toNat) = some 0 := by
  rw [execute_source_refines_publicSpec, execute_source_refines_publicSpec]
  decide

theorem execute_period (c : Config) (mode : Period)
    (convert : CoeffExpr → BitVec c.width) (initial : α)
    (din : Nat → α) (sync : Nat → Bool) (t : Nat) :
    (compileFor c mode (graphFor c mode)).map
      (fun p => runPlan c p convert initial din sync t) =
    some (publicSpec c (resolvedROM c convert) initial din sync t) := by
  rw [compile_for_period, Option.map_some, canonical_plan_execution, compiled_run_eq_publicSpec]

end Casper.PfbCoeffGen.Bridge

namespace Casper.PfbCoeffGen

/-! ## Mask arguments and UserData, kept before double conversion -/
namespace Mask

inductive Numeric where
  | double | single | int8 | uint8 | int16 | uint16 | int32 | uint32 | int64 | uint64 | logical
  deriving DecidableEq

inductive RealPart where
  | finite (value : Rat) | nan | posInf | negInf
  deriving DecidableEq

structure Number where
  re : RealPart
  im : Option RealPart := none
  deriving DecidableEq

def real (x : Rat) : Number := ⟨.finite x, none⟩
def Number.parts (z : Number) := (z.re, z.im.getD (.finite 0))

/-- Dimensions are MATLAB sizes. Drop trailing singleton axes past the second.
The payload is column-major, with values already evaluated in its declared class. -/
def shape (ds : List Nat) : List Nat :=
  [ds[0]?.getD 1, ds[1]?.getD 1] ++
  (((ds.drop 2).reverse.dropWhile (· == 1)).reverse)

def codeUnits (c : Char) : List UInt16 :=
  let n := c.toNat
  if n < 65536 then [n.toUInt16] else
    [(55296+(n-65536)/1024).toUInt16, (56320+(n-65536)%1024).toUInt16]

def utf16 (s : String) := s.toList.flatMap codeUnits

inductive Value where
  | numeric (cls : Numeric) (dims : List Nat) (data : List Number)
  | chars (dims : List Nat) (data : String)
  | cell (dims : List Nat) (values : List Value)

def row (n : Nat) : List Nat := if n = 0 then [0,0] else [1,n]
def text (s : String) : Value := .chars (row (utf16 s).length) s
def scalar (x : Rat) (cls : Numeric := .double) : Value := .numeric cls [1,1] [real x]
def empty (cls : Numeric) (a b : Nat) : Value := .numeric cls [a,b] []
def nan : Value := .numeric .double [1,1] [⟨.nan, none⟩]

def size : Value → List Nat
  | .numeric _ d _ | .chars d _ | .cell d _ => shape d

def isEmpty (v : Value) := (size v).contains 0

def asText : Value → Option String
  | .chars ds s => if shape ds = row (utf16 s).length then some s else none
  | _ => none

def asNumbers : Value → List Number
  | .numeric _ _ xs => xs
  | .chars _ s => (utf16 s).map (fun u => real u.toNat)
  | .cell .. => []

def sameClass : Value → Value → Bool
  | .numeric a .., .numeric b .. => decide (a = b)
  | .chars .., .chars .. | .cell .., .cell .. => true
  | _, _ => false

def numberEq (nanOK : Bool) (a b : Number) : Bool :=
  decide (a.parts = b.parts) &&
    (nanOK || (decide (a.parts.1 ≠ .nan) && decide (a.parts.2 ≠ .nan)))

/- Numeric classes and character codes compare by value in isequal(n).
The snapshot helper adds class checks at every cell boundary and leaf. -/
mutual
  def compareValue (strict nanOK : Bool) (a b : Value) : Bool :=
    decide (size a = size b) && (!strict || sameClass a b) &&
      match a, b with
      | .cell _ xs, .cell _ ys => compareCells strict nanOK xs ys
      | .cell .., _ | _, .cell .. => false
      | x, y => (asNumbers x).isEqv (asNumbers y) (numberEq nanOK)
  def compareCells (strict nanOK : Bool) : List Value → List Value → Bool
    | [], [] => true
    | a::xs, b::ys => compareValue strict nanOK a b && compareCells strict nanOK xs ys
    | _, _ => false
end

def isequal := compareValue false false
def isequaln := compareValue false true
def sameValues := compareValue true true

theorem recursive_snapshot (ds es : List Nat) (a b : Value) (xs ys : List Value) :
    sameValues (.cell ds (a::xs)) (.cell es (b::ys)) =
      (decide (shape ds = shape es) && (sameValues a b && compareCells true true xs ys)) := by
  simp [sameValues, compareValue, compareCells, size, sameClass]
  rfl

theorem typed_arrays (cls cls' : Numeric) (d e : List Nat) (xs ys : List Number) :
    sameValues (.numeric cls d xs) (.numeric cls' e ys) =
      (decide (shape d = shape e) && decide (cls = cls') && xs.isEqv ys (numberEq true)) := by
  simp [sameValues, compareValue, sameClass, size, asNumbers]
  rfl

theorem numeric_equality (a b : Numeric) (x : Rat) :
    isequal (scalar x a) (scalar x b) = true ∧
    isequaln (scalar x a) (scalar x b) = true ∧
    sameValues (scalar x a) (scalar x b) = decide (a = b) := by
  simp [isequal, isequaln, sameValues, compareValue, scalar, size, asNumbers,
    sameClass, List.isEqv, numberEq, Number.parts, real]

theorem character_equality (d : List Nat) (s : String) (c : Numeric) :
    isequal (.chars d s) (.numeric c d ((utf16 s).map (fun u => real u.toNat))) = true ∧
    sameValues (.chars d s) (.numeric c d ((utf16 s).map (fun u => real u.toNat))) = false := by
  simp [isequal, sameValues, compareValue, size, sameClass, asNumbers]
  induction utf16 s with
  | nil => rfl
  | cons u us ih => simp [List.isEqv, numberEq, real, Number.parts] at *; exact ih

theorem empty_shapes (k : Numeric) (n m : Nat) :
    sameValues (empty k 0 n) (empty k 0 m) = decide (n = m) ∧
    sameValues (empty k n 0) (empty k m 0) = decide (n = m) ∧
    sameValues (empty k 0 n) (empty k m 0) = decide (m = 0 ∧ n = 0) := by
  simp [empty, typed_arrays, shape, List.isEqv, eq_comm]

theorem special_values (k : Numeric) (x : Rat) :
    isequal nan nan = false ∧ isequaln nan nan = true ∧ sameValues nan nan = true ∧
    sameValues (scalar x k) (.numeric k [1,1,1] [⟨.finite x, some (.finite 0)⟩]) = true ∧
    sameValues (scalar x k) (.numeric k [1,1] [⟨.finite x, some (.finite 1)⟩]) = false := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩ <;>
    simp [scalar, typed_arrays, shape, List.isEqv, numberEq, Number.parts, real]

theorem utf16_boundaries :
    codeUnits 'a' = [97] ∧ codeUnits '😀' = [55357,56832] ∧
    shape [1,1,1] = [1,1] ∧ shape [0,0] ≠ shape [0,2] ∧ shape [2,0] ≠ shape [0,2] := by decide

abbrev Args := List Value

def keyIs (key : String) : Value → Bool
  | .chars d s => s == key && decide (shape d = row (utf16 s).length)
  | _ => false

/-- Only odd positions are searched. An unmatched final key can fail on access. -/
def direct (key : String) : Args → Option (Option Value)
  | [] => none
  | [k] => if keyIs key k then some none else none
  | k::v::xs => if keyIs key k then some (some v) else direct key xs

def inherited (key : String) : Args → Option Value
  | [] => some nan
  | [k] => if keyIs "defaults" k then none else some nan
  | k::v::xs =>
    if keyIs "defaults" k then
      match v with
      | .cell _ inner =>
        match direct key inner with
        | some answer => answer
        | none => inherited key inner
      | _ => none
    else inherited key xs

def getVar (key : String) (args : Args) : Option Value :=
  match direct key args with
  | some answer => answer
  | none => inherited key args

theorem key_text (key s : String) : keyIs key (text s) = (s == key) := by
  simp [keyIs, text]
  have h (n : Nat) : shape (row n) = row n := by
    unfold row
    split <;> simp [shape]
  simp [h]

theorem first_name (key : String) (v : Value) (tail : Args) :
    getVar key (text key::v::tail) = some v := by
  simp [getVar, direct, key_text]

theorem skip_value (key name : String) (h : name ≠ key) (hd : name ≠ "defaults")
    (v : Value) (xs : Args) :
    getVar key (text name::v::xs) = getVar key xs := by
  simp only [getVar, direct, key_text, beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte]
  rw [inherited.eq_def key (text name::v::xs)]
  simp [key_text, hd]

theorem recursive_defaults (key : String) (h : "defaults" ≠ key) (d : List Nat)
    (inner rest : Args) (miss : direct key rest = none) :
    getVar key (text "defaults" :: .cell d inner :: rest) = getVar key inner := by
  simp [getVar, direct, key_text, h, miss, inherited]

theorem explicit_over_defaults (key : String) (h : "defaults" ≠ key) (v : Value)
    (defaults : Value) (rest : Args) :
    getVar key (text "defaults"::defaults::text key::v::rest) = some v := by
  simp [getVar, direct, key_text, h]

def defaults : Value := .cell [1,2] [text "block_version", scalar 2]
def withDefaults (args : Args) : Args := text "defaults" :: defaults :: args

theorem defaults_exact (xs : Args) :
    withDefaults xs = text "defaults" :: .cell [1,2] [text "block_version", scalar 2] :: xs ∧
    getVar "block_version" (withDefaults []) = some (scalar 2) ∧
    getVar "TotalTaps" (withDefaults []) = some nan ∧
    getVar "defaults" (withDefaults xs) = some defaults := by
  refine ⟨rfl, ?_, ?_, first_name ..⟩ <;>
    simp [withDefaults, defaults, getVar, direct, inherited, key_text, scalar]

structure Inputs where
  pfbSize : Value
  width : Value
  taps : Value
  distributed : Value
  window : Value
  bram : Value
  inputs : Value
  lane : Value
  fwidth : Value
  debug : Value
  fan : Value

def initial : Inputs :=
  ⟨scalar 2, scalar 8, scalar 4, text "off", text "hamming", scalar 2,
    scalar 0, scalar 0, scalar 1, text "off", scalar 1⟩

def callback (a : Inputs) : Args :=
  [text "PFBSize", a.pfbSize, text "CoeffBitWidth", a.width, text "TotalTaps", a.taps,
   text "CoeffDistMem", a.distributed, text "WindowType", a.window, text "bram_latency", a.bram,
   text "n_inputs", a.inputs, text "nput", a.lane, text "fwidth", a.fwidth,
   text "fan_latency", a.fan, text "debug_mode", a.debug]

theorem callback_exact (a : Inputs) :
    withDefaults (callback a) =
      [text "defaults", .cell [1,2] [text "block_version", scalar 2],
       text "PFBSize", a.pfbSize, text "CoeffBitWidth", a.width, text "TotalTaps", a.taps,
       text "CoeffDistMem", a.distributed, text "WindowType", a.window, text "bram_latency", a.bram,
       text "n_inputs", a.inputs, text "nput", a.lane, text "fwidth", a.fwidth,
       text "fan_latency", a.fan, text "debug_mode", a.debug] := rfl

def evaluated : List String :=
  ["PFBSize","CoeffBitWidth","TotalTaps","bram_latency","n_inputs","nput","fwidth","fan_latency"]

structure Field where
  expression : String
  reeval : Except String Value

abbrev Environment := String → Field

def validate (env : Environment) : Args → Option (String × String)
  | k::v::xs =>
    let name := (asText k).getD ""
    if isEmpty v && evaluated.contains name && (env name).expression != "" then
      match (env name).reeval with
      | .error id => some (name, id)
      | .ok check => if isEmpty check then validate env xs
                     else some (name, "casper:emptyMaskParamError")
    else validate env xs
  | _ => none

theorem validate_step (env : Environment) (k v : Value) (xs : Args) :
    let n := (asText k).getD ""
    validate env (k::v::xs) =
      (if isEmpty v && evaluated.contains n && (env n).expression != "" then
        match (env n).reeval with
        | .error id => some (n,id)
        | .ok x => if isEmpty x then validate env xs else some (n,"casper:emptyMaskParamError")
       else validate env xs) := by rfl

theorem evaluated_exact :
    evaluated = ["PFBSize","CoeffBitWidth","TotalTaps","bram_latency","n_inputs",
      "nput","fwidth","fan_latency"] := rfl

structure Cache where
  version : Option Value
  state : Option UInt32
  snapshot : Option Value
  parameters : Args

abbrev Hash := Args → Option UInt32
def snapshot (xs : Args) : Value := .cell [1,xs.length] xs

def matchesCache (hash : Hash) (c : Cache) (xs : Args) : Bool :=
  match c.version, c.state, c.snapshot with
  | some version, some state, some saved =>
    isequal version (scalar 3) && decide (some state = hash xs) &&
      sameValues saved (snapshot xs)
  | _, _, _ => false

def invalidate (c : Cache) : Cache := { c with state := none }

def save (hash : Hash) (library : Bool) (xs : Args) : Cache :=
  if library then ⟨none, none, none, xs⟩
  else ⟨some (scalar 3), hash xs, some (snapshot xs), xs⟩

theorem cache_exact (hash : Hash) (c : Cache) (xs : Args) :
    matchesCache hash c xs = true ↔
    ∃ v h s, c.version = some v ∧ c.state = some h ∧ c.snapshot = some s ∧
      isequal v (scalar 3) = true ∧ some h = hash xs ∧ sameValues s (snapshot xs) = true := by
  rcases c with ⟨_ | v, _ | h, _ | s, params⟩ <;> simp [matchesCache, and_assoc]

theorem invalidation (hash : Hash) (c : Cache) (args : Args) :
    matchesCache hash (invalidate c) args = false ∧
    (invalidate c).parameters = c.parameters ∧
    save hash false args = ⟨some (scalar 3), hash args, some (.cell [1,args.length] args), args⟩ ∧
    save hash true args = ⟨none,none,none,args⟩ := by
  refine ⟨?_,rfl,rfl,rfl⟩
  cases c with
  | mk v h s a => cases v <;> rfl

theorem collision_rejected (hash : Hash) (v saved : Value) (h : UInt32) (xs params : Args)
    (bad : sameValues saved (snapshot xs) = false) :
    matchesCache hash ⟨some v,some h,some saved,params⟩ xs = false := by
  simp [matchesCache, bad]

/-- Round a wide integer to the nearest binary64 value, breaking ties to even.
A single has already been rounded by the mask evaluator. -/
def widen (k : Numeric) (x : Rat) : Rat :=
  if k = .uint64 ∨ k = .int64 then
    let u := x.num.natAbs
    let step := 2 ^ (u.log2 - 52)
    let q := u / step
    let twice := 2 * (u % step)
    let nearest := if twice > step ∨ (twice = step ∧ q % 2 = 1) then q+1 else q
    if x.num < 0 then -((nearest * step : Nat) : Rat) else ((nearest * step : Nat) : Rat)
  else x

def double : Value → Option Rat
  | .numeric k ds [z] =>
    if shape ds = [1,1] then
      match z.parts with
      | (.finite x, .finite y) => if y = 0 then some (widen k x) else none
      | _ => none
    else none
  | _ => none

def intField (xs : Args) (key : String) : Option Int := do
  let n ← (getVar key xs).bind double
  if n.den = 1 then return n.num else none

def readRaw (xs : Args) : Option RawConfig := do
  let p ← intField xs "PFBSize"
  let w ← intField xs "CoeffBitWidth"
  let t ← intField xs "TotalTaps"
  let mem ← (getVar "CoeffDistMem" xs).bind asText
  let win ← (getVar "WindowType" xs).bind asText
  let b ← intField xs "bram_latency"
  let f ← intField xs "fan_latency"
  let i ← intField xs "n_inputs"
  let k ← intField xs "nput"
  let scale ← (getVar "fwidth" xs).bind double
  let dbg ← (getVar "debug_mode" xs).bind asText
  return ⟨p,i,t,w,k,f,b,dbg,mem,win,scale.num,scale.den⟩

def resolve (xs : Args) := (readRaw xs).bind resolveRaw

theorem wide_ties :
    widen .uint64 9007199254740993 = 9007199254740992 ∧
    widen .int64 (-9007199254740995) = -9007199254740996 := by decide

theorem initial_values :
    initial = ⟨scalar 2, scalar 8, scalar 4, text "off", text "hamming", scalar 2,
      scalar 0, scalar 0, scalar 1, text "off", scalar 1⟩ ∧
    maskDefaults = ⟨2,0,4,8,0,1,2,false,false,"hamming",1,1⟩ := ⟨rfl,rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem default_resolution : resolve (withDefaults (callback initial)) = some maskDefaults := by
  decide +kernel

/-! ## Direct child selection by full parent and numeric handle -/
structure Hit where
  parent : String
  name : String
  block : Bool
  handle : Nat

inductive Link where
  | inactive (ancestor : String)
  | resolved (reference : String)
  | unlinked (blockType : String)
  | implicitLink (ancestor blockType : String)
  | unknown

def builtin (ty : String) :=
  if ty = "SubSystem" ∨ ty = "S-Function" then "" else "built-in/" ++ ty

/-- Reference and ancestor strings have already selected the first element
of a cell-valued parameter. -/
def source : Link → String
  | .inactive a | .resolved a => a
  | .unlinked ty => builtin ty
  | .implicitLink a ty => if a = "" then builtin ty else a
  | .unknown => ""

def handles (parent name : String) (hits : List Hit) : List Nat :=
  ((hits.filter (fun h => h.block && h.name == name && h.parent == parent)).map Hit.handle).eraseDups

theorem handles_exact (p n : String) (hits : List Hit) (h : Nat) :
    h ∈ handles p n hits ↔
    ∃ x ∈ hits, x.block = true ∧ x.name = n ∧ x.parent = p ∧ x.handle = h := by
  simp [handles]
  grind

def childPath (p n : String) := p ++ "/" ++ n.replace "/" "//"

structure Drawing where
  fullName : String
  hits : List Hit
  link : Nat → Link
  force : Bool

inductive Action where
  | add (path : String)
  | setParams (handle : Nat)
  | forced (handle : Nat)
  | replace (handle : Nat) (path : String)
  | multiple
  deriving DecidableEq

def reuse (d : Drawing) (b : Child) : Action :=
  match handles d.fullName b.name d.hits with
  | [] => .add (childPath d.fullName b.name)
  | [h] =>
    if (source (d.link h) |>.replace "\n" " ").toLower = b.reference.toLower then .setParams h
    else if d.force then .forced h else .replace h (childPath d.fullName b.name)
  | _::_::_ => .multiple

theorem reuse_exact (d : Drawing) (b : Child) :
    reuse d b =
      match handles d.fullName b.name d.hits with
      | [] => .add (d.fullName ++ "/" ++ b.name.replace "/" "//")
      | [h] => if ((source (d.link h)).replace "\n" " ").toLower = b.reference.toLower
          then .setParams h else if d.force then .forced h
          else .replace h (d.fullName ++ "/" ++ b.name.replace "/" "//")
      | _::_::_ => .multiple := by rfl

theorem link_sources (a r ty : String) :
    source (.inactive a) = a ∧ source (.resolved r) = r ∧
    source (.implicitLink a ty) = (if a = "" then builtin ty else a) ∧
    source (.unlinked ty) = (if ty = "SubSystem" ∨ ty = "S-Function" then "" else "built-in/" ++ ty) ∧
    source .unknown = "" := ⟨rfl,rfl,rfl,rfl,rfl⟩

def redrawActions (d : Drawing) (c : Config) : List (Child × Action) :=
  (children c).map (fun b => (b, reuse d b))

theorem actions_complete (d : Drawing) (c : Config) :
    redrawActions d c = (Bridge.expectedNodes c.taps).map (fun n =>
      (Bridge.expectedChild c n, reuse d (Bridge.expectedChild c n))) := by
  simp [redrawActions, children_nodes, Bridge.source_nodes_match, Bridge.child_matches,
    Function.comp_def]

structure Context where
  env : Environment
  cache : Cache
  hash : Hash
  maskType : String
  library : Bool
  drawing : Drawing
  cachedPeriod : Option Period
  direct : Option CounterMask
  scratch : Unit → CounterMask
  probeOK : Bool
  drawOK : Bool

inductive Event where
  | checkMask | munge | readFields | probe (warning : Bool)
  | invalidateHash | deleteLines | make (block : Child) (action : Action)
  | periodProbe (p : Period) | wire (edge : SourceWire)
  | reinterpret (tap : Nat) | memory (tap : Nat) (setting : String)
  | clean | annotate (debug : Bool) | writeState | persistent

def setting (c : Config) : String :=
  if c.distributed then "Distributed memory" else "Block RAM"

def make (d : Drawing) (c : Config) (n : SourceNode) :=
  Event.make (child c n) (reuse d (child c n))

def tapEvents (d : Drawing) (c : Config) (i : Nat) : List Event :=
  [make d c (.fanDelay i), .wire ((.counter,1),(.fanDelay i,1)),
   make d c (.rom i), .wire ((.fanDelay i,1),(.rom i,1)),
   make d c (.reinterpret i), .reinterpret i, .wire ((.rom i,1),(.reinterpret i,1)),
   .wire ((.reinterpret i,1), if c.taps = 1 then (.register,1) else (.concat,i+1))]

def trace (ctx : Context) (c : Config) (p : Period) : List Event :=
  let d := ctx.drawing
  [.checkMask, .munge, .readFields, .probe (!ctx.probeOK), .invalidateHash, .deleteLines] ++
  ((staticSourceNodes c.taps).take 6).map (make d c) ++ [.periodProbe p] ++
  ((staticSourceNodes c.taps).drop 6).map (make d c) ++
  (staticSourceWires c.taps).map Event.wire ++
  (List.range c.taps).flatMap (tapEvents d c) ++
  (List.range c.taps).map (fun i => .memory i (setting c)) ++
  [.clean, .annotate c.debug, .writeState, .persistent]

inductive Result where
  | invalid (name error : String)
  | hit (previous : Cache)
  | maskMismatch
  | external
  | failed (expired : Cache)
  | drawn (p : Period) (graph : Bridge.Graph) (events : List Event) (saved : Cache)

def redraw (ctx : Context) (xs : Args) (c : Config) : Result :=
  let p := periodMode ctx.cachedPeriod ctx.direct ctx.scratch
  let expired := invalidate ctx.cache
  if (redrawActions ctx.drawing c).any (fun x => decide (x.2 = .multiple)) || !ctx.drawOK
    then .failed expired
  else .drawn p (Bridge.graphFor c p) (trace ctx c p) (save ctx.hash ctx.library xs)

def initializeBlock (ctx : Context) (args : Args) : Result :=
  let xs := withDefaults args
  match validate ctx.env xs with
  | some (name,id) => .invalid name id
  | none =>
    if matchesCache ctx.hash ctx.cache xs then .hit ctx.cache
    else if ctx.maskType ≠ "pfb_coeff_gen" then .maskMismatch
    else match resolve xs with
      | none => .external
      | some c => redraw ctx xs c

def invoke (ctx : Context) (a : Inputs) := initializeBlock ctx (callback a)

theorem validation_first (ctx : Context) (args : Args) (name id : String)
    (h : validate ctx.env (withDefaults args) = some (name,id)) :
    initializeBlock ctx args = .invalid name id := by simp [initializeBlock,h]

theorem cache_before_mask (ctx : Context) (args : Args)
    (ok : validate ctx.env (withDefaults args) = none)
    (hit : matchesCache ctx.hash ctx.cache (withDefaults args) = true) :
    initializeBlock ctx args = .hit ctx.cache := by simp [initializeBlock, ok, hit]

theorem miss_order (ctx : Context) (args : Args)
    (ok : validate ctx.env (withDefaults args) = none)
    (miss : matchesCache ctx.hash ctx.cache (withDefaults args) = false) :
    initializeBlock ctx args =
      (if ctx.maskType ≠ "pfb_coeff_gen" then .maskMismatch
       else match resolve (withDefaults args) with
         | none => .external
         | some c => redraw ctx (withDefaults args) c) := by
  simp [initializeBlock, ok, miss]

theorem redraw_contract (ctx : Context) (a : Inputs) (c : Config)
    (ok : validate ctx.env (withDefaults (callback a)) = none)
    (miss : matchesCache ctx.hash ctx.cache (withDefaults (callback a)) = false)
    (mask : ctx.maskType = "pfb_coeff_gen")
    (resolved : resolve (withDefaults (callback a)) = some c) :
    let p := periodMode ctx.cachedPeriod ctx.direct ctx.scratch
    let xs := withDefaults (callback a)
    let graph := Bridge.graphFor c p
    invoke ctx a =
      (if (redrawActions ctx.drawing c).any (fun x => decide (x.2 = .multiple)) || !ctx.drawOK
       then .failed { ctx.cache with state := none }
       else .drawn p graph (trace ctx c p) (save ctx.hash ctx.library xs)) ∧
    Bridge.compileFor c p graph = some (Bridge.canonicalPlan c) := by
  refine ⟨?_, Bridge.compile_for_period ..⟩
  simp [invoke, miss_order ctx _ ok miss, mask, resolved, redraw, invalidate]

theorem redraw_wires (d : Drawing) (c : Config) (i : Nat) :
    (tapEvents d c i).filterMap (fun e => match e with
      | .wire w => some w | _ => none) =
      [((.counter,1),(.fanDelay i,1)), ((.fanDelay i,1),(.rom i,1)),
       ((.rom i,1),(.reinterpret i,1)), ((.reinterpret i,1),
         if c.taps = 1 then (.register,1) else (.concat,i+1))] := by rfl

theorem shape_exact (d : List Nat) :
    shape d = [d[0]?.getD 1, d[1]?.getD 1] ++
      ((d.drop 2).reverse.dropWhile (· == 1)).reverse ∧
    row 0 = [0,0] ∧ (∀ n, row (n+1) = [1,n+1]) := by
  exact ⟨rfl,rfl,fun _ => rfl⟩

theorem scalars (k : Numeric) (x : Rat) (d : List Nat) :
    double (.numeric k d [⟨.finite x, some (.finite 0)⟩]) =
      (if shape d = [1,1] then some (widen k x) else none) ∧
    double (scalar x k) = some (widen k x) := by
  simp [double, Number.parts, scalar, real, shape]

private theorem reflexive_numbers (xs : List Number) : xs.isEqv xs (numberEq true) = true := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.isEqv, numberEq, ih]

theorem snapshot_self (v : Value) : sameValues v v = true := by
  refine Value.rec (motive_1 := fun a => sameValues a a = true)
    (motive_2 := fun xs => compareCells true true xs xs = true) ?_ ?_ ?_ rfl ?_ v
  · intro k d xs
    simp [typed_arrays, reflexive_numbers]
  · intro ds s
    simp [sameValues, compareValue, sameClass, reflexive_numbers]
  · intro ds xs ih
    simp [sameValues, compareValue, sameClass, ih]
  · intro x xs hx ih
    simp only [sameValues] at hx
    simp [compareCells, ih, hx]

theorem save_hit (hash : Hash) (xs : Args) (h : UInt32) (ok : hash xs = some h) :
    matchesCache hash (save hash false xs) xs = true ∧
    matchesCache hash (save hash true xs) xs = false := by
  simp [save, matchesCache, ok, snapshot_self, (numeric_equality .double .double 3).1]

theorem validation_cases (env : Environment) (xs : Args) (k v : Value)
    (name : String) (hn : asText k = some name)
    (he : isEmpty v = true) (ev : name ∈ evaluated) (hs : (env name).expression ≠ "") :
    validate env (k::v::xs) =
      match (env name).reeval with
      | .error id => some (name,id)
      | .ok value => if isEmpty value then validate env xs
                     else some (name,"casper:emptyMaskParamError") := by
  simp [validate_step, hn, he, ev, hs]

theorem callback_stages (ctx : Context) (c : Config) (p : Period) :
    let add := make ctx.drawing c
    trace ctx c p =
      [.checkMask, .munge, .readFields, .probe (!ctx.probeOK), .invalidateHash, .deleteLines,
       add .din, add .sync, add .dout, add .syncOut, add .coeff, add .syncDelay, .periodProbe p,
       add .counter, add .dataDelay] ++
      (if c.taps > 1 then [add .concat] else []) ++ [add .register] ++
      (staticSourceWires c.taps).map Event.wire ++
      (List.range c.taps).flatMap (tapEvents ctx.drawing c) ++
      (List.range c.taps).map (fun i => .memory i
        (if c.distributed then "Distributed memory" else "Block RAM")) ++
      [.clean, .annotate c.debug, .writeState, .persistent] := by
  by_cases h : c.taps > 1 <;> simp [trace, staticSourceNodes, setting, h]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem typed_redraw_values :
    let args : Inputs :=
      ⟨scalar 7 .uint8, scalar 9 .int16, scalar 3 .int32, text "on", text "bohamwin",
       scalar 4 .uint32, scalar 2 .uint16, scalar 1 .logical, scalar (-3/2) .single,
       text "on", scalar 5 .int8⟩
    resolve (withDefaults (callback args)) =
      some ⟨7,2,3,9,1,5,4,true,true,"bohamwin",-3,2⟩ := by decide +kernel

/-! ## Observable validation and creation contracts -/

theorem empty_iff_zero_axis (v : Value) : isEmpty v = true ↔ 0 ∈ size v := by
  exact List.contains_iff_mem

theorem empty_matrix (k : Numeric) (rows cols : Nat) :
    isEmpty (empty k rows cols) = true ↔ rows = 0 ∨ cols = 0 := by
  rw [empty_iff_zero_axis]
  change 0 ∈ [rows, cols] ↔ _
  simp [eq_comm]

/-- A zero in either dimension triggers evaluation before the cache lookup,
even when the other dimension is positive. -/
theorem empty_field_rechecked (ctx : Context) (k : Numeric) (rows cols : Nat)
    (hz : rows = 0 ∨ cols = 0) (args : Args)
    (hs : (ctx.env "PFBSize").expression ≠ "")
    (he : (ctx.env "PFBSize").reeval = .ok (scalar 2)) :
    initializeBlock ctx (text "PFBSize" :: empty k rows cols :: args) =
      .invalid "PFBSize" "casper:emptyMaskParamError" := by
  apply validation_first
  have hn : asText (text "PFBSize") = some "PFBSize" := by decide +kernel
  have ev : "PFBSize" ∈ evaluated := by decide
  have hd : isEmpty defaults = false := by decide +kernel
  have hv := validation_cases ctx.env args _ _ _ hn ((empty_matrix k rows cols).mpr hz) ev hs
  rw [withDefaults, validate_step]
  simp only [hd, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [hv, he]
  rfl

theorem signed_infinities :
    let pos : Value := .numeric .double [1,1] [⟨.posInf, none⟩]
    let neg : Value := .numeric .double [1,1] [⟨.negInf, none⟩]
    isequal pos pos = true ∧ isequaln neg neg = true ∧
    isequal pos neg = false ∧ isequaln pos neg = false ∧
    sameValues (snapshot [pos]) (snapshot [neg]) = false := by decide +kernel

private theorem distinct_handles (bound : Nat) (xs : List Nat)
    (h : xs.length ≤ bound) : xs.eraseDups.Nodup := by
  induction bound generalizing xs with
  | zero => simp [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)]
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      rw [List.eraseDups_cons, List.nodup_cons]
      refine ⟨by simp [List.mem_eraseDups], ih _ ?_⟩
      exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ h)

theorem handles_nodup (p n : String) (hits : List Hit) : (handles p n hits).Nodup :=
  distinct_handles _ _ (Nat.le_refl _)

theorem repeated_hit (p n : String) (h : Nat) :
    let x : Hit := ⟨p,n,true,h⟩
    handles p n [x,x] = [h] := by
  simp [handles, List.eraseDups_cons]

/-- Project only child creation/reconfiguration from the callback trace.
Each event retains both the child request and the action on its handle. -/
def creation : Event → Option (Child × Action)
  | .make b a => some (b,a)
  | _ => none

theorem tap_creations (d : Drawing) (c : Config) (i : Nat) :
    (tapEvents d c i).filterMap creation =
      [SourceNode.fanDelay i, .rom i, .reinterpret i].map (fun n =>
        (child c n, reuse d (child c n))) := rfl

theorem trace_creations (ctx : Context) (c : Config) (p : Period) :
    (trace ctx c p).filterMap creation =
      (Bridge.graphFor c p).blocks.map (fun b => (b, reuse ctx.drawing b)) := by
  have mem (xs : List Nat) :
      (xs.map (fun i => Event.memory i (setting c))).filterMap creation = [] := by
    induction xs with
    | nil => rfl
    | cons i xs ih => simp only [List.map_cons, List.filterMap_cons, creation, ih]
  have wires (ws : List SourceWire) :
      (ws.map Event.wire).filterMap creation = [] := by
    induction ws with
    | nil => rfl
    | cons w ws ih => simp only [List.map_cons, List.filterMap_cons, creation, ih]
  simp only [trace, List.filterMap_append, wires, mem, List.filterMap_flatMap,
    tap_creations, Bridge.graphFor, children_nodes, sourceNodes,
    Bridge.dynamic_nodes_flatMap, List.map_append, List.map_flatMap, List.map_map]
  by_cases h : c.taps > 1 <;> simp [staticSourceNodes, h, List.filterMap_cons, creation, make, Function.comp_def]

end Mask

end Casper.PfbCoeffGen

namespace Casper.PfbCoeffGen
namespace Simulink
open Casper.Simulink

def inputs (ty : HW.Ty) : Ports := single ty

def outputs (c : Config) (ty : HW.Ty) : Ports :=
  join (single ty) (single (packed c.packedWidth))

def decode (c : Config) (ty : HW.Ty) (y : Runtime.Output c (BitVec ty.w)) :
    PortFrame (outputs c ty) :=
  ⟨Casper.Simulink.sumCase (fun _ => y.dout) (fun _ => y.coeff), y.syncOut⟩

variable (c : Config) (ty : HW.Ty) (convert : CoeffExpr → BitVec c.width)
  (initial : BitVec ty.w)

def block : SimulinkBlock (inputs ty) (outputs c ty) :=
  ⟨fun x t => decode c ty (Runtime.compiledRun c convert initial
    (fun k => (x k).data ()) (pulses x) t)⟩

theorem spec : Spec (block c ty convert initial) (fun x t =>
    decode c ty (Runtime.publicSpec c (Runtime.resolvedROM c convert) initial
      (fun k => (x k).data ()) (pulses x) t)) :=
  fun x => funext fun t => congrArg (decode c ty)
    (Runtime.compiled_run_eq_publicSpec c convert initial (fun k => (x k).data ()) (pulses x) t)

theorem sync : SyncContract (block c ty convert initial) c.latency := by
  refine ⟨rfl, rfl, fun x => funext fun t => ?_⟩
  rw [spec c ty convert initial x]
  change (if t < c.latency then false else pulses x (t - c.latency)) = _
  by_cases h : c.latency ≤ t
  · simp [shift, h, Nat.not_lt.mpr h]
  · simp [shift, h, Nat.lt_of_not_ge h]

end Simulink
end Casper.PfbCoeffGen
