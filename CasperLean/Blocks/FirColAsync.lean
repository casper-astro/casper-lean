import CasperLean.Blocks.FirColAsyncBus
import CasperLean.Blocks.FirColAsyncTree

/-!
# Executable resolved FIR column and independent contract

`executeColumn` composes the already accepted FIR tap interpreter with the
source-shaped pairwise reduction tree. `specColumn` uses independently indexed
service histories and literal fixed-point formulas. Neither entry is
`Netlist.run`. Their bridge is a theorem, not a hypothesis or an axiom.

Each tap forwards its input after one enabled event. Its product traverses the
optional doubled pre-adder and multiplier. Back inputs and outputs are reversed
at the tap boundary. All tap controls use the same public dv; both trees
share this enable through additions, odd delays and the sync pipeline.
There is no public valid-output, reset, ready, sync or backpressure signal.
-/

namespace CasperLean.FirColAsync

open CasperLean.FirTapAsync

def sumOperand (p : SumPolicy) (x : Fixed) : Fixed :=
  if p.subtract then ⟨-x.code, x.point⟩ else x

def sumLane (p : SumPolicy) (a b : Fixed) : Fixed :=
  add p.precision a (sumOperand p b)

def specSumLane (p : SumPolicy) (a b : Fixed) : Fixed :=
  let point := max a.point b.point
  let bcode := if p.subtract then -b.code else b.code
  applyPrecision p.precision
    ⟨a.code * powerTwo (point - a.point).toNat +
      bcode * powerTwo (point - b.point).toNat, point⟩

def sumPair (c : ColumnConfig) (site : TreeSite) (a b : Pair) : Pair :=
  let p := c.policies.sum site
  ⟨sumLane p.realLane a.real b.real, sumLane p.imagLane a.imag b.imag⟩

def specSumPair (c : ColumnConfig) (site : TreeSite) (a b : Pair) : Pair :=
  let p := c.policies.sum site
  ⟨specSumLane p.realLane a.real b.real, specSumLane p.imagLane a.imag b.imag⟩

theorem sumLane_eq_spec (p : SumPolicy) (a b : Fixed) :
    sumLane p a b = specSumLane p a b := by
  cases h : p.subtract <;> simp [sumLane, sumOperand, specSumLane, add, addExact, h]

theorem sumPair_eq_spec (c : ColumnConfig) : sumPair c = specSumPair c := by
  funext site a b
  simp [sumPair, specSumPair, sumLane_eq_spec]

structure ColumnInitial where
  taps : Nat → Initial
  tree : TreeSite → PipeState Pair

structure ColumnOutput where
  front : List Pair
  back : List Pair
  sum : Pair
  deriving DecidableEq, Repr

def tapOutputs (c : ColumnConfig) (initial : ColumnInitial) (dv : Nat → Bool)
    (input : Nat → ColumnInput) (i t : Nat) : Output :=
  execute (columnTapConfig c i) (initial.taps i) dv
    (fun u => tapInput c (input u) i) t

def tapSpecs (c : ColumnConfig) (initial : ColumnInitial) (dv : Nat → Bool)
    (input : Nat → ColumnInput) (i t : Nat) : Output :=
  spec (columnTapConfig c i) (initial.taps i) dv
    (fun u => tapInput c (input u) i) t

def executeColumn (c : ColumnConfig) (initial : ColumnInitial) (dv : Nat → Bool)
    (input : Nat → ColumnInput) (t : Nat) : ColumnOutput :=
  let taps := tapOutputs c initial dv input
  { front := (List.range c.size).map fun i =>
      ⟨(taps i t).bypass.a, (taps i t).bypass.b⟩
    back := if c.doubled then (List.range c.size).map fun j =>
      let i := reverseLane c.size j
      ⟨(taps i t).bypass.c, (taps i t).bypass.d⟩
      else []
    sum := executeTree c.addLatency initial.tree (sumPair c) (columnTreeEnable c dv)
      (fun i u => (taps i u).arithmetic) (makeTree c.size) t }

def specColumn (c : ColumnConfig) (initial : ColumnInitial) (dv : Nat → Bool)
    (input : Nat → ColumnInput) (t : Nat) : ColumnOutput :=
  let taps := tapSpecs c initial dv input
  { front := (List.range c.size).map fun i =>
      ⟨(taps i t).bypass.a, (taps i t).bypass.b⟩
    back := if c.doubled then (List.range c.size).map fun j =>
      let i := reverseLane c.size j
      ⟨(taps i t).bypass.c, (taps i t).bypass.d⟩
      else []
    sum := treeSpec c.addLatency initial.tree (specSumPair c) (columnTreeEnable c dv)
      (fun i u => (taps i u).arithmetic) (makeTree c.size) t }

inductive PublicValue where
  | scalar (value : Fixed)
  | packed (width bits : Nat)
  deriving DecidableEq, Repr

def columnPublicValues (c : ColumnConfig) (output : ColumnOutput) : List PublicValue :=
  (if c.busInput then
    [PublicValue.packed (2 * c.size * c.inputFormat.width)
      (packedPairs c.inputFormat output.front)] ++
    (if c.doubled then
      [PublicValue.packed (2 * c.size * c.inputFormat.width)
        (packedPairs c.inputFormat output.back)] else [])
   else (pairFields output.front).map PublicValue.scalar ++
     (pairFields output.back).map PublicValue.scalar) ++
  [.scalar output.sum.real, .scalar output.sum.imag]

def runColumnFamily (resolved : ColumnResolved) (initial : ColumnInitial)
    (dv : Nat → Bool) (input : Nat → ColumnInput) (t : Nat) : List PublicValue :=
  match resolved with
  | .empty => []
  | .active c => columnPublicValues c (executeColumn c initial dv input t)

def columnFamilySpec (resolved : ColumnResolved) (initial : ColumnInitial)
    (dv : Nat → Bool) (input : Nat → ColumnInput) (t : Nat) : List PublicValue :=
  match resolved with
  | .empty => []
  | .active c => columnPublicValues c (specColumn c initial dv input t)

def tapName (i : Nat) : String := "fir_tap" ++ toString (i + 1)
def portRef (name : String) (port : Nat) : String := name ++ "/" ++ toString port

def tapNodes (c : ColumnConfig) : List Node :=
  (List.range c.size).map fun i =>
    ⟨tapName i, "casper_library_downconverter/fir_tap_async",
      [("add_latency", toString (tapRequest c i).addLatency), ("mult_latency", toString c.multLatency),
       ("factor", reprStr (coeffText (tapRequest c i))),
       ("coeff_bit_width", toString c.coeffFormat.width),
       ("coeff_bin_pt", toString c.coeffFormat.point),
       ("dbl", setting c.doubled), ("async", setting c.asyncOps) ]⟩

def busNodes (c : ColumnConfig) : List Node :=
  if c.busInput then
    let pair (back : Bool) : List Node :=
      [⟨if back then "inbus_back" else "inbus", "casper_library_flow_control/bus_expand",
        [("mode", "divisions of equal size"), ("outputNum", toString (2 * c.size)),
         ("outputWidth", toString c.inputFormat.width),
         ("outputBinaryPt", toString c.inputFormat.point),
         ("outputArithmeticType", if c.inputFormat.signed then "1" else "0"),
         ("show_format", "off"), ("outputToWorkspace", "off")]⟩,
       ⟨if back then "outbus_back" else "outbus", "casper_library_flow_control/bus_create",
        [("inputNum", toString (2 * c.size))]⟩]
    pair false ++ (if c.doubled then pair true else [])
  else []

def sumNodes (c : ColumnConfig) : List Node :=
  if 1 < c.size then
    let tree (name : String) : Node :=
      ⟨name, "casper_library_misc/adder_tree",
        [("n_inputs", toString c.size), ("dvalid_en", setting c.asyncOps), ("csp_latency", toString c.addLatency),
         ("first_stage_hdl", c.firstStageHdl), ("adder_imp", c.adderImplementation)]⟩
    [tree "adder_tree1", tree "adder_tree2",
      ⟨"c1", "xbsIndex_r4/Constant", [("gui_display_data_type", "Fixed-point"),
        ("arith_type", "Unsigned"), ("const", "1"), ("n_bits", "1"), ("bin_pt", "0"),
        ("explicit_period", "on")]⟩,
      ⟨"c2", "xbsIndex_r4/Constant", [("gui_display_data_type", "Fixed-point"),
        ("arith_type", "Unsigned"), ("const", "1"), ("n_bits", "1"), ("bin_pt", "0"),
        ("explicit_period", "on")]⟩,
      ⟨"term1", "built-in/Terminator", []⟩, ⟨"term2", "built-in/Terminator", []⟩]
  else []

def enableNodes (c : ColumnConfig) : List Node :=
  if c.asyncOps then
    ⟨"dv_in", "built-in/goto", [("GotoTag", "dv_in")]⟩ ::
      (List.range c.size).map (fun i =>
        ⟨"dv_in" ++ toString (i + 1), "built-in/from", [("GotoTag", "dv_in")]⟩)
  else []

def columnInputWires (c : ColumnConfig) : List (String × String) :=
  (List.range c.size).flatMap fun i =>
    let front (component : Nat) : String :=
      if c.busInput then portRef "inbus" (2 * i + component + 1)
      else portRef ((if component = 0 then "real" else "imag") ++ toString (i + 1)) 1
    let back (component : Nat) : String :=
      let j := reverseLane c.size i
      if c.busInput then portRef "inbus_back" (2 * j + component + 1)
      else portRef ((if component = 0 then "real_back" else "imag_back") ++ toString (j + 1)) 1
    [(front 0, portRef (tapName i) 1), (front 1, portRef (tapName i) 2)] ++
    (if c.doubled then [(back 0, portRef (tapName i) 3), (back 1, portRef (tapName i) 4)]
      else [])

def columnBypassWires (c : ColumnConfig) : List (String × String) :=
  (List.range c.size).flatMap fun i =>
    let front (component : Nat) : String :=
      if c.busInput then portRef "outbus" (2 * i + component + 1)
      else portRef ((if component = 0 then "real_out" else "imag_out") ++ toString (i + 1)) 1
    let back (component : Nat) : String :=
      let j := reverseLane c.size i
      if c.busInput then portRef "outbus_back" (2 * j + component + 1)
      else portRef ((if component = 0 then "real_back_out" else "imag_back_out") ++ toString (j + 1)) 1
    [(portRef (tapName i) 1, front 0), (portRef (tapName i) 2, front 1)] ++
    (if c.doubled then [(portRef (tapName i) 3, back 0), (portRef (tapName i) 4, back 1)]
      else [])

def columnSumWires (c : ColumnConfig) : List (String × String) :=
  let productPort := if c.doubled then 5 else 3
  if 1 < c.size then
    let offset := if c.asyncOps then 3 else 2
    (List.range c.size).flatMap (fun i =>
      [(portRef (tapName i) productPort, portRef "adder_tree1" (i + offset)),
       (portRef (tapName i) (productPort + 1), portRef "adder_tree2" (i + offset))]) ++
    [("adder_tree1/2", "real_sum/1"), ("adder_tree2/2", "imag_sum/1"),
     ("adder_tree1/1", "term1/1"), ("adder_tree2/1", "term2/1")] ++
    (if c.asyncOps then
      [("dv/1", "adder_tree1/1"), ("dv/1", "adder_tree2/1"),
       ("c1/1", "adder_tree1/2"), ("c2/1", "adder_tree2/2")]
     else [("c1/1", "adder_tree1/1"), ("c2/1", "adder_tree2/1")])
  else [(portRef "fir_tap1" productPort, "real_sum/1"),
        (portRef "fir_tap1" (productPort + 1), "imag_sum/1")]

def columnBusWires (c : ColumnConfig) : List (String × String) :=
  if c.busInput then
    [("dbus_in/1", "inbus/1"), ("outbus/1", "dbus_out/1")] ++
    (if c.doubled then [("dbus_back_in/1", "inbus_back/1"),
      ("outbus_back/1", "dbus_back_out/1")] else [])
  else []

def columnEnableWires (c : ColumnConfig) : List (String × String) :=
  if c.asyncOps then ("dv/1", "dv_in/1") ::
    (List.range c.size).map (fun i =>
      (portRef ("dv_in" ++ toString (i + 1)) 1,
        portRef (tapName i) (if c.doubled then 5 else 3)))
  else []

/-- A rendered structural inventory of the typed composed interpreter. String
    factor labels point to `columnTapConfig`; they are not MATLAB serialization. -/
def columnGraph (c : ColumnConfig) : Graph :=
  ⟨columnInputPorts c, columnOutputPorts c,
    tapNodes c ++ busNodes c ++ sumNodes c ++ enableNodes c,
    columnInputWires c ++ columnBypassWires c ++ columnSumWires c ++
      columnBusWires c ++ columnEnableWires c⟩


/-- Active input port order is imposed after deleting obsolete ports. -/
def inputEdits (existing names : List String) : List String × List (String × Nat) :=
  (existing.filter (fun x => !names.contains x), names.zipIdx 1)

def treeInputs (n : Nat) (asynchronous : Bool) : List String :=
  (if asynchronous then ["dv_in"] else []) ++ ["sync"] ++
    (List.range n).map (fun i => "din" ++ toString (i+1))

def treeSync (c : ColumnConfig) (init : Nat → Bool) (dv sync : Nat → Bool) (t : Nat) : Bool :=
  pipeOut ((makeTree c.size).height * c.addLatency) init (columnTreeEnable c dv) sync t

/-- Source-level control endpoints. Data edges are the two operands of
    each add, the child of each delay, and the tree root at dout. -/
inductive TreeSink where
  | adder (site : TreeSite) (port : Nat)
  | delay (site : TreeSite) (port : Nat)
  | sync (port : Nat)
  | terminate
  deriving DecidableEq, Repr

def stageEnables : ReductionTree → List TreeSink
  | .leaf _ => []
  | .delay s x => .delay s 2 :: stageEnables x
  | .add s x y => .adder s 3 :: (stageEnables x ++ stageEnables y)

def dvSinks (c : ColumnConfig) : List TreeSink :=
  if !c.asyncOps then []
  else if (makeTree c.size).height * c.addLatency = 0 then [.terminate]
  else .sync 2 :: stageEnables (makeTree c.size)

/-- The fixed-point tree instance behind each adder_tree child. -/
structure TreeDrawing where
  inputs : List String
  outputs : List String
  data : ReductionTree
  latency : Nat
  syncDelay : Nat
  dv : List TreeSink
  firstHdl : String
  laterHdl : Bool
  hardware : String

def childTree (c : ColumnConfig) : Option TreeDrawing :=
  if c.size > 1 then some
    ⟨treeInputs c.size c.asyncOps, ["sync_out", "dout"], makeTree c.size, c.addLatency,
      (makeTree c.size).height * c.addLatency, dvSinks c,
      effectiveFirstStageHdl c, laterBehavioral c, treeHardware c⟩
  else none

/-- A miss invalidates UserData before the first deletion. The observation
    on failure records cache state only, since edits can already be partial. -/
inductive Edit where
  | munge | delegate | invalidate | deleteLines | draw | clean | save
  deriving DecidableEq, Repr

structure DrawResult where
  result : Except ColumnError ColumnResolved
  cache : ColumnCache
  edits : List Edit

def drawColumn (hash : ColumnHash) (old : ColumnCache) (existing : ColumnResolved)
    (p : ColumnParams) (q : ColumnPolicies) (library completed : Bool) : ColumnPlan → DrawResult
  | .reject e => ⟨.error e, old, []⟩
  | .retain => ⟨.ok existing, old, []⟩
  | .clear => ⟨.ok .empty, saveColumn hash library p, [.munge, .invalidate, .deleteLines, .clean, .save]⟩
  | .rebuild d _ =>
    let actions : List Edit := [.munge] ++ (if d then [.delegate] else []) ++
      [.invalidate, .deleteLines, .draw]
    let result := if d then resolveDoubleColumn p q else resolveColumnBody p q
    match result with
    | .error e => ⟨.error e, expireColumn old, actions⟩
    | .ok r =>
      if completed then ⟨.ok r, saveColumn hash library p, actions ++ [.clean, .save]⟩
      else ⟨.error .childFailure, expireColumn old, actions⟩

def initializeColumn (m : String) (hash : ColumnHash) (old : ColumnCache) (existing : ColumnResolved)
    (p : ColumnParams) (q : ColumnPolicies) (library completed : Bool) : DrawResult :=
  drawColumn hash old existing p q library completed (planColumn m hash old p)

def renderedColumn : ColumnResolved → Graph
  | .empty => ⟨[], [], [], []⟩
  | .active c => columnGraph c

/-- Model the existing instance selected by reuse_block. Template comparison
    is a resolved case-insensitive comparison of normalized link sources. -/
structure ChildContext where
  parent : String
  searches : String → List SearchHit
  compatible : Nat → Bool
  forceExists : Bool
  forceValue : Bool
  cache : Nat → TapCache
  existing : Nat → Resolved

def selectChild (ctx : ChildContext) (name : String) : ReuseAction :=
  reuseChild ctx.parent name (ctx.searches name) ctx.compatible (ctx.forceExists && ctx.forceValue)

def requestTap (ctx : ChildContext) (hash : TapHash) (c : ColumnConfig) (i : Nat) :
    Option (Except ResolveError Resolved) :=
  let run (old : TapCache) (existing : Resolved) :=
    resolveFrontend "fir_tap_async" hash old existing (tapRequest c i) c.policies.tap
  match selectChild ctx (tapName i) with
  | .multiple => none
  | .configure id => some (run (ctx.cache id) (ctx.existing id))
  | _ => some (run {} .empty)


theorem graph_inventory (c : ColumnConfig) :
    columnGraph c = ⟨columnInputPorts c, columnOutputPorts c,
      tapNodes c ++ busNodes c ++ sumNodes c ++ enableNodes c,
      columnInputWires c ++ columnBypassWires c ++ columnSumWires c ++
        columnBusWires c ++ columnEnableWires c⟩ ∧
    renderedColumn (.active c) = columnGraph c := ⟨rfl,rfl⟩

theorem graph_ports (c : ColumnConfig) :
    let lanes (r j : String) := (List.range c.size).flatMap fun i =>
      [r ++ toString (i+1), j ++ toString (i+1)]
    (columnGraph c).inputs =
      (if c.busInput then (if c.doubled then ["dbus_in", "dbus_back_in"] else ["dbus_in"])
       else lanes "real" "imag" ++ (if c.doubled then lanes "real_back" "imag_back" else [])) ++
      (if c.asyncOps then ["dv"] else []) ∧
    (columnGraph c).outputs =
      (if c.busInput then (if c.doubled then ["dbus_out", "dbus_back_out"] else ["dbus_out"])
       else lanes "real_out" "imag_out" ++
         (if c.doubled then lanes "real_back_out" "imag_back_out" else [])) ++
      ["real_sum", "imag_sum"] := ⟨rfl, rfl⟩

theorem graph_taps (c : ColumnConfig) (i port : Nat) (s : String) :
    tapName i = "fir_tap" ++ toString (i+1) ∧ portRef s port = s ++ "/" ++ toString port ∧
    tapNodes c = (List.range c.size).map (fun k =>
      ⟨tapName k, "casper_library_downconverter/fir_tap_async",
       [("add_latency", toString (tapRequest c k).addLatency), ("mult_latency", toString c.multLatency),
        ("factor", reprStr (coeffText (tapRequest c k))),
        ("coeff_bit_width", toString c.coeffFormat.width), ("coeff_bin_pt", toString c.coeffFormat.point),
        ("dbl", if c.doubled then "on" else "off"), ("async", if c.asyncOps then "on" else "off")]⟩) :=
  ⟨rfl, rfl, rfl⟩

theorem graph_buses (c : ColumnConfig) :
    let nodes (expand pack : String) : List Node :=
      [⟨expand, "casper_library_flow_control/bus_expand",
        [("mode", "divisions of equal size"), ("outputNum", toString (2*c.size)),
         ("outputWidth", toString c.inputFormat.width), ("outputBinaryPt", toString c.inputFormat.point),
         ("outputArithmeticType", if c.inputFormat.signed then "1" else "0"),
         ("show_format", "off"), ("outputToWorkspace", "off")]⟩,
       ⟨pack, "casper_library_flow_control/bus_create", [("inputNum", toString (2*c.size))]⟩]
    busNodes c = (if c.busInput then nodes "inbus" "outbus" ++
      (if c.doubled then nodes "inbus_back" "outbus_back" else []) else []) ∧
    columnBusWires c = (if c.busInput then
      [("dbus_in/1", "inbus/1"), ("outbus/1", "dbus_out/1")] ++
      (if c.doubled then [("dbus_back_in/1","inbus_back/1"), ("outbus_back/1","dbus_back_out/1")] else [])
      else []) := ⟨rfl, rfl⟩

theorem graph_enables (c : ColumnConfig) :
    enableNodes c = (if c.asyncOps then
      ⟨"dv_in", "built-in/goto", [("GotoTag", "dv_in")]⟩ ::
        (List.range c.size).map (fun i =>
          ⟨"dv_in" ++ toString (i+1), "built-in/from", [("GotoTag", "dv_in")]⟩)
      else []) ∧
    columnEnableWires c = (if c.asyncOps then ("dv/1", "dv_in/1") ::
      (List.range c.size).map (fun i => (portRef ("dv_in" ++ toString (i+1)) 1,
        portRef (tapName i) (if c.doubled then 5 else 3))) else []) := by
  refine ⟨rfl, ?_⟩
  rfl

theorem graph_trees (c : ColumnConfig) :
    let tree (name : String) : Node := ⟨name, "casper_library_misc/adder_tree",
      [("n_inputs", toString c.size), ("dvalid_en", if c.asyncOps then "on" else "off"),
       ("csp_latency", toString c.addLatency), ("first_stage_hdl", c.firstStageHdl),
       ("adder_imp", c.adderImplementation)]⟩
    let one (name : String) : Node := ⟨name, "xbsIndex_r4/Constant",
      [("gui_display_data_type", "Fixed-point"), ("arith_type", "Unsigned"),
       ("const", "1"), ("n_bits", "1"), ("bin_pt", "0"), ("explicit_period", "on")]⟩
    sumNodes c = if 1 < c.size then
      [tree "adder_tree1", tree "adder_tree2", one "c1", one "c2",
       ⟨"term1","built-in/Terminator",[]⟩, ⟨"term2","built-in/Terminator",[]⟩]
      else [] := rfl

theorem graph_sums (c : ColumnConfig) :
    let realPort := if c.doubled then 5 else 3
    let imagPort := if c.doubled then 6 else 4
    let dataPort (i : Nat) := if c.asyncOps then i+3 else i+2
    columnSumWires c = if 1 < c.size then
      (List.range c.size).flatMap (fun i =>
        [(portRef (tapName i) realPort, portRef "adder_tree1" (dataPort i)),
         (portRef (tapName i) imagPort, portRef "adder_tree2" (dataPort i))]) ++
      [("adder_tree1/2","real_sum/1"), ("adder_tree2/2","imag_sum/1"),
       ("adder_tree1/1","term1/1"), ("adder_tree2/1","term2/1")] ++
      (if c.asyncOps then
        [("dv/1","adder_tree1/1"), ("dv/1","adder_tree2/1"),
         ("c1/1","adder_tree1/2"), ("c2/1","adder_tree2/2")]
       else [("c1/1","adder_tree1/1"), ("c2/1","adder_tree2/1")])
    else [(portRef "fir_tap1" realPort, "real_sum/1"),
          (portRef "fir_tap1" imagPort, "imag_sum/1")] := by
  cases hd : c.doubled <;> cases ha : c.asyncOps <;> simp [columnSumWires, hd, ha]

theorem graph_data (c : ColumnConfig) :
    let edge (bus scalar : String) (i offset : Nat) :=
      if c.busInput then portRef bus (2*i + offset + 1)
      else portRef (scalar ++ toString (i+1)) 1
    columnInputWires c = (List.range c.size).flatMap (fun i =>
      let j := c.size - 1 - i
      [(edge "inbus" "real" i 0, portRef (tapName i) 1),
       (edge "inbus" "imag" i 1, portRef (tapName i) 2)] ++
      (if c.doubled then [(edge "inbus_back" "real_back" j 0, portRef (tapName i) 3),
                         (edge "inbus_back" "imag_back" j 1, portRef (tapName i) 4)] else [])) ∧
    columnBypassWires c = (List.range c.size).flatMap (fun i =>
      let j := c.size - 1 - i
      [(portRef (tapName i) 1, edge "outbus" "real_out" i 0),
       (portRef (tapName i) 2, edge "outbus" "imag_out" i 1)] ++
      (if c.doubled then [(portRef (tapName i) 3, edge "outbus_back" "real_back_out" j 0),
                         (portRef (tapName i) 4, edge "outbus_back" "imag_back_out" j 1)] else [])) :=
  ⟨rfl,rfl⟩

theorem public_output_order (c : ColumnConfig) (o : ColumnOutput) :
    let pair (x : Pair) := [x.real, x.imag]
    let bus (xs : List Pair) := PublicValue.packed (2*c.size*c.inputFormat.width)
      (packBus c.inputFormat.width ((xs.flatMap pair).map (encodeField c.inputFormat)))
    columnPublicValues c o =
      (if c.busInput then [bus o.front] ++ (if c.doubled then [bus o.back] else [])
       else (o.front.flatMap pair).map PublicValue.scalar ++ (o.back.flatMap pair).map PublicValue.scalar) ++
      [.scalar o.sum.real, .scalar o.sum.imag] := rfl


/-- Child callback keys on the resolved fixed-point library path. Simulink
    supplies the class of evaluated checkboxes and the radio button value. -/
inductive Helper where
  | tree | expand | pack
  deriving DecidableEq, Repr

def helperDefaults : Helper → Args
  | .tree =>
    [("n_inputs", .num "double" 3), ("csp_latency", .num "double" 1),
     ("first_stage_hdl", .text "off"), ("adder_imp", .text "Fabric"),
     ("dvalid_en", .text "off"), ("floating_point", .text "off"),
     ("float_type", .text "single"), ("exp_width", .num "double" 8), ("frac_width", .num "double" 24)]
  | .expand =>
    [("mode", .text "divisions of equal size"), ("outputNum", .num "double" 2),
     ("outputWidth", .num "double" 8), ("outputBinaryPt", .num "double" 7),
     ("outputArithmeticType", .num "double" 1), ("outputToWorkspace", .text "off"),
     ("variablePrefix", .text "out"), ("outputToModelAsWell", .text "off"),
     ("block_version", .num "double" 1), ("draw_version", .num "double" 3)]
  | .pack => [("inputNum", .num "double" 2)]

def helperArgs (c : ColumnConfig) (checkbox : String) (radio : Arg) : Helper → Args
  | .tree =>
    [("n_inputs", .num "double" c.size), ("csp_latency", .num "double" c.addLatency),
     ("adder_imp", .text c.adderImplementation), ("dvalid_en", .num checkbox (if c.asyncOps then 1 else 0)),
     ("floating_point", .num checkbox 0), ("float_type", radio), ("exp_width", .num "double" 0),
     ("frac_width", .num "double" 0), ("first_stage_hdl", .text c.firstStageHdl)]
  | .expand =>
    [("mode", .text "divisions of equal size"), ("outputNum", .num "double" (2*c.size)),
     ("outputWidth", .num "double" c.inputFormat.width), ("outputBinaryPt", .num "double" c.inputFormat.point),
     ("outputArithmeticType", .num "double" (if c.inputFormat.signed then 1 else 0)),
     ("show_format", .text "off"), ("outputToWorkspace", .text "off"),
     ("variablePrefix", .text "out"), ("outputToModelAsWell", .text "on")]
  | .pack => [("inputNum", .num "double" (2*c.size))]

def helperKey (c : ColumnConfig) (checkbox : String) (radio : Arg) (k : Helper) : ColumnKey :=
  [("defaults", .defaults (helperDefaults k))] ++
    (if k = .tree then [("adder_tree_draw_version", .value (.num "double" 5)),
      ("draw_version", .value (.num "double" 3))] else []) ++
    (helperArgs c checkbox radio k).map (fun x => (x.1, .value x.2))

/-- Unlike a snapshot, an expanded bus's parameters form a record. Compare
    names independently of order and reject missing or extra fields. -/
def exactParameters (args saved : ColumnKey) : Bool :=
  saved.length == args.length && args.all (fun p => saved.lookup p.1 == some p.2)

def helperHit (hash : ColumnHash) (old : ColumnCache) (k : Helper) (key : ColumnKey) : Bool :=
  old.version == some 3 && old.state == some (hash key) && old.snapshot == some key &&
    (k != .expand || old.parameters.any (exactParameters key))

theorem helper_cache_iff (hash : ColumnHash) (old : ColumnCache) (k : Helper) (key : ColumnKey) :
    helperHit hash old k key = true ↔ old.version = some 3 ∧ old.state = some (hash key) ∧
    old.snapshot = some key ∧ (k ≠ .expand ∨ ∃ saved, old.parameters = some saved ∧
      saved.length = key.length ∧ ∀ kv ∈ key, saved.lookup kv.1 = some kv.2) := by
  cases h : old.parameters <;> simp [helperHit, h, exactParameters, and_assoc]

theorem helper_ordered_key (c : ColumnConfig) (box : String) (r : Arg) (k : Helper) :
    helperKey c box r k =
      ("defaults", .defaults (helperDefaults k)) ::
      ((if k = .tree then [("adder_tree_draw_version", Cell.value (.num "double" 5)),
        ("draw_version", Cell.value (.num "double" 3))] else []) ++
      (helperArgs c box r k).map (fun x => (x.1, Cell.value x.2))) := by
  cases k <;> rfl

theorem helper_fallbacks :
    helperDefaults .tree =
      [("n_inputs", .num "double" 3), ("csp_latency", .num "double" 1),
       ("first_stage_hdl", .text "off"), ("adder_imp", .text "Fabric"),
       ("dvalid_en", .text "off"), ("floating_point", .text "off"),
       ("float_type", .text "single"), ("exp_width", .num "double" 8), ("frac_width", .num "double" 24)] ∧
    helperDefaults .expand =
      [("mode", .text "divisions of equal size"), ("outputNum", .num "double" 2),
       ("outputWidth", .num "double" 8), ("outputBinaryPt", .num "double" 7),
       ("outputArithmeticType", .num "double" 1), ("outputToWorkspace", .text "off"),
       ("variablePrefix", .text "out"), ("outputToModelAsWell", .text "off"),
       ("block_version", .num "double" 1), ("draw_version", .num "double" 3)] ∧
    helperDefaults .pack = [("inputNum", .num "double" 2)] := ⟨rfl, rfl, rfl⟩

theorem helper_callback_order (c : ColumnConfig) (box : String) (r : Arg) :
    helperArgs c box r .tree =
      [("n_inputs", .num "double" c.size), ("csp_latency", .num "double" c.addLatency),
       ("adder_imp", .text c.adderImplementation), ("dvalid_en", .num box (if c.asyncOps then 1 else 0)),
       ("floating_point", .num box 0), ("float_type", r), ("exp_width", .num "double" 0),
       ("frac_width", .num "double" 0), ("first_stage_hdl", .text c.firstStageHdl)] ∧
    helperArgs c box r .expand =
      [("mode", .text "divisions of equal size"), ("outputNum", .num "double" (2*c.size)),
       ("outputWidth", .num "double" c.inputFormat.width), ("outputBinaryPt", .num "double" c.inputFormat.point),
       ("outputArithmeticType", .num "double" (if c.inputFormat.signed then 1 else 0)),
       ("show_format", .text "off"), ("outputToWorkspace", .text "off"),
       ("variablePrefix", .text "out"), ("outputToModelAsWell", .text "on")] ∧
    helperArgs c box r .pack = [("inputNum", .num "double" (2*c.size))] := ⟨rfl,rfl,rfl⟩

end CasperLean.FirColAsync
