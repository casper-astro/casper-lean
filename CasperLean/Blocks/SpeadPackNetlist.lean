import CasperLean.Blocks.SpeadPackConfig

namespace Casper.SpeadPack.Netlist

/-!
The resolved graph *after redraw* at mlib_devel@399af2db. The 58 fixed block
identities and 55 physical edges are read from the saved SPEAD subsystem;
`itemNodes` and `itemWires` implement the initializer's deletion/redraw loops.
Header identities are ordinal roles, with actual port number 3 + ordinal:
mask-derived hexadecimal port labels do not alter graph incidence. Goto/From
bindings are explicit `tag` edges with virtual port zero, never asserted to be
physical `add_line` edges. The source check independently binds these identities,
physical ports, tag names and branch conditions to the MATLAB/XML snapshots.

This module does not infer a complete graph from the initializer's cache guard:
that guard checks only a subset of the graph. A retained circuit needs a separate
full-graph invariant before these redraw theorems can be applied. Primitive
arithmetic and tick semantics remain those of the family execution model.
-/

inductive HeaderRole where
  | input | valueAssert | valueDelay | send | lowId | highId | idConcat
  | receive | wordConcat | wordAssert
  deriving DecidableEq, Repr

inductive Node where
  | fixed (name : String)
  | header (ordinal : Nat) (role : HeaderRole)
  | lengthCast | lengthZeros | lengthConcat
  deriving DecidableEq, Repr

inductive WireKind where
  | physical | tag
  deriving DecidableEq, Repr

structure Wire where
  kind : WireKind
  source : Node
  sourcePort : Nat
  target : Node
  targetPort : Nat
  deriving DecidableEq, Repr

/-- A real signal edge. Every source block in this subsystem has one output. -/
def signal (source target : Node) (targetPort : Nat) : Wire :=
  ⟨.physical, source, 1, target, targetPort⟩

/-- Named Goto/From resolution; port zero marks virtual rather than physical ports. -/
def tag (source target : Node) : Wire := ⟨.tag, source, 0, target, 0⟩

def fixedSignal (source target : String) (targetPort : Nat) : Wire :=
  signal (.fixed source) (.fixed target) targetPort

def wideId (c : Config) : Prop := 32 < c.wordBits - c.valueBits

instance instDecidableWideId (c : Config) : Decidable (wideId c) :=
  inferInstanceAs (Decidable (32 < c.wordBits - c.valueBits))

/-- Literal saved nodes remaining after the initializer removes generated headers. -/
def fixedNodes : List Node :=
  [.fixed "data64_ready",
   .fixed "data64_valid",
   .fixed "data64",
   .fixed "AddSub",
   .fixed "Assert17",
   .fixed "Assert18",
   .fixed "Assert5",
   .fixed "Assert6",
   .fixed "Assert7",
   .fixed "Concat",
   .fixed "Constant3",
   .fixed "Constant4",
   .fixed "Constant7",
   .fixed "Delay1",
   .fixed "Delay3",
   .fixed "From1",
   .fixed "From2",
   .fixed "From20",
   .fixed "From21",
   .fixed "From29",
   .fixed "From3",
   .fixed "From31",
   .fixed "From4",
   .fixed "From6",
   .fixed "From7",
   .fixed "From8",
   .fixed "Goto1",
   .fixed "Goto11",
   .fixed "Goto13",
   .fixed "Goto2",
   .fixed "Goto3",
   .fixed "Logical1",
   .fixed "Logical2",
   .fixed "Logical3",
   .fixed "Logical4",
   .fixed "Register1",
   .fixed "Register3",
   .fixed "Relational1",
   .fixed "Relational2",
   .fixed "assert_data",
   .fixed "data_ctr",
   .fixed "delay_data",
   .fixed "delay_data1",
   .fixed "delay_data2",
   .fixed "delay_valid",
   .fixed "edge_detect1",
   .fixed "edge_detect2",
   .fixed "hdr_ctr",
   .fixed "heap_addr_width",
   .fixed "item_id_width",
   .fixed "mainmux",
   .fixed "num_headers",
   .fixed "num_item_pts",
   .fixed "only_one",
   .fixed "data_out",
   .fixed "valid_out",
   .fixed "eof",
   .fixed "data_overflow"]

/-- Flattened saved physical lines, including every branch destination. -/
def fixedWires : List Wire :=
  [fixedSignal "Logical4" "data_overflow" 1,
   fixedSignal "From6" "Logical4" 2,
   fixedSignal "delay_data2" "delay_valid" 1,
   fixedSignal "delay_data1" "delay_data" 1,
   fixedSignal "Logical2" "Goto3" 1,
   fixedSignal "edge_detect2" "Register1" 2,
   fixedSignal "edge_detect2" "Logical2" 2,
   fixedSignal "Register1" "Logical2" 1,
   fixedSignal "Delay3" "eof" 1,
   fixedSignal "Relational1" "Delay3" 1,
   fixedSignal "AddSub" "Relational1" 2,
   fixedSignal "data_ctr" "Relational1" 1,
   fixedSignal "From2" "data_ctr" 1,
   fixedSignal "From1" "data_ctr" 2,
   fixedSignal "edge_detect1" "Register3" 2,
   fixedSignal "num_item_pts" "Concat" 6,
   fixedSignal "Assert18" "data_out" 1,
   fixedSignal "Assert17" "mainmux" 2,
   fixedSignal "From4" "assert_data" 1,
   fixedSignal "Logical1" "Goto11" 1,
   fixedSignal "Relational2" "Logical1" 1,
   fixedSignal "Register3" "Logical1" 2,
   fixedSignal "From7" "Register3" 1,
   fixedSignal "From7" "Register3" 3,
   fixedSignal "Delay1" "valid_out" 1,
   fixedSignal "Assert7" "delay_data2" 1,
   fixedSignal "Assert7" "edge_detect2" 1,
   fixedSignal "data64_valid" "Assert7" 1,
   fixedSignal "From29" "Logical3" 2,
   fixedSignal "From21" "Logical3" 1,
   fixedSignal "Logical3" "Delay1" 1,
   fixedSignal "Logical3" "Logical4" 1,
   fixedSignal "From20" "hdr_ctr" 1,
   fixedSignal "From8" "hdr_ctr" 2,
   fixedSignal "num_headers" "Relational2" 2,
   fixedSignal "data64_ready" "Assert5" 1,
   fixedSignal "Assert5" "Register1" 1,
   fixedSignal "Assert5" "Register1" 3,
   fixedSignal "Assert6" "delay_data1" 1,
   fixedSignal "data64" "Assert6" 1,
   fixedSignal "From31" "mainmux" 1,
   fixedSignal "hdr_ctr" "Goto1" 1,
   fixedSignal "hdr_ctr" "Relational2" 1,
   fixedSignal "mainmux" "Assert18" 1,
   fixedSignal "Constant7" "Concat" 5,
   fixedSignal "heap_addr_width" "Concat" 4,
   fixedSignal "item_id_width" "Concat" 3,
   fixedSignal "Constant4" "Concat" 2,
   fixedSignal "Constant3" "Concat" 1,
   fixedSignal "Concat" "Assert17" 1,
   fixedSignal "delay_data" "Goto2" 1,
   fixedSignal "delay_valid" "Goto13" 1,
   fixedSignal "delay_valid" "edge_detect1" 1,
   fixedSignal "only_one" "AddSub" 2,
   fixedSignal "From3" "AddSub" 1]

/-- Ten fixed From blocks bind to the five fixed Goto tags. `From3` binds
instead to dynamically generated `header_to4`, handled in `generatedWires`. -/
def fixedTags : List Wire :=
  [tag (.fixed "Goto13") (.fixed "From1"),
   tag (.fixed "Goto3") (.fixed "From2"),
   tag (.fixed "Goto3") (.fixed "From20"),
   tag (.fixed "Goto11") (.fixed "From21"),
   tag (.fixed "Goto13") (.fixed "From29"),
   tag (.fixed "Goto1") (.fixed "From31"),
   tag (.fixed "Goto2") (.fixed "From4"),
   tag (.fixed "Goto3") (.fixed "From6"),
   tag (.fixed "Goto3") (.fixed "From7"),
   tag (.fixed "Goto11") (.fixed "From8")]

/-- One-based item loop, including the wide-ID and item-four padding branches. -/
def itemNodes (c : Config) (i : Nat) : List Node :=
  [.header i .input, .header i .valueAssert, .header i .valueDelay,
   .header i .send, .header i .lowId, .header i .receive,
   .header i .wordConcat, .header i .wordAssert] ++
  (if wideId c then [.header i .highId, .header i .idConcat] else []) ++
  (if i = 4 then [.lengthCast] ++
    (if c.padBits = 0 then [] else [.lengthZeros, .lengthConcat]) else [])

/-- Generator order follows the two initializer loops. The input chain carries
all item values through its assertion, ctr+1 delay and local tag. -/
def itemWires (c : Config) (i : Nat) : List Wire :=
  [signal (.header i .input) (.header i .valueAssert) 1,
   signal (.header i .valueAssert) (.header i .valueDelay) 1,
   signal (.header i .valueDelay) (.header i .send) 1,
   tag (.header i .send) (.header i .receive),
   signal (.header i .wordConcat) (.header i .wordAssert) 1,
   signal (.header i .wordAssert) (.fixed "mainmux") (i + 2)] ++
  (if wideId c then
    [signal (.header i .highId) (.header i .idConcat) 1,
     signal (.header i .lowId) (.header i .idConcat) 2,
     signal (.header i .idConcat) (.header i .wordConcat) 1]
   else [signal (.header i .lowId) (.header i .wordConcat) 1]) ++
  (if i = 4 then
    [signal (.header i .receive) .lengthCast 1] ++
      (if c.padBits = 0 then [signal .lengthCast (.header i .wordConcat) 2]
       else [signal .lengthCast .lengthConcat 1,
             signal .lengthZeros .lengthConcat 2,
             signal .lengthConcat (.header i .wordConcat) 2])
   else [signal (.header i .receive) (.header i .wordConcat) 2])

/-- Complete node list emitted by a redraw; no stale saved item instance is retained. -/
def generatedNodes (c : Config) : List Node :=
  fixedNodes ++ (List.range c.headers).flatMap (fun j => itemNodes c (j + 1))

/-- Complete physical and explicitly resolved tag graph. The last physical line
is the rebuilt payload input at mux port num_headers + 3. -/
def generatedWires (c : Config) : List Wire :=
  fixedWires ++ fixedTags ++
  (List.range c.headers).flatMap (fun j => itemWires c (j + 1)) ++
  [tag (.header 4 .send) (.fixed "From3"),
   signal (.fixed "assert_data") (.fixed "mainmux") (c.headers + 3)]

structure Circuit where
  nodes : List Node
  wires : List Wire
  deriving DecidableEq, Repr

def generated (c : Config) : Circuit := ⟨generatedNodes c, generatedWires c⟩

/-- Independent requirements, grouped by public interfaces and signal role
rather than the saved block ordering or the generator's item-loop order. -/
def requiredFixedNodes : List Node :=
  (["data64_ready", "data64_valid", "data64", "data_out", "valid_out", "eof", "data_overflow"] ++
   ["Assert6", "delay_data1", "delay_data", "Goto2", "From4", "assert_data", "mainmux", "Assert18"] ++
   ["Assert7", "delay_data2", "delay_valid", "Goto13", "From1", "From29", "edge_detect1", "Logical3", "Delay1"] ++
   ["Assert5", "Register1", "edge_detect2", "Logical2", "Goto3", "From2", "From20", "From6", "From7"] ++
   ["Register3", "Logical1", "Goto11", "From8", "From21", "hdr_ctr", "num_headers", "Relational2", "Goto1", "From31"] ++
   ["From3", "only_one", "AddSub", "data_ctr", "Relational1", "Delay3"] ++
   ["Logical4"] ++
   ["Constant3", "Constant4", "item_id_width", "heap_addr_width", "Constant7", "num_item_pts", "Concat", "Assert17"]).map Node.fixed

/-- Independent physical/tag requirements grouped into the payload, validity,
start, header-control, EOF and SPEAD-word signal paths. -/
def requiredFixedWires : List Wire :=
  [fixedSignal "data64" "Assert6" 1,
   fixedSignal "Assert6" "delay_data1" 1,
   fixedSignal "delay_data1" "delay_data" 1,
   fixedSignal "delay_data" "Goto2" 1,
   tag (.fixed "Goto2") (.fixed "From4"),
   fixedSignal "From4" "assert_data" 1,
   fixedSignal "mainmux" "Assert18" 1,
   fixedSignal "Assert18" "data_out" 1,
   fixedSignal "data64_valid" "Assert7" 1,
   fixedSignal "Assert7" "delay_data2" 1,
   fixedSignal "delay_data2" "delay_valid" 1,
   fixedSignal "delay_valid" "Goto13" 1,
   fixedSignal "delay_valid" "edge_detect1" 1,
   tag (.fixed "Goto13") (.fixed "From1"),
   tag (.fixed "Goto13") (.fixed "From29"),
   fixedSignal "From1" "data_ctr" 2,
   fixedSignal "From29" "Logical3" 2,
   fixedSignal "data64_ready" "Assert5" 1,
   fixedSignal "Assert5" "Register1" 1,
   fixedSignal "Assert5" "Register1" 3,
   fixedSignal "Assert7" "edge_detect2" 1,
   fixedSignal "edge_detect2" "Register1" 2,
   fixedSignal "edge_detect2" "Logical2" 2,
   fixedSignal "Register1" "Logical2" 1,
   fixedSignal "Logical2" "Goto3" 1,
   tag (.fixed "Goto3") (.fixed "From2"),
   tag (.fixed "Goto3") (.fixed "From20"),
   tag (.fixed "Goto3") (.fixed "From6"),
   tag (.fixed "Goto3") (.fixed "From7"),
   fixedSignal "From2" "data_ctr" 1,
   fixedSignal "From20" "hdr_ctr" 1,
   fixedSignal "From6" "Logical4" 2,
   fixedSignal "From7" "Register3" 1,
   fixedSignal "From7" "Register3" 3,
   fixedSignal "edge_detect1" "Register3" 2,
   fixedSignal "Register3" "Logical1" 2,
   fixedSignal "Relational2" "Logical1" 1,
   fixedSignal "Logical1" "Goto11" 1,
   tag (.fixed "Goto11") (.fixed "From8"),
   tag (.fixed "Goto11") (.fixed "From21"),
   fixedSignal "From8" "hdr_ctr" 2,
   fixedSignal "hdr_ctr" "Relational2" 1,
   fixedSignal "num_headers" "Relational2" 2,
   fixedSignal "hdr_ctr" "Goto1" 1,
   tag (.fixed "Goto1") (.fixed "From31"),
   fixedSignal "From31" "mainmux" 1,
   fixedSignal "From21" "Logical3" 1,
   fixedSignal "Logical3" "Delay1" 1,
   fixedSignal "Delay1" "valid_out" 1,
   fixedSignal "Logical3" "Logical4" 1,
   fixedSignal "Logical4" "data_overflow" 1,
   fixedSignal "From3" "AddSub" 1,
   fixedSignal "only_one" "AddSub" 2,
   fixedSignal "AddSub" "Relational1" 2,
   fixedSignal "data_ctr" "Relational1" 1,
   fixedSignal "Relational1" "Delay3" 1,
   fixedSignal "Delay3" "eof" 1,
   fixedSignal "Constant3" "Concat" 1,
   fixedSignal "Constant4" "Concat" 2,
   fixedSignal "item_id_width" "Concat" 3,
   fixedSignal "heap_addr_width" "Concat" 4,
   fixedSignal "Constant7" "Concat" 5,
   fixedSignal "num_item_pts" "Concat" 6,
   fixedSignal "Concat" "Assert17" 1,
   fixedSignal "Assert17" "mainmux" 2]

/-- Every generated item role, including optional nodes, is independently required. -/
structure HeaderNodesPresent (c : Config) (i : Nat) (g : Circuit) : Prop where
  input : .header i .input ∈ g.nodes
  assertion : .header i .valueAssert ∈ g.nodes
  delay : .header i .valueDelay ∈ g.nodes
  send : .header i .send ∈ g.nodes
  receive : .header i .receive ∈ g.nodes
  low : .header i .lowId ∈ g.nodes
  concat : .header i .wordConcat ∈ g.nodes
  outputAssertion : .header i .wordAssert ∈ g.nodes
  wide : wideId c → .header i .highId ∈ g.nodes ∧ .header i .idConcat ∈ g.nodes
  fourth : i = 4 → .lengthCast ∈ g.nodes
  padding : i = 4 → c.padBits ≠ 0 → .lengthZeros ∈ g.nodes ∧ .lengthConcat ∈ g.nodes

/-- Port-sensitive requirements independent of the generator's list construction. -/
structure HeaderConnected (c : Config) (i : Nat) (g : Circuit) : Prop where
  inputAssertion : signal (.header i .input) (.header i .valueAssert) 1 ∈ g.wires
  assertionDelay : signal (.header i .valueAssert) (.header i .valueDelay) 1 ∈ g.wires
  delayTag : signal (.header i .valueDelay) (.header i .send) 1 ∈ g.wires
  valueTag : tag (.header i .send) (.header i .receive) ∈ g.wires
  outputAssertion : signal (.header i .wordConcat) (.header i .wordAssert) 1 ∈ g.wires
  mux : signal (.header i .wordAssert) (.fixed "mainmux") (i + 2) ∈ g.wires
  narrowId : ¬ wideId c → signal (.header i .lowId) (.header i .wordConcat) 1 ∈ g.wires
  wideId : Netlist.wideId c →
    signal (.header i .highId) (.header i .idConcat) 1 ∈ g.wires ∧
    signal (.header i .lowId) (.header i .idConcat) 2 ∈ g.wires ∧
    signal (.header i .idConcat) (.header i .wordConcat) 1 ∈ g.wires
  ordinaryValue : i ≠ 4 → signal (.header i .receive) (.header i .wordConcat) 2 ∈ g.wires
  lengthCast : i = 4 → signal (.header i .receive) .lengthCast 1 ∈ g.wires
  zeroPad : i = 4 → c.padBits = 0 → signal .lengthCast (.header i .wordConcat) 2 ∈ g.wires
  positivePad : i = 4 → c.padBits ≠ 0 →
    signal .lengthCast .lengthConcat 1 ∈ g.wires ∧
    signal .lengthZeros .lengthConcat 2 ∈ g.wires ∧
    signal .lengthConcat (.header i .wordConcat) 2 ∈ g.wires

/-- Coverage is not a self-equality: each field is an independently stated node,
wire, port or branch requirement. Endpoint closure also forbids dangling wires. -/
structure Complete (c : Config) (g : Circuit) : Prop where
  fixedNodes : ∀ n ∈ requiredFixedNodes, n ∈ g.nodes
  fixedWires : ∀ w ∈ requiredFixedWires, w ∈ g.wires
  headerNodes : ∀ i, 1 ≤ i → i ≤ c.headers → HeaderNodesPresent c i g
  headerWires : ∀ i, 1 ≤ i → i ≤ c.headers → HeaderConnected c i g
  lengthFeedback : tag (.header 4 .send) (.fixed "From3") ∈ g.wires
  payloadMux : signal (.fixed "assert_data") (.fixed "mainmux") (c.headers + 3) ∈ g.wires
  endpoints : ∀ w ∈ g.wires, w.source ∈ g.nodes ∧ w.target ∈ g.nodes

/-- Closed comparison of independent saved-node inventory and interface requirements. -/
theorem required_fixed_nodes_present :
    ∀ n ∈ requiredFixedNodes, n ∈ fixedNodes := by decide

theorem every_fixed_node_required :
    ∀ n ∈ fixedNodes, n ∈ requiredFixedNodes := by decide

/-- Every saved physical branch and every fixed tag is covered by the independent spec. -/
theorem required_fixed_wires_present :
    ∀ w ∈ requiredFixedWires, w ∈ fixedWires ++ fixedTags := by decide

theorem every_fixed_wire_required :
    ∀ w ∈ fixedWires ++ fixedTags, w ∈ requiredFixedWires := by decide

theorem fixed_nodes_count : fixedNodes.length = 58 := by decide

theorem fixed_physical_edges_count : fixedWires.length = 55 := by decide

theorem fixed_tag_edges_count : fixedTags.length = 10 := by decide

theorem fixed_node_in_generated (c : Config) (n : Node) (h : n ∈ fixedNodes) :
    n ∈ generatedNodes c := by simp [generatedNodes, h]

theorem fixed_wire_in_generated (c : Config) (w : Wire)
    (h : w ∈ fixedWires ++ fixedTags) : w ∈ generatedWires c := by
  rcases List.mem_append.mp h with h | h <;> simp [generatedWires, h]

theorem item_node_in_generated (c : Config) (i : Nat)
    (hi : 1 ≤ i) (hn : i ≤ c.headers) (n : Node) (h : n ∈ itemNodes c i) :
    n ∈ generatedNodes c := by
  have hj : i - 1 ∈ List.range c.headers := List.mem_range.mpr (by omega)
  have hs : i - 1 + 1 = i := by omega
  have hm : n ∈ (List.range c.headers).flatMap (fun j => itemNodes c (j + 1)) :=
    List.mem_flatMap.mpr ⟨i - 1, hj, by simpa only [hs] using h⟩
  simp only [generatedNodes, List.mem_append, hm, or_true]

theorem item_wire_in_generated (c : Config) (i : Nat)
    (hi : 1 ≤ i) (hn : i ≤ c.headers) (w : Wire) (h : w ∈ itemWires c i) :
    w ∈ generatedWires c := by
  have hj : i - 1 ∈ List.range c.headers := List.mem_range.mpr (by omega)
  have hs : i - 1 + 1 = i := by omega
  have hm : w ∈ (List.range c.headers).flatMap (fun j => itemWires c (j + 1)) :=
    List.mem_flatMap.mpr ⟨i - 1, hj, by simpa only [hs] using h⟩
  simp only [generatedWires, List.mem_append, hm, or_true, true_or]

/-- Arbitrary legal ordinal: all input, assert, delay, tag and output roles exist,
with exactly the optional role requirements of the two source branches. -/
theorem generated_header_nodes (c : Config) (i : Nat)
    (hi : 1 ≤ i) (hn : i ≤ c.headers) : HeaderNodesPresent c i (generated c) := by
  have put (n : Node) (h : n ∈ itemNodes c i) : n ∈ (generated c).nodes :=
    item_node_in_generated c i hi hn n h
  constructor
  · exact put _ (by simp [itemNodes])
  · exact put _ (by simp [itemNodes])
  · exact put _ (by simp [itemNodes])
  · exact put _ (by simp [itemNodes])
  · exact put _ (by simp [itemNodes])
  · exact put _ (by simp [itemNodes])
  · exact put _ (by simp [itemNodes])
  · exact put _ (by simp [itemNodes])
  · intro hw
    exact ⟨put _ (by simp [itemNodes, hw]), put _ (by simp [itemNodes, hw])⟩
  · intro h4
    exact put _ (by simp [itemNodes, h4])
  · intro h4 hp
    exact ⟨put _ (by simp [itemNodes, h4, hp]), put _ (by simp [itemNodes, h4, hp])⟩

/-- Arbitrary legal ordinal: every internal port connection is required; neither
assertions nor the delay/Goto/From path may be bypassed or silently disconnected. -/
theorem generated_header_connections (c : Config) (i : Nat)
    (hi : 1 ≤ i) (hn : i ≤ c.headers) : HeaderConnected c i (generated c) := by
  have put (w : Wire) (h : w ∈ itemWires c i) : w ∈ (generated c).wires :=
    item_wire_in_generated c i hi hn w h
  constructor
  · exact put _ (by simp [itemWires])
  · exact put _ (by simp [itemWires])
  · exact put _ (by simp [itemWires])
  · exact put _ (by simp [itemWires])
  · exact put _ (by simp [itemWires])
  · exact put _ (by simp [itemWires])
  · intro hw
    exact put _ (by simp [itemWires, hw])
  · intro hw
    exact ⟨put _ (by simp [itemWires, hw]), put _ (by simp [itemWires, hw]),
      put _ (by simp [itemWires, hw])⟩
  · intro h4
    exact put _ (by simp [itemWires, h4])
  · intro h4
    exact put _ (by simp [itemWires, h4])
  · intro h4 hp
    exact put _ (by simp [itemWires, h4, hp])
  · intro h4 hp
    exact ⟨put _ (by simp [itemWires, h4, hp]), put _ (by simp [itemWires, h4, hp]),
      put _ (by simp [itemWires, h4, hp])⟩

theorem fixed_endpoints_present :
    ∀ w ∈ fixedWires ++ fixedTags, w.source ∈ fixedNodes ∧ w.target ∈ fixedNodes := by
  decide

/-- Local endpoint closure covers both wide/narrow IDs and both fourth-item pad branches. -/
theorem item_endpoints_present (c : Config) (i : Nat) :
    ∀ w ∈ itemWires c i,
      w.source ∈ itemNodes c i ++ fixedNodes ∧ w.target ∈ itemNodes c i ++ fixedNodes := by
  by_cases hw : wideId c <;> by_cases h4 : i = 4 <;> by_cases hp : c.padBits = 0 <;>
    simp [itemWires, itemNodes, hw, h4, hp, signal, tag, fixedNodes]

/-- Every emitted physical or virtual edge has two emitted endpoint nodes.
The compulsory fourth item exists throughout the legal header-count domain. -/
theorem generated_endpoints_present (c : Config) (h : 5 ≤ c.headers) :
    ∀ w ∈ generatedWires c, w.source ∈ generatedNodes c ∧ w.target ∈ generatedNodes c := by
  intro w hw
  simp only [generatedWires, List.mem_append, List.mem_flatMap, List.mem_cons,
    List.mem_nil_iff, or_false, or_assoc] at hw
  rcases hw with hf | ht | ⟨j, hj, hiw⟩ | rfl | rfl
  · have ends := fixed_endpoints_present w (List.mem_append.mpr (.inl hf))
    exact ⟨fixed_node_in_generated c _ ends.1, fixed_node_in_generated c _ ends.2⟩
  · have ends := fixed_endpoints_present w (List.mem_append.mpr (.inr ht))
    exact ⟨fixed_node_in_generated c _ ends.1, fixed_node_in_generated c _ ends.2⟩
  · have hj' : j < c.headers := List.mem_range.mp hj
    have put (n : Node) (hn : n ∈ itemNodes c (j + 1) ++ fixedNodes) :
        n ∈ generatedNodes c := by
      rcases List.mem_append.mp hn with ha | hb
      · exact item_node_in_generated c (j + 1) (by omega) (by omega) n ha
      · exact fixed_node_in_generated c n hb
    have ends := item_endpoints_present c (j + 1) w hiw
    exact ⟨put _ ends.1, put _ ends.2⟩
  · exact ⟨(generated_header_nodes c 4 (by decide) (by omega)).send,
      fixed_node_in_generated c _ (by simp [fixedNodes, tag])⟩
  · exact ⟨fixed_node_in_generated c _ (by simp [fixedNodes, signal]),
      fixed_node_in_generated c _ (by simp [fixedNodes, signal])⟩

/-- Complete structural redraw contract over every permitted header count and
both width/padding branches. The specification contains all fixed and dynamic
nodes and port-sensitive edges, rather than equating a graph to itself. -/
theorem generated_netlist_complete (c : Config) (h : 5 ≤ c.headers) :
    Complete c (generated c) := by
  constructor
  · intro n hn
    exact fixed_node_in_generated c n (required_fixed_nodes_present n hn)
  · intro w hw
    exact fixed_wire_in_generated c w (required_fixed_wires_present w hw)
  · exact generated_header_nodes c
  · exact generated_header_connections c
  · simp [generated, generatedWires]
  · simp [generated, generatedWires]
  · exact generated_endpoints_present c h

theorem encodable_generated_netlist_complete (c : Config) (h : Encodable c) :
    Complete c (generated c) := by
  rcases h with ⟨_, hh, _⟩
  exact generated_netlist_complete c hh

/-- Structural influence along one or more signal/tag edges; no timing, Boolean
sensitization or valid/EOF gating claim is smuggled into graph reachability. -/
inductive Reaches (g : Circuit) : Node → Node → Prop where
  | edge {w : Wire} (h : w ∈ g.wires) : Reaches g w.source w.target
  | trans {a b d : Node} : Reaches g a b → Reaches g b d → Reaches g a d

/-- A complete graph must route every input item through its full assertion,
delay/tag and (for item four) byte-conversion path to the public data output. -/
theorem complete_header_reaches_output (c : Config) (g : Circuit)
    (h : Complete c g) (i : Nat) (hi : 1 ≤ i) (hn : i ≤ c.headers) :
    Reaches g (.header i .input) (.fixed "data_out") := by
  have item := h.headerWires i hi hn
  have start : Reaches g (.header i .input) (.header i .receive) :=
    .trans (.edge item.inputAssertion)
      (.trans (.edge item.assertionDelay) (.trans (.edge item.delayTag) (.edge item.valueTag)))
  have value : Reaches g (.header i .receive) (.header i .wordConcat) := by
    by_cases h4 : i = 4
    · apply Reaches.trans (.edge (item.lengthCast h4))
      by_cases hp : c.padBits = 0
      · exact .edge (item.zeroPad h4 hp)
      · have pad := item.positivePad h4 hp
        exact .trans (.edge pad.1) (.edge pad.2.2)
    · exact .edge (item.ordinaryValue h4)
  have output : Reaches g (.header i .wordConcat) (.fixed "data_out") :=
    .trans (.edge item.outputAssertion) (.trans (.edge item.mux)
      (.trans (.edge (h.fixedWires _ (by decide :
        fixedSignal "mainmux" "Assert18" 1 ∈ requiredFixedWires)))
        (.edge (h.fixedWires _ (by decide :
          fixedSignal "Assert18" "data_out" 1 ∈ requiredFixedWires)))))
  exact .trans start (.trans value output)

/-- Low ID bits always reach the selected item word; wide IDs additionally route
the high constant into concat port 1 and the low constant into concat port 2. -/
theorem complete_id_halves_reach_mux (c : Config) (g : Circuit)
    (h : Complete c g) (i : Nat) (hi : 1 ≤ i) (hn : i ≤ c.headers) :
    Reaches g (.header i .lowId) (.fixed "mainmux") ∧
    (wideId c → Reaches g (.header i .highId) (.fixed "mainmux")) := by
  have item := h.headerWires i hi hn
  have output : Reaches g (.header i .wordConcat) (.fixed "mainmux") :=
    .trans (.edge item.outputAssertion) (.edge item.mux)
  constructor
  · apply Reaches.trans (b := .header i .wordConcat) _ output
    by_cases hw : wideId c
    · have ids := item.wideId hw
      exact .trans (.edge ids.2.1) (.edge ids.2.2)
    · exact .edge (item.narrowId hw)
  · intro hw
    have ids := item.wideId hw
    exact .trans (.edge ids.1) (.trans (.edge ids.2.2) output)

/-- Payload, validity, length feedback and start/overflow all terminate at their
actual public output ports; the unchanged early-header EOF defect is not hidden. -/
theorem complete_public_outputs_connected (c : Config) (g : Circuit)
    (h : Complete c g) (hh : 5 ≤ c.headers) :
    Reaches g (.fixed "data64") (.fixed "data_out") ∧
    Reaches g (.fixed "data64_valid") (.fixed "valid_out") ∧
    Reaches g (.header 4 .input) (.fixed "eof") ∧
    Reaches g (.fixed "data64_ready") (.fixed "data_overflow") := by
  have edge (a b : String) (p : Nat) (hw : fixedSignal a b p ∈ requiredFixedWires) :
      Reaches g (.fixed a) (.fixed b) := .edge (h.fixedWires _ hw)
  have binding (a b : String) (hw : tag (.fixed a) (.fixed b) ∈ requiredFixedWires) :
      Reaches g (.fixed a) (.fixed b) := .edge (h.fixedWires _ hw)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact .trans (edge "data64" "Assert6" 1 (by decide))
      (.trans (edge "Assert6" "delay_data1" 1 (by decide))
      (.trans (edge "delay_data1" "delay_data" 1 (by decide))
      (.trans (edge "delay_data" "Goto2" 1 (by decide))
      (.trans (binding "Goto2" "From4" (by decide))
      (.trans (edge "From4" "assert_data" 1 (by decide))
      (.trans (.edge h.payloadMux)
      (.trans (edge "mainmux" "Assert18" 1 (by decide))
        (edge "Assert18" "data_out" 1 (by decide)))))))))
  · exact .trans (edge "data64_valid" "Assert7" 1 (by decide))
      (.trans (edge "Assert7" "delay_data2" 1 (by decide))
      (.trans (edge "delay_data2" "delay_valid" 1 (by decide))
      (.trans (edge "delay_valid" "Goto13" 1 (by decide))
      (.trans (binding "Goto13" "From29" (by decide))
      (.trans (edge "From29" "Logical3" 2 (by decide))
      (.trans (edge "Logical3" "Delay1" 1 (by decide))
        (edge "Delay1" "valid_out" 1 (by decide))))))))
  · have item := h.headerWires 4 (by decide) (by omega)
    exact .trans (.edge item.inputAssertion)
      (.trans (.edge item.assertionDelay)
      (.trans (.edge item.delayTag)
      (.trans (.edge h.lengthFeedback)
      (.trans (edge "From3" "AddSub" 1 (by decide))
      (.trans (edge "AddSub" "Relational1" 2 (by decide))
      (.trans (edge "Relational1" "Delay3" 1 (by decide))
        (edge "Delay3" "eof" 1 (by decide))))))))
  · exact .trans (edge "data64_ready" "Assert5" 1 (by decide))
      (.trans (edge "Assert5" "Register1" 1 (by decide))
      (.trans (edge "Register1" "Logical2" 1 (by decide))
      (.trans (edge "Logical2" "Goto3" 1 (by decide))
      (.trans (binding "Goto3" "From6" (by decide))
      (.trans (edge "From6" "Logical4" 2 (by decide))
        (edge "Logical4" "data_overflow" 1 (by decide)))))))

/-- Every arbitrary legal header input in the generated redraw reaches data_out. -/
theorem generated_header_reaches_output (c : Config) (h : 5 ≤ c.headers)
    (i : Nat) (hi : 1 ≤ i) (hn : i ≤ c.headers) :
    Reaches (generated c) (.header i .input) (.fixed "data_out") :=
  complete_header_reaches_output c (generated c) (generated_netlist_complete c h) i hi hn

/-- Connectivity of all four public outputs, uniformly over every legal header count. -/
theorem generated_public_outputs_connected (c : Config) (h : 5 ≤ c.headers) :
    Reaches (generated c) (.fixed "data64") (.fixed "data_out") ∧
    Reaches (generated c) (.fixed "data64_valid") (.fixed "valid_out") ∧
    Reaches (generated c) (.header 4 .input) (.fixed "eof") ∧
    Reaches (generated c) (.fixed "data64_ready") (.fixed "data_overflow") :=
  complete_public_outputs_connected c (generated c) (generated_netlist_complete c h) h

end Casper.SpeadPack.Netlist
