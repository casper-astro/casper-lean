import CasperLean.Blocks.SpeadUnpackConfig

namespace Casper.Blocks.SpeadUnpack.Netlist

/-!
Complete resolved redraw graph at mlib_devel@399af2db. Its fixed portion is the
saved subsystem after generated header/mode nodes and the obsolete word-count
comparison edge are removed. Ordinal header identities stand for the source's
mask-derived labels; `Config.valuePort` and `Config.itemErrorPort` supply public
output numbering. Virtual Goto/From links are distinguished from physical lines.

The fixed callback appends three zero bits to the full word counter and compares
the resulting bytes directly with the delayed, unsliced item-four value. No
Convert or truncating cast is inserted on either comparator operand. The combined
mode length error passes through an explicit one-cycle Delay before its OR input.
Arithmetic/timing properties are proved by the separate register-machine model;
here independent node, port and routing requirements bind the entire graph.

These are redraw guarantees. The cache guard checks only a subset of wiring, so
a cache hit alone cannot establish this complete structural invariant. As in the
saved template, the unchanged startup behaviour remains visible to the temporal
model. Primitive and cleanup interpretation retain the disclosed source boundary.
-/

inductive HeaderRole where
  | receive | lowId | highId | idConcat | register | valueDelay
  | valueSlice | idSlice | compare | valueOutput | errorOutput
  deriving DecidableEq, Repr

inductive ModeRole where
  | lengthDelay | errorOr | eofFrom | errorGate | combinedOutput
  | firstErrorOutput | lengthErrorOutput
  deriving DecidableEq, Repr

inductive Node where
  | fixed (name : String)
  | header (ordinal : Nat) (role : HeaderRole)
  | mode (role : ModeRole)
  | bytePad | byteConcat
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

def signal (source target : Node) (targetPort : Nat) : Wire :=
  ⟨.physical, source, 1, target, targetPort⟩

/-- Virtual tag edges have port zero and are not physical add_line calls. -/
def tag (source target : Node) : Wire := ⟨.tag, source, 0, target, 0⟩

def fixedSignal (source target : String) (targetPort : Nat) : Wire :=
  signal (.fixed source) (.fixed target) targetPort

def wideId (c : Config) : Prop := 32 < c.idBits

instance instDecidableWideId (c : Config) : Decidable (wideId c) :=
  inferInstanceAs (Decidable (32 < c.idBits))

/-- Saved nodes untouched by the initializer's generated-header and mode cleanup. -/
def fixedNodes : List Node :=
  [.fixed "pkt_data",
   .fixed "pkt_valid",
   .fixed "pkt_eof",
   .fixed "Assert1",
   .fixed "Assert5",
   .fixed "Assert6",
   .fixed "Assert7",
   .fixed "Constant3",
   .fixed "Constant4",
   .fixed "Constant7",
   .fixed "Delay1",
   .fixed "Delay2",
   .fixed "Delay3",
   .fixed "Delay4",
   .fixed "From1",
   .fixed "From10",
   .fixed "From11",
   .fixed "From12",
   .fixed "From2",
   .fixed "From3",
   .fixed "From4",
   .fixed "From6",
   .fixed "From8",
   .fixed "From9",
   .fixed "Goto1",
   .fixed "Goto14",
   .fixed "Goto2",
   .fixed "Goto3",
   .fixed "Goto4",
   .fixed "Goto5",
   .fixed "Goto6",
   .fixed "Goto9",
   .fixed "Inverter",
   .fixed "Logical",
   .fixed "Logical1",
   .fixed "Logical2",
   .fixed "Register",
   .fixed "Relational",
   .fixed "badpktand",
   .fixed "check_datalen",
   .fixed "data_ctr",
   .fixed "delay",
   .fixed "delay1",
   .fixed "delay4",
   .fixed "delay5",
   .fixed "delay_one",
   .fixed "edge_detect1",
   .fixed "edge_detect2",
   .fixed "edge_detect3",
   .fixed "from",
   .fixed "from_gbe_data",
   .fixed "hdr_chk",
   .fixed "hdr_ctr",
   .fixed "header_one",
   .fixed "heap_addr_width",
   .fixed "item_id_width",
   .fixed "num_headers",
   .fixed "num_item_pts",
   .fixed "reg_hdr_one",
   .fixed "pkt_start",
   .fixed "data64",
   .fixed "valid64",
   .fixed "eof64"]

/-- Saved physical lines surviving redraw; the legacy data_ctr-to-comparator
line is intentionally absent and is replaced by `byteWires`. -/
def fixedWires : List Wire :=
  [fixedSignal "delay" "data64" 1,
   fixedSignal "Logical1" "delay4" 1,
   fixedSignal "delay5" "Goto6" 1,
   fixedSignal "delay5" "eof64" 1,
   fixedSignal "delay4" "valid64" 1,
   fixedSignal "From11" "delay5" 1,
   fixedSignal "Delay4" "Goto9" 1,
   fixedSignal "Delay2" "Goto14" 1,
   fixedSignal "Delay1" "edge_detect3" 1,
   fixedSignal "From12" "Logical2" 2,
   fixedSignal "Logical2" "hdr_ctr" 2,
   fixedSignal "Logical2" "Goto5" 1,
   fixedSignal "From3" "Logical2" 1,
   fixedSignal "edge_detect3" "Goto2" 1,
   fixedSignal "From1" "Logical1" 1,
   fixedSignal "Inverter" "Logical1" 2,
   fixedSignal "From2" "Register" 2,
   fixedSignal "From10" "delay1" 1,
   fixedSignal "Delay3" "badpktand" 2,
   fixedSignal "From9" "Delay3" 1,
   fixedSignal "From8" "data_ctr" 2,
   fixedSignal "From4" "data_ctr" 1,
   fixedSignal "From4" "Inverter" 1,
   fixedSignal "from_gbe_data" "delay" 1,
   fixedSignal "Logical" "Goto3" 1,
   fixedSignal "Logical" "edge_detect2" 1,
   fixedSignal "Register" "Logical" 2,
   fixedSignal "edge_detect2" "Goto4" 1,
   fixedSignal "Relational" "Logical" 1,
   fixedSignal "num_headers" "Relational" 2,
   fixedSignal "hdr_ctr" "Relational" 1,
   fixedSignal "From6" "hdr_ctr" 1,
   fixedSignal "From6" "Register" 1,
   fixedSignal "From6" "Register" 3,
   fixedSignal "Assert6" "edge_detect1" 1,
   fixedSignal "Assert6" "Delay1" 1,
   fixedSignal "Assert7" "Delay2" 1,
   fixedSignal "Assert5" "Delay4" 1,
   fixedSignal "edge_detect1" "Goto1" 1,
   fixedSignal "pkt_eof" "Assert6" 1,
   fixedSignal "pkt_data" "Assert5" 1,
   fixedSignal "pkt_valid" "Assert7" 1,
   fixedSignal "from" "reg_hdr_one" 2,
   fixedSignal "reg_hdr_one" "delay_one" 1,
   fixedSignal "header_one" "Assert1" 1,
   fixedSignal "Constant3" "header_one" 1,
   fixedSignal "Constant4" "header_one" 2,
   fixedSignal "item_id_width" "header_one" 3,
   fixedSignal "heap_addr_width" "header_one" 4,
   fixedSignal "Constant7" "header_one" 5,
   fixedSignal "Assert1" "hdr_chk" 2,
   fixedSignal "delay1" "pkt_start" 1,
   fixedSignal "num_item_pts" "header_one" 6,
   fixedSignal "delay_one" "hdr_chk" 1,
   fixedSignal "check_datalen" "badpktand" 1]

/-- Fixed virtual bindings; item capture enables and the combined EOF tag are
emitted by their owning item/mode graph fragments. -/
def fixedTags : List Wire :=
  [tag (.fixed "Goto14") (.fixed "From1"),
   tag (.fixed "Goto4") (.fixed "From10"),
   tag (.fixed "Goto2") (.fixed "From11"),
   tag (.fixed "Goto14") (.fixed "From12"),
   tag (.fixed "Goto4") (.fixed "From2"),
   tag (.fixed "Goto3") (.fixed "From3"),
   tag (.fixed "Goto3") (.fixed "From4"),
   tag (.fixed "Goto1") (.fixed "From6"),
   tag (.fixed "Goto14") (.fixed "From8"),
   tag (.fixed "Goto2") (.fixed "From9"),
   tag (.fixed "Goto5") (.fixed "from"),
   tag (.fixed "Goto9") (.fixed "from_gbe_data")]

def modeNodes (c : Config) : List Node :=
  if c.combineErrors then
    [.mode .lengthDelay, .mode .errorOr, .mode .eofFrom,
     .mode .errorGate, .mode .combinedOutput]
  else [.mode .firstErrorOutput, .mode .lengthErrorOutput]

/-- Combined length mismatches have their own Delay and OR input; split mode
has distinct first-word and packet-length public outputs. -/
def modeWires (c : Config) : List Wire :=
  if c.combineErrors then
    [signal (.fixed "badpktand") (.mode .lengthDelay) 1,
     signal (.mode .lengthDelay) (.mode .errorOr) 1,
     signal (.fixed "hdr_chk") (.mode .errorOr) 2,
     signal (.mode .errorOr) (.mode .errorGate) 1,
     signal (.mode .eofFrom) (.mode .errorGate) 2,
     signal (.mode .errorGate) (.mode .combinedOutput) 1,
     tag (.fixed "Goto6") (.mode .eofFrom)]
  else
    [signal (.fixed "badpktand") (.mode .lengthErrorOutput) 1,
     signal (.fixed "hdr_chk") (.mode .firstErrorOutput) 1]

def itemNodes (c : Config) (i : Nat) : List Node :=
  [.header i .receive, .header i .lowId, .header i .register,
   .header i .valueDelay, .header i .valueSlice, .header i .idSlice,
   .header i .compare, .header i .valueOutput] ++
  (if wideId c then [.header i .highId, .header i .idConcat] else []) ++
  (if c.combineErrors then [] else [.header i .errorOutput])

/-- Per-item branches and tags independent of the neighbouring capture register. -/
def itemCoreWires (c : Config) (i : Nat) : List Wire :=
  [signal (.header i .receive) (.header i .register) 2,
   signal (.header i .register) (.header i .idSlice) 1,
   signal (.header i .register) (.header i .valueSlice) 1,
   signal (.header i .idSlice) (.header i .compare) 1,
   signal (.header i .valueSlice) (.header i .valueDelay) 1,
   signal (.header i .valueDelay) (.header i .valueOutput) 1,
   tag (.fixed "Goto5") (.header i .receive)] ++
  (if wideId c then
    [signal (.header i .highId) (.header i .idConcat) 1,
     signal (.header i .lowId) (.header i .idConcat) 2,
     signal (.header i .idConcat) (.header i .compare) 2]
   else [signal (.header i .lowId) (.header i .compare) 2]) ++
  (if c.combineErrors then
    [signal (.header i .compare) (.mode .errorOr) (i + 2)]
   else [signal (.header i .compare) (.header i .errorOutput) 1])

/-- Reverse capture chain: the final item receives the delayed packet word,
item i receives register i+1, and register 1 feeds the first-word checker. -/
def itemWires (c : Config) (i : Nat) : List Wire :=
  itemCoreWires c i ++
  [if i = c.itemCount then signal (.fixed "from_gbe_data") (.header i .register) 1
   else signal (.header (i + 1) .register) (.header i .register) 1] ++
  (if i = 1 then [signal (.header i .register) (.fixed "reg_hdr_one") 1] else [])

/-- Word count is zero-extended by concatenation, never by a truncating cast. -/
def byteWires : List Wire :=
  [signal (.fixed "data_ctr") .byteConcat 1,
   signal .bytePad .byteConcat 2,
   signal .byteConcat (.fixed "check_datalen") 1,
   signal (.header 4 .valueDelay) (.fixed "check_datalen") 2]

def generatedNodes (c : Config) : List Node :=
  fixedNodes ++ [.bytePad, .byteConcat] ++ modeNodes c ++
  (List.range c.itemCount).flatMap (fun j => itemNodes c (j + 1))

def generatedWires (c : Config) : List Wire :=
  fixedWires ++ fixedTags ++ modeWires c ++
  (List.range c.itemCount).flatMap (fun j => itemWires c (j + 1)) ++ byteWires

structure Circuit where
  nodes : List Node
  wires : List Wire
  deriving DecidableEq, Repr

def generated (c : Config) : Circuit := ⟨generatedNodes c, generatedWires c⟩

/-- Independent node requirements grouped by externally meaningful signal paths. -/
def requiredFixedNodes : List Node :=
  (["pkt_data", "pkt_valid", "pkt_eof", "pkt_start", "data64", "valid64", "eof64"] ++
   ["Assert5", "Delay4", "Goto9", "from_gbe_data", "delay"] ++
   ["Assert7", "Delay2", "Goto14", "From1", "From8", "From12", "Logical1", "delay4"] ++
   ["Assert6", "Delay1", "edge_detect1", "edge_detect3", "Goto1", "Goto2", "From6", "From9", "From11", "Delay3", "delay5", "Goto6"] ++
   ["hdr_ctr", "num_headers", "Relational", "Logical", "Register", "Goto3", "From3", "From4", "Logical2", "Goto5", "edge_detect2", "Goto4", "From2", "From10", "delay1"] ++
   ["Inverter", "data_ctr", "check_datalen", "badpktand"] ++
   ["Constant3", "Constant4", "item_id_width", "heap_addr_width", "Constant7", "num_item_pts", "header_one", "Assert1", "from", "reg_hdr_one", "delay_one", "hdr_chk"]).map Node.fixed

/-- Independent port-sensitive requirements for every fixed physical/tag edge. -/
def requiredFixedWires : List Wire :=
  [fixedSignal "pkt_data" "Assert5" 1,
   fixedSignal "Assert5" "Delay4" 1,
   fixedSignal "Delay4" "Goto9" 1,
   tag (.fixed "Goto9") (.fixed "from_gbe_data"),
   fixedSignal "from_gbe_data" "delay" 1,
   fixedSignal "delay" "data64" 1,
   fixedSignal "pkt_valid" "Assert7" 1,
   fixedSignal "Assert7" "Delay2" 1,
   fixedSignal "Delay2" "Goto14" 1,
   tag (.fixed "Goto14") (.fixed "From1"),
   fixedSignal "From1" "Logical1" 1,
   fixedSignal "Logical1" "delay4" 1,
   fixedSignal "delay4" "valid64" 1,
   fixedSignal "pkt_eof" "Assert6" 1,
   fixedSignal "Assert6" "Delay1" 1,
   fixedSignal "Delay1" "edge_detect3" 1,
   fixedSignal "edge_detect3" "Goto2" 1,
   fixedSignal "Assert6" "edge_detect1" 1,
   fixedSignal "edge_detect1" "Goto1" 1,
   tag (.fixed "Goto1") (.fixed "From6"),
   tag (.fixed "Goto2") (.fixed "From9"),
   tag (.fixed "Goto2") (.fixed "From11"),
   fixedSignal "From11" "delay5" 1,
   fixedSignal "delay5" "Goto6" 1,
   fixedSignal "delay5" "eof64" 1,
   fixedSignal "From9" "Delay3" 1,
   fixedSignal "Delay3" "badpktand" 2,
   fixedSignal "From6" "hdr_ctr" 1,
   fixedSignal "From6" "Register" 1,
   fixedSignal "From6" "Register" 3,
   fixedSignal "hdr_ctr" "Relational" 1,
   fixedSignal "num_headers" "Relational" 2,
   fixedSignal "Relational" "Logical" 1,
   fixedSignal "Register" "Logical" 2,
   fixedSignal "Logical" "Goto3" 1,
   fixedSignal "Logical" "edge_detect2" 1,
   fixedSignal "edge_detect2" "Goto4" 1,
   tag (.fixed "Goto3") (.fixed "From3"),
   tag (.fixed "Goto3") (.fixed "From4"),
   tag (.fixed "Goto4") (.fixed "From2"),
   tag (.fixed "Goto4") (.fixed "From10"),
   fixedSignal "From2" "Register" 2,
   fixedSignal "From10" "delay1" 1,
   fixedSignal "delay1" "pkt_start" 1,
   fixedSignal "From3" "Logical2" 1,
   tag (.fixed "Goto14") (.fixed "From12"),
   fixedSignal "From12" "Logical2" 2,
   fixedSignal "Logical2" "hdr_ctr" 2,
   fixedSignal "Logical2" "Goto5" 1,
   fixedSignal "From4" "data_ctr" 1,
   fixedSignal "From4" "Inverter" 1,
   fixedSignal "Inverter" "Logical1" 2,
   tag (.fixed "Goto14") (.fixed "From8"),
   fixedSignal "From8" "data_ctr" 2,
   fixedSignal "check_datalen" "badpktand" 1,
   tag (.fixed "Goto5") (.fixed "from"),
   fixedSignal "from" "reg_hdr_one" 2,
   fixedSignal "reg_hdr_one" "delay_one" 1,
   fixedSignal "delay_one" "hdr_chk" 1,
   fixedSignal "Constant3" "header_one" 1,
   fixedSignal "Constant4" "header_one" 2,
   fixedSignal "item_id_width" "header_one" 3,
   fixedSignal "heap_addr_width" "header_one" 4,
   fixedSignal "Constant7" "header_one" 5,
   fixedSignal "num_item_pts" "header_one" 6,
   fixedSignal "header_one" "Assert1" 1,
   fixedSignal "Assert1" "hdr_chk" 2]

structure HeaderNodesPresent (c : Config) (i : Nat) (g : Circuit) : Prop where
  enableFrom : .header i .receive ∈ g.nodes
  low : .header i .lowId ∈ g.nodes
  register : .header i .register ∈ g.nodes
  delay : .header i .valueDelay ∈ g.nodes
  valueSlice : .header i .valueSlice ∈ g.nodes
  idSlice : .header i .idSlice ∈ g.nodes
  compare : .header i .compare ∈ g.nodes
  output : .header i .valueOutput ∈ g.nodes
  wide : wideId c → .header i .highId ∈ g.nodes ∧ .header i .idConcat ∈ g.nodes
  split : c.combineErrors = false → .header i .errorOutput ∈ g.nodes

structure HeaderConnected (c : Config) (i : Nat) (g : Circuit) : Prop where
  enable : signal (.header i .receive) (.header i .register) 2 ∈ g.wires
  idSlice : signal (.header i .register) (.header i .idSlice) 1 ∈ g.wires
  valueSlice : signal (.header i .register) (.header i .valueSlice) 1 ∈ g.wires
  compare : signal (.header i .idSlice) (.header i .compare) 1 ∈ g.wires
  delay : signal (.header i .valueSlice) (.header i .valueDelay) 1 ∈ g.wires
  output : signal (.header i .valueDelay) (.header i .valueOutput) 1 ∈ g.wires
  captureTag : tag (.fixed "Goto5") (.header i .receive) ∈ g.wires
  narrowId : ¬ wideId c → signal (.header i .lowId) (.header i .compare) 2 ∈ g.wires
  wideId : Netlist.wideId c →
    signal (.header i .highId) (.header i .idConcat) 1 ∈ g.wires ∧
    signal (.header i .lowId) (.header i .idConcat) 2 ∈ g.wires ∧
    signal (.header i .idConcat) (.header i .compare) 2 ∈ g.wires
  combinedError : c.combineErrors = true → signal (.header i .compare) (.mode .errorOr) (i + 2) ∈ g.wires
  splitError : c.combineErrors = false → signal (.header i .compare) (.header i .errorOutput) 1 ∈ g.wires
  lastInput : i = c.itemCount → signal (.fixed "from_gbe_data") (.header i .register) 1 ∈ g.wires
  chainInput : i < c.itemCount → signal (.header (i + 1) .register) (.header i .register) 1 ∈ g.wires
  firstWord : i = 1 → signal (.header i .register) (.fixed "reg_hdr_one") 1 ∈ g.wires

structure ModeNodesPresent (c : Config) (g : Circuit) : Prop where
  combined : c.combineErrors = true →
    .mode .lengthDelay ∈ g.nodes ∧ .mode .errorOr ∈ g.nodes ∧
    .mode .eofFrom ∈ g.nodes ∧ .mode .errorGate ∈ g.nodes ∧ .mode .combinedOutput ∈ g.nodes
  split : c.combineErrors = false →
    .mode .firstErrorOutput ∈ g.nodes ∧ .mode .lengthErrorOutput ∈ g.nodes

structure ModeConnected (c : Config) (g : Circuit) : Prop where
  combined : c.combineErrors = true →
    signal (.fixed "badpktand") (.mode .lengthDelay) 1 ∈ g.wires ∧
    signal (.mode .lengthDelay) (.mode .errorOr) 1 ∈ g.wires ∧
    signal (.fixed "hdr_chk") (.mode .errorOr) 2 ∈ g.wires ∧
    signal (.mode .errorOr) (.mode .errorGate) 1 ∈ g.wires ∧
    signal (.mode .eofFrom) (.mode .errorGate) 2 ∈ g.wires ∧
    signal (.mode .errorGate) (.mode .combinedOutput) 1 ∈ g.wires ∧
    tag (.fixed "Goto6") (.mode .eofFrom) ∈ g.wires
  split : c.combineErrors = false →
    signal (.fixed "badpktand") (.mode .lengthErrorOutput) 1 ∈ g.wires ∧
    signal (.fixed "hdr_chk") (.mode .firstErrorOutput) 1 ∈ g.wires

/-- Every independent interface, internal-route and mode requirement, including
both full-width operands of the byte-length comparator and endpoint closure. -/
structure Complete (c : Config) (g : Circuit) : Prop where
  fixedNodes : ∀ n ∈ requiredFixedNodes, n ∈ g.nodes
  fixedWires : ∀ w ∈ requiredFixedWires, w ∈ g.wires
  headerNodes : ∀ i, 1 ≤ i → i ≤ c.itemCount → HeaderNodesPresent c i g
  headerWires : ∀ i, 1 ≤ i → i ≤ c.itemCount → HeaderConnected c i g
  modeNodes : ModeNodesPresent c g
  modeWires : ModeConnected c g
  bytePad : .bytePad ∈ g.nodes
  byteConcat : .byteConcat ∈ g.nodes
  counterBytes : signal (.fixed "data_ctr") .byteConcat 1 ∈ g.wires
  padBytes : signal .bytePad .byteConcat 2 ∈ g.wires
  compareBytes : signal .byteConcat (.fixed "check_datalen") 1 ∈ g.wires
  compareLength : signal (.header 4 .valueDelay) (.fixed "check_datalen") 2 ∈ g.wires
  endpoints : ∀ w ∈ g.wires, w.source ∈ g.nodes ∧ w.target ∈ g.nodes

/-- Independently grouped requirements cover the entire fixed saved graph. -/
theorem required_fixed_nodes_present :
    ∀ n ∈ requiredFixedNodes, n ∈ fixedNodes := by decide

theorem every_fixed_node_required :
    ∀ n ∈ fixedNodes, n ∈ requiredFixedNodes := by decide

theorem required_fixed_wires_present :
    ∀ w ∈ requiredFixedWires, w ∈ fixedWires ++ fixedTags := by decide

theorem every_fixed_wire_required :
    ∀ w ∈ fixedWires ++ fixedTags, w ∈ requiredFixedWires := by decide

theorem fixed_nodes_count : fixedNodes.length = 63 := by decide

theorem fixed_physical_edges_count : fixedWires.length = 55 := by decide

theorem fixed_tag_edges_count : fixedTags.length = 12 := by decide

theorem fixed_node_in_generated (c : Config) (n : Node) (h : n ∈ fixedNodes) :
    n ∈ generatedNodes c := by simp [generatedNodes, h]

theorem mode_node_in_generated (c : Config) (n : Node) (h : n ∈ modeNodes c) :
    n ∈ generatedNodes c := by simp only [generatedNodes, List.mem_append, h, or_true, true_or]

theorem byte_node_in_generated (c : Config) (n : Node) (h : n ∈ [.bytePad, .byteConcat]) :
    n ∈ generatedNodes c := by simp only [generatedNodes, List.mem_append, h, or_true, true_or]

theorem fixed_wire_in_generated (c : Config) (w : Wire)
    (h : w ∈ fixedWires ++ fixedTags) : w ∈ generatedWires c := by
  rcases List.mem_append.mp h with h | h <;> simp [generatedWires, h]

theorem mode_wire_in_generated (c : Config) (w : Wire) (h : w ∈ modeWires c) :
    w ∈ generatedWires c := by
  simp only [generatedWires, List.mem_append, h, or_true, true_or]

theorem byte_wire_in_generated (c : Config) (w : Wire) (h : w ∈ byteWires) :
    w ∈ generatedWires c := by
  simp only [generatedWires, List.mem_append, h, or_true, true_or]

theorem item_node_in_generated (c : Config) (i : Nat)
    (hi : 1 ≤ i) (hn : i ≤ c.itemCount) (n : Node) (h : n ∈ itemNodes c i) :
    n ∈ generatedNodes c := by
  have hj : i - 1 ∈ List.range c.itemCount := List.mem_range.mpr (by omega)
  have hs : i - 1 + 1 = i := by omega
  have hm : n ∈ (List.range c.itemCount).flatMap (fun j => itemNodes c (j + 1)) :=
    List.mem_flatMap.mpr ⟨i - 1, hj, by simpa only [hs] using h⟩
  simp only [generatedNodes, List.mem_append, hm, or_true, true_or]

theorem item_wire_in_generated (c : Config) (i : Nat)
    (hi : 1 ≤ i) (hn : i ≤ c.itemCount) (w : Wire) (h : w ∈ itemWires c i) :
    w ∈ generatedWires c := by
  have hj : i - 1 ∈ List.range c.itemCount := List.mem_range.mpr (by omega)
  have hs : i - 1 + 1 = i := by omega
  have hm : w ∈ (List.range c.itemCount).flatMap (fun j => itemWires c (j + 1)) :=
    List.mem_flatMap.mpr ⟨i - 1, hj, by simpa only [hs] using h⟩
  simp only [generatedWires, List.mem_append, hm, or_true, true_or]

/-- Every item node is emitted uniformly in both output modes and ID-width branches. -/
theorem generated_header_nodes (c : Config) (i : Nat)
    (hi : 1 ≤ i) (hn : i ≤ c.itemCount) : HeaderNodesPresent c i (generated c) := by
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
  · intro hc
    exact put _ (by simp [itemNodes, hc])

/-- Arbitrary item ordinal: complete data, enable, slices, comparison and public
output routes, including its neighbour in the reverse capture chain. -/
theorem generated_header_connections (c : Config) (i : Nat)
    (hi : 1 ≤ i) (hn : i ≤ c.itemCount) : HeaderConnected c i (generated c) := by
  have put (w : Wire) (h : w ∈ itemCoreWires c i) : w ∈ (generated c).wires :=
    item_wire_in_generated c i hi hn w (by simp [itemWires, h])
  constructor
  · exact put _ (by simp [itemCoreWires])
  · exact put _ (by simp [itemCoreWires])
  · exact put _ (by simp [itemCoreWires])
  · exact put _ (by simp [itemCoreWires])
  · exact put _ (by simp [itemCoreWires])
  · exact put _ (by simp [itemCoreWires])
  · exact put _ (by simp [itemCoreWires])
  · intro hw
    exact put _ (by simp [itemCoreWires, hw])
  · intro hw
    exact ⟨put _ (by simp [itemCoreWires, hw]), put _ (by simp [itemCoreWires, hw]),
      put _ (by simp [itemCoreWires, hw])⟩
  · intro hc
    exact put _ (by simp [itemCoreWires, hc])
  · intro hc
    exact put _ (by simp [itemCoreWires, hc])
  · intro hl
    exact item_wire_in_generated c i hi hn _ (by simp [itemWires, hl])
  · intro hl
    have hne : i ≠ c.itemCount := by omega
    exact item_wire_in_generated c i hi hn _ (by simp [itemWires, hne])
  · intro h1
    exact item_wire_in_generated c i hi hn _ (by simp [itemWires, h1])

theorem generated_mode_nodes (c : Config) : ModeNodesPresent c (generated c) := by
  have put (n : Node) (h : n ∈ modeNodes c) : n ∈ (generated c).nodes :=
    mode_node_in_generated c n h
  constructor
  · intro hc
    exact ⟨put _ (by simp [modeNodes, hc]), put _ (by simp [modeNodes, hc]),
      put _ (by simp [modeNodes, hc]), put _ (by simp [modeNodes, hc]),
      put _ (by simp [modeNodes, hc])⟩
  · intro hc
    exact ⟨put _ (by simp [modeNodes, hc]), put _ (by simp [modeNodes, hc])⟩

/-- The combined OR uses the delayed packet-length mismatch; split mode exposes
its own comparator output independently of the item-value outputs. -/
theorem generated_mode_connections (c : Config) : ModeConnected c (generated c) := by
  have put (w : Wire) (h : w ∈ modeWires c) : w ∈ (generated c).wires :=
    mode_wire_in_generated c w h
  constructor
  · intro hc
    exact ⟨put _ (by simp [modeWires, hc]), put _ (by simp [modeWires, hc]),
      put _ (by simp [modeWires, hc]), put _ (by simp [modeWires, hc]),
      put _ (by simp [modeWires, hc]), put _ (by simp [modeWires, hc]),
      put _ (by simp [modeWires, hc])⟩
  · intro hc
    exact ⟨put _ (by simp [modeWires, hc]), put _ (by simp [modeWires, hc])⟩

theorem fixed_endpoints_present :
    ∀ w ∈ fixedWires ++ fixedTags, w.source ∈ fixedNodes ∧ w.target ∈ fixedNodes := by decide

theorem mode_endpoints_present (c : Config) :
    ∀ w ∈ modeWires c,
      w.source ∈ fixedNodes ++ modeNodes c ∧ w.target ∈ fixedNodes ++ modeNodes c := by
  cases hc : c.combineErrors <;>
    simp [modeWires, modeNodes, hc, signal, tag, fixedNodes]

theorem item_core_endpoints_present (c : Config) (i : Nat) :
    ∀ w ∈ itemCoreWires c i,
      w.source ∈ fixedNodes ++ modeNodes c ++ itemNodes c i ∧
      w.target ∈ fixedNodes ++ modeNodes c ++ itemNodes c i := by
  cases hc : c.combineErrors <;> by_cases hw : wideId c <;>
    simp [itemCoreWires, itemNodes, modeNodes, hc, hw, signal, tag, fixedNodes]

/-- Neighbour-register endpoints exist because every non-final legal ordinal
has a successor inside the same generated item range. -/
theorem generated_item_endpoints (c : Config) (i : Nat)
    (hi : 1 ≤ i) (hn : i ≤ c.itemCount) :
    ∀ w ∈ itemWires c i, w.source ∈ generatedNodes c ∧ w.target ∈ generatedNodes c := by
  intro w hw
  simp only [itemWires, List.mem_append, or_assoc] at hw
  rcases hw with hcore | hinput | hfirst
  · have put (n : Node) (h : n ∈ fixedNodes ++ modeNodes c ++ itemNodes c i) :
        n ∈ generatedNodes c := by
      simp only [List.mem_append, or_assoc] at h
      rcases h with hf | hm | hi'
      · exact fixed_node_in_generated c n hf
      · exact mode_node_in_generated c n hm
      · exact item_node_in_generated c i hi hn n hi'
    have ends := item_core_endpoints_present c i w hcore
    exact ⟨put _ ends.1, put _ ends.2⟩
  · by_cases hl : i = c.itemCount
    · have heq : w = signal (.fixed "from_gbe_data") (.header i .register) 1 := by
        simpa [hl] using hinput
      subst w
      exact ⟨fixed_node_in_generated c _ (by simp [signal, fixedNodes]),
        (generated_header_nodes c i hi hn).register⟩
    · have heq : w = signal (.header (i + 1) .register) (.header i .register) 1 := by
        simpa [hl] using hinput
      subst w
      exact ⟨(generated_header_nodes c (i + 1) (by omega) (by omega)).register,
        (generated_header_nodes c i hi hn).register⟩
  · by_cases h1 : i = 1
    · have heq : w = signal (.header i .register) (.fixed "reg_hdr_one") 1 := by
        simpa [h1] using hfirst
      subst w
      exact ⟨(generated_header_nodes c i hi hn).register,
        fixed_node_in_generated c _ (by simp [signal, fixedNodes])⟩
    · simp [h1] at hfirst

/-- Every generated edge has two generated endpoints, including all mode-specific
outputs and the compulsory fourth-item byte-length feedback. -/
theorem generated_endpoints_present (c : Config) (hh : 5 ≤ c.itemCount) :
    ∀ w ∈ generatedWires c, w.source ∈ generatedNodes c ∧ w.target ∈ generatedNodes c := by
  intro w hw
  simp only [generatedWires, List.mem_append, List.mem_flatMap, or_assoc] at hw
  rcases hw with hf | ht | hm | ⟨j, hj, hiw⟩ | hb
  · have ends := fixed_endpoints_present w (List.mem_append.mpr (.inl hf))
    exact ⟨fixed_node_in_generated c _ ends.1, fixed_node_in_generated c _ ends.2⟩
  · have ends := fixed_endpoints_present w (List.mem_append.mpr (.inr ht))
    exact ⟨fixed_node_in_generated c _ ends.1, fixed_node_in_generated c _ ends.2⟩
  · have put (n : Node) (h : n ∈ fixedNodes ++ modeNodes c) : n ∈ generatedNodes c := by
      rcases List.mem_append.mp h with hf | hm
      · exact fixed_node_in_generated c n hf
      · exact mode_node_in_generated c n hm
    have ends := mode_endpoints_present c w hm
    exact ⟨put _ ends.1, put _ ends.2⟩
  · have hj' : j < c.itemCount := List.mem_range.mp hj
    exact generated_item_endpoints c (j + 1) (by omega) (by omega) w hiw
  · simp only [byteWires, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact ⟨fixed_node_in_generated c _ (by simp [signal, fixedNodes]),
        byte_node_in_generated c _ (by simp [signal])⟩
    · exact ⟨byte_node_in_generated c _ (by simp [signal]),
        byte_node_in_generated c _ (by simp [signal])⟩
    · exact ⟨byte_node_in_generated c _ (by simp [signal]),
        fixed_node_in_generated c _ (by simp [signal, fixedNodes])⟩
    · exact ⟨(generated_header_nodes c 4 (by decide) (by omega)).delay,
        fixed_node_in_generated c _ (by simp [signal, fixedNodes])⟩

/-- Full independent redraw graph contract for every legal item count, both
error-output modes, and both ID-constant width branches. -/
theorem generated_netlist_complete (c : Config) (hh : 5 ≤ c.itemCount) :
    Complete c (generated c) := by
  constructor
  · intro n hn
    exact fixed_node_in_generated c n (required_fixed_nodes_present n hn)
  · intro w hw
    exact fixed_wire_in_generated c w (required_fixed_wires_present w hw)
  · exact generated_header_nodes c
  · exact generated_header_connections c
  · exact generated_mode_nodes c
  · exact generated_mode_connections c
  · exact byte_node_in_generated c _ (by simp)
  · exact byte_node_in_generated c _ (by simp)
  · exact byte_wire_in_generated c _ (by simp [byteWires])
  · exact byte_wire_in_generated c _ (by simp [byteWires])
  · exact byte_wire_in_generated c _ (by simp [byteWires])
  · exact byte_wire_in_generated c _ (by simp [byteWires])
  · exact generated_endpoints_present c hh

/-- Every successfully resolved source request satisfies the structural domain. -/
theorem resolved_generated_netlist_complete (r : RawConfig) (c : Config)
    (h : resolve r = .ok c) : Complete c (generated c) :=
  generated_netlist_complete c (successful_item_count r c h).2

/-- The source's one-based ctr numbering agrees with the public interface API. -/
theorem generated_value_output_number (c : Config) (i : Nat) (hi : 1 ≤ i) :
    c.valuePort (i - 1) = if c.combineErrors then 5 + i else 5 + 2 * i := by
  cases hc : c.combineErrors <;> simp [Config.valuePort, hc] <;> omega

theorem generated_item_error_output_number (c : Config) (i : Nat) (hi : 1 ≤ i) :
    c.itemErrorPort (i - 1) = if c.combineErrors then none else some (6 + 2 * i) := by
  cases hc : c.combineErrors <;> simp [Config.itemErrorPort, hc] <;> omega

/-- One-or-more-edge structural influence, without claiming Boolean sensitization,
latency refinement, or elimination of the deferred startup defect. -/
inductive Reaches (g : Circuit) : Node → Node → Prop where
  | edge {w : Wire} (h : w ∈ g.wires) : Reaches g w.source w.target
  | trans {a b d : Node} : Reaches g a b → Reaches g b d → Reaches g a d

/-- No input of the combined OR may be silently omitted: length, first-word,
and all item mismatches occupy its full contiguous port range. -/
theorem complete_combined_error_inputs (c : Config) (g : Circuit)
    (h : Complete c g) (hc : c.combineErrors = true) :
    ∀ p, 1 ≤ p → p ≤ c.itemCount + 2 →
      ∃ n, signal n (.mode .errorOr) p ∈ g.wires := by
  intro p hp hn
  have mode := h.modeWires.combined hc
  by_cases hp1 : p = 1
  · subst p
    exact ⟨.mode .lengthDelay, mode.2.1⟩
  · by_cases hp2 : p = 2
    · subst p
      exact ⟨.fixed "hdr_chk", mode.2.2.1⟩
    · have hi : 1 ≤ p - 2 := by omega
      have hin : p - 2 ≤ c.itemCount := by omega
      have hs : p - 2 + 2 = p := by omega
      exact ⟨.header (p - 2) .compare,
        by simpa only [hs] using (h.headerWires (p - 2) hi hin).combinedError hc⟩

/-- Strong induction traverses every reverse capture-register link, rather than
checking only the first or last header of a concrete default configuration. -/
theorem complete_capture_chain (c : Config) (g : Circuit) (h : Complete c g) :
    ∀ i, 1 ≤ i → i ≤ c.itemCount →
      Reaches g (.fixed "from_gbe_data") (.header i .register) := by
  have aux : ∀ d i, c.itemCount - i = d → 1 ≤ i → i ≤ c.itemCount →
      Reaches g (.fixed "from_gbe_data") (.header i .register) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro i hd hi hn
      have item := h.headerWires i hi hn
      by_cases hl : i = c.itemCount
      · exact .edge (item.lastInput hl)
      · have hlt : i < c.itemCount := by omega
        have hd' : c.itemCount - (i + 1) < d := by omega
        have next := ih (c.itemCount - (i + 1)) hd' (i + 1) rfl (by omega) (by omega)
        exact .trans next (.edge (item.chainInput hlt))
  intro i hi hn
  exact aux (c.itemCount - i) i rfl hi hn

/-- The physical packet-data interface reaches the capture and payload source tag. -/
theorem complete_packet_input_path (c : Config) (g : Circuit) (h : Complete c g) :
    Reaches g (.fixed "pkt_data") (.fixed "from_gbe_data") := by
  exact .trans (.edge (h.fixedWires _ (by decide :
      fixedSignal "pkt_data" "Assert5" 1 ∈ requiredFixedWires)))
    (.trans (.edge (h.fixedWires _ (by decide :
      fixedSignal "Assert5" "Delay4" 1 ∈ requiredFixedWires)))
    (.trans (.edge (h.fixedWires _ (by decide :
      fixedSignal "Delay4" "Goto9" 1 ∈ requiredFixedWires)))
      (.edge (h.fixedWires _ (by decide :
        tag (.fixed "Goto9") (.fixed "from_gbe_data") ∈ requiredFixedWires)))))

/-- Every public header-value output is connected to the packet input through
its full capture-register chain and value-slice/delay path in both modes. -/
theorem complete_header_output_connected (c : Config) (g : Circuit)
    (h : Complete c g) (i : Nat) (hi : 1 ≤ i) (hn : i ≤ c.itemCount) :
    Reaches g (.fixed "pkt_data") (.header i .valueOutput) := by
  have item := h.headerWires i hi hn
  exact .trans (complete_packet_input_path c g h)
    (.trans (complete_capture_chain c g h i hi hn)
    (.trans (.edge item.valueSlice) (.trans (.edge item.delay) (.edge item.output))))

/-- Per-item ID mismatches reach the right mode-specific public error port. -/
theorem complete_header_error_connected (c : Config) (g : Circuit)
    (h : Complete c g) (i : Nat) (hi : 1 ≤ i) (hn : i ≤ c.itemCount) :
    if c.combineErrors then Reaches g (.header i .idSlice) (.mode .combinedOutput)
    else Reaches g (.header i .idSlice) (.header i .errorOutput) := by
  have item := h.headerWires i hi hn
  cases hc : c.combineErrors
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact .trans (.edge item.compare) (.edge (item.splitError hc))
  · simp only [hc, ↓reduceIte]
    have mode := h.modeWires.combined hc
    exact .trans (.edge item.compare)
      (.trans (.edge (item.combinedError hc))
      (.trans (.edge mode.2.2.2.1) (.edge mode.2.2.2.2.2.1)))

/-- Both exact ID halves feed the comparator; their concatenation port order is
already required independently by HeaderConnected.wideId. -/
theorem complete_id_halves_connected (c : Config) (g : Circuit)
    (h : Complete c g) (i : Nat) (hi : 1 ≤ i) (hn : i ≤ c.itemCount) :
    Reaches g (.header i .lowId) (.header i .compare) ∧
    (wideId c → Reaches g (.header i .highId) (.header i .compare)) := by
  have item := h.headerWires i hi hn
  constructor
  · by_cases hw : wideId c
    · have ids := item.wideId hw
      exact .trans (.edge ids.2.1) (.edge ids.2.2)
    · exact .edge (item.narrowId hw)
  · intro hw
    have ids := item.wideId hw
    exact .trans (.edge ids.1) (.edge ids.2.2)

/-- Pure length mismatches retain a route to the public output in combined mode,
through the required Delay and OR, or to the independent split-mode outport. -/
theorem complete_length_error_connected (c : Config) (g : Circuit) (h : Complete c g) :
    if c.combineErrors then Reaches g (.fixed "check_datalen") (.mode .combinedOutput)
    else Reaches g (.fixed "check_datalen") (.mode .lengthErrorOutput) := by
  have check : Reaches g (.fixed "check_datalen") (.fixed "badpktand") :=
    .edge (h.fixedWires _ (by decide :
      fixedSignal "check_datalen" "badpktand" 1 ∈ requiredFixedWires))
  cases hc : c.combineErrors
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact .trans check (.edge (h.modeWires.split hc).1)
  · simp only [hc, ↓reduceIte]
    have mode := h.modeWires.combined hc
    exact .trans check (.trans (.edge mode.1)
      (.trans (.edge mode.2.1)
      (.trans (.edge mode.2.2.2.1) (.edge mode.2.2.2.2.2.1))))

/-- Neither comparator operand loses its route: the full word counter travels
through the byte concat, while item four's full delayed value reaches operand two. -/
theorem complete_byte_comparator_inputs (c : Config) (g : Circuit) (h : Complete c g) :
    Reaches g (.fixed "data_ctr") (.fixed "check_datalen") ∧
    Reaches g (.header 4 .valueDelay) (.fixed "check_datalen") :=
  ⟨.trans (.edge h.counterBytes) (.edge h.compareBytes), .edge h.compareLength⟩

/-- First-word mismatches reach the first error port (split) or combined error
through OR input two, independently from the length-error route. -/
theorem complete_first_error_connected (c : Config) (g : Circuit) (h : Complete c g) :
    if c.combineErrors then Reaches g (.fixed "hdr_chk") (.mode .combinedOutput)
    else Reaches g (.fixed "hdr_chk") (.mode .firstErrorOutput) := by
  cases hc : c.combineErrors
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact .edge (h.modeWires.split hc).2
  · simp only [hc, ↓reduceIte]
    have mode := h.modeWires.combined hc
    exact .trans (.edge mode.2.2.1)
      (.trans (.edge mode.2.2.2.1) (.edge mode.2.2.2.2.2.1))

/-- All four fixed public outputs have complete source/control paths. This is a
structural claim, leaving the deferred startup-validity counterexample intact. -/
theorem complete_public_outputs_connected (c : Config) (g : Circuit) (h : Complete c g) :
    Reaches g (.fixed "pkt_data") (.fixed "data64") ∧
    Reaches g (.fixed "pkt_valid") (.fixed "valid64") ∧
    Reaches g (.fixed "pkt_eof") (.fixed "eof64") ∧
    Reaches g (.fixed "pkt_eof") (.fixed "pkt_start") := by
  have edge (a b : String) (p : Nat) (hw : fixedSignal a b p ∈ requiredFixedWires) :
      Reaches g (.fixed a) (.fixed b) := .edge (h.fixedWires _ hw)
  have binding (a b : String) (hw : tag (.fixed a) (.fixed b) ∈ requiredFixedWires) :
      Reaches g (.fixed a) (.fixed b) := .edge (h.fixedWires _ hw)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact .trans (complete_packet_input_path c g h)
      (.trans (edge "from_gbe_data" "delay" 1 (by decide)) (edge "delay" "data64" 1 (by decide)))
  · exact .trans (edge "pkt_valid" "Assert7" 1 (by decide))
      (.trans (edge "Assert7" "Delay2" 1 (by decide))
      (.trans (edge "Delay2" "Goto14" 1 (by decide))
      (.trans (binding "Goto14" "From1" (by decide))
      (.trans (edge "From1" "Logical1" 1 (by decide))
      (.trans (edge "Logical1" "delay4" 1 (by decide))
        (edge "delay4" "valid64" 1 (by decide)))))))
  · exact .trans (edge "pkt_eof" "Assert6" 1 (by decide))
      (.trans (edge "Assert6" "Delay1" 1 (by decide))
      (.trans (edge "Delay1" "edge_detect3" 1 (by decide))
      (.trans (edge "edge_detect3" "Goto2" 1 (by decide))
      (.trans (binding "Goto2" "From11" (by decide))
      (.trans (edge "From11" "delay5" 1 (by decide))
        (edge "delay5" "eof64" 1 (by decide)))))))
  · exact .trans (edge "pkt_eof" "Assert6" 1 (by decide))
      (.trans (edge "Assert6" "edge_detect1" 1 (by decide))
      (.trans (edge "edge_detect1" "Goto1" 1 (by decide))
      (.trans (binding "Goto1" "From6" (by decide))
      (.trans (edge "From6" "Register" 1 (by decide))
      (.trans (edge "Register" "Logical" 2 (by decide))
      (.trans (edge "Logical" "edge_detect2" 1 (by decide))
      (.trans (edge "edge_detect2" "Goto4" 1 (by decide))
      (.trans (binding "Goto4" "From10" (by decide))
      (.trans (edge "From10" "delay1" 1 (by decide))
        (edge "delay1" "pkt_start" 1 (by decide)))))))))))

/-- Arbitrary legal item value route in the actual generated graph. -/
theorem generated_header_output_connected (c : Config) (hh : 5 ≤ c.itemCount)
    (i : Nat) (hi : 1 ≤ i) (hn : i ≤ c.itemCount) :
    Reaches (generated c) (.fixed "pkt_data") (.header i .valueOutput) :=
  complete_header_output_connected c (generated c) (generated_netlist_complete c hh) i hi hn

/-- All four fixed outputs are connected for every legal item count and both modes. -/
theorem generated_public_outputs_connected (c : Config) (hh : 5 ≤ c.itemCount) :
    Reaches (generated c) (.fixed "pkt_data") (.fixed "data64") ∧
    Reaches (generated c) (.fixed "pkt_valid") (.fixed "valid64") ∧
    Reaches (generated c) (.fixed "pkt_eof") (.fixed "eof64") ∧
    Reaches (generated c) (.fixed "pkt_eof") (.fixed "pkt_start") :=
  complete_public_outputs_connected c (generated c) (generated_netlist_complete c hh)

/-- The repaired length-error route is present in both actual generated modes. -/
theorem generated_length_error_connected (c : Config) (hh : 5 ≤ c.itemCount) :
    if c.combineErrors then Reaches (generated c) (.fixed "check_datalen") (.mode .combinedOutput)
    else Reaches (generated c) (.fixed "check_datalen") (.mode .lengthErrorOutput) :=
  complete_length_error_connected c (generated c) (generated_netlist_complete c hh)

end Casper.Blocks.SpeadUnpack.Netlist
