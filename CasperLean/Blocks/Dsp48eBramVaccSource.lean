import Std

/-! Source-grounded structural data for dsp48e_bram_vacc including the gated extender.
Literal identities and parameters correspond to the saved accumulator library XML.
No theorem in this module claims to parse MATLAB/SLX or prove vendor hardware. -/
namespace Casper.Dsp48eBramVacc

structure SourceNode where
  sid : String
  name : String
  kind : String
  inputPorts : Nat
  outputPorts : Nat
  params : List (String × String)
  deriving DecidableEq, Repr

structure SourceEdge where
  src : String
  srcPort : Nat
  dst : String
  dstPort : Nat
  deriving DecidableEq, Repr

structure SourceGraph where
  name : String
  nodes : List SourceNode
  edges : List SourceEdge
  deriving DecidableEq, Repr

-- BEGIN CHECKED SOURCE DATA
def sourceTop : SourceGraph :=
  { name := "system_588"
    nodes := [
      ⟨"588:1", "new_acc", "Inport", 0, 1, [("Port", "1")]⟩,
      ⟨"588:2", "din", "Inport", 0, 1, [("Port", "2")]⟩,
      ⟨"588:3", "Concat", "xbsIndex_r4/Concat", 3, 1, [("block_type", "concat"), ("block_version", "11.4"), ("dbl_ovrd", "off"), ("num_inputs", "3")]⟩,
      ⟨"588:4", "Convert_AB", "xbsIndex_r4/Convert", 1, 1, [("arith_type", "Signed  (2's comp)"), ("bin_pt", "0"), ("block_type", "convert"), ("block_version", "10.1.3"), ("dbl_ovrd", "off"), ("en", "off"), ("exp_bits", "8"), ("float_type", "Single"), ("fraction_bits", "24"), ("gui_display_data_type", "Fixed-point"), ("latency", "0"), ("n_bits", "48"), ("overflow", "Wrap"), ("pipeline", "on"), ("quantization", "Truncate")]⟩,
      ⟨"588:5", "Convert_C", "xbsIndex_r4/Convert", 1, 1, [("arith_type", "Signed  (2's comp)"), ("bin_pt", "0"), ("block_type", "convert"), ("block_version", "10.1.3"), ("dbl_ovrd", "off"), ("en", "off"), ("exp_bits", "8"), ("float_type", "Single"), ("fraction_bits", "24"), ("gui_display_data_type", "Fixed-point"), ("latency", "0"), ("n_bits", "48"), ("overflow", "Wrap"), ("pipeline", "on"), ("quantization", "Truncate")]⟩,
      ⟨"588:6", "DSP48E", "xbsIndex_r4/DSP48E", 7, 1, [("addsub_mode", "ONE48"), ("block_type", "dsp48e"), ("block_version", "10.1.3"), ("en_a1", "off"), ("en_a2", "off"), ("en_all", "off"), ("en_alumode", "off"), ("en_b1", "off"), ("en_b2", "off"), ("en_c", "off"), ("en_carry_in", "off"), ("en_ctrl", "off"), ("en_mult", "off"), ("en_multcarryin", "off"), ("en_p", "off"), ("mask_from_creg", "off"), ("pattern", "'000000000000'"), ("pattern_from_creg", "off"), ("pattern_mask", "'3FFFFFFFFFFF'"), ("pipeline_a", "1"), ("pipeline_acout", "1"), ("pipeline_alumode", "on"), ("pipeline_b", "1"), ("pipeline_bcout", "1"), ("pipeline_c", "on"), ("pipeline_carryin", "on"), ("pipeline_carryinsel", "on"), ("pipeline_mult", "on"), ("pipeline_opmode", "on"), ("pipeline_p", "on"), ("reset_preg", "off"), ("rst_a", "off"), ("rst_all", "off"), ("rst_alumode", "off"), ("rst_b", "off"), ("rst_c", "off"), ("rst_carry_in", "off"), ("rst_ctrl", "off"), ("rst_mult", "off"), ("rst_p", "off"), ("sel_rounding_mask", "Select mask"), ("use_a", "Direct from A Port"), ("use_acout", "off"), ("use_b", "Direct from B Port"), ("use_bcout", "off"), ("use_carrycascin", "off"), ("use_carrycascout", "off"), ("use_carryout", "off"), ("use_creg", "on"), ("use_multsignin", "off"), ("use_multsignout", "off"), ("use_op", "off"), ("use_overflow", "off"), ("use_patternbdetect", "off"), ("use_patterndetect", "off"), ("use_pcin", "off"), ("use_pcout", "off"), ("use_synth_model", "off"), ("use_underflow", "off"), ("xl_useadderonly", "off")]⟩,
      ⟨"588:7", "Inverter", "xbsIndex_r4/Inverter", 1, 1, [("block_type", "inv"), ("block_version", "11.4"), ("dbl_ovrd", "off"), ("en", "off"), ("latency", "0")]⟩,
      ⟨"588:8", "Reinterpret", "xbsIndex_r4/Reinterpret", 1, 1, [("arith_type", "Signed  (2's comp)"), ("bin_pt", "bin_pt_in"), ("block_type", "reinterpret"), ("block_version", "10.1.3"), ("force_arith_type", "on"), ("force_bin_pt", "on")]⟩,
      ⟨"588:9", "Reinterpret_A", "xbsIndex_r4/Reinterpret", 1, 1, [("arith_type", "Signed  (2's comp)"), ("bin_pt", "0"), ("block_type", "reinterpret"), ("block_version", "10.1.3"), ("force_arith_type", "on"), ("force_bin_pt", "on")]⟩,
      ⟨"588:10", "Reinterpret_B", "xbsIndex_r4/Reinterpret", 1, 1, [("arith_type", "Signed  (2's comp)"), ("bin_pt", "0"), ("block_type", "reinterpret"), ("block_version", "10.1.3"), ("force_arith_type", "on"), ("force_bin_pt", "on")]⟩,
      ⟨"588:11", "Reinterpret_C", "xbsIndex_r4/Reinterpret", 1, 1, [("arith_type", "Signed  (2's comp)"), ("bin_pt", "0"), ("block_type", "reinterpret"), ("block_version", "10.1.3"), ("force_arith_type", "off"), ("force_bin_pt", "on")]⟩,
      ⟨"588:12", "Slice", "xbsIndex_r4/Slice", 1, 1, [("base0", "LSB of Input"), ("base1", "MSB of Input"), ("bit0", "0"), ("bit1", "0"), ("block_type", "slice"), ("block_version", "11.4"), ("boolean_output", "off"), ("dbl_ovrd", "off"), ("mode", "Lower Bit Location + Width"), ("nbits", "n_bits_out")]⟩,
      ⟨"588:13", "Slice_A", "xbsIndex_r4/Slice", 1, 1, [("base0", "LSB of Input"), ("base1", "MSB of Input"), ("bit0", "0"), ("bit1", "0"), ("block_type", "slice"), ("block_version", "11.4"), ("boolean_output", "off"), ("dbl_ovrd", "off"), ("mode", "Upper Bit Location + Width"), ("nbits", "30")]⟩,
      ⟨"588:14", "Slice_B", "xbsIndex_r4/Slice", 1, 1, [("base0", "LSB of Input"), ("base1", "MSB of Input"), ("bit0", "0"), ("bit1", "0"), ("block_type", "slice"), ("block_version", "11.4"), ("boolean_output", "off"), ("dbl_ovrd", "off"), ("mode", "Lower Bit Location + Width"), ("nbits", "18")]⟩,
      ⟨"588:15", "Slice_p", "xbsIndex_r4/Slice", 1, 1, [("base0", "LSB of Input"), ("base1", "MSB of Input"), ("bit0", "0"), ("bit1", "0"), ("block_type", "slice"), ("block_version", "11.4"), ("boolean_output", "off"), ("dbl_ovrd", "off"), ("mode", "Lower Bit Location + Width"), ("nbits", "32")]⟩,
      ⟨"588:16", "alumode", "xbsIndex_r4/Constant", 0, 1, [("arith_type", "Unsigned"), ("bin_pt", "0"), ("block_type", "constant"), ("block_version", "10.1.3"), ("carry", "CIN"), ("const", "0"), ("dbl_ovrd", "off"), ("equ", "P=C"), ("exp_width", "8"), ("explicit_period", "on"), ("frac_width", "24"), ("gui_display_data_type", "Fixed-point"), ("inp1", "P"), ("inp2", "PCIN>>17"), ("n_bits", "4"), ("opr", "+"), ("opselect", "C"), ("period", "1"), ("preci_type", "Single")]⟩,
      ⟨"588:17", "carryin", "xbsIndex_r4/Constant", 0, 1, [("arith_type", "Unsigned"), ("bin_pt", "0"), ("block_type", "constant"), ("block_version", "10.1.3"), ("carry", "CIN"), ("const", "0"), ("dbl_ovrd", "off"), ("equ", "P=C"), ("exp_width", "8"), ("explicit_period", "on"), ("frac_width", "24"), ("gui_display_data_type", "Fixed-point"), ("inp1", "P"), ("inp2", "PCIN>>17"), ("n_bits", "1"), ("opr", "+"), ("opselect", "C"), ("period", "1"), ("preci_type", "Single")]⟩,
      ⟨"588:18", "carryinsel", "xbsIndex_r4/Constant", 0, 1, [("arith_type", "Unsigned"), ("bin_pt", "0"), ("block_type", "constant"), ("block_version", "10.1.3"), ("carry", "CIN"), ("const", "0"), ("dbl_ovrd", "off"), ("equ", "P=C"), ("exp_width", "8"), ("explicit_period", "on"), ("frac_width", "24"), ("gui_display_data_type", "Fixed-point"), ("inp1", "P"), ("inp2", "PCIN>>17"), ("n_bits", "3"), ("opr", "+"), ("opselect", "C"), ("period", "1"), ("preci_type", "Single")]⟩,
      ⟨"588:19", "delay_bram", "SubSystem", 1, 1, [("mask:DelayLen", "vec_len - 2"), ("mask:bram_latency", "2"), ("mask_initialization", "if (DelayLen <= bram_latency)\n\terror('delay value must be greater than BRAM Latency');\nend\nBitWidth = max(ceil(log2(DelayLen)), 2);"), ("mask_type", "delay_bram"), ("system_ref", "system_588_19")]⟩,
      ⟨"588:20", "opmode_Z", "xbsIndex_r4/Constant", 0, 1, [("arith_type", "Unsigned"), ("bin_pt", "0"), ("block_type", "constant"), ("block_version", "10.1.3"), ("carry", "CIN"), ("const", "3"), ("dbl_ovrd", "off"), ("equ", "P=C"), ("exp_width", "8"), ("explicit_period", "on"), ("frac_width", "24"), ("gui_display_data_type", "Fixed-point"), ("inp1", "P"), ("inp2", "PCIN>>17"), ("n_bits", "5"), ("opr", "+"), ("opselect", "C"), ("period", "1"), ("preci_type", "Single")]⟩,
      ⟨"588:21", "pulse_ext", "SubSystem", 1, 1, [("mask:pulse_len", "vec_len"), ("mask_initialization", "bits = ceil(log2(pulse_len+1));"), ("mask_type", "pulse_ext"), ("system_ref", "system_588_21")]⟩,
      ⟨"588:33", "dout", "Outport", 1, 0, [("Port", "1")]⟩,
      ⟨"588:34", "valid", "Outport", 1, 0, [("Port", "2")]⟩]
    edges := [
      ⟨"588:5", 1, "588:6", 3⟩,
      ⟨"588:12", 1, "588:8", 1⟩,
      ⟨"588:12", 1, "588:4", 1⟩,
      ⟨"588:8", 1, "588:33", 1⟩,
      ⟨"588:11", 1, "588:5", 1⟩,
      ⟨"588:4", 1, "588:14", 1⟩,
      ⟨"588:4", 1, "588:13", 1⟩,
      ⟨"588:10", 1, "588:6", 2⟩,
      ⟨"588:14", 1, "588:10", 1⟩,
      ⟨"588:13", 1, "588:9", 1⟩,
      ⟨"588:2", 1, "588:11", 1⟩,
      ⟨"588:7", 1, "588:3", 2⟩,
      ⟨"588:7", 1, "588:3", 3⟩,
      ⟨"588:9", 1, "588:6", 1⟩,
      ⟨"588:3", 1, "588:6", 4⟩,
      ⟨"588:16", 1, "588:6", 5⟩,
      ⟨"588:17", 1, "588:6", 6⟩,
      ⟨"588:18", 1, "588:6", 7⟩,
      ⟨"588:20", 1, "588:3", 1⟩,
      ⟨"588:1", 1, "588:21", 1⟩,
      ⟨"588:6", 1, "588:15", 1⟩,
      ⟨"588:21", 1, "588:34", 1⟩,
      ⟨"588:21", 1, "588:7", 1⟩,
      ⟨"588:15", 1, "588:19", 1⟩,
      ⟨"588:19", 1, "588:12", 1⟩] }

def sourceDelayBram : SourceGraph :=
  { name := "system_588_19"
    nodes := [
      ⟨"588:19:1", "In1", "Inport", 0, 1, [("Port", "1")]⟩,
      ⟨"588:19:2", "Constant2", "xbsIndex_r4/Constant", 0, 1, [("arith_type", "Boolean"), ("bin_pt", "0"), ("block_type", "constant"), ("block_version", "10.1.3"), ("carry", "CIN"), ("const", "1"), ("dbl_ovrd", "off"), ("equ", "P=C"), ("exp_width", "8"), ("explicit_period", "on"), ("frac_width", "24"), ("gui_display_data_type", "Fixed-point"), ("inp1", "P"), ("inp2", "PCIN>>17"), ("n_bits", "1"), ("opr", "+"), ("opselect", "C"), ("period", "1"), ("preci_type", "Single")]⟩,
      ⟨"588:19:3", "Counter", "xbsIndex_r4/Counter", 0, 1, [("arith_type", "Unsigned"), ("bin_pt", "0"), ("block_type", "counter"), ("block_version", "10.1.3"), ("cnt_by_val", "1"), ("cnt_to", "DelayLen - bram_latency - 1"), ("cnt_type", "Count Limited"), ("dbl_ovrd", "off"), ("en", "off"), ("explicit_period", "off"), ("implementation", "Fabric"), ("load_pin", "off"), ("n_bits", "BitWidth"), ("operation", "Up"), ("period", "1"), ("rst", "off"), ("start_count", "0"), ("use_behavioral_HDL", "off"), ("use_rpm", "off")]⟩,
      ⟨"588:19:4", "Single Port RAM", "xbsIndex_r4/Single Port RAM", 3, 1, [("block_type", "spram"), ("block_version", "10.1.3"), ("dbl_ovrd", "off"), ("depth", "2^BitWidth"), ("distributed_mem", "Block RAM"), ("en", "off"), ("initVector", "0"), ("init_reg", "0"), ("latency", "bram_latency"), ("optimize", "Area"), ("optimize_latency", "off"), ("rst", "off"), ("simulation_type", "fast_sim"), ("write_mode", "Read Before Write")]⟩,
      ⟨"588:19:5", "Out1", "Outport", 1, 0, [("Port", "1")]⟩]
    edges := [
      ⟨"588:19:4", 1, "588:19:5", 1⟩,
      ⟨"588:19:3", 1, "588:19:4", 1⟩,
      ⟨"588:19:1", 1, "588:19:4", 2⟩,
      ⟨"588:19:2", 1, "588:19:4", 3⟩] }

def sourcePulseExt : SourceGraph :=
  { name := "system_588_21"
    nodes := [
      ⟨"588:22", "in", "Inport", 0, 1, [("Port", "1")]⟩,
      ⟨"588:23", "Constant5", "xbsIndex_r4/Constant", 0, 1, [("arith_type", "Unsigned"), ("bin_pt", "0"), ("block_type", "constant"), ("block_version", "10.1.3"), ("carry", "CIN"), ("const", "pulse_len"), ("dbl_ovrd", "off"), ("equ", "P=C"), ("exp_width", "8"), ("explicit_period", "off"), ("frac_width", "24"), ("gui_display_data_type", "Fixed-point"), ("inp1", "P"), ("inp2", "PCIN>>17"), ("n_bits", "bits"), ("opr", "+"), ("opselect", "C"), ("period", "1"), ("preci_type", "Single")]⟩,
      ⟨"588:24", "Counter3", "xbsIndex_r4/Counter", 2, 1, [("arith_type", "Unsigned"), ("bin_pt", "0"), ("block_type", "counter"), ("block_version", "10.1.3"), ("cnt_by_val", "1"), ("cnt_to", "1023"), ("cnt_type", "Free Running"), ("dbl_ovrd", "off"), ("en", "on"), ("explicit_period", "on"), ("implementation", "Fabric"), ("load_pin", "off"), ("n_bits", "bits"), ("operation", "Up"), ("period", "1"), ("rst", "on"), ("start_count", "0"), ("use_behavioral_HDL", "off"), ("use_rpm", "on")]⟩,
      ⟨"588:25", "Relational5", "xbsIndex_r4/Relational", 2, 1, [("block_type", "relational"), ("block_version", "10.1.3"), ("dbl_ovrd", "off"), ("en", "off"), ("latency", "0"), ("mode", "a!=b"), ("op_type", "Bool")]⟩,
      ⟨"588:26", "posedge", "SubSystem", 1, 1, [("Tag", "Rising Edge Detector"), ("system_ref", "system_588_26")]⟩,
      ⟨"588:36", "Armed", "xbsIndex_r4/Register", 2, 1, [("block_type", "register"), ("block_version", "10.1.3"), ("dbl_ovrd", "off"), ("en", "on"), ("init", "0"), ("rst", "off")]⟩,
      ⟨"588:37", "Gate", "xbsIndex_r4/Logical", 2, 1, [("align_bp", "on"), ("arith_type", "Unsigned"), ("bin_pt", "2"), ("block_type", "logical"), ("block_version", "10.1.3"), ("dbl_ovrd", "off"), ("en", "off"), ("inputs", "2"), ("latency", "0"), ("logical_function", "AND"), ("n_bits", "8"), ("precision", "Full")]⟩,
      ⟨"588:32", "out", "Outport", 1, 0, [("Port", "1")]⟩]
    edges := [
      ⟨"588:26", 1, "588:24", 1⟩,
      ⟨"588:26", 1, "588:36", 1⟩,
      ⟨"588:26", 1, "588:36", 2⟩,
      ⟨"588:22", 1, "588:26", 1⟩,
      ⟨"588:25", 1, "588:37", 1⟩,
      ⟨"588:36", 1, "588:37", 2⟩,
      ⟨"588:37", 1, "588:32", 1⟩,
      ⟨"588:37", 1, "588:24", 2⟩,
      ⟨"588:23", 1, "588:25", 2⟩,
      ⟨"588:24", 1, "588:25", 1⟩] }

def sourcePosedge : SourceGraph :=
  { name := "system_588_26"
    nodes := [
      ⟨"588:27", "In", "Inport", 0, 1, [("Port", "1")]⟩,
      ⟨"588:28", "Delay", "xbsIndex_r4/Delay", 1, 1, [("block_type", "delay"), ("block_version", "10.1.3"), ("dbl_ovrd", "off"), ("en", "off"), ("latency", "1"), ("reg_retiming", "off"), ("rst", "off")]⟩,
      ⟨"588:29", "Inverter", "xbsIndex_r4/Inverter", 1, 1, [("block_type", "inv"), ("block_version", "10.1.3"), ("dbl_ovrd", "off"), ("en", "off"), ("latency", "0")]⟩,
      ⟨"588:30", "Logical", "xbsIndex_r4/Logical", 2, 1, [("align_bp", "on"), ("arith_type", "Unsigned"), ("bin_pt", "2"), ("block_type", "logical"), ("block_version", "10.1.3"), ("dbl_ovrd", "off"), ("en", "off"), ("inputs", "2"), ("latency", "0"), ("logical_function", "AND"), ("n_bits", "8"), ("precision", "Full")]⟩,
      ⟨"588:31", "Out", "Outport", 1, 0, [("Port", "1")]⟩]
    edges := [
      ⟨"588:30", 1, "588:31", 1⟩,
      ⟨"588:27", 1, "588:30", 2⟩,
      ⟨"588:27", 1, "588:28", 1⟩,
      ⟨"588:29", 1, "588:30", 1⟩,
      ⟨"588:28", 1, "588:29", 1⟩] }
-- END CHECKED SOURCE DATA

def sourceNodeParams (g : SourceGraph) (name : String) : List (String × String) :=
  match g.nodes.find? (fun n => n.name == name) with
  | some n => n.params
  | none => []

def sourceParam (g : SourceGraph) (name key : String) : Option String :=
  ((sourceNodeParams g name).find? (fun p => p.1 == key)).map Prod.snd

def sourceInputs (g : SourceGraph) : List (String × Option String) :=
  g.nodes.filterMap fun n =>
    if n.kind == "Inport" then some (n.name, sourceParam g n.name "Port") else none

def sourceOutputs (g : SourceGraph) : List (String × Option String) :=
  g.nodes.filterMap fun n =>
    if n.kind == "Outport" then some (n.name, sourceParam g n.name "Port") else none

def sourceDriver (g : SourceGraph) (sid : String) (port : Nat) : Option (String × Nat) :=
  (g.edges.find? (fun e => e.dst == sid && e.dstPort == port)).map fun e => (e.src, e.srcPort)

/-- Every input has exactly one driver and each wire has legal endpoint arities. -/
def sourceWellFormed (g : SourceGraph) : Bool :=
  (g.nodes.map (fun n => n.sid)).eraseDups.length == g.nodes.length &&
  g.edges.all (fun e =>
    match g.nodes.find? (fun n => n.sid == e.src), g.nodes.find? (fun n => n.sid == e.dst) with
    | some s, some d => 1 ≤ e.srcPort && e.srcPort ≤ s.outputPorts &&
        1 ≤ e.dstPort && e.dstPort ≤ d.inputPorts
    | _, _ => false) &&
  g.nodes.all (fun n => (List.range n.inputPorts).all fun p =>
    (g.edges.filter (fun e => e.dst == n.sid && e.dstPort == p + 1)).length == 1)

/-- The exact public interface has no extra reset, stall, carry or overflow ports. -/
theorem source_interface :
    sourceInputs sourceTop = [("new_acc", some "1"), ("din", some "2")] ∧
    sourceOutputs sourceTop = [("dout", some "1"), ("valid", some "2")] := by
  decide

theorem source_inventory :
    sourceTop.nodes.length = 23 ∧ sourceTop.edges.length = 25 ∧
    sourceDelayBram.nodes.length = 5 ∧ sourceDelayBram.edges.length = 4 ∧
    sourcePulseExt.nodes.length = 8 ∧ sourcePulseExt.edges.length = 10 ∧
    sourcePosedge.nodes.length = 5 ∧ sourcePosedge.edges.length = 5 := by
  decide

theorem source_wellformed :
    sourceWellFormed sourceTop = true ∧ sourceWellFormed sourceDelayBram = true ∧
    sourceWellFormed sourcePulseExt = true ∧ sourceWellFormed sourcePosedge = true := by
  decide

/-- Direct source wires, including the raw sideband and the full feedback route. -/
theorem source_feedback_edges :
    sourceDriver sourceTop "588:33" 1 = some ("588:8", 1) ∧
    sourceDriver sourceTop "588:34" 1 = some ("588:21", 1) ∧
    sourceDriver sourceTop "588:8" 1 = some ("588:12", 1) ∧
    sourceDriver sourceTop "588:4" 1 = some ("588:12", 1) ∧
    sourceDriver sourceTop "588:12" 1 = some ("588:19", 1) ∧
    sourceDriver sourceTop "588:19" 1 = some ("588:15", 1) ∧
    sourceDriver sourceTop "588:15" 1 = some ("588:6", 1) ∧
    sourceDriver sourceTop "588:6" 1 = some ("588:9", 1) ∧
    sourceDriver sourceTop "588:6" 2 = some ("588:10", 1) ∧
    sourceDriver sourceTop "588:6" 3 = some ("588:5", 1) ∧
    sourceDriver sourceTop "588:6" 4 = some ("588:3", 1) := by
  decide

/-- Armed AND (count != L) drives both the pulse output and counter enable. -/
theorem source_control_edges :
    sourceDriver sourcePulseExt "588:24" 1 = some ("588:26", 1) ∧
    sourceDriver sourcePulseExt "588:24" 2 = some ("588:37", 1) ∧
    sourceDriver sourcePulseExt "588:32" 1 = some ("588:37", 1) ∧
    sourceDriver sourcePulseExt "588:36" 1 = some ("588:26", 1) ∧
    sourceDriver sourcePulseExt "588:36" 2 = some ("588:26", 1) ∧
    sourceDriver sourcePulseExt "588:37" 1 = some ("588:25", 1) ∧
    sourceDriver sourcePulseExt "588:37" 2 = some ("588:36", 1) ∧
    sourceDriver sourcePosedge "588:30" 1 = some ("588:29", 1) ∧
    sourceDriver sourcePosedge "588:30" 2 = some ("588:27", 1) ∧
    sourceDriver sourcePosedge "588:29" 1 = some ("588:28", 1) ∧
    sourceDriver sourcePosedge "588:28" 1 = some ("588:27", 1) ∧
    sourceDriver sourceTop "588:3" 1 = some ("588:20", 1) ∧
    sourceDriver sourceTop "588:3" 2 = some ("588:7", 1) ∧
    sourceDriver sourceTop "588:3" 3 = some ("588:7", 1) := by
  decide

theorem source_child_parameters :
    sourceParam sourceTop "delay_bram" "mask:DelayLen" = some "vec_len - 2" ∧
    sourceParam sourceTop "delay_bram" "mask:bram_latency" = some "2" ∧
    sourceParam sourceTop "pulse_ext" "mask:pulse_len" = some "vec_len" ∧
    sourceParam sourceDelayBram "Counter" "cnt_to" = some "DelayLen - bram_latency - 1" ∧
    sourceParam sourceDelayBram "Counter" "start_count" = some "0" ∧
    sourceParam sourceDelayBram "Single Port RAM" "write_mode" = some "Read Before Write" ∧
    sourceParam sourceDelayBram "Single Port RAM" "latency" = some "bram_latency" ∧
    sourceParam sourceDelayBram "Single Port RAM" "initVector" = some "0" ∧
    sourceParam sourceDelayBram "Single Port RAM" "init_reg" = some "0" ∧
    sourceParam sourcePulseExt "Counter3" "start_count" = some "0" ∧
    sourceParam sourcePulseExt "Counter3" "rst" = some "on" ∧
    sourceParam sourcePulseExt "Counter3" "en" = some "on" ∧
    sourceParam sourcePulseExt "Relational5" "mode" = some "a!=b" ∧
    sourceParam sourcePosedge "Delay" "latency" = some "1" := by
  decide

theorem source_arithmetic_parameters :
    sourceParam sourceTop "Convert_AB" "n_bits" = some "48" ∧
    sourceParam sourceTop "Convert_C" "n_bits" = some "48" ∧
    sourceParam sourceTop "Convert_C" "overflow" = some "Wrap" ∧
    sourceParam sourceTop "Reinterpret_C" "force_arith_type" = some "off" ∧
    sourceParam sourceTop "Reinterpret_C" "bin_pt" = some "0" ∧
    sourceParam sourceTop "Slice_A" "nbits" = some "30" ∧
    sourceParam sourceTop "Slice_B" "nbits" = some "18" ∧
    sourceParam sourceTop "Slice_p" "nbits" = some "32" ∧
    sourceParam sourceTop "Slice" "nbits" = some "n_bits_out" ∧
    sourceParam sourceTop "DSP48E" "addsub_mode" = some "ONE48" ∧
    sourceParam sourceTop "DSP48E" "pipeline_a" = some "1" ∧
    sourceParam sourceTop "DSP48E" "pipeline_b" = some "1" ∧
    sourceParam sourceTop "DSP48E" "pipeline_c" = some "on" ∧
    sourceParam sourceTop "DSP48E" "pipeline_p" = some "on" ∧
    sourceParam sourceTop "DSP48E" "pipeline_opmode" = some "on" ∧
    sourceParam sourceTop "opmode_Z" "const" = some "3" ∧
    sourceParam sourceTop "opmode_Z" "n_bits" = some "5" := by
  decide

/-- Concrete resolved metadata used alongside the fully transcribed source graph.
Natural sizes enter only after the integer initializer validation has succeeded. -/
structure ResolvedSource where
  topology : List SourceGraph
  vectorLength : Nat
  outputWidth : Nat
  outputBinaryPoint : Nat
  outputSigned : Bool
  dspLatency : Nat
  bramLatency : Nat
  delayLength : Nat
  addressPeriod : Nat
  pulseLength : Nat
  deriving DecidableEq, Repr

def resolveSource (L n b : Nat) (signed : Bool) : ResolvedSource :=
  { topology := [sourceTop, sourceDelayBram, sourcePulseExt, sourcePosedge]
    vectorLength := L
    outputWidth := n
    outputBinaryPoint := b
    outputSigned := signed
    dspLatency := 2
    bramLatency := 2
    delayLength := L - 2
    addressPeriod := L - 4
    pulseLength := L }

/-- All valid vector lengths discharge the embedded delay mask check. The physical
address reuse interval plus RAM and DSP registers is exactly the vector length. -/
theorem source_resolved_schedule (L n b : Nat) (signed : Bool) (hL : 6 ≤ L) :
    2 ≤ (resolveSource L n b signed).addressPeriod ∧
    (resolveSource L n b signed).bramLatency < (resolveSource L n b signed).delayLength ∧
    (resolveSource L n b signed).addressPeriod +
      (resolveSource L n b signed).bramLatency = (resolveSource L n b signed).delayLength ∧
    (resolveSource L n b signed).dspLatency +
      (resolveSource L n b signed).delayLength = L ∧
    (resolveSource L n b signed).pulseLength = L := by
  change 2 ≤ L - 4 ∧ 2 < L - 2 ∧ (L - 4) + 2 = L - 2 ∧
    2 + (L - 2) = L ∧ L = L
  omega


/-- Complete port-level routing. Node signatures also bind SID, name, kind
and both arities for every node, including constants and both outputs. -/
def sourceSignature (g : SourceGraph) : List (String × String × String × Nat × Nat) :=
  g.nodes.map fun n => (n.sid, n.name, n.kind, n.inputPorts, n.outputPorts)

theorem resolved_topology_exact (L n b : Nat) (signed : Bool) :
    resolveSource L n b signed =
      ⟨[sourceTop, sourceDelayBram, sourcePulseExt, sourcePosedge],
       L, n, b, signed, 2, 2, L - 2, L - 4, L⟩ := rfl

theorem sourceTop_netlist :
    sourceSignature sourceTop = [
      ("588:1", "new_acc", "Inport", 0, 1),
      ("588:2", "din", "Inport", 0, 1),
      ("588:3", "Concat", "xbsIndex_r4/Concat", 3, 1),
      ("588:4", "Convert_AB", "xbsIndex_r4/Convert", 1, 1),
      ("588:5", "Convert_C", "xbsIndex_r4/Convert", 1, 1),
      ("588:6", "DSP48E", "xbsIndex_r4/DSP48E", 7, 1),
      ("588:7", "Inverter", "xbsIndex_r4/Inverter", 1, 1),
      ("588:8", "Reinterpret", "xbsIndex_r4/Reinterpret", 1, 1),
      ("588:9", "Reinterpret_A", "xbsIndex_r4/Reinterpret", 1, 1),
      ("588:10", "Reinterpret_B", "xbsIndex_r4/Reinterpret", 1, 1),
      ("588:11", "Reinterpret_C", "xbsIndex_r4/Reinterpret", 1, 1),
      ("588:12", "Slice", "xbsIndex_r4/Slice", 1, 1),
      ("588:13", "Slice_A", "xbsIndex_r4/Slice", 1, 1),
      ("588:14", "Slice_B", "xbsIndex_r4/Slice", 1, 1),
      ("588:15", "Slice_p", "xbsIndex_r4/Slice", 1, 1),
      ("588:16", "alumode", "xbsIndex_r4/Constant", 0, 1),
      ("588:17", "carryin", "xbsIndex_r4/Constant", 0, 1),
      ("588:18", "carryinsel", "xbsIndex_r4/Constant", 0, 1),
      ("588:19", "delay_bram", "SubSystem", 1, 1),
      ("588:20", "opmode_Z", "xbsIndex_r4/Constant", 0, 1),
      ("588:21", "pulse_ext", "SubSystem", 1, 1),
      ("588:33", "dout", "Outport", 1, 0),
      ("588:34", "valid", "Outport", 1, 0)] ∧
    sourceTop.edges = [
      ⟨"588:5", 1, "588:6", 3⟩,
      ⟨"588:12", 1, "588:8", 1⟩,
      ⟨"588:12", 1, "588:4", 1⟩,
      ⟨"588:8", 1, "588:33", 1⟩,
      ⟨"588:11", 1, "588:5", 1⟩,
      ⟨"588:4", 1, "588:14", 1⟩,
      ⟨"588:4", 1, "588:13", 1⟩,
      ⟨"588:10", 1, "588:6", 2⟩,
      ⟨"588:14", 1, "588:10", 1⟩,
      ⟨"588:13", 1, "588:9", 1⟩,
      ⟨"588:2", 1, "588:11", 1⟩,
      ⟨"588:7", 1, "588:3", 2⟩,
      ⟨"588:7", 1, "588:3", 3⟩,
      ⟨"588:9", 1, "588:6", 1⟩,
      ⟨"588:3", 1, "588:6", 4⟩,
      ⟨"588:16", 1, "588:6", 5⟩,
      ⟨"588:17", 1, "588:6", 6⟩,
      ⟨"588:18", 1, "588:6", 7⟩,
      ⟨"588:20", 1, "588:3", 1⟩,
      ⟨"588:1", 1, "588:21", 1⟩,
      ⟨"588:6", 1, "588:15", 1⟩,
      ⟨"588:21", 1, "588:34", 1⟩,
      ⟨"588:21", 1, "588:7", 1⟩,
      ⟨"588:15", 1, "588:19", 1⟩,
      ⟨"588:19", 1, "588:12", 1⟩] := by
  decide

theorem sourceDelayBram_netlist :
    sourceSignature sourceDelayBram = [
      ("588:19:1", "In1", "Inport", 0, 1),
      ("588:19:2", "Constant2", "xbsIndex_r4/Constant", 0, 1),
      ("588:19:3", "Counter", "xbsIndex_r4/Counter", 0, 1),
      ("588:19:4", "Single Port RAM", "xbsIndex_r4/Single Port RAM", 3, 1),
      ("588:19:5", "Out1", "Outport", 1, 0)] ∧
    sourceDelayBram.edges = [
      ⟨"588:19:4", 1, "588:19:5", 1⟩,
      ⟨"588:19:3", 1, "588:19:4", 1⟩,
      ⟨"588:19:1", 1, "588:19:4", 2⟩,
      ⟨"588:19:2", 1, "588:19:4", 3⟩] := by
  decide

theorem sourcePulseExt_netlist :
    sourceSignature sourcePulseExt = [
      ("588:22", "in", "Inport", 0, 1),
      ("588:23", "Constant5", "xbsIndex_r4/Constant", 0, 1),
      ("588:24", "Counter3", "xbsIndex_r4/Counter", 2, 1),
      ("588:25", "Relational5", "xbsIndex_r4/Relational", 2, 1),
      ("588:26", "posedge", "SubSystem", 1, 1),
      ("588:36", "Armed", "xbsIndex_r4/Register", 2, 1),
      ("588:37", "Gate", "xbsIndex_r4/Logical", 2, 1),
      ("588:32", "out", "Outport", 1, 0)] ∧
    sourcePulseExt.edges = [
      ⟨"588:26", 1, "588:24", 1⟩,
      ⟨"588:26", 1, "588:36", 1⟩,
      ⟨"588:26", 1, "588:36", 2⟩,
      ⟨"588:22", 1, "588:26", 1⟩,
      ⟨"588:25", 1, "588:37", 1⟩,
      ⟨"588:36", 1, "588:37", 2⟩,
      ⟨"588:37", 1, "588:32", 1⟩,
      ⟨"588:37", 1, "588:24", 2⟩,
      ⟨"588:23", 1, "588:25", 2⟩,
      ⟨"588:24", 1, "588:25", 1⟩] := by
  decide

theorem sourcePosedge_netlist :
    sourceSignature sourcePosedge = [
      ("588:27", "In", "Inport", 0, 1),
      ("588:28", "Delay", "xbsIndex_r4/Delay", 1, 1),
      ("588:29", "Inverter", "xbsIndex_r4/Inverter", 1, 1),
      ("588:30", "Logical", "xbsIndex_r4/Logical", 2, 1),
      ("588:31", "Out", "Outport", 1, 0)] ∧
    sourcePosedge.edges = [
      ⟨"588:30", 1, "588:31", 1⟩,
      ⟨"588:27", 1, "588:30", 2⟩,
      ⟨"588:27", 1, "588:28", 1⟩,
      ⟨"588:29", 1, "588:30", 1⟩,
      ⟨"588:28", 1, "588:29", 1⟩] := by
  decide

set_option maxRecDepth 4096

/-- Timed controls and feedback formats at the primitive inputs. -/
theorem primitive_controls :
    sourceParam sourceTop "Inverter" "latency" = some "0" ∧
    sourceParam sourceTop "alumode" "const" = some "0" ∧
    sourceParam sourceTop "carryin" "const" = some "0" ∧
    sourceParam sourceTop "carryinsel" "const" = some "0" ∧
    sourceParam sourceTop "DSP48E" "pipeline_carryin" = some "on" ∧
    sourceParam sourceTop "DSP48E" "pipeline_carryinsel" = some "on" ∧
    sourceParam sourceTop "DSP48E" "pipeline_alumode" = some "on" ∧
    sourceParam sourceTop "DSP48E" "en_all" = some "off" ∧
    sourceParam sourceTop "DSP48E" "rst_all" = some "off" ∧
    sourceParam sourceTop "Convert_AB" "latency" = some "0" ∧
    sourceParam sourceTop "Convert_C" "latency" = some "0" ∧
    sourceParam sourceTop "Convert_AB" "overflow" = some "Wrap" ∧
    sourceParam sourceTop "Reinterpret" "bin_pt" = some "bin_pt_in" ∧
    sourceParam sourceTop "Reinterpret" "force_arith_type" = some "on" ∧
    sourceParam sourceTop "Slice" "mode" = some "Lower Bit Location + Width" ∧
    sourceParam sourceTop "Slice_p" "mode" = some "Lower Bit Location + Width" := by
  decide

theorem feedback_slice_exact :
    sourceParam sourceTop "Slice" "base0" = some "LSB of Input" ∧
    sourceParam sourceTop "Slice" "bit0" = some "0" ∧
    sourceParam sourceTop "Slice" "mode" = some "Lower Bit Location + Width" ∧
    sourceParam sourceTop "Slice" "nbits" = some "n_bits_out" := by
  decide

theorem embedded_settings :
    sourceParam sourceTop "pulse_ext" "mask_initialization" = some "bits = ceil(log2(pulse_len+1));" ∧
    sourceParam sourceTop "delay_bram" "mask_initialization" =
      some "if (DelayLen <= bram_latency)\n\terror('delay value must be greater than BRAM Latency');\nend\nBitWidth = max(ceil(log2(DelayLen)), 2);" ∧
    sourceParam sourceDelayBram "Constant2" "const" = some "1" ∧
    sourceParam sourceDelayBram "Counter" "cnt_type" = some "Count Limited" ∧
    sourceParam sourceDelayBram "Counter" "cnt_by_val" = some "1" ∧
    sourceParam sourceDelayBram "Counter" "n_bits" = some "BitWidth" ∧
    sourceParam sourceDelayBram "Single Port RAM" "depth" = some "2^BitWidth" ∧
    sourceParam sourceDelayBram "Single Port RAM" "en" = some "off" ∧
    sourceParam sourcePulseExt "Constant5" "const" = some "pulse_len" ∧
    sourceParam sourcePulseExt "Constant5" "n_bits" = some "bits" ∧
    sourceParam sourcePulseExt "Counter3" "cnt_by_val" = some "1" ∧
    sourceParam sourcePulseExt "Counter3" "n_bits" = some "bits" ∧
    sourceParam sourcePulseExt "Counter3" "cnt_type" = some "Free Running" ∧
    sourceParam sourcePulseExt "Relational5" "latency" = some "0" ∧
    sourceParam sourcePosedge "Logical" "logical_function" = some "AND" ∧
    sourceParam sourcePosedge "Logical" "latency" = some "0" ∧
    sourceParam sourcePosedge "Inverter" "latency" = some "0" := by
  decide

/- Each equality fixes the entire ordered parameter list for one reference.
This also binds inactive settings and excludes extra or duplicate keys. The
output Reinterpret arithmetic here is the saved value before the callback. -/
theorem slice_parameters_exact :
    sourceNodeParams sourceTop "Slice" =
      [("base0", "LSB of Input"), ("base1", "MSB of Input"), ("bit0", "0"), ("bit1", "0"),
       ("block_type", "slice"), ("block_version", "11.4"), ("boolean_output", "off"),
       ("dbl_ovrd", "off"), ("mode", "Lower Bit Location + Width"), ("nbits", "n_bits_out")] ∧
    sourceNodeParams sourceTop "Slice_A" =
      [("base0", "LSB of Input"), ("base1", "MSB of Input"), ("bit0", "0"), ("bit1", "0"),
       ("block_type", "slice"), ("block_version", "11.4"), ("boolean_output", "off"),
       ("dbl_ovrd", "off"), ("mode", "Upper Bit Location + Width"), ("nbits", "30")] ∧
    sourceNodeParams sourceTop "Slice_B" =
      [("base0", "LSB of Input"), ("base1", "MSB of Input"), ("bit0", "0"), ("bit1", "0"),
       ("block_type", "slice"), ("block_version", "11.4"), ("boolean_output", "off"),
       ("dbl_ovrd", "off"), ("mode", "Lower Bit Location + Width"), ("nbits", "18")] ∧
    sourceNodeParams sourceTop "Slice_p" =
      [("base0", "LSB of Input"), ("base1", "MSB of Input"), ("bit0", "0"), ("bit1", "0"),
       ("block_type", "slice"), ("block_version", "11.4"), ("boolean_output", "off"),
       ("dbl_ovrd", "off"), ("mode", "Lower Bit Location + Width"), ("nbits", "32")] :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem reinterpret_parameters_exact :
    sourceNodeParams sourceTop "Reinterpret" =
      [("arith_type", "Signed  (2's comp)"), ("bin_pt", "bin_pt_in"),
       ("block_type", "reinterpret"), ("block_version", "10.1.3"), ("force_arith_type", "on"),
       ("force_bin_pt", "on")] ∧
    sourceNodeParams sourceTop "Reinterpret_A" =
      [("arith_type", "Signed  (2's comp)"), ("bin_pt", "0"), ("block_type", "reinterpret"),
       ("block_version", "10.1.3"), ("force_arith_type", "on"), ("force_bin_pt", "on")] ∧
    sourceNodeParams sourceTop "Reinterpret_B" =
      [("arith_type", "Signed  (2's comp)"), ("bin_pt", "0"), ("block_type", "reinterpret"),
       ("block_version", "10.1.3"), ("force_arith_type", "on"), ("force_bin_pt", "on")] ∧
    sourceNodeParams sourceTop "Reinterpret_C" =
      [("arith_type", "Signed  (2's comp)"), ("bin_pt", "0"), ("block_type", "reinterpret"),
       ("block_version", "10.1.3"), ("force_arith_type", "off"), ("force_bin_pt", "on")] :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem convert_parameters_exact :
    sourceNodeParams sourceTop "Convert_AB" =
      [("arith_type", "Signed  (2's comp)"), ("bin_pt", "0"), ("block_type", "convert"),
       ("block_version", "10.1.3"), ("dbl_ovrd", "off"), ("en", "off"), ("exp_bits", "8"),
       ("float_type", "Single"), ("fraction_bits", "24"),
       ("gui_display_data_type", "Fixed-point"), ("latency", "0"), ("n_bits", "48"),
       ("overflow", "Wrap"), ("pipeline", "on"), ("quantization", "Truncate")] ∧
    sourceNodeParams sourceTop "Convert_C" =
      [("arith_type", "Signed  (2's comp)"), ("bin_pt", "0"), ("block_type", "convert"),
       ("block_version", "10.1.3"), ("dbl_ovrd", "off"), ("en", "off"), ("exp_bits", "8"),
       ("float_type", "Single"), ("fraction_bits", "24"),
       ("gui_display_data_type", "Fixed-point"), ("latency", "0"), ("n_bits", "48"),
       ("overflow", "Wrap"), ("pipeline", "on"), ("quantization", "Truncate")] :=
  ⟨rfl, rfl⟩

theorem dsp_parameters_exact :
    sourceNodeParams sourceTop "DSP48E" =
      [("addsub_mode", "ONE48"), ("block_type", "dsp48e"), ("block_version", "10.1.3"),
       ("en_a1", "off"), ("en_a2", "off"), ("en_all", "off"), ("en_alumode", "off"),
       ("en_b1", "off"), ("en_b2", "off"), ("en_c", "off"), ("en_carry_in", "off"),
       ("en_ctrl", "off"), ("en_mult", "off"), ("en_multcarryin", "off"), ("en_p", "off"),
       ("mask_from_creg", "off"), ("pattern", "'000000000000'"), ("pattern_from_creg", "off"),
       ("pattern_mask", "'3FFFFFFFFFFF'"), ("pipeline_a", "1"), ("pipeline_acout", "1"),
       ("pipeline_alumode", "on"), ("pipeline_b", "1"), ("pipeline_bcout", "1"),
       ("pipeline_c", "on"), ("pipeline_carryin", "on"), ("pipeline_carryinsel", "on"),
       ("pipeline_mult", "on"), ("pipeline_opmode", "on"), ("pipeline_p", "on"),
       ("reset_preg", "off"), ("rst_a", "off"), ("rst_all", "off"), ("rst_alumode", "off"),
       ("rst_b", "off"), ("rst_c", "off"), ("rst_carry_in", "off"), ("rst_ctrl", "off"),
       ("rst_mult", "off"), ("rst_p", "off"), ("sel_rounding_mask", "Select mask"),
       ("use_a", "Direct from A Port"), ("use_acout", "off"), ("use_b", "Direct from B Port"),
       ("use_bcout", "off"), ("use_carrycascin", "off"), ("use_carrycascout", "off"),
       ("use_carryout", "off"), ("use_creg", "on"), ("use_multsignin", "off"),
       ("use_multsignout", "off"), ("use_op", "off"), ("use_overflow", "off"),
       ("use_patternbdetect", "off"), ("use_patterndetect", "off"), ("use_pcin", "off"),
       ("use_pcout", "off"), ("use_synth_model", "off"), ("use_underflow", "off"),
       ("xl_useadderonly", "off")] :=
  rfl

theorem opmode_parameters_exact :
    sourceNodeParams sourceTop "Concat" =
      [("block_type", "concat"), ("block_version", "11.4"), ("dbl_ovrd", "off"),
       ("num_inputs", "3")] ∧
    sourceNodeParams sourceTop "Inverter" =
      [("block_type", "inv"), ("block_version", "11.4"), ("dbl_ovrd", "off"), ("en", "off"),
       ("latency", "0")] :=
  ⟨rfl, rfl⟩

theorem control_constants_exact :
    sourceNodeParams sourceTop "alumode" =
      [("arith_type", "Unsigned"), ("bin_pt", "0"), ("block_type", "constant"),
       ("block_version", "10.1.3"), ("carry", "CIN"), ("const", "0"), ("dbl_ovrd", "off"),
       ("equ", "P=C"), ("exp_width", "8"), ("explicit_period", "on"), ("frac_width", "24"),
       ("gui_display_data_type", "Fixed-point"), ("inp1", "P"), ("inp2", "PCIN>>17"),
       ("n_bits", "4"), ("opr", "+"), ("opselect", "C"), ("period", "1"),
       ("preci_type", "Single")] ∧
    sourceNodeParams sourceTop "carryin" =
      [("arith_type", "Unsigned"), ("bin_pt", "0"), ("block_type", "constant"),
       ("block_version", "10.1.3"), ("carry", "CIN"), ("const", "0"), ("dbl_ovrd", "off"),
       ("equ", "P=C"), ("exp_width", "8"), ("explicit_period", "on"), ("frac_width", "24"),
       ("gui_display_data_type", "Fixed-point"), ("inp1", "P"), ("inp2", "PCIN>>17"),
       ("n_bits", "1"), ("opr", "+"), ("opselect", "C"), ("period", "1"),
       ("preci_type", "Single")] ∧
    sourceNodeParams sourceTop "carryinsel" =
      [("arith_type", "Unsigned"), ("bin_pt", "0"), ("block_type", "constant"),
       ("block_version", "10.1.3"), ("carry", "CIN"), ("const", "0"), ("dbl_ovrd", "off"),
       ("equ", "P=C"), ("exp_width", "8"), ("explicit_period", "on"), ("frac_width", "24"),
       ("gui_display_data_type", "Fixed-point"), ("inp1", "P"), ("inp2", "PCIN>>17"),
       ("n_bits", "3"), ("opr", "+"), ("opselect", "C"), ("period", "1"),
       ("preci_type", "Single")] ∧
    sourceNodeParams sourceTop "opmode_Z" =
      [("arith_type", "Unsigned"), ("bin_pt", "0"), ("block_type", "constant"),
       ("block_version", "10.1.3"), ("carry", "CIN"), ("const", "3"), ("dbl_ovrd", "off"),
       ("equ", "P=C"), ("exp_width", "8"), ("explicit_period", "on"), ("frac_width", "24"),
       ("gui_display_data_type", "Fixed-point"), ("inp1", "P"), ("inp2", "PCIN>>17"),
       ("n_bits", "5"), ("opr", "+"), ("opselect", "C"), ("period", "1"),
       ("preci_type", "Single")] :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem ram_parameters_exact :
    sourceNodeParams sourceDelayBram "Constant2" =
      [("arith_type", "Boolean"), ("bin_pt", "0"), ("block_type", "constant"),
       ("block_version", "10.1.3"), ("carry", "CIN"), ("const", "1"), ("dbl_ovrd", "off"),
       ("equ", "P=C"), ("exp_width", "8"), ("explicit_period", "on"), ("frac_width", "24"),
       ("gui_display_data_type", "Fixed-point"), ("inp1", "P"), ("inp2", "PCIN>>17"),
       ("n_bits", "1"), ("opr", "+"), ("opselect", "C"), ("period", "1"),
       ("preci_type", "Single")] ∧
    sourceNodeParams sourceDelayBram "Counter" =
      [("arith_type", "Unsigned"), ("bin_pt", "0"), ("block_type", "counter"),
       ("block_version", "10.1.3"), ("cnt_by_val", "1"),
       ("cnt_to", "DelayLen - bram_latency - 1"), ("cnt_type", "Count Limited"),
       ("dbl_ovrd", "off"), ("en", "off"), ("explicit_period", "off"),
       ("implementation", "Fabric"), ("load_pin", "off"), ("n_bits", "BitWidth"),
       ("operation", "Up"), ("period", "1"), ("rst", "off"), ("start_count", "0"),
       ("use_behavioral_HDL", "off"), ("use_rpm", "off")] ∧
    sourceNodeParams sourceDelayBram "Single Port RAM" =
      [("block_type", "spram"), ("block_version", "10.1.3"), ("dbl_ovrd", "off"),
       ("depth", "2^BitWidth"), ("distributed_mem", "Block RAM"), ("en", "off"),
       ("initVector", "0"), ("init_reg", "0"), ("latency", "bram_latency"),
       ("optimize", "Area"), ("optimize_latency", "off"), ("rst", "off"),
       ("simulation_type", "fast_sim"), ("write_mode", "Read Before Write")] :=
  ⟨rfl, rfl, rfl⟩

theorem pulse_parameters_exact :
    sourceNodeParams sourcePulseExt "Constant5" =
      [("arith_type", "Unsigned"), ("bin_pt", "0"), ("block_type", "constant"),
       ("block_version", "10.1.3"), ("carry", "CIN"), ("const", "pulse_len"),
       ("dbl_ovrd", "off"), ("equ", "P=C"), ("exp_width", "8"), ("explicit_period", "off"),
       ("frac_width", "24"), ("gui_display_data_type", "Fixed-point"), ("inp1", "P"),
       ("inp2", "PCIN>>17"), ("n_bits", "bits"), ("opr", "+"), ("opselect", "C"),
       ("period", "1"), ("preci_type", "Single")] ∧
    sourceNodeParams sourcePulseExt "Counter3" =
      [("arith_type", "Unsigned"), ("bin_pt", "0"), ("block_type", "counter"),
       ("block_version", "10.1.3"), ("cnt_by_val", "1"), ("cnt_to", "1023"),
       ("cnt_type", "Free Running"), ("dbl_ovrd", "off"), ("en", "on"),
       ("explicit_period", "on"), ("implementation", "Fabric"), ("load_pin", "off"),
       ("n_bits", "bits"), ("operation", "Up"), ("period", "1"), ("rst", "on"),
       ("start_count", "0"), ("use_behavioral_HDL", "off"), ("use_rpm", "on")] ∧
    sourceNodeParams sourcePulseExt "Relational5" =
      [("block_type", "relational"), ("block_version", "10.1.3"), ("dbl_ovrd", "off"),
       ("en", "off"), ("latency", "0"), ("mode", "a!=b"), ("op_type", "Bool")] :=
  ⟨rfl, rfl, rfl⟩

theorem gate_parameters_exact :
    sourceNodeParams sourcePulseExt "Armed" =
      [("block_type", "register"), ("block_version", "10.1.3"), ("dbl_ovrd", "off"),
       ("en", "on"), ("init", "0"), ("rst", "off")] ∧
    sourceNodeParams sourcePulseExt "Gate" = sourceNodeParams sourcePosedge "Logical" :=
  ⟨rfl, rfl⟩

theorem edge_parameters_exact :
    sourceNodeParams sourcePosedge "Delay" =
      [("block_type", "delay"), ("block_version", "10.1.3"), ("dbl_ovrd", "off"), ("en", "off"),
       ("latency", "1"), ("reg_retiming", "off"), ("rst", "off")] ∧
    sourceNodeParams sourcePosedge "Inverter" =
      [("block_type", "inv"), ("block_version", "10.1.3"), ("dbl_ovrd", "off"), ("en", "off"),
       ("latency", "0")] ∧
    sourceNodeParams sourcePosedge "Logical" =
      [("align_bp", "on"), ("arith_type", "Unsigned"), ("bin_pt", "2"),
       ("block_type", "logical"), ("block_version", "10.1.3"), ("dbl_ovrd", "off"),
       ("en", "off"), ("inputs", "2"), ("latency", "0"), ("logical_function", "AND"),
       ("n_bits", "8"), ("precision", "Full")] :=
  ⟨rfl, rfl, rfl⟩

end Casper.Dsp48eBramVacc
