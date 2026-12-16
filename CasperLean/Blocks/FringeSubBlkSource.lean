import CasperLean.Blocks.FringeSubBlk

/-! Exact pinned source graph metadata for casper_library_delays/Fringe_sub_blk.
These declarations record the saved CASPER graph; they do not claim execution of
MATLAB, Simulink, System Generator, or the generic CasperLean netlist interpreter. -/

namespace Casper.FringeSubBlk

structure SourceNode where
  sid : String
  name : String
  kind : String
  sourceBlock : String
  inputPorts : Nat
  outputPorts : Nat
  publicPort : Option Nat
  parameters : List (String × String)
  deriving DecidableEq, Repr

structure SourceWire where
  srcSid : String
  srcPort : Nat
  dstSid : String
  dstPort : Nat
  deriving DecidableEq, Repr

structure SourceMaskParameter where
  name : String
  defaultValue : String
  deriving DecidableEq, Repr

def sourceRevision : String := "6989d899ee09873333fdad1b6c182869bcfa027f"

def sourceCatalogEntry : String := "casper_library_delays/Fringe_sub_blk"

def sourceMaskParameters : List SourceMaskParameter :=
  [⟨"fft_len", "1024"⟩, ⟨"theta_bits", "20"⟩,
   ⟨"theta_binary_bits", "17"⟩, ⟨"fft_cycle_bits", "17"⟩,
   ⟨"sync_period", "27"⟩]

def sourceNodes : List SourceNode :=
  [
⟨"74", "sync", "Inport", "", 0, 1, some 1, []⟩,
   ⟨"75", "theta_fs", "Inport", "", 0, 1, some 2, []⟩,
   ⟨"76", "en_theta_fs", "Inport", "", 0, 1, some 3, []⟩,
   ⟨"77", "fft_fs", "Inport", "", 0, 1, some 4, []⟩,
   ⟨"78", "Convert1", "Reference", "xbsIndex_r4/Convert", 1, 1, none, [("arith_type", "Boolean"), ("n_bits", "8"), ("bin_pt", "6"), ("en", "off"), ("latency", "0"), ("quantization", "Truncate"), ("overflow", "Wrap")]⟩,
   ⟨"79", "Delay1", "Reference", "xbsIndex_r4/Delay", 1, 1, none, [("rst", "off"), ("en", "off"), ("latency", "1")]⟩,
   ⟨"80", "Delay2", "Reference", "xbsIndex_r4/Delay", 1, 1, none, [("rst", "off"), ("en", "off"), ("latency", "1")]⟩,
   ⟨"81", "Delay3", "Reference", "xbsIndex_r4/Delay", 1, 1, none, [("rst", "off"), ("en", "off"), ("latency", "2")]⟩,
   ⟨"82", "FFT_Chnl_Cnt1", "Reference", "xbsIndex_r4/Counter", 1, 1, none, [("cnt_type", "Free Running"), ("cnt_to", "Inf"), ("operation", "Up"), ("start_count", "0"), ("cnt_by_val", "1"), ("arith_type", "Unsigned"), ("n_bits", "(ceil(log2(fft_len)))-1"), ("bin_pt", "0"), ("load_pin", "off"), ("rst", "on"), ("en", "off"), ("explicit_period", "off"), ("period", "1")]⟩,
   ⟨"83", "FFT_Cycle_Cnt1", "Reference", "xbsIndex_r4/Counter", 2, 1, none, [("cnt_type", "Free Running"), ("cnt_to", "Inf"), ("operation", "Up"), ("start_count", "0"), ("cnt_by_val", "1"), ("arith_type", "Unsigned"), ("n_bits", "fft_cycle_bits"), ("bin_pt", "0"), ("load_pin", "off"), ("rst", "on"), ("en", "on"), ("explicit_period", "off"), ("period", "1")]⟩,
   ⟨"84", "FFT_Length1", "Reference", "xbsIndex_r4/Constant", 0, 1, none, [("arith_type", "Unsigned"), ("n_bits", "(ceil(log2(fft_len))) -1"), ("bin_pt", "0"), ("explicit_period", "on"), ("period", "1"), ("const", "(fft_len/2)-1")]⟩,
   ⟨"85", "Fringe_Rate_Reg1", "Reference", "xbsIndex_r4/Register", 2, 1, none, [("rst", "off"), ("en", "on"), ("init", "0")]⟩,
   ⟨"86", "Fringe_Theta_Cnt", "Reference", "xbsIndex_r4/Counter", 3, 1, none, [("cnt_type", "Free Running"), ("cnt_to", "Inf"), ("operation", "Up"), ("start_count", "0"), ("cnt_by_val", "1"), ("arith_type", "Unsigned"), ("n_bits", "theta_bits"), ("bin_pt", "0"), ("load_pin", "on"), ("rst", "off"), ("en", "on"), ("explicit_period", "on"), ("period", "1")]⟩,
   ⟨"87", "Logical1", "Reference", "xbsIndex_r4/Logical", 2, 1, none, [("arith_type", "Unsigned"), ("n_bits", "1"), ("bin_pt", "0"), ("en", "off"), ("latency", "0"), ("precision", "Full"), ("align_bp", "on"), ("logical_function", "OR"), ("inputs", "2")]⟩,
   ⟨"88", "Logical2", "Reference", "xbsIndex_r4/Logical", 2, 1, none, [("arith_type", "Unsigned"), ("n_bits", "1"), ("bin_pt", "0"), ("en", "off"), ("latency", "0"), ("precision", "Full"), ("align_bp", "on"), ("logical_function", "AND"), ("inputs", "2")]⟩,
   ⟨"89", "Logical3", "Reference", "xbsIndex_r4/Logical", 2, 1, none, [("arith_type", "Unsigned"), ("n_bits", "1"), ("bin_pt", "0"), ("en", "off"), ("latency", "0"), ("precision", "Full"), ("align_bp", "on"), ("logical_function", "OR"), ("inputs", "2")]⟩,
   ⟨"90", "Reinterpret", "Reference", "xbsIndex_r4/Reinterpret", 1, 1, none, [("arith_type", "Signed  (2's comp)"), ("bin_pt", "theta_binary_bits"), ("force_arith_type", "on"), ("force_bin_pt", "on")]⟩,
   ⟨"91", "Relational1", "Reference", "xbsIndex_r4/Relational", 2, 1, none, [("en", "off"), ("latency", "0"), ("mode", "a=b"), ("op_type", "Bool")]⟩,
   ⟨"92", "Relational2", "Reference", "xbsIndex_r4/Relational", 2, 1, none, [("en", "off"), ("latency", "0"), ("mode", "a=b"), ("op_type", "Bool")]⟩,
   ⟨"93", "Relational_sel", "Reference", "xbsIndex_r4/Relational", 2, 1, none, [("en", "off"), ("latency", "0"), ("mode", "a!=b"), ("op_type", "Bool")]⟩,
   ⟨"94", "fstop_mux", "Reference", "xbsIndex_r4/Mux", 3, 1, none, [("arith_type", "Signed  (2's comp)"), ("n_bits", "8"), ("bin_pt", "2"), ("en", "off"), ("latency", "0"), ("precision", "Full"), ("quantization", "Truncate"), ("overflow", "Wrap"), ("inputs", "2")]⟩,
   ⟨"95", "fstop_sel1", "Reference", "xbsIndex_r4/Constant", 0, 1, none, [("arith_type", "Unsigned"), ("n_bits", "17"), ("bin_pt", "0"), ("explicit_period", "on"), ("period", "1"), ("const", "0")]⟩,
   ⟨"241", "posedge1", "Reference", "casper_library_misc/edge_detect", 1, 1, none, [("edge", "Rising"), ("polarity", "Active High")]⟩,
   ⟨"242", "pulse_ext", "Reference", "casper_library_misc/pulse_ext", 1, 1, none, [("pulse_len", "sync_period")]⟩,
   ⟨"98", "fringe_theta_out", "Outport", "", 1, 0, some 1, []⟩]

def sourceWires : List SourceWire :=
  [
⟨"241", 1, "87", 1⟩,
   ⟨"241", 1, "89", 2⟩,
   ⟨"87", 1, "78", 1⟩,
   ⟨"82", 1, "91", 1⟩,
   ⟨"84", 1, "91", 2⟩,
   ⟨"78", 1, "83", 1⟩,
   ⟨"91", 1, "83", 2⟩,
   ⟨"83", 1, "92", 1⟩,
   ⟨"85", 1, "92", 2⟩,
   ⟨"92", 1, "241", 1⟩,
   ⟨"242", 1, "88", 2⟩,
   ⟨"88", 1, "79", 1⟩,
   ⟨"79", 1, "86", 1⟩,
   ⟨"79", 1, "94", 2⟩,
   ⟨"80", 1, "89", 1⟩,
   ⟨"95", 1, "93", 1⟩,
   ⟨"93", 1, "94", 1⟩,
   ⟨"89", 1, "94", 3⟩,
   ⟨"94", 1, "86", 3⟩,
   ⟨"86", 1, "81", 1⟩,
   ⟨"81", 1, "90", 1⟩,
   ⟨"76", 1, "242", 1⟩,
   ⟨"75", 1, "86", 2⟩,
   ⟨"74", 1, "88", 1⟩,
   ⟨"74", 1, "80", 1⟩,
   ⟨"74", 1, "87", 2⟩,
   ⟨"74", 1, "82", 1⟩,
   ⟨"74", 1, "85", 2⟩,
   ⟨"90", 1, "98", 1⟩,
   ⟨"77", 1, "85", 1⟩,
   ⟨"77", 1, "93", 2⟩]

def edgeDetectNodes : List SourceNode :=
  [
⟨"56:1", "in", "Inport", "", 0, 1, some 1, []⟩,
   ⟨"56:2", "Delay", "Reference", "xbsIndex_r4/Delay", 1, 1, none, [("rst", "off"), ("en", "off"), ("latency", "1")]⟩,
   ⟨"56:3", "Inverter", "Reference", "xbsIndex_r4/Inverter", 1, 1, none, [("en", "off"), ("latency", "0")]⟩,
   ⟨"56:4", "edge_op", "Reference", "xbsIndex_r4/Logical", 2, 1, none, [("arith_type", "Unsigned"), ("n_bits", "8"), ("bin_pt", "2"), ("en", "off"), ("latency", "0"), ("precision", "Full"), ("align_bp", "on"), ("logical_function", "NOR"), ("inputs", "2")]⟩,
   ⟨"56:5", "out", "Outport", "", 1, 0, some 1, []⟩]

def edgeDetectWires : List SourceWire :=
  [
⟨"56:2", 1, "56:4", 2⟩,
   ⟨"56:1", 1, "56:2", 1⟩,
   ⟨"56:1", 1, "56:3", 1⟩,
   ⟨"56:4", 1, "56:5", 1⟩,
   ⟨"56:3", 1, "56:4", 1⟩]

def pulseExtNodes : List SourceNode :=
  [
⟨"110", "in", "Inport", "", 0, 1, some 1, []⟩,
   ⟨"111", "Constant5", "Reference", "xbsIndex_r4/Constant", 0, 1, none, [("arith_type", "Unsigned"), ("n_bits", "bits"), ("bin_pt", "0"), ("explicit_period", "off"), ("period", "1"), ("const", "pulse_len")]⟩,
   ⟨"112", "Counter3", "Reference", "xbsIndex_r4/Counter", 2, 1, none, [("cnt_type", "Free Running"), ("cnt_to", "1023"), ("operation", "Up"), ("start_count", "0"), ("cnt_by_val", "1"), ("arith_type", "Unsigned"), ("n_bits", "bits"), ("bin_pt", "0"), ("load_pin", "off"), ("rst", "on"), ("en", "on"), ("explicit_period", "on"), ("period", "1")]⟩,
   ⟨"113", "Relational5", "Reference", "xbsIndex_r4/Relational", 2, 1, none, [("en", "off"), ("latency", "0"), ("mode", "a!=b"), ("op_type", "Bool")]⟩,
   ⟨"552", "posedge", "Reference", "$bdroot/edge_detect", 1, 1, none, [("edge", "Rising"), ("polarity", "Active High")]⟩,
   ⟨"120", "out", "Outport", "", 1, 0, some 1, []⟩]

def pulseExtWires : List SourceWire :=
  [
⟨"552", 1, "112", 1⟩,
   ⟨"110", 1, "552", 1⟩,
   ⟨"113", 1, "120", 1⟩,
   ⟨"113", 1, "112", 2⟩,
   ⟨"111", 1, "113", 2⟩,
   ⟨"112", 1, "113", 1⟩]


/-! Independent, closed contracts for the literal tables. These cover spare
parameters and inactive ports too, even when the interpreter reads only a
subset. The reference constructors factor the shared vendor settings. -/

theorem source_identity_and_defaults :
    sourceRevision = "6989d899ee09873333fdad1b6c182869bcfa027f" ∧
    sourceCatalogEntry = "casper_library_delays/Fringe_sub_blk" ∧
    sourceMaskParameters = [⟨"fft_len", "1024"⟩, ⟨"theta_bits", "20"⟩,
      ⟨"theta_binary_bits", "17"⟩, ⟨"fft_cycle_bits", "17"⟩, ⟨"sync_period", "27"⟩] ∧
    defaultConfig = ⟨9, 511, 20, 17, 17, 5, 27⟩ ∧
    defaultPolicies = ⟨.controlFirst, .controlFirst, .enableFirst⟩ := by decide

private def primitiveRecord (sid name kind : String) (arity : Nat)
    (params : List (String × String)) : SourceNode :=
  ⟨sid, name, "Reference", "xbsIndex_r4/" ++ kind, arity, 1, none, params⟩

private def counterRecord (sid name : String) (arity : Nat)
    (limit bits load reset enable period : String) : SourceNode :=
  primitiveRecord sid name "Counter" arity
    [("cnt_type", "Free Running"), ("cnt_to", limit), ("operation", "Up"),
     ("start_count", "0"), ("cnt_by_val", "1"), ("arith_type", "Unsigned"),
     ("n_bits", bits), ("bin_pt", "0"), ("load_pin", load), ("rst", reset),
     ("en", enable), ("explicit_period", period), ("period", "1")]

private def logicRecord (sid name bits point op : String) : SourceNode :=
  primitiveRecord sid name "Logical" 2
    [("arith_type", "Unsigned"), ("n_bits", bits), ("bin_pt", point), ("en", "off"),
     ("latency", "0"), ("precision", "Full"), ("align_bp", "on"),
     ("logical_function", op), ("inputs", "2")]

private def relationRecord (sid name mode : String) : SourceNode :=
  primitiveRecord sid name "Relational" 2
    [("en", "off"), ("latency", "0"), ("mode", mode), ("op_type", "Bool")]

private def constantRecord (sid name bits period value : String) : SourceNode :=
  primitiveRecord sid name "Constant" 0
    [("arith_type", "Unsigned"), ("n_bits", bits), ("bin_pt", "0"),
     ("explicit_period", period), ("period", "1"), ("const", value)]

private def delayRecord (sid name latency : String) : SourceNode :=
  primitiveRecord sid name "Delay" 1 [("rst", "off"), ("en", "off"), ("latency", latency)]

theorem parent_inventory_exact :
    sourceNodes = [
    ⟨"74", "sync", "Inport", "", 0, 1, some 1, []⟩,
    ⟨"75", "theta_fs", "Inport", "", 0, 1, some 2, []⟩,
    ⟨"76", "en_theta_fs", "Inport", "", 0, 1, some 3, []⟩,
    ⟨"77", "fft_fs", "Inport", "", 0, 1, some 4, []⟩,
    primitiveRecord "78" "Convert1" "Convert" 1
      [("arith_type", "Boolean"), ("n_bits", "8"), ("bin_pt", "6"), ("en", "off"), ("latency", "0"), ("quantization", "Truncate"), ("overflow", "Wrap")],
    delayRecord "79" "Delay1" "1",
    delayRecord "80" "Delay2" "1",
    delayRecord "81" "Delay3" "2",
    counterRecord "82" "FFT_Chnl_Cnt1" 1 "Inf" "(ceil(log2(fft_len)))-1" "off" "on" "off" "off",
    counterRecord "83" "FFT_Cycle_Cnt1" 2 "Inf" "fft_cycle_bits" "off" "on" "on" "off",
    constantRecord "84" "FFT_Length1" "(ceil(log2(fft_len))) -1" "on" "(fft_len/2)-1",
    primitiveRecord "85" "Fringe_Rate_Reg1" "Register" 2
      [("rst", "off"), ("en", "on"), ("init", "0")],
    counterRecord "86" "Fringe_Theta_Cnt" 3 "Inf" "theta_bits" "on" "off" "on" "on",
    logicRecord "87" "Logical1" "1" "0" "OR",
    logicRecord "88" "Logical2" "1" "0" "AND",
    logicRecord "89" "Logical3" "1" "0" "OR",
    primitiveRecord "90" "Reinterpret" "Reinterpret" 1
      [("arith_type", "Signed  (2's comp)"), ("bin_pt", "theta_binary_bits"), ("force_arith_type", "on"), ("force_bin_pt", "on")],
    relationRecord "91" "Relational1" "a=b",
    relationRecord "92" "Relational2" "a=b",
    relationRecord "93" "Relational_sel" "a!=b",
    primitiveRecord "94" "fstop_mux" "Mux" 3
      [("arith_type", "Signed  (2's comp)"), ("n_bits", "8"), ("bin_pt", "2"), ("en", "off"), ("latency", "0"), ("precision", "Full"), ("quantization", "Truncate"), ("overflow", "Wrap"), ("inputs", "2")],
    constantRecord "95" "fstop_sel1" "17" "on" "0",
    ⟨"241", "posedge1", "Reference", "casper_library_misc/edge_detect", 1, 1, none, [("edge", "Rising"), ("polarity", "Active High")]⟩,
    ⟨"242", "pulse_ext", "Reference", "casper_library_misc/pulse_ext", 1, 1, none, [("pulse_len", "sync_period")]⟩,
    ⟨"98", "fringe_theta_out", "Outport", "", 1, 0, some 1, []⟩] := rfl

theorem parent_routing_exact :
    sourceWires = [
    ⟨"241", 1, "87", 1⟩, ⟨"241", 1, "89", 2⟩, ⟨"87", 1, "78", 1⟩,
    ⟨"82", 1, "91", 1⟩, ⟨"84", 1, "91", 2⟩, ⟨"78", 1, "83", 1⟩,
    ⟨"91", 1, "83", 2⟩, ⟨"83", 1, "92", 1⟩, ⟨"85", 1, "92", 2⟩,
    ⟨"92", 1, "241", 1⟩, ⟨"242", 1, "88", 2⟩, ⟨"88", 1, "79", 1⟩,
    ⟨"79", 1, "86", 1⟩, ⟨"79", 1, "94", 2⟩, ⟨"80", 1, "89", 1⟩,
    ⟨"95", 1, "93", 1⟩, ⟨"93", 1, "94", 1⟩, ⟨"89", 1, "94", 3⟩,
    ⟨"94", 1, "86", 3⟩, ⟨"86", 1, "81", 1⟩, ⟨"81", 1, "90", 1⟩,
    ⟨"76", 1, "242", 1⟩, ⟨"75", 1, "86", 2⟩, ⟨"74", 1, "88", 1⟩,
    ⟨"74", 1, "80", 1⟩, ⟨"74", 1, "87", 2⟩, ⟨"74", 1, "82", 1⟩,
    ⟨"74", 1, "85", 2⟩, ⟨"90", 1, "98", 1⟩, ⟨"77", 1, "85", 1⟩,
    ⟨"77", 1, "93", 2⟩] := rfl

theorem edge_inventory_exact :
    edgeDetectNodes = [
    ⟨"56:1", "in", "Inport", "", 0, 1, some 1, []⟩,
    delayRecord "56:2" "Delay" "1",
    primitiveRecord "56:3" "Inverter" "Inverter" 1
      [("en", "off"), ("latency", "0")],
    logicRecord "56:4" "edge_op" "8" "2" "NOR",
    ⟨"56:5", "out", "Outport", "", 1, 0, some 1, []⟩] := rfl

theorem edge_routing_exact :
    edgeDetectWires = [
    ⟨"56:2", 1, "56:4", 2⟩, ⟨"56:1", 1, "56:2", 1⟩, ⟨"56:1", 1, "56:3", 1⟩,
    ⟨"56:4", 1, "56:5", 1⟩, ⟨"56:3", 1, "56:4", 1⟩] := rfl

theorem pulse_inventory_exact :
    pulseExtNodes = [
    ⟨"110", "in", "Inport", "", 0, 1, some 1, []⟩,
    constantRecord "111" "Constant5" "bits" "off" "pulse_len",
    counterRecord "112" "Counter3" 2 "1023" "bits" "off" "on" "on" "on",
    relationRecord "113" "Relational5" "a!=b",
    ⟨"552", "posedge", "Reference", "$bdroot/edge_detect", 1, 1, none, [("edge", "Rising"), ("polarity", "Active High")]⟩,
    ⟨"120", "out", "Outport", "", 1, 0, some 1, []⟩] := rfl

theorem pulse_routing_exact :
    pulseExtWires = [
    ⟨"552", 1, "112", 1⟩, ⟨"110", 1, "552", 1⟩, ⟨"113", 1, "120", 1⟩,
    ⟨"113", 1, "112", 2⟩, ⟨"111", 1, "113", 2⟩, ⟨"112", 1, "113", 1⟩] := rfl

def sourceParameter (sid key : String) : Option String :=
  (sourceNodes.find? (fun node => node.sid == sid)).bind fun node =>
    (node.parameters.find? (fun pair => pair.1 == key)).map Prod.snd

def hasSourceWire (src : String) (srcPort : Nat) (dst : String)
    (dstPort : Nat) : Bool :=
  sourceWires.contains ⟨src, srcPort, dst, dstPort⟩

def sourcePublicInputs : List (String × Nat) :=
  sourceNodes.filterMap fun node =>
    if node.kind == "Inport" then node.publicPort.map (fun n => (node.name, n))
    else none

def sourcePublicOutputs : List (String × Nat) :=
  sourceNodes.filterMap fun node =>
    if node.kind == "Outport" then node.publicPort.map (fun n => (node.name, n))
    else none

/-- The exact static subsystem has 25 nodes, 31 connections and five mask fields. -/
theorem source_graph_shape :
    sourceNodes.length = 25 ∧ sourceWires.length = 31 ∧
    sourceMaskParameters.length = 5 := by decide

/-- All public port numbers, including the first-port library defaults. -/
theorem source_public_interface :
    sourcePublicInputs = [("sync", 1), ("theta_fs", 2),
      ("en_theta_fs", 3), ("fft_fs", 4)] ∧
    sourcePublicOutputs = [("fringe_theta_out", 1)] := by decide

/-- No FFT power-of-two restriction appears in the actual width/target expressions. -/
theorem source_channel_parameters :
    sourceParameter "82" "n_bits" = some "(ceil(log2(fft_len)))-1" ∧
    sourceParameter "84" "const" = some "(fft_len/2)-1" ∧
    sourceParameter "82" "operation" = some "Up" ∧
    sourceParameter "82" "cnt_by_val" = some "1" ∧
    sourceParameter "82" "start_count" = some "0" ∧
    sourceParameter "82" "rst" = some "on" ∧
    sourceParameter "82" "en" = some "off" := by decide

/-- Phase behavior is a loaded, enabled, unsigned unit-step counter without reset. -/
theorem source_phase_parameters :
    sourceParameter "86" "n_bits" = some "theta_bits" ∧
    sourceParameter "86" "bin_pt" = some "0" ∧
    sourceParameter "86" "arith_type" = some "Unsigned" ∧
    sourceParameter "86" "operation" = some "Up" ∧
    sourceParameter "86" "cnt_by_val" = some "1" ∧
    sourceParameter "86" "start_count" = some "0" ∧
    sourceParameter "86" "load_pin" = some "on" ∧
    sourceParameter "86" "rst" = some "off" ∧
    sourceParameter "86" "en" = some "on" := by decide

/-- The phase payload is current input; only its load control is delayed. -/
theorem source_phase_wiring :
    hasSourceWire "75" 1 "86" 2 = true ∧
    hasSourceWire "79" 1 "86" 1 = true ∧
    hasSourceWire "94" 1 "86" 3 = true ∧
    hasSourceWire "86" 1 "81" 1 = true ∧
    hasSourceWire "81" 1 "90" 1 = true ∧
    hasSourceWire "90" 1 "98" 1 = true := by decide

/-- Rate equality uses the register while the mux selects from the live rate input. -/
theorem source_rate_wiring :
    hasSourceWire "77" 1 "85" 1 = true ∧
    hasSourceWire "74" 1 "85" 2 = true ∧
    hasSourceWire "85" 1 "92" 2 = true ∧
    hasSourceWire "77" 1 "93" 2 = true ∧
    hasSourceWire "93" 1 "94" 1 = true ∧
    hasSourceWire "79" 1 "94" 2 = true ∧
    hasSourceWire "89" 1 "94" 3 = true := by decide

/-- Source delay counts and final signed reinterpretation parameters. -/
theorem source_output_parameters :
    sourceParameter "79" "latency" = some "1" ∧
    sourceParameter "80" "latency" = some "1" ∧
    sourceParameter "81" "latency" = some "2" ∧
    sourceParameter "90" "force_arith_type" = some "on" ∧
    sourceParameter "90" "arith_type" = some "Signed  (2's comp)" ∧
    sourceParameter "90" "force_bin_pt" = some "on" ∧
    sourceParameter "90" "bin_pt" = some "theta_binary_bits" := by decide

/-- The child is a rising-edge detector; the extender length is not exponentiated. -/
theorem source_child_parameters :
    sourceParameter "241" "edge" = some "Rising" ∧
    sourceParameter "241" "polarity" = some "Active High" ∧
    sourceParameter "242" "pulse_len" = some "sync_period" ∧
    edgeDetectNodes.length = 5 ∧ edgeDetectWires.length = 5 ∧
    pulseExtNodes.length = 6 ∧ pulseExtWires.length = 6 := by decide

/-! Source-expression resolution. The parent mask performs no validation.
These declarations preserve signed raw fields and unevaluated text separately
from the total resolved Config model. They do not simulate MATLAB expressions
or claim that vendor tools accept every mathematical zero-width configuration. -/

structure RawSignedFields where
  fftLen : Int
  thetaBits : Int
  thetaBinaryBits : Int
  fftCycleBits : Int
  syncPeriod : Int
  deriving DecidableEq, Repr

/-- Arbitrary expressions remain visible, including fractional, complex,
nonfinite, array-valued, and unresolved MATLAB inputs. -/
inductive RawMaskInput where
  | integerFields (fields : RawSignedFields)
  | expressions (fftLen thetaBits thetaBinaryBits fftCycleBits syncPeriod : String)
  deriving DecidableEq, Repr

/-- Model-side correspondence routes, not CASPER error cases or validation order. -/
inductive ResolutionBoundary where
  | integerExpressionDomain
  | expressionResolution
  | constantResolution
  | widthValidation
  deriving DecidableEq, Repr

def classifyRawInput : RawMaskInput → ResolutionBoundary
  | .expressions _ _ _ _ _ => .expressionResolution
  | .integerFields fields =>
      if fields.thetaBits < 0 ∨ fields.fftCycleBits < 0 then .widthValidation
      else if fields.fftLen ≤ 0 ∨ fields.syncPeriod < 0 then .expressionResolution
      else if fields.fftLen = 1 then .widthValidation
      else if fields.fftLen % 2 ≠ 0 then .constantResolution
      else .integerExpressionDomain

/-- An integer characterization of ceil(log2 n), without floating-point logs.
The predecessor clause states minimality of the enclosing power of two. -/
def CeilPow2 (n bits : Nat) : Prop :=
  0 < n ∧ n ≤ 2 ^ bits ∧ (bits = 0 ∨ 2 ^ (bits - 1) < n)

/-- Exact source expressions for positive even FFT lengths and integral
nonnegative pulse lengths. Non-power-of-two FFTs are included. Arbitrary
binary points are preserved. This relation makes no vendor acceptance claim. -/
structure ExactEvenMaskResolution (raw : RawSignedFields) (c : Config) : Prop where
  fftLength : raw.fftLen = (2 * (c.channelTarget + 1) : Nat)
  channelLog : CeilPow2 (2 * (c.channelTarget + 1)) (c.channelBits + 1)
  thetaWidth : raw.thetaBits = (c.thetaBits : Int)
  binaryPoint : raw.thetaBinaryBits = c.thetaBinaryBits
  cycleWidth : raw.fftCycleBits = (c.cycleBits : Int)
  pulseLength : raw.syncPeriod = (c.pulseTarget : Int)
  pulseLog : CeilPow2 (c.pulseTarget + 1) c.pulseBits

/-- Exact even-FFT/integral-pulse targets fit their unsigned source words;
no Constant rounding or wrapping assumption is needed on this domain. -/
theorem exact_resolution_targets_fit {raw : RawSignedFields} {c : Config}
    (h : ExactEvenMaskResolution raw c) :
    c.channelTarget < 2 ^ c.channelBits ∧ c.pulseTarget < 2 ^ c.pulseBits := by
  have hc := h.channelLog.2.1
  have hp := h.pulseLog.2.1
  simp only [Nat.pow_succ] at hc
  omega

theorem raw_expressions_require_resolution (a b c d e : String) :
    classifyRawInput (.expressions a b c d e) = .expressionResolution := rfl

theorem negative_theta_width_is_external (raw : RawSignedFields)
    (h : raw.thetaBits < 0) :
    classifyRawInput (.integerFields raw) = .widthValidation := by
  simp [classifyRawInput, h]

theorem negative_cycle_width_is_external (raw : RawSignedFields)
    (h : raw.fftCycleBits < 0) :
    classifyRawInput (.integerFields raw) = .widthValidation := by
  simp [classifyRawInput, h]

def defaultRawFields : RawSignedFields := ⟨1024, 20, 17, 17, 27⟩

/-- A zero-width boundary witness for the mathematical source expressions.
It is deliberately not labeled an accepted hardware configuration. -/
def zeroWidthRawFields : RawSignedFields := ⟨2, 0, 0, 0, 0⟩

def zeroWidthConfig : Config := ⟨0, 0, 0, 0, 0, 0, 0⟩

def minimumPositiveRawFields : RawSignedFields := ⟨4, 1, 0, 1, 1⟩

def minimumPositiveConfig : Config := ⟨1, 1, 1, 0, 1, 1, 1⟩

def fftSixRawFields : RawSignedFields := ⟨6, 3, 1, 2, 3⟩

def fftSixConfig : Config := ⟨2, 2, 3, 1, 2, 2, 3⟩

theorem default_source_resolution :
    ExactEvenMaskResolution defaultRawFields defaultConfig := by
  constructor <;> (try unfold CeilPow2) <;> decide

theorem zero_width_source_resolution :
    ExactEvenMaskResolution zeroWidthRawFields zeroWidthConfig := by
  constructor <;> (try unfold CeilPow2) <;> decide

theorem minimum_positive_source_resolution :
    ExactEvenMaskResolution minimumPositiveRawFields minimumPositiveConfig := by
  constructor <;> (try unfold CeilPow2) <;> decide

/-- FFT length six has two channel bits and target two, not a modulo-three counter. -/
theorem fft_six_source_resolution :
    ExactEvenMaskResolution fftSixRawFields fftSixConfig := by
  constructor <;> (try unfold CeilPow2) <;> decide

theorem raw_partition_witnesses :
    classifyRawInput (.integerFields defaultRawFields) = .integerExpressionDomain ∧
    classifyRawInput (.integerFields ⟨3, 1, 0, 1, 1⟩) = .constantResolution ∧
    classifyRawInput (.integerFields ⟨0, 1, 0, 1, 1⟩) = .expressionResolution ∧
    classifyRawInput (.integerFields ⟨4, -1, 0, 1, 1⟩) = .widthValidation := by
  decide

/-! Executable interpretation of the pinned graph. The state cut contains the
saved registers; combinational connections are resolved from sourceWires.
Unavailable nodes and unsupported primitive forms return none. The theorem
below proves that every used connection resolves in this source graph.
This interpreter is neither Netlist.run nor a vendor execution engine. -/

inductive GraphValue where
  | boolean (value : Bool)
  | integer (value : Int)
  | rate (value : Rate)
  deriving DecidableEq, Repr

def graphBool : Option GraphValue → Bool
  | some (GraphValue.boolean value) => value
  | _ => false

def graphInt : Option GraphValue → Int
  | some (GraphValue.integer value) => value
  | _ => 0

def graphRate : Option GraphValue → Rate
  | some (GraphValue.rate value) => value
  | _ => zeroRate

def graphParameter (node : SourceNode) (key : String) : Option String :=
  (node.parameters.find? (fun pair => pair.1 == key)).map Prod.snd

def graphHasParameter (node : SourceNode) (key value : String) : Bool :=
  graphParameter node key == some value

def graphNode (nodes : List SourceNode) (sid : String) : Option SourceNode :=
  nodes.find? (fun node => node.sid == sid)

def graphIncoming (wires : List SourceWire) (values : String → Option GraphValue)
    (sid : String) (port : Nat) : Option GraphValue :=
  match wires.find? (fun wire => wire.dstSid == sid && wire.dstPort == port) with
  | some wire => if wire.srcPort == 1 then values wire.srcSid else none
  | none => none

def graphWidth (c : Config) (expression : Option String) : Option Nat :=
  match expression with
  | some "(ceil(log2(fft_len)))-1" => some c.channelBits
  | some "(ceil(log2(fft_len))) -1" => some c.channelBits
  | some "theta_bits" => some c.thetaBits
  | some "fft_cycle_bits" => some c.cycleBits
  | some "bits" => some c.pulseBits
  | some "17" => some 17
  | _ => none

def graphCounterFormat (node : SourceNode) : Bool :=
  node.sourceBlock == "xbsIndex_r4/Counter" &&
  graphHasParameter node "cnt_type" "Free Running" &&
  graphHasParameter node "operation" "Up" &&
  graphHasParameter node "cnt_by_val" "1" &&
  graphHasParameter node "start_count" "0" &&
  graphHasParameter node "arith_type" "Unsigned" &&
  graphHasParameter node "bin_pt" "0"

def graphLogic (operation : Option String) (a b : Bool) : Option GraphValue :=
  match operation with
  | some "AND" => some (GraphValue.boolean (a && b))
  | some "OR" => some (GraphValue.boolean (a || b))
  | some "NOR" => some (GraphValue.boolean (!(a || b)))
  | _ => none

def graphEqual : GraphValue → GraphValue → Bool
  | .integer a, .integer b => a == b
  | .integer count, .rate rate => rate.matches count
  | .rate rate, .integer count => rate.matches count
  | .rate a, .rate b => a.numerator * b.denominator == b.numerator * a.denominator
  | .boolean a, .boolean b => a == b
  | _, _ => false

def graphRelation (mode : Option String) (a b : Option GraphValue) : Option GraphValue :=
  match mode, a, b with
  | some "a=b", some x, some y => some (GraphValue.boolean (graphEqual x y))
  | some "a!=b", some x, some y => some (GraphValue.boolean (!(graphEqual x y)))
  | _, _, _ => none

def graphMux2 (select a b : Option GraphValue) : Option GraphValue :=
  match select, a, b with
  | some (GraphValue.boolean choose), some (GraphValue.boolean x), some (GraphValue.boolean y) =>
      some (GraphValue.boolean (if choose then y else x))
  | _, _, _ => none

def graphLogicalNode (node : SourceNode) (port : Nat → Option GraphValue) : Option GraphValue :=
  if graphHasParameter node "latency" "0" && graphHasParameter node "en" "off" &&
      graphHasParameter node "inputs" "2" && graphHasParameter node "precision" "Full" then
    graphLogic (graphParameter node "logical_function") (graphBool (port 1)) (graphBool (port 2))
  else none

def graphRelationalNode (node : SourceNode) (port : Nat → Option GraphValue) : Option GraphValue :=
  if graphHasParameter node "latency" "0" && graphHasParameter node "en" "off" &&
      graphHasParameter node "op_type" "Bool" then
    graphRelation (graphParameter node "mode") (port 1) (port 2)
  else none

def graphConstant (c : Config) (node : SourceNode) : Option GraphValue :=
  if graphHasParameter node "arith_type" "Unsigned" &&
      graphHasParameter node "bin_pt" "0" then
    match graphParameter node "const", graphWidth c (graphParameter node "n_bits") with
    | some "(fft_len/2)-1", some width => some (GraphValue.integer (word width c.channelTarget))
    | some "pulse_len", some width => some (GraphValue.integer (word width c.pulseTarget))
    | some "0", some _ => some (GraphValue.integer 0)
    | _, _ => none
  else none

def edgeGraphPrimitive (previous : Bool) (node : SourceNode)
    (port : Nat → Option GraphValue) : Option GraphValue :=
  if node.sourceBlock == "xbsIndex_r4/Delay" then
    if graphHasParameter node "latency" "1" then some (GraphValue.boolean previous) else none
  else if node.sourceBlock == "xbsIndex_r4/Inverter" then
    if graphHasParameter node "latency" "0" then some (GraphValue.boolean (!(graphBool (port 1)))) else none
  else if node.sourceBlock == "xbsIndex_r4/Logical" then
    graphLogicalNode node port
  else none

def edgeGraphEval (current previous : Bool) : Nat → String → Option GraphValue
  | 0, _ => none
  | fuel + 1, sid =>
      match graphNode edgeDetectNodes sid with
      | none => none
      | some node =>
          if node.kind == "Inport" then some (GraphValue.boolean current)
          else if node.kind == "Outport" then
            graphIncoming edgeDetectWires (edgeGraphEval current previous fuel) sid 1
          else edgeGraphPrimitive previous node
            (graphIncoming edgeDetectWires (edgeGraphEval current previous fuel) sid)

def edgeGraphOutput (current previous : Bool) : Bool :=
  graphBool (edgeGraphEval current previous 5 "56:5")

theorem edge_graph_output_eq (current previous : Bool) :
    edgeGraphOutput current previous = rising current previous := by
  cases current <;> cases previous <;> decide

def pulseGraphPrimitive (c : Config) (s : State) (node : SourceNode)
    (port : Nat → Option GraphValue) : Option GraphValue :=
  if node.sourceBlock == "xbsIndex_r4/Counter" then
    if graphCounterFormat node then some (GraphValue.integer s.pulse) else none
  else if node.sourceBlock == "xbsIndex_r4/Constant" then graphConstant c node
  else if node.sourceBlock == "xbsIndex_r4/Relational" then
    graphRelationalNode node port
  else if node.sourceBlock == "$bdroot/edge_detect" then
    if graphHasParameter node "edge" "Rising" &&
        graphHasParameter node "polarity" "Active High" then
      some (GraphValue.boolean (edgeGraphOutput (graphBool (port 1)) s.previousEn))
    else none
  else none

def pulseGraphEval (c : Config) (s : State) (current : Bool) : Nat → String → Option GraphValue
  | 0, _ => none
  | fuel + 1, sid =>
      match graphNode pulseExtNodes sid with
      | none => none
      | some node =>
          if node.kind == "Inport" then some (GraphValue.boolean current)
          else if node.kind == "Outport" then
            graphIncoming pulseExtWires (pulseGraphEval c s current fuel) sid 1
          else pulseGraphPrimitive c s node
            (graphIncoming pulseExtWires (pulseGraphEval c s current fuel) sid)

def pulseGraphInput (c : Config) (s : State) (current : Bool) (port : Nat) : Option GraphValue :=
  graphIncoming pulseExtWires (pulseGraphEval c s current 5) "112" port

def pulseGraphOutput (c : Config) (s : State) (current : Bool) : Option GraphValue :=
  pulseGraphEval c s current 5 "120"

def mainGraphStateOutput (s : State) (node : SourceNode) : Option GraphValue :=
  if graphCounterFormat node then
    match node.sid with
    | "82" => some (GraphValue.integer s.channel)
    | "83" => some (GraphValue.integer s.cycle)
    | "86" => some (GraphValue.integer s.phase)
    | _ => none
  else if node.sourceBlock == "xbsIndex_r4/Register" && node.sid == "85" then
    some (GraphValue.rate s.rate)
  else if node.sourceBlock == "xbsIndex_r4/Delay" then
    match node.sid, graphParameter node "latency" with
    | "79", some "1" => some (GraphValue.boolean s.loadDelay)
    | "80", some "1" => some (GraphValue.boolean s.syncDelay)
    | "81", some "2" => some (GraphValue.integer s.delayTwo)
    | _, _ => none
  else none

def mainGraphInputValue (input : Input) (port : Option Nat) : Option GraphValue :=
  match port with
  | some 1 => some (GraphValue.boolean input.sync)
  | some 2 => some (GraphValue.integer input.theta)
  | some 3 => some (GraphValue.boolean input.enTheta)
  | some 4 => some (GraphValue.rate input.rate)
  | _ => none

def mainGraphPrimitive (c : Config) (s : State) (node : SourceNode)
    (port : Nat → Option GraphValue) : Option GraphValue :=
  if node.sourceBlock == "xbsIndex_r4/Logical" then
    graphLogicalNode node port
  else if node.sourceBlock == "xbsIndex_r4/Relational" then
    graphRelationalNode node port
  else if node.sourceBlock == "xbsIndex_r4/Constant" then graphConstant c node
  else if node.sourceBlock == "xbsIndex_r4/Convert" then
    if graphHasParameter node "arith_type" "Boolean" &&
        graphHasParameter node "latency" "0" then some (GraphValue.boolean (graphBool (port 1))) else none
  else if node.sourceBlock == "xbsIndex_r4/Mux" then
    if graphHasParameter node "inputs" "2" && graphHasParameter node "latency" "0" &&
        graphHasParameter node "en" "off" && graphHasParameter node "precision" "Full" then
      graphMux2 (port 1) (port 2) (port 3)
    else none
  else if node.sourceBlock == "casper_library_misc/edge_detect" then
    if graphHasParameter node "edge" "Rising" &&
        graphHasParameter node "polarity" "Active High" then
      some (GraphValue.boolean (edgeGraphOutput (graphBool (port 1)) s.previousEqual))
    else none
  else if node.sourceBlock == "casper_library_misc/pulse_ext" then
    if graphHasParameter node "pulse_len" "sync_period" then
      pulseGraphOutput c s (graphBool (port 1))
    else none
  else if node.sourceBlock == "xbsIndex_r4/Reinterpret" then
    if graphHasParameter node "force_arith_type" "on" &&
        graphHasParameter node "arith_type" "Signed  (2's comp)" &&
        graphHasParameter node "force_bin_pt" "on" &&
        graphHasParameter node "bin_pt" "theta_binary_bits" then
      some (GraphValue.integer (signed c.thetaBits (graphInt (port 1))))
    else none
  else mainGraphStateOutput s node

def sourceGraphEval (c : Config) (s : State) (input : Input) : Nat → String → Option GraphValue
  | 0, _ => none
  | fuel + 1, sid =>
      match graphNode sourceNodes sid with
      | none => none
      | some node =>
          if node.kind == "Inport" then mainGraphInputValue input node.publicPort
          else if node.kind == "Outport" then
            graphIncoming sourceWires (sourceGraphEval c s input fuel) sid 1
          else mainGraphPrimitive c s node
            (graphIncoming sourceWires (sourceGraphEval c s input fuel) sid)

def sourceGraphInput (c : Config) (s : State) (input : Input)
    (sid : String) (port : Nat) : Option GraphValue :=
  graphIncoming sourceWires (sourceGraphEval c s input 8) sid port

def graphResetNode (nodes : List SourceNode) (c : Config) (priority : Priority)
    (old : Int) (sid : String) (port : Nat → Option GraphValue) : Int :=
  match graphNode nodes sid with
  | none => old
  | some node =>
      if graphCounterFormat node && graphHasParameter node "load_pin" "off" &&
          graphHasParameter node "rst" "on" then
        match graphWidth c (graphParameter node "n_bits"), graphParameter node "en" with
        | some width, some "off" => resetCounter priority width old (graphBool (port 1)) true
        | some width, some "on" => resetCounter priority width old (graphBool (port 1)) (graphBool (port 2))
        | _, _ => old
      else old

def graphLoadNode (c : Config) (priority : Priority) (old : Int)
    (port : Nat → Option GraphValue) : Int :=
  match graphNode sourceNodes "86" with
  | none => old
  | some node =>
      if graphCounterFormat node && graphHasParameter node "load_pin" "on" &&
          graphHasParameter node "rst" "off" && graphHasParameter node "en" "on" then
        match graphWidth c (graphParameter node "n_bits") with
        | some width => loadCounter priority width old (graphInt (port 2))
            (graphBool (port 1)) (graphBool (port 3))
        | none => old
      else old

def graphRateNext (s : State) (port : Nat → Option GraphValue) : Rate :=
  match graphNode sourceNodes "85" with
  | none => s.rate
  | some node =>
      if node.sourceBlock == "xbsIndex_r4/Register" && graphHasParameter node "rst" "off" &&
          graphHasParameter node "en" "on" && graphHasParameter node "init" "0" then
        if graphBool (port 2) then graphRate (port 1) else s.rate
      else s.rate

def graphSingleDelayNext (sid : String) (old : Bool)
    (port : Nat → Option GraphValue) : Bool :=
  match graphNode sourceNodes sid with
  | none => old
  | some node =>
      if node.sourceBlock == "xbsIndex_r4/Delay" && graphHasParameter node "latency" "1" &&
          graphHasParameter node "rst" "off" && graphHasParameter node "en" "off" then
        graphBool (port 1)
      else old

def graphDoubleDelayNext (s : State) (port : Nat → Option GraphValue) : Int × Int :=
  match graphNode sourceNodes "81" with
  | none => (s.delayOne, s.delayTwo)
  | some node =>
      if node.sourceBlock == "xbsIndex_r4/Delay" && graphHasParameter node "latency" "2" &&
          graphHasParameter node "rst" "off" && graphHasParameter node "en" "off" then
        (graphInt (port 1), s.delayOne)
      else (s.delayOne, s.delayTwo)

def graphPulseNext (c : Config) (p : Policies) (s : State) (input : Input) : Int :=
  graphResetNode pulseExtNodes c p.pulseReset s.pulse "112"
    (pulseGraphInput c s (graphBool (sourceGraphInput c s input "242" 1)))

def graphStep (c : Config) (p : Policies) (s : State) (input : Input) : State :=
  { channel := graphResetNode sourceNodes c .controlFirst s.channel "82"
      (sourceGraphInput c s input "82")
    cycle := graphResetNode sourceNodes c p.cycleReset s.cycle "83"
      (sourceGraphInput c s input "83")
    rate := graphRateNext s (sourceGraphInput c s input "85")
    previousEqual := graphBool (sourceGraphInput c s input "241" 1)
    pulse := graphPulseNext c p s input
    previousEn := graphBool (sourceGraphInput c s input "242" 1)
    loadDelay := graphSingleDelayNext "79" s.loadDelay (sourceGraphInput c s input "79")
    syncDelay := graphSingleDelayNext "80" s.syncDelay (sourceGraphInput c s input "80")
    phase := graphLoadNode c p.phaseLoad s.phase (sourceGraphInput c s input "86")
    delayOne := (graphDoubleDelayNext s (sourceGraphInput c s input "81")).1
    delayTwo := (graphDoubleDelayNext s (sourceGraphInput c s input "81")).2 }

def graphOutput (c : Config) (s : State) (input : Input) : Output :=
  ⟨graphInt (sourceGraphEval c s input 8 "98"), c.thetaBits, c.thetaBinaryBits⟩

/-! Staged evaluation facts keep proof checking linear in the source graph. -/

theorem source_eval_74 (c : Config) (state : State) (input : Input) (fuel : Nat) :
    sourceGraphEval c state input (fuel + 1) "74" =
      some (GraphValue.boolean input.sync) := rfl

theorem source_eval_75 (c : Config) (state : State) (input : Input) (fuel : Nat) :
    sourceGraphEval c state input (fuel + 1) "75" =
      some (GraphValue.integer input.theta) := rfl

theorem source_eval_76 (c : Config) (state : State) (input : Input) (fuel : Nat) :
    sourceGraphEval c state input (fuel + 1) "76" =
      some (GraphValue.boolean input.enTheta) := rfl

theorem source_eval_77 (c : Config) (state : State) (input : Input) (fuel : Nat) :
    sourceGraphEval c state input (fuel + 1) "77" =
      some (GraphValue.rate input.rate) := rfl

theorem source_eval_79 (c : Config) (state : State) (input : Input) (fuel : Nat) :
    sourceGraphEval c state input (fuel + 1) "79" =
      some (GraphValue.boolean state.loadDelay) := rfl

theorem source_eval_80 (c : Config) (state : State) (input : Input) (fuel : Nat) :
    sourceGraphEval c state input (fuel + 1) "80" =
      some (GraphValue.boolean state.syncDelay) := rfl

theorem source_eval_81 (c : Config) (state : State) (input : Input) (fuel : Nat) :
    sourceGraphEval c state input (fuel + 1) "81" =
      some (GraphValue.integer state.delayTwo) := rfl

theorem source_eval_82 (c : Config) (state : State) (input : Input) (fuel : Nat) :
    sourceGraphEval c state input (fuel + 1) "82" =
      some (GraphValue.integer state.channel) := rfl

theorem source_eval_83 (c : Config) (state : State) (input : Input) (fuel : Nat) :
    sourceGraphEval c state input (fuel + 1) "83" =
      some (GraphValue.integer state.cycle) := rfl

theorem source_eval_84 (c : Config) (state : State) (input : Input) (fuel : Nat) :
    sourceGraphEval c state input (fuel + 1) "84" =
      some (GraphValue.integer (channelTargetWord c)) := rfl

theorem source_eval_85 (c : Config) (state : State) (input : Input) (fuel : Nat) :
    sourceGraphEval c state input (fuel + 1) "85" =
      some (GraphValue.rate state.rate) := rfl

theorem source_eval_86 (c : Config) (state : State) (input : Input) (fuel : Nat) :
    sourceGraphEval c state input (fuel + 1) "86" =
      some (GraphValue.integer state.phase) := rfl

theorem source_eval_95 (c : Config) (state : State) (input : Input) (fuel : Nat) :
    sourceGraphEval c state input (fuel + 1) "95" =
      some (GraphValue.integer 0) := rfl

theorem source_eval_242 (c : Config) (state : State) (input : Input) (fuel : Nat) :
    sourceGraphEval c state input (fuel + 1) "242" =
      some (GraphValue.boolean (pulseActive c state)) := rfl


theorem source_eval_91 (c : Config) (state : State) (input : Input) (fuel : Nat) :
    sourceGraphEval c state input (fuel + 2) "91" =
      some (GraphValue.boolean (channelEnd c state)) := by
  change graphRelation (some "a=b")
    (sourceGraphEval c state input (fuel + 1) "82")
    (sourceGraphEval c state input (fuel + 1) "84") = _
  rw [source_eval_82, source_eval_84]
  rfl

theorem source_eval_92 (c : Config) (state : State) (input : Input) (fuel : Nat) :
    sourceGraphEval c state input (fuel + 2) "92" =
      some (GraphValue.boolean (equality state)) := by
  change graphRelation (some "a=b")
    (sourceGraphEval c state input (fuel + 1) "83")
    (sourceGraphEval c state input (fuel + 1) "85") = _
  rw [source_eval_83, source_eval_85]
  rfl

theorem source_eval_93 (c : Config) (state : State) (input : Input) (fuel : Nat) :
    sourceGraphEval c state input (fuel + 2) "93" =
      some (GraphValue.boolean input.rate.nonzero) := by
  change graphRelation (some "a!=b")
    (sourceGraphEval c state input (fuel + 1) "95")
    (sourceGraphEval c state input (fuel + 1) "77") = _
  rw [source_eval_95, source_eval_77]
  simp only [graphRelation, graphEqual, Rate.matches, Rate.nonzero, Int.zero_mul]
  rfl

theorem source_eval_241 (c : Config) (state : State) (input : Input) (fuel : Nat) :
    sourceGraphEval c state input (fuel + 3) "241" =
      some (GraphValue.boolean (rateEdge state)) := by
  change some (GraphValue.boolean (edgeGraphOutput
    (graphBool (sourceGraphEval c state input (fuel + 2) "92")) state.previousEqual)) = _
  rw [source_eval_92]
  simp only [graphBool, edge_graph_output_eq, rateEdge]

theorem source_eval_87 (c : Config) (state : State) (input : Input) (fuel : Nat) :
    sourceGraphEval c state input (fuel + 4) "87" =
      some (GraphValue.boolean (rateEdge state || input.sync)) := by
  change graphLogic (some "OR")
    (graphBool (sourceGraphEval c state input (fuel + 3) "241"))
    (graphBool (sourceGraphEval c state input (fuel + 3) "74")) = _
  rw [source_eval_241, source_eval_74 c state input (fuel + 2)]
  rfl

theorem source_eval_78 (c : Config) (state : State) (input : Input) (fuel : Nat) :
    sourceGraphEval c state input (fuel + 5) "78" =
      some (GraphValue.boolean (rateEdge state || input.sync)) := by
  change some (GraphValue.boolean
    (graphBool (sourceGraphEval c state input (fuel + 4) "87"))) = _
  rw [source_eval_87]
  rfl

theorem source_eval_88 (c : Config) (state : State) (input : Input) (fuel : Nat) :
    sourceGraphEval c state input (fuel + 2) "88" =
      some (GraphValue.boolean (input.sync && pulseActive c state)) := by
  change graphLogic (some "AND")
    (graphBool (sourceGraphEval c state input (fuel + 1) "74"))
    (graphBool (sourceGraphEval c state input (fuel + 1) "242")) = _
  rw [source_eval_74, source_eval_242]
  rfl

theorem source_eval_89 (c : Config) (state : State) (input : Input) (fuel : Nat) :
    sourceGraphEval c state input (fuel + 4) "89" =
      some (GraphValue.boolean (state.syncDelay || rateEdge state)) := by
  change graphLogic (some "OR")
    (graphBool (sourceGraphEval c state input (fuel + 3) "80"))
    (graphBool (sourceGraphEval c state input (fuel + 3) "241")) = _
  rw [source_eval_80 c state input (fuel + 2), source_eval_241]
  rfl

theorem source_eval_94 (c : Config) (state : State) (input : Input) (fuel : Nat) :
    sourceGraphEval c state input (fuel + 5) "94" =
      some (GraphValue.boolean (phaseEnable state input)) := by
  change graphMux2
    (sourceGraphEval c state input (fuel + 4) "93")
    (sourceGraphEval c state input (fuel + 4) "79")
    (sourceGraphEval c state input (fuel + 4) "89") = _
  rw [source_eval_93 c state input (fuel + 2),
    source_eval_79 c state input (fuel + 3), source_eval_89]
  rfl

theorem source_eval_90 (c : Config) (state : State) (input : Input) (fuel : Nat) :
    sourceGraphEval c state input (fuel + 2) "90" =
      some (GraphValue.integer (signed c.thetaBits state.delayTwo)) := by
  change some (GraphValue.integer (signed c.thetaBits
    (graphInt (sourceGraphEval c state input (fuel + 1) "81")))) = _
  rw [source_eval_81]
  rfl

theorem source_eval_98 (c : Config) (state : State) (input : Input) (fuel : Nat) :
    sourceGraphEval c state input (fuel + 3) "98" =
      some (GraphValue.integer (signed c.thetaBits state.delayTwo)) := by
  change sourceGraphEval c state input (fuel + 2) "90" = _
  exact source_eval_90 c state input fuel

/-- Every used source connection has the required signal type. Thus the
projection defaults cannot conceal a missing wire in the transition bridge. -/
theorem source_graph_ports_resolve (c : Config) (s : State) (input : Input) :
    sourceGraphInput c s input "82" 1 = some (GraphValue.boolean input.sync) ∧
    sourceGraphInput c s input "83" 1 = some (GraphValue.boolean (input.sync || rateEdge s)) ∧
    sourceGraphInput c s input "83" 2 = some (GraphValue.boolean (channelEnd c s)) ∧
    sourceGraphInput c s input "85" 1 = some (GraphValue.rate input.rate) ∧
    sourceGraphInput c s input "85" 2 = some (GraphValue.boolean input.sync) ∧
    sourceGraphInput c s input "241" 1 = some (GraphValue.boolean (equality s)) ∧
    sourceGraphInput c s input "242" 1 = some (GraphValue.boolean input.enTheta) ∧
    sourceGraphInput c s input "79" 1 = some (GraphValue.boolean (input.sync && pulseActive c s)) ∧
    sourceGraphInput c s input "80" 1 = some (GraphValue.boolean input.sync) ∧
    sourceGraphInput c s input "86" 1 = some (GraphValue.boolean s.loadDelay) ∧
    sourceGraphInput c s input "86" 2 = some (GraphValue.integer input.theta) ∧
    sourceGraphInput c s input "86" 3 = some (GraphValue.boolean (phaseEnable s input)) ∧
    sourceGraphInput c s input "81" 1 = some (GraphValue.integer s.phase) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change sourceGraphEval c s input 8 "74" = _
    exact source_eval_74 c s input 7
  · change sourceGraphEval c s input 8 "78" = _
    exact (source_eval_78 c s input 3).trans
      (congrArg (fun value => some (GraphValue.boolean value))
        (Bool.or_comm (rateEdge s) input.sync))
  · change sourceGraphEval c s input 8 "91" = _
    exact source_eval_91 c s input 6
  · change sourceGraphEval c s input 8 "77" = _
    exact source_eval_77 c s input 7
  · change sourceGraphEval c s input 8 "74" = _
    exact source_eval_74 c s input 7
  · change sourceGraphEval c s input 8 "92" = _
    exact source_eval_92 c s input 6
  · change sourceGraphEval c s input 8 "76" = _
    exact source_eval_76 c s input 7
  · change sourceGraphEval c s input 8 "88" = _
    exact source_eval_88 c s input 6
  · change sourceGraphEval c s input 8 "74" = _
    exact source_eval_74 c s input 7
  · change sourceGraphEval c s input 8 "79" = _
    exact source_eval_79 c s input 7
  · change sourceGraphEval c s input 8 "75" = _
    exact source_eval_75 c s input 7
  · change sourceGraphEval c s input 8 "94" = _
    exact source_eval_94 c s input 3
  · change sourceGraphEval c s input 8 "86" = _
    exact source_eval_86 c s input 7

theorem pulse_graph_ports_resolve (c : Config) (s : State) (current : Bool) :
    pulseGraphInput c s current 1 = some (GraphValue.boolean (rising current s.previousEn)) ∧
    pulseGraphInput c s current 2 = some (GraphValue.boolean (pulseActive c s)) ∧
    pulseGraphOutput c s current = some (GraphValue.boolean (pulseActive c s)) := by
  refine ⟨?_, rfl, rfl⟩
  have raw : pulseGraphInput c s current 1 =
      some (GraphValue.boolean (edgeGraphOutput current s.previousEn)) := rfl
  exact raw.trans (congrArg (fun value => some (GraphValue.boolean value))
    (edge_graph_output_eq current s.previousEn))


/-- Metadata-only transition reductions leave incoming values abstract. -/
theorem graph_reset_channel (c : Config) (priority : Priority) (old : Int)
    (port : Nat → Option GraphValue) :
    graphResetNode sourceNodes c priority old "82" port =
      resetCounter priority c.channelBits old (graphBool (port 1)) true := rfl

theorem graph_reset_cycle (c : Config) (priority : Priority) (old : Int)
    (port : Nat → Option GraphValue) :
    graphResetNode sourceNodes c priority old "83" port =
      resetCounter priority c.cycleBits old (graphBool (port 1)) (graphBool (port 2)) := rfl

theorem graph_reset_pulse (c : Config) (priority : Priority) (old : Int)
    (port : Nat → Option GraphValue) :
    graphResetNode pulseExtNodes c priority old "112" port =
      resetCounter priority c.pulseBits old (graphBool (port 1)) (graphBool (port 2)) := rfl

theorem graph_load_phase (c : Config) (priority : Priority) (old : Int)
    (port : Nat → Option GraphValue) :
    graphLoadNode c priority old port =
      loadCounter priority c.thetaBits old (graphInt (port 2))
        (graphBool (port 1)) (graphBool (port 3)) := rfl

theorem graph_rate_next (s : State) (port : Nat → Option GraphValue) :
    graphRateNext s port = (if graphBool (port 2) then graphRate (port 1) else s.rate) := rfl

theorem graph_delay_load (old : Bool) (port : Nat → Option GraphValue) :
    graphSingleDelayNext "79" old port = graphBool (port 1) := rfl

theorem graph_delay_sync (old : Bool) (port : Nat → Option GraphValue) :
    graphSingleDelayNext "80" old port = graphBool (port 1) := rfl

theorem graph_delay_output (s : State) (port : Nat → Option GraphValue) :
    graphDoubleDelayNext s port = (graphInt (port 1), s.delayOne) := rfl

theorem graph_state_ext (left right : State)
    (hc : left.channel = right.channel) (hcy : left.cycle = right.cycle)
    (hr : left.rate = right.rate) (he : left.previousEqual = right.previousEqual)
    (hp : left.pulse = right.pulse) (hen : left.previousEn = right.previousEn)
    (hl : left.loadDelay = right.loadDelay) (hs : left.syncDelay = right.syncDelay)
    (hph : left.phase = right.phase) (hd1 : left.delayOne = right.delayOne)
    (hd2 : left.delayTwo = right.delayTwo) : left = right := by
  cases left
  cases right
  simp_all

theorem graph_step_eq_step (c : Config) (p : Policies) (s : State) (input : Input) :
    graphStep c p s input = step c p s input := by
  have main := source_graph_ports_resolve c s input
  have pulse := pulse_graph_ports_resolve c s input.enTheta
  rcases main with ⟨a, b, d, e, f, g, h, k, l, m, n, o, q⟩
  rcases pulse with ⟨r, u, _⟩
  apply graph_state_ext
  · change graphResetNode sourceNodes c .controlFirst s.channel "82"
        (sourceGraphInput c s input "82") =
      resetCounter .controlFirst c.channelBits s.channel input.sync true
    rw [graph_reset_channel, a]
    rfl
  · change graphResetNode sourceNodes c p.cycleReset s.cycle "83"
        (sourceGraphInput c s input "83") =
      resetCounter p.cycleReset c.cycleBits s.cycle
        (input.sync || rateEdge s) (channelEnd c s)
    rw [graph_reset_cycle, b, d]
    rfl
  · change graphRateNext s (sourceGraphInput c s input "85") =
      (if input.sync then input.rate else s.rate)
    rw [graph_rate_next, f, e]
    rfl
  · change graphBool (sourceGraphInput c s input "241" 1) = equality s
    rw [g]
    rfl
  · change graphPulseNext c p s input =
      resetCounter p.pulseReset c.pulseBits s.pulse
        (rising input.enTheta s.previousEn) (pulseActive c s)
    rw [graphPulseNext, graph_reset_pulse, h]
    change resetCounter p.pulseReset c.pulseBits s.pulse
      (graphBool (pulseGraphInput c s input.enTheta 1))
      (graphBool (pulseGraphInput c s input.enTheta 2)) = _
    rw [r, u]
    rfl
  · change graphBool (sourceGraphInput c s input "242" 1) = input.enTheta
    rw [h]
    rfl
  · change graphSingleDelayNext "79" s.loadDelay (sourceGraphInput c s input "79") =
      (input.sync && pulseActive c s)
    rw [graph_delay_load, k]
    rfl
  · change graphSingleDelayNext "80" s.syncDelay (sourceGraphInput c s input "80") = input.sync
    rw [graph_delay_sync, l]
    rfl
  · change graphLoadNode c p.phaseLoad s.phase (sourceGraphInput c s input "86") =
      loadCounter p.phaseLoad c.thetaBits s.phase input.theta s.loadDelay (phaseEnable s input)
    rw [graph_load_phase, n, m, o]
    rfl
  · change (graphDoubleDelayNext s (sourceGraphInput c s input "81")).1 = s.phase
    rw [graph_delay_output, q]
    rfl
  · change (graphDoubleDelayNext s (sourceGraphInput c s input "81")).2 = s.delayOne
    rw [graph_delay_output]

theorem graph_output_eq_output (c : Config) (s : State) (input : Input) :
    graphOutput c s input = output c s := by
  unfold graphOutput
  rw [source_eval_98 c s input 5]
  rfl

/-- Execution of the source-table interpreter, with the same stated startup convention. -/
def graphRun (c : Config) (p : Policies) (inputs : Nat → Input) : Nat → State
  | 0 => initial
  | t + 1 => graphStep c p (graphRun c p inputs t) (inputs t)

theorem graph_run_eq_run (c : Config) (p : Policies) (inputs : Nat → Input) (t : Nat) :
    graphRun c p inputs t = run c p inputs t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [graphRun, run, graph_step_eq_step, ih]

end Casper.FringeSubBlk
