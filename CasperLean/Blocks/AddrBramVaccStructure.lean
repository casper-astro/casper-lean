import Std

/-!
# Source structure of `casper_library_accumulators/addr_bram_vacc`

These are the complete node identities and expanded directed wires of the exact
parent subsystem and its three reachable nested subsystems. The literal lists can be checked against the accumulator library XML.
That comparison is external source evidence, not a Lean proof of SLX parsing.
The kernel checks the finite graph facts and quantified parameter algebra below.
-/

namespace Casper.AddrBramVacc

structure SourceNode where
  system : String
  sid : String
  name : String
  kind : String
  primitive : String
  deriving DecidableEq, Repr

structure SourceWire where
  system : String
  source : String
  target : String
  sourceSid : String
  targetSid : String
  sourcePort : Nat
  targetPort : Nat
  deriving DecidableEq, Repr

-- BEGIN SOURCE NODES
def sourceNodes : List SourceNode := [
  ⟨"system_1", "2", "new_acc", "Inport", ""⟩,
  ⟨"system_1", "3", "din", "Inport", ""⟩,
  ⟨"system_1", "4", "Adder", "Reference", "xbsIndex_r4/AddSub"⟩,
  ⟨"system_1", "5", "Constant", "Reference", "xbsIndex_r4/Constant"⟩,
  ⟨"system_1", "6", "Counter", "Reference", "xbsIndex_r4/Counter"⟩,
  ⟨"system_1", "7", "Delay1", "Reference", "xbsIndex_r4/Delay"⟩,
  ⟨"system_1", "8", "Delay2", "Reference", "xbsIndex_r4/Delay"⟩,
  ⟨"system_1", "9", "Delay4", "Reference", "xbsIndex_r4/Delay"⟩,
  ⟨"system_1", "10", "Delay8", "Reference", "xbsIndex_r4/Delay"⟩,
  ⟨"system_1", "11", "Mux", "Reference", "xbsIndex_r4/Mux"⟩,
  ⟨"system_1", "12", "delay_bram", "SubSystem", ""⟩,
  ⟨"system_1", "13", "pulse_ext", "SubSystem", ""⟩,
  ⟨"system_1", "1242", "EdgeDelay", "Reference", "xbsIndex_r4/Delay"⟩,
  ⟨"system_1", "1243", "EdgeInv", "Reference", "xbsIndex_r4/Inverter"⟩,
  ⟨"system_1", "1244", "EdgeAnd", "Reference", "xbsIndex_r4/Logical"⟩,
  ⟨"system_1", "25", "addr", "Outport", ""⟩,
  ⟨"system_1", "26", "dout", "Outport", ""⟩,
  ⟨"system_1", "27", "we", "Outport", ""⟩,
  ⟨"system_12", "12:1", "In1", "Inport", ""⟩,
  ⟨"system_12", "12:2", "Constant2", "Reference", "xbsIndex_r4/Constant"⟩,
  ⟨"system_12", "12:3", "Counter", "Reference", "xbsIndex_r4/Counter"⟩,
  ⟨"system_12", "12:4", "Single Port RAM", "Reference", "xbsIndex_r4/Single Port RAM"⟩,
  ⟨"system_12", "12:5", "Out1", "Outport", ""⟩,
  ⟨"system_13", "14", "in", "Inport", ""⟩,
  ⟨"system_13", "15", "Constant5", "Reference", "xbsIndex_r4/Constant"⟩,
  ⟨"system_13", "16", "Counter3", "Reference", "xbsIndex_r4/Counter"⟩,
  ⟨"system_13", "17", "Relational5", "Reference", "xbsIndex_r4/Relational"⟩,
  ⟨"system_13", "18", "posedge", "SubSystem", ""⟩,
  ⟨"system_13", "1240", "Armed", "Reference", "xbsIndex_r4/Register"⟩,
  ⟨"system_13", "1241", "Gate", "Reference", "xbsIndex_r4/Logical"⟩,
  ⟨"system_13", "24", "out", "Outport", ""⟩,
  ⟨"system_18", "19", "In", "Inport", ""⟩,
  ⟨"system_18", "20", "Delay", "Reference", "xbsIndex_r4/Delay"⟩,
  ⟨"system_18", "21", "Inverter", "Reference", "xbsIndex_r4/Inverter"⟩,
  ⟨"system_18", "22", "Logical", "Reference", "xbsIndex_r4/Logical"⟩,
  ⟨"system_18", "23", "Out", "Outport", ""⟩
]
-- END SOURCE NODES

-- BEGIN SOURCE WIRES
def sourceWires : List SourceWire := [
  ⟨"system_1", "9#out:1", "6#in:1", "9", "6", 1, 1⟩,
  ⟨"system_1", "8#out:1", "26#in:1", "8", "26", 1, 1⟩,
  ⟨"system_1", "7#out:1", "27#in:1", "7", "27", 1, 1⟩,
  ⟨"system_1", "6#out:1", "25#in:1", "6", "25", 1, 1⟩,
  ⟨"system_1", "10#out:1", "4#in:1", "10", "4", 1, 1⟩,
  ⟨"system_1", "5#out:1", "11#in:3", "5", "11", 1, 3⟩,
  ⟨"system_1", "11#out:1", "4#in:2", "11", "4", 1, 2⟩,
  ⟨"system_1", "13#out:1", "7#in:1", "13", "7", 1, 1⟩,
  ⟨"system_1", "13#out:1", "11#in:1", "13", "11", 1, 1⟩,
  ⟨"system_1", "3#out:1", "10#in:1", "3", "10", 1, 1⟩,
  ⟨"system_1", "2#out:1", "1242#in:1", "2", "1242", 1, 1⟩,
  ⟨"system_1", "2#out:1", "1244#in:2", "2", "1244", 1, 2⟩,
  ⟨"system_1", "2#out:1", "13#in:1", "2", "13", 1, 1⟩,
  ⟨"system_1", "1242#out:1", "1243#in:1", "1242", "1243", 1, 1⟩,
  ⟨"system_1", "1243#out:1", "1244#in:1", "1243", "1244", 1, 1⟩,
  ⟨"system_1", "1244#out:1", "9#in:1", "1244", "9", 1, 1⟩,
  ⟨"system_1", "12#out:1", "8#in:1", "12", "8", 1, 1⟩,
  ⟨"system_1", "12#out:1", "11#in:2", "12", "11", 1, 2⟩,
  ⟨"system_1", "4#out:1", "12#in:1", "4", "12", 1, 1⟩,
  ⟨"system_12", "12:4#out:1", "12:5#in:1", "12:4", "12:5", 1, 1⟩,
  ⟨"system_12", "12:3#out:1", "12:4#in:1", "12:3", "12:4", 1, 1⟩,
  ⟨"system_12", "12:1#out:1", "12:4#in:2", "12:1", "12:4", 1, 2⟩,
  ⟨"system_12", "12:2#out:1", "12:4#in:3", "12:2", "12:4", 1, 3⟩,
  ⟨"system_13", "18#out:1", "16#in:1", "18", "16", 1, 1⟩,
  ⟨"system_13", "18#out:1", "1240#in:1", "18", "1240", 1, 1⟩,
  ⟨"system_13", "18#out:1", "1240#in:2", "18", "1240", 1, 2⟩,
  ⟨"system_13", "14#out:1", "18#in:1", "14", "18", 1, 1⟩,
  ⟨"system_13", "17#out:1", "1241#in:1", "17", "1241", 1, 1⟩,
  ⟨"system_13", "1240#out:1", "1241#in:2", "1240", "1241", 1, 2⟩,
  ⟨"system_13", "1241#out:1", "24#in:1", "1241", "24", 1, 1⟩,
  ⟨"system_13", "1241#out:1", "16#in:2", "1241", "16", 1, 2⟩,
  ⟨"system_13", "15#out:1", "17#in:2", "15", "17", 1, 2⟩,
  ⟨"system_13", "16#out:1", "17#in:1", "16", "17", 1, 1⟩,
  ⟨"system_18", "22#out:1", "23#in:1", "22", "23", 1, 1⟩,
  ⟨"system_18", "19#out:1", "22#in:2", "19", "22", 1, 2⟩,
  ⟨"system_18", "19#out:1", "20#in:1", "19", "20", 1, 1⟩,
  ⟨"system_18", "21#out:1", "22#in:1", "21", "22", 1, 1⟩,
  ⟨"system_18", "20#out:1", "21#in:1", "20", "21", 1, 1⟩
]
-- END SOURCE WIRES

def sourceInputPorts : List (String × Nat) := [("new_acc", 1), ("din", 2)]
def sourceOutputPorts : List (String × Nat) := [("addr", 1), ("dout", 2), ("we", 3)]

def sourceMaskDefaults : List (String × String) :=
  [("vec_len", "16"), ("arith_type", "Signed"), ("n_bits", "32"), ("bin_pt", "0")]

/-- Saved control masks by SID. Logical blocks use full precision, so their
inactive numeric format fields do not override Boolean inputs. -/
def controlSettings : List (String × List (String × String)) := [
  ("6", [("cnt_type", "Count Limited"), ("cnt_to", "double(vec_len) - 1"), ("operation", "Up"),
          ("start_count", "0"), ("cnt_by_val", "1"),
          ("arith_type", "Unsigned"), ("n_bits", "nextpow2(double(vec_len))"), ("bin_pt", "0"), ("load_pin", "off"), ("rst", "on"), ("en", "off")]),
  ("7", [("rst", "off"), ("en", "off"), ("latency", "1")]),
  ("9", [("rst", "off"), ("en", "off"), ("latency", "1")]),
  ("13", [("mask:pulse_len", "double(vec_len)"), ("mask_initialization", "bits = ceil(log2(pulse_len+1));")]),
  ("1242", [("rst", "off"), ("en", "off"), ("latency", "1")]),
  ("1243", [("en", "off"), ("latency", "0")]),
  ("1244", [("logical_function", "AND"), ("inputs", "2"), ("en", "off"), ("latency", "0"), ("precision", "Full"),
          ("arith_type", "Unsigned"), ("n_bits", "8"), ("bin_pt", "2")]),
  ("15", [("const", "pulse_len"),
          ("arith_type", "Unsigned"), ("n_bits", "bits"), ("bin_pt", "0")]),
  ("16", [("cnt_type", "Free Running"), ("cnt_to", "1023"), ("operation", "Up"),
          ("start_count", "0"), ("cnt_by_val", "1"),
          ("arith_type", "Unsigned"), ("n_bits", "bits"), ("bin_pt", "0"), ("load_pin", "off"), ("rst", "on"), ("en", "on")]),
  ("17", [("mode", "a!=b"), ("op_type", "Bool"), ("en", "off"), ("latency", "0")]),
  ("1240", [("init", "0"), ("rst", "off"), ("en", "on")]),
  ("1241", [("logical_function", "AND"), ("inputs", "2"), ("en", "off"), ("latency", "0"), ("precision", "Full"),
          ("arith_type", "Unsigned"), ("n_bits", "8"), ("bin_pt", "2")]),
  ("20", [("rst", "off"), ("en", "off"), ("latency", "1")]),
  ("21", [("en", "off"), ("latency", "0")]),
  ("22", [("logical_function", "AND"), ("inputs", "2"), ("en", "off"), ("latency", "0"), ("precision", "Full"),
          ("arith_type", "Unsigned"), ("n_bits", "8"), ("bin_pt", "2")])]

def controlSetting (sid key : String) : Option String :=
  (controlSettings.lookup sid).bind (fun fields => fields.lookup key)

theorem gate_settings :
    controlSetting "1240" "init" = some "0" ∧ controlSetting "1240" "en" = some "on" ∧
    controlSetting "1240" "rst" = some "off" ∧ controlSetting "1241" "latency" = some "0" ∧
    controlSetting "1241" "logical_function" = some "AND" ∧
    controlSetting "1241" "precision" = some "Full" ∧
    controlSettings.lookup "1241" = controlSettings.lookup "22" := by decide

theorem address_counter_settings :
    controlSetting "6" "cnt_type" = some "Count Limited" ∧
    controlSetting "6" "cnt_to" = some "double(vec_len) - 1" ∧
    controlSetting "6" "n_bits" = some "nextpow2(double(vec_len))" ∧
    controlSetting "6" "start_count" = some "0" ∧ controlSetting "6" "cnt_by_val" = some "1" ∧
    controlSetting "6" "rst" = some "on" ∧ controlSetting "6" "en" = some "off" ∧
    controlSetting "9" "latency" = some "1" ∧ controlSetting "7" "latency" = some "1" ∧
    controlSettings.lookup "1242" = controlSettings.lookup "20" ∧
    controlSettings.lookup "1243" = controlSettings.lookup "21" ∧
    controlSettings.lookup "1244" = controlSettings.lookup "22" := by decide

def sourceNodePresent (system sid : String) : Bool :=
  sourceNodes.any (fun n => n.system == system && n.sid == sid)

def sourceWireClosed (wire : SourceWire) : Bool :=
  sourceNodePresent wire.system wire.sourceSid &&
  sourceNodePresent wire.system wire.targetSid

theorem source_public_interface :
    sourceInputPorts = [("new_acc", 1), ("din", 2)] ∧
    sourceOutputPorts = [("addr", 1), ("dout", 2), ("we", 3)] := by decide

theorem source_node_count : sourceNodes.length = 36 := by decide

theorem source_wire_count : sourceWires.length = 38 := by decide

theorem source_node_identities_unique :
    (sourceNodes.map (fun n => (n.system, n.sid))).Nodup := by decide

theorem source_targets_unique :
    (sourceWires.map (fun w => (w.system, w.target))).Nodup := by decide

theorem source_wiring_closed : sourceWires.all sourceWireClosed = true := by decide

/-- Resolve a block name within its own subsystem, independently of the wire table. -/
def sourceBlockSid (system name : String) : String :=
  ((sourceNodes.find? (fun n => n.system == system && n.name == name)).map SourceNode.sid).getD ""

/-- Construct both the serialized endpoints and the decomposed SID/port fields. -/
def sourceRoute (system driver : String) (output : Nat) (receiver : String) (input : Nat) :
    SourceWire :=
  let src := sourceBlockSid system driver
  let dst := sourceBlockSid system receiver
  ⟨system, src ++ "#out:" ++ toString output, dst ++ "#in:" ++ toString input,
   src, dst, output, input⟩

theorem source_accumulator_routes :
    sourceWires.filter (fun w => w.system == "system_1") = [
      sourceRoute "system_1" "Delay4" 1 "Counter" 1,
      sourceRoute "system_1" "Delay2" 1 "dout" 1,
      sourceRoute "system_1" "Delay1" 1 "we" 1,
      sourceRoute "system_1" "Counter" 1 "addr" 1,
      sourceRoute "system_1" "Delay8" 1 "Adder" 1,
      sourceRoute "system_1" "Constant" 1 "Mux" 3,
      sourceRoute "system_1" "Mux" 1 "Adder" 2,
      sourceRoute "system_1" "pulse_ext" 1 "Delay1" 1,
      sourceRoute "system_1" "pulse_ext" 1 "Mux" 1,
      sourceRoute "system_1" "din" 1 "Delay8" 1,
      sourceRoute "system_1" "new_acc" 1 "EdgeDelay" 1,
      sourceRoute "system_1" "new_acc" 1 "EdgeAnd" 2,
      sourceRoute "system_1" "new_acc" 1 "pulse_ext" 1,
      sourceRoute "system_1" "EdgeDelay" 1 "EdgeInv" 1,
      sourceRoute "system_1" "EdgeInv" 1 "EdgeAnd" 1,
      sourceRoute "system_1" "EdgeAnd" 1 "Delay4" 1,
      sourceRoute "system_1" "delay_bram" 1 "Delay2" 1,
      sourceRoute "system_1" "delay_bram" 1 "Mux" 2,
      sourceRoute "system_1" "Adder" 1 "delay_bram" 1] := by rfl

theorem source_bram_routes :
    sourceWires.filter (fun w => w.system == "system_12") = [
      sourceRoute "system_12" "Single Port RAM" 1 "Out1" 1,
      sourceRoute "system_12" "Counter" 1 "Single Port RAM" 1,
      sourceRoute "system_12" "In1" 1 "Single Port RAM" 2,
      sourceRoute "system_12" "Constant2" 1 "Single Port RAM" 3] := by rfl

theorem source_pulse_routes :
    sourceWires.filter (fun w => w.system == "system_13") = [
      sourceRoute "system_13" "posedge" 1 "Counter3" 1,
      sourceRoute "system_13" "posedge" 1 "Armed" 1,
      sourceRoute "system_13" "posedge" 1 "Armed" 2,
      sourceRoute "system_13" "in" 1 "posedge" 1,
      sourceRoute "system_13" "Relational5" 1 "Gate" 1,
      sourceRoute "system_13" "Armed" 1 "Gate" 2,
      sourceRoute "system_13" "Gate" 1 "out" 1,
      sourceRoute "system_13" "Gate" 1 "Counter3" 2,
      sourceRoute "system_13" "Constant5" 1 "Relational5" 2,
      sourceRoute "system_13" "Counter3" 1 "Relational5" 1] := by rfl

theorem source_posedge_routes :
    sourceWires.filter (fun w => w.system == "system_18") = [
      sourceRoute "system_18" "Logical" 1 "Out" 1,
      sourceRoute "system_18" "In" 1 "Logical" 2,
      sourceRoute "system_18" "In" 1 "Delay" 1,
      sourceRoute "system_18" "Inverter" 1 "Logical" 1,
      sourceRoute "system_18" "Delay" 1 "Inverter" 1] := by rfl

/-- Exact source expressions evaluated in the supported positive-integer domain.
`sourceCeilLog2` is ceil(log2 n) for positive n; zero is outside the runtime
configuration domain. The raw MATLAB evaluator remains a separate boundary. -/
def sourceCeilLog2 (n : Nat) : Nat := if n ≤ 1 then 0 else (n - 1).log2 + 1

structure SourceConfiguration where
  vecLen : Nat
  nBits : Nat
  binPt : Int
  signed : Bool
  deriving DecidableEq, Repr

structure SourceResolvedParameters where
  dataWidth : Nat
  binaryPoint : Int
  adderSigned : Bool
  zeroSigned : Bool
  bramDelay : Nat
  bramLatency : Nat
  activeRing : Nat
  ringCounterMaximum : Nat
  addressCounterMaximum : Nat
  addressWidth : Nat
  pulseWidth : Nat
  ramAddressWidth : Nat
  registers : List (String × Nat)
  deriving DecidableEq, Repr

/-- Parameter expressions are transcribed from the pinned mask and all child
instances; the expression bindings below denote their values after redraw. -/
def resolveSourceParameters (c : SourceConfiguration) : SourceResolvedParameters where
  dataWidth := c.nBits
  binaryPoint := c.binPt
  adderSigned := c.signed
  zeroSigned := c.signed
  bramDelay := c.vecLen - 2 - 2
  bramLatency := 2
  activeRing := c.vecLen - 2 - 2 - 2
  ringCounterMaximum := c.vecLen - 2 - 2 - 2 - 1
  addressCounterMaximum := c.vecLen - 1
  addressWidth := sourceCeilLog2 c.vecLen
  pulseWidth := sourceCeilLog2 (c.vecLen + 1)
  ramAddressWidth := max (sourceCeilLog2 (c.vecLen - 2 - 2)) 2
  registers := [("Adder", 2), ("Mux", 2), ("Delay8", 2),
    ("Delay1", 1), ("Delay2", 1), ("Delay4", 1), ("EdgeDelay", 1),
    ("pulse_ext/Armed", 1), ("pulse_ext/posedge/Delay", 1), ("delay_bram/Single Port RAM", 2)]

theorem source_parameter_family (c : SourceConfiguration) (h : 7 ≤ c.vecLen) :
    (resolveSourceParameters c).dataWidth = c.nBits ∧
    (resolveSourceParameters c).binaryPoint = c.binPt ∧
    (resolveSourceParameters c).adderSigned = c.signed ∧
    (resolveSourceParameters c).zeroSigned = c.signed ∧
    (resolveSourceParameters c).bramDelay = c.vecLen - 4 ∧
    (resolveSourceParameters c).activeRing = c.vecLen - 6 ∧
    (resolveSourceParameters c).ringCounterMaximum = c.vecLen - 7 ∧
    (resolveSourceParameters c).addressCounterMaximum = c.vecLen - 1 ∧
    (resolveSourceParameters c).activeRing +
      (resolveSourceParameters c).bramLatency =
      (resolveSourceParameters c).bramDelay ∧
    2 + 2 + (resolveSourceParameters c).bramDelay = c.vecLen := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    dsimp [resolveSourceParameters] <;> omega

theorem source_register_pipeline (c : SourceConfiguration) :
    (resolveSourceParameters c).registers =
      [("Adder", 2), ("Mux", 2), ("Delay8", 2),
       ("Delay1", 1), ("Delay2", 1), ("Delay4", 1), ("EdgeDelay", 1),
       ("pulse_ext/Armed", 1), ("pulse_ext/posedge/Delay", 1), ("delay_bram/Single Port RAM", 2)] := rfl

theorem source_child_guard (length : Int) :
    (length - 2 - 2 > 2 ↔ 7 ≤ length) := by omega

theorem source_minimum_ring :
    (resolveSourceParameters ⟨8, 1, 0, false⟩).activeRing = 2 ∧
    (resolveSourceParameters ⟨8, 1, 0, true⟩).bramDelay = 4 ∧
    (resolveSourceParameters ⟨8, 1, 0, true⟩).addressCounterMaximum = 7 := by decide

theorem source_default_parameters :
    (resolveSourceParameters ⟨16, 32, 0, true⟩).dataWidth = 32 ∧
    (resolveSourceParameters ⟨16, 32, 0, true⟩).activeRing = 10 ∧
    (resolveSourceParameters ⟨16, 32, 0, true⟩).bramDelay = 12 ∧
    (resolveSourceParameters ⟨16, 32, 0, true⟩).addressCounterMaximum = 15 ∧
    (resolveSourceParameters ⟨16, 32, 0, true⟩).addressWidth = 4 ∧
    (resolveSourceParameters ⟨16, 32, 0, true⟩).pulseWidth = 5 := by decide

end Casper.AddrBramVacc
