import Std

/-!
Pinned source inventory for xps_library/IO/onehundred_gbe, SID 260:276.
The Python source checker binds these finite data to the exact reviewed XML and
MATLAB snapshots. Lean proves facts about this represented inventory, not an
unverified claim that MATLAB or the external Ethernet core executes the model.
-/
namespace Casper.OneHundredGbe

structure SourcePort where
  name : String
  number : Nat
  width : Nat
  isBoolean : Bool
  deriving DecidableEq

structure SourceWire where
  source : String
  sourcePort : Nat
  destination : String
  destinationPort : Nat
  deriving DecidableEq

def topNodeNames : List String :=
  [
    "rst",
    "tx_data",
    "tx_valid",
    "tx_dest_ip",
    "tx_dest_port",
    "tx_end_of_frame",
    "rx_ack",
    "rx_overrun_ack",
    "debug_rst",
    "tx_byte_enable",
    "Constant1",
    "Constant10",
    "Constant11",
    "Constant12",
    "Constant13",
    "Constant14",
    "Constant2",
    "Constant3",
    "Constant4",
    "Constant5",
    "Constant6",
    "Constant7",
    "Constant8",
    "Constant9",
    "Terminator",
    "Terminator1",
    "Terminator2",
    "Terminator3",
    "Terminator4",
    "Terminator5",
    "Terminator6",
    "Terminator7",
    "Terminator8",
    "assert_rst",
    "assert_rx_ack",
    "assert_rx_overrun_ack",
    "assert_tx_byte_enable",
    "assert_tx_data",
    "assert_tx_dest_ip",
    "assert_tx_dest_port",
    "assert_tx_end_of_frame",
    "assert_tx_valid",
    "convert_tx_valid",
    "pipeline_led_rx",
    "pipeline_led_tx",
    "pipeline_led_up",
    "pipeline_rx_bad_frame",
    "pipeline_rx_data",
    "pipeline_rx_dest_ip",
    "pipeline_rx_dest_port",
    "pipeline_rx_end_of_frame",
    "pipeline_rx_overrun",
    "pipeline_rx_source_ip",
    "pipeline_rx_source_port",
    "pipeline_rx_valid",
    "pipeline_tx_afull",
    "pipeline_tx_overflow",
    "term1",
    "xps_library_IO_onehundred_gbe_led_rx",
    "xps_library_IO_onehundred_gbe_led_tx",
    "xps_library_IO_onehundred_gbe_led_up",
    "xps_library_IO_onehundred_gbe_rst",
    "xps_library_IO_onehundred_gbe_rx_ack",
    "xps_library_IO_onehundred_gbe_rx_bad_frame",
    "xps_library_IO_onehundred_gbe_rx_data",
    "xps_library_IO_onehundred_gbe_rx_dest_ip",
    "xps_library_IO_onehundred_gbe_rx_dest_port",
    "xps_library_IO_onehundred_gbe_rx_end_of_frame",
    "xps_library_IO_onehundred_gbe_rx_overrun",
    "xps_library_IO_onehundred_gbe_rx_overrun_ack",
    "xps_library_IO_onehundred_gbe_rx_source_ip",
    "xps_library_IO_onehundred_gbe_rx_source_port",
    "xps_library_IO_onehundred_gbe_rx_valid",
    "xps_library_IO_onehundred_gbe_tx_afull",
    "xps_library_IO_onehundred_gbe_tx_byte_enable",
    "xps_library_IO_onehundred_gbe_tx_data",
    "xps_library_IO_onehundred_gbe_tx_dest_ip",
    "xps_library_IO_onehundred_gbe_tx_dest_port",
    "xps_library_IO_onehundred_gbe_tx_end_of_frame",
    "xps_library_IO_onehundred_gbe_tx_overflow",
    "xps_library_IO_onehundred_gbe_tx_valid",
    "led_up",
    "led_rx",
    "led_tx",
    "tx_afull",
    "tx_overflow",
    "rx_data",
    "rx_valid",
    "rx_source_ip",
    "rx_source_port",
    "rx_end_of_frame",
    "rx_bad_frame",
    "rx_overrun",
    "rx_dest_ip",
    "rx_dest_port"
  ]

def publicInputPorts : List SourcePort :=
  [
    ⟨"rst", 1, 1, true⟩,
    ⟨"tx_data", 2, 512, false⟩,
    ⟨"tx_valid", 3, 1, true⟩,
    ⟨"tx_dest_ip", 4, 32, false⟩,
    ⟨"tx_dest_port", 5, 16, false⟩,
    ⟨"tx_end_of_frame", 6, 1, true⟩,
    ⟨"rx_ack", 7, 1, true⟩,
    ⟨"rx_overrun_ack", 8, 1, true⟩,
    ⟨"debug_rst", 9, 0, false⟩,
    ⟨"tx_byte_enable", 10, 64, false⟩
  ]

def publicOutputPorts : List SourcePort :=
  [
    ⟨"led_up", 1, 1, true⟩,
    ⟨"led_rx", 2, 1, true⟩,
    ⟨"led_tx", 3, 1, true⟩,
    ⟨"tx_afull", 4, 1, true⟩,
    ⟨"tx_overflow", 5, 1, true⟩,
    ⟨"rx_data", 6, 512, false⟩,
    ⟨"rx_valid", 7, 4, false⟩,
    ⟨"rx_source_ip", 8, 32, false⟩,
    ⟨"rx_source_port", 9, 16, false⟩,
    ⟨"rx_end_of_frame", 10, 1, true⟩,
    ⟨"rx_bad_frame", 11, 1, true⟩,
    ⟨"rx_overrun", 12, 1, true⟩,
    ⟨"rx_dest_ip", 13, 32, false⟩,
    ⟨"rx_dest_port", 14, 16, false⟩
  ]

def topWires : List SourceWire :=
  [
    ⟨"tx_byte_enable", 1, "assert_tx_byte_enable", 1⟩,
    ⟨"assert_tx_byte_enable", 1, "xps_library_IO_onehundred_gbe_tx_byte_enable", 1⟩,
    ⟨"xps_library_IO_onehundred_gbe_tx_byte_enable", 1, "Terminator4", 1⟩,
    ⟨"pipeline_rx_data", 1, "rx_data", 1⟩,
    ⟨"pipeline_tx_overflow", 1, "tx_overflow", 1⟩,
    ⟨"pipeline_tx_afull", 1, "tx_afull", 1⟩,
    ⟨"pipeline_rx_valid", 1, "rx_valid", 1⟩,
    ⟨"xps_library_IO_onehundred_gbe_rx_valid", 1, "pipeline_rx_valid", 1⟩,
    ⟨"debug_rst", 1, "term1", 1⟩,
    ⟨"xps_library_IO_onehundred_gbe_led_tx", 1, "pipeline_led_tx", 1⟩,
    ⟨"Constant4", 1, "xps_library_IO_onehundred_gbe_led_tx", 1⟩,
    ⟨"xps_library_IO_onehundred_gbe_led_rx", 1, "pipeline_led_rx", 1⟩,
    ⟨"Constant3", 1, "xps_library_IO_onehundred_gbe_led_rx", 1⟩,
    ⟨"xps_library_IO_onehundred_gbe_led_up", 1, "pipeline_led_up", 1⟩,
    ⟨"Constant1", 1, "xps_library_IO_onehundred_gbe_led_up", 1⟩,
    ⟨"xps_library_IO_onehundred_gbe_rx_end_of_frame", 1, "pipeline_rx_end_of_frame", 1⟩,
    ⟨"Constant10", 1, "xps_library_IO_onehundred_gbe_rx_end_of_frame", 1⟩,
    ⟨"xps_library_IO_onehundred_gbe_rx_source_port", 1, "pipeline_rx_source_port", 1⟩,
    ⟨"Constant9", 1, "xps_library_IO_onehundred_gbe_rx_source_port", 1⟩,
    ⟨"Constant8", 1, "xps_library_IO_onehundred_gbe_rx_source_ip", 1⟩,
    ⟨"xps_library_IO_onehundred_gbe_rx_source_ip", 1, "pipeline_rx_source_ip", 1⟩,
    ⟨"xps_library_IO_onehundred_gbe_tx_end_of_frame", 1, "Terminator8", 1⟩,
    ⟨"assert_tx_end_of_frame", 1, "xps_library_IO_onehundred_gbe_tx_end_of_frame", 1⟩,
    ⟨"tx_end_of_frame", 1, "assert_tx_end_of_frame", 1⟩,
    ⟨"xps_library_IO_onehundred_gbe_tx_dest_port", 1, "Terminator7", 1⟩,
    ⟨"assert_tx_dest_port", 1, "xps_library_IO_onehundred_gbe_tx_dest_port", 1⟩,
    ⟨"tx_dest_port", 1, "assert_tx_dest_port", 1⟩,
    ⟨"xps_library_IO_onehundred_gbe_rst", 1, "Terminator5", 1⟩,
    ⟨"assert_rst", 1, "xps_library_IO_onehundred_gbe_rst", 1⟩,
    ⟨"rst", 1, "assert_rst", 1⟩,
    ⟨"Constant7", 1, "xps_library_IO_onehundred_gbe_rx_valid", 1⟩,
    ⟨"xps_library_IO_onehundred_gbe_rx_ack", 1, "Terminator3", 1⟩,
    ⟨"Constant6", 1, "xps_library_IO_onehundred_gbe_rx_data", 1⟩,
    ⟨"Constant2", 1, "xps_library_IO_onehundred_gbe_tx_afull", 1⟩,
    ⟨"xps_library_IO_onehundred_gbe_tx_valid", 1, "Terminator2", 1⟩,
    ⟨"xps_library_IO_onehundred_gbe_tx_dest_ip", 1, "Terminator1", 1⟩,
    ⟨"xps_library_IO_onehundred_gbe_tx_data", 1, "Terminator", 1⟩,
    ⟨"xps_library_IO_onehundred_gbe_tx_afull", 1, "pipeline_tx_afull", 1⟩,
    ⟨"convert_tx_valid", 1, "xps_library_IO_onehundred_gbe_tx_valid", 1⟩,
    ⟨"assert_tx_dest_ip", 1, "xps_library_IO_onehundred_gbe_tx_dest_ip", 1⟩,
    ⟨"tx_dest_ip", 1, "assert_tx_dest_ip", 1⟩,
    ⟨"assert_tx_data", 1, "xps_library_IO_onehundred_gbe_tx_data", 1⟩,
    ⟨"tx_data", 1, "assert_tx_data", 1⟩,
    ⟨"xps_library_IO_onehundred_gbe_rx_data", 1, "pipeline_rx_data", 1⟩,
    ⟨"assert_rx_ack", 1, "xps_library_IO_onehundred_gbe_rx_ack", 1⟩,
    ⟨"rx_ack", 1, "assert_rx_ack", 1⟩,
    ⟨"xps_library_IO_onehundred_gbe_rx_bad_frame", 1, "pipeline_rx_bad_frame", 1⟩,
    ⟨"Constant5", 1, "xps_library_IO_onehundred_gbe_rx_bad_frame", 1⟩,
    ⟨"xps_library_IO_onehundred_gbe_rx_overrun", 1, "pipeline_rx_overrun", 1⟩,
    ⟨"Constant11", 1, "xps_library_IO_onehundred_gbe_rx_overrun", 1⟩,
    ⟨"xps_library_IO_onehundred_gbe_rx_overrun_ack", 1, "Terminator6", 1⟩,
    ⟨"assert_rx_overrun_ack", 1, "xps_library_IO_onehundred_gbe_rx_overrun_ack", 1⟩,
    ⟨"rx_overrun_ack", 1, "assert_rx_overrun_ack", 1⟩,
    ⟨"Constant12", 1, "xps_library_IO_onehundred_gbe_tx_overflow", 1⟩,
    ⟨"xps_library_IO_onehundred_gbe_tx_overflow", 1, "pipeline_tx_overflow", 1⟩,
    ⟨"xps_library_IO_onehundred_gbe_rx_dest_port", 1, "pipeline_rx_dest_port", 1⟩,
    ⟨"Constant14", 1, "xps_library_IO_onehundred_gbe_rx_dest_port", 1⟩,
    ⟨"Constant13", 1, "xps_library_IO_onehundred_gbe_rx_dest_ip", 1⟩,
    ⟨"xps_library_IO_onehundred_gbe_rx_dest_ip", 1, "pipeline_rx_dest_ip", 1⟩,
    ⟨"pipeline_rx_source_ip", 1, "rx_source_ip", 1⟩,
    ⟨"pipeline_rx_source_port", 1, "rx_source_port", 1⟩,
    ⟨"pipeline_rx_dest_ip", 1, "rx_dest_ip", 1⟩,
    ⟨"pipeline_rx_dest_port", 1, "rx_dest_port", 1⟩,
    ⟨"pipeline_rx_end_of_frame", 1, "rx_end_of_frame", 1⟩,
    ⟨"pipeline_rx_bad_frame", 1, "rx_bad_frame", 1⟩,
    ⟨"pipeline_rx_overrun", 1, "rx_overrun", 1⟩,
    ⟨"pipeline_led_up", 1, "led_up", 1⟩,
    ⟨"pipeline_led_rx", 1, "led_rx", 1⟩,
    ⟨"pipeline_led_tx", 1, "led_tx", 1⟩,
    ⟨"tx_valid", 1, "assert_tx_valid", 1⟩,
    ⟨"assert_tx_valid", 1, "convert_tx_valid", 1⟩
  ]

def incomingPipelineWires : List SourceWire :=
  [
    ⟨"xps_library_IO_onehundred_gbe_led_up", 1, "pipeline_led_up", 1⟩,
    ⟨"pipeline_led_up", 1, "led_up", 1⟩,
    ⟨"xps_library_IO_onehundred_gbe_led_rx", 1, "pipeline_led_rx", 1⟩,
    ⟨"pipeline_led_rx", 1, "led_rx", 1⟩,
    ⟨"xps_library_IO_onehundred_gbe_led_tx", 1, "pipeline_led_tx", 1⟩,
    ⟨"pipeline_led_tx", 1, "led_tx", 1⟩,
    ⟨"xps_library_IO_onehundred_gbe_tx_afull", 1, "pipeline_tx_afull", 1⟩,
    ⟨"pipeline_tx_afull", 1, "tx_afull", 1⟩,
    ⟨"xps_library_IO_onehundred_gbe_tx_overflow", 1, "pipeline_tx_overflow", 1⟩,
    ⟨"pipeline_tx_overflow", 1, "tx_overflow", 1⟩,
    ⟨"xps_library_IO_onehundred_gbe_rx_data", 1, "pipeline_rx_data", 1⟩,
    ⟨"pipeline_rx_data", 1, "rx_data", 1⟩,
    ⟨"xps_library_IO_onehundred_gbe_rx_valid", 1, "pipeline_rx_valid", 1⟩,
    ⟨"pipeline_rx_valid", 1, "rx_valid", 1⟩,
    ⟨"xps_library_IO_onehundred_gbe_rx_source_ip", 1, "pipeline_rx_source_ip", 1⟩,
    ⟨"pipeline_rx_source_ip", 1, "rx_source_ip", 1⟩,
    ⟨"xps_library_IO_onehundred_gbe_rx_source_port", 1, "pipeline_rx_source_port", 1⟩,
    ⟨"pipeline_rx_source_port", 1, "rx_source_port", 1⟩,
    ⟨"xps_library_IO_onehundred_gbe_rx_end_of_frame", 1, "pipeline_rx_end_of_frame", 1⟩,
    ⟨"pipeline_rx_end_of_frame", 1, "rx_end_of_frame", 1⟩,
    ⟨"xps_library_IO_onehundred_gbe_rx_bad_frame", 1, "pipeline_rx_bad_frame", 1⟩,
    ⟨"pipeline_rx_bad_frame", 1, "rx_bad_frame", 1⟩,
    ⟨"xps_library_IO_onehundred_gbe_rx_overrun", 1, "pipeline_rx_overrun", 1⟩,
    ⟨"pipeline_rx_overrun", 1, "rx_overrun", 1⟩,
    ⟨"xps_library_IO_onehundred_gbe_rx_dest_ip", 1, "pipeline_rx_dest_ip", 1⟩,
    ⟨"pipeline_rx_dest_ip", 1, "rx_dest_ip", 1⟩,
    ⟨"xps_library_IO_onehundred_gbe_rx_dest_port", 1, "pipeline_rx_dest_port", 1⟩,
    ⟨"pipeline_rx_dest_port", 1, "rx_dest_port", 1⟩
  ]

def maskDefaults : List (String × String) :=
  [
    ("flavour", "cx4"),
    ("slot", "1"),
    ("port_r1", "0"),
    ("port_r2_cx4", "0"),
    ("port_r2_sfpp", "0"),
    ("port", "0"),
    ("rx_dist_ram", "on"),
    ("large_frames", "on"),
    ("input_pipeline_delay", "0"),
    ("show_param", "on"),
    ("pre_emph_r2", "0.74"),
    ("pre_emph", "3"),
    ("post_emph_r2", "0.18"),
    ("rxeqmix_r2", "7"),
    ("swing_r2", "940"),
    ("swing", "800"),
    ("fab_en", "on"),
    ("fab_mac", "hex2dec('123456780000')"),
    ("fab_ip", "192*(2^24) + 168*(2^16) + 5*(2^8) + 20*(2^0)"),
    ("fab_udp", "10000"),
    ("fab_gate", "1"),
    ("cpu_rx_en", "on"),
    ("cpu_tx_en", "on"),
    ("ttl", "hex2dec('FF')"),
    ("promisc_mode", "off"),
    ("debug_ctr_width", "16"),
    ("debug_en_all", "off"),
    ("debug_dis_all", "off"),
    ("txctr", "off"),
    ("txerrctr", "off"),
    ("txerrctr_len", "100"),
    ("txofctr", "off"),
    ("txfullctr", "off"),
    ("txvldctr", "off"),
    ("txsnaplen", "0 - no snap"),
    ("rxctr", "off"),
    ("rxerrctr", "off"),
    ("rxerrctr_len", "100"),
    ("rxofctr", "off"),
    ("rxbadctr", "off"),
    ("rxvldctr", "off"),
    ("rxeofctr", "off"),
    ("rxsnaplen", "0 - no snap"),
    ("rxsrcip", "off"),
    ("rxdstip", "off")
  ]

def systemBlockCounts : List Nat :=
  [
    95,
    3,
    10,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2
  ]

/-- Endpoint checking for an attempted source-generated connection. -/
def endpointsPresent (nodes : List String) (wire : SourceWire) : Bool :=
  nodes.contains wire.source && nodes.contains wire.destination

inductive DrawResult where
  | connected
  | missingSource
  | missingDestination
  deriving DecidableEq

/-- A diagnostic interpreter. This does not replace the mask's swallowed error. -/
def drawLink (nodes : List String) (wire : SourceWire) : DrawResult :=
  if wire.source ∈ nodes then
    if wire.destination ∈ nodes then .connected else .missingDestination
  else .missingSource

/-- An independent endpoint relation, including the source-first failure order. -/
def DrawContract (nodes : List String) (wire : SourceWire) (result : DrawResult) : Prop :=
  (result = .connected ∧ wire.source ∈ nodes ∧ wire.destination ∈ nodes) ∨
  (result = .missingSource ∧ wire.source ∉ nodes) ∨
  (result = .missingDestination ∧ wire.source ∈ nodes ∧ wire.destination ∉ nodes)

theorem drawLink_contract (nodes : List String) (wire : SourceWire) :
    DrawContract nodes wire (drawLink nodes wire) := by
  by_cases hs : wire.source ∈ nodes
  · by_cases hd : wire.destination ∈ nodes
    · simp [drawLink, DrawContract, hs, hd]
    · simp [drawLink, DrawContract, hs, hd]
  · simp [drawLink, DrawContract, hs]

theorem source_shape :
    topNodeNames.length = 95 ∧ systemBlockCounts.sum = 136 ∧
    topWires.length = 71 ∧ maskDefaults.length = 45 := by decide

theorem public_interface_shape :
    publicInputPorts.length = 10 ∧ publicOutputPorts.length = 14 ∧
    publicInputPorts.map SourcePort.number = List.range' 1 10 ∧
    publicOutputPorts.map SourcePort.number = List.range' 1 14 := by decide

theorem all_static_endpoints_present :
    topWires.all (endpointsPresent topNodeNames) = true := by decide

theorem all_incoming_pipeline_paths :
    incomingPipelineWires.length = 28 ∧
    incomingPipelineWires.all (fun wire => topWires.contains wire) = true := by decide

theorem debug_reset_terminates :
    topWires.contains ⟨"debug_rst", 1, "term1", 1⟩ = true := by decide

theorem absent_rx_validity_source : "rx_dv_or" ∉ topNodeNames := by decide

/-- The static child is four copies of one asserted Boolean, not a 512-bit mask. -/
def validReplication : Nat := 4

theorem interface_widths :
    (publicInputPorts.find? (fun p => p.name == "tx_data")).map SourcePort.width = some 512 ∧
    (publicInputPorts.find? (fun p => p.name == "tx_byte_enable")).map SourcePort.width = some 64 ∧
    (publicOutputPorts.find? (fun p => p.name == "rx_data")).map SourcePort.width = some 512 ∧
    (publicOutputPorts.find? (fun p => p.name == "rx_valid")).map SourcePort.width = some 4 ∧
    validReplication = 4 := by decide


/-! ### Rebuilt source graph and normalized gateway names -/

/-- Independent decomposition of every static wrapper route, including assertions,
all simulation drivers, gateways, pipelines, public outputs and terminators. -/
def requiredStaticWires : List SourceWire :=
  ([ ("rst", "Terminator5"), ("tx_data", "Terminator"),
     ("tx_dest_ip", "Terminator1"), ("tx_dest_port", "Terminator7"),
     ("tx_end_of_frame", "Terminator8"), ("rx_ack", "Terminator3"),
     ("rx_overrun_ack", "Terminator6"), ("tx_byte_enable", "Terminator4") ].flatMap
    fun pair =>
      [⟨pair.1, 1, "assert_" ++ pair.1, 1⟩,
       ⟨"assert_" ++ pair.1, 1, "xps_library_IO_onehundred_gbe_" ++ pair.1, 1⟩,
       ⟨"xps_library_IO_onehundred_gbe_" ++ pair.1, 1, pair.2, 1⟩]) ++
  [⟨"tx_valid", 1, "assert_tx_valid", 1⟩,
   ⟨"assert_tx_valid", 1, "convert_tx_valid", 1⟩,
   ⟨"convert_tx_valid", 1, "xps_library_IO_onehundred_gbe_tx_valid", 1⟩,
   ⟨"xps_library_IO_onehundred_gbe_tx_valid", 1, "Terminator2", 1⟩,
   ⟨"debug_rst", 1, "term1", 1⟩] ++
  ([ ("led_up", "Constant1"), ("led_rx", "Constant3"), ("led_tx", "Constant4"),
     ("tx_afull", "Constant2"), ("tx_overflow", "Constant12"),
     ("rx_data", "Constant6"), ("rx_valid", "Constant7"),
     ("rx_source_ip", "Constant8"), ("rx_source_port", "Constant9"),
     ("rx_end_of_frame", "Constant10"), ("rx_bad_frame", "Constant5"),
     ("rx_overrun", "Constant11"), ("rx_dest_ip", "Constant13"),
     ("rx_dest_port", "Constant14") ].flatMap fun pair =>
      [⟨pair.2, 1, "xps_library_IO_onehundred_gbe_" ++ pair.1, 1⟩,
       ⟨"xps_library_IO_onehundred_gbe_" ++ pair.1, 1, "pipeline_" ++ pair.1, 1⟩,
       ⟨"pipeline_" ++ pair.1, 1, pair.1, 1⟩])

/-- Full node/wire coverage, stronger than vacuous endpoint validity. Changing or
disconnecting any static edge or deleting a node invalidates this theorem. -/
theorem full_static_graph_contract :
    topNodeNames.length = 95 ∧ topNodeNames.Nodup ∧
    requiredStaticWires.length = 71 ∧ topWires.length = 71 ∧ topWires.Nodup ∧
    requiredStaticWires.all topWires.contains = true ∧
    topWires.all requiredStaticWires.contains = true ∧
    topNodeNames.all (fun name =>
      requiredStaticWires.any (fun wire => wire.source == name || wire.destination == name)) = true := by
  decide

/-- New zero-latency validity comparator, drawn whenever any RX consumer is selected. -/
def rxValidityNodes (targets : List (String × Nat)) : List String :=
  topNodeNames ++ ["rx_debug_zero", "rx_debug_valid"] ++ targets.map Prod.fst

def rxValidityProducerWires : List SourceWire :=
  [⟨"pipeline_rx_valid", 1, "rx_debug_valid", 1⟩,
   ⟨"rx_debug_zero", 1, "rx_debug_valid", 2⟩]

def rxValidityConsumerWires (targets : List (String × Nat)) : List SourceWire :=
  targets.map fun target => ⟨"rx_debug_valid", 1, target.1, target.2⟩

theorem rx_validity_producer_graph :
    rxValidityProducerWires =
      [⟨"pipeline_rx_valid", 1, "rx_debug_valid", 1⟩,
       ⟨"rx_debug_zero", 1, "rx_debug_valid", 2⟩] ∧
    rxValidityProducerWires.all (endpointsPresent (rxValidityNodes [])) = true := by
  decide

/-- Every requested destination is connected to the actual new producer. -/
theorem rx_validity_links_connected (targets : List (String × Nat))
    (target : String × Nat) (h : target ∈ targets) :
    drawLink (rxValidityNodes targets)
      ⟨"rx_debug_valid", 1, target.1, target.2⟩ = .connected := by
  have ht : target.1 ∈ targets.map Prod.fst := List.mem_map.mpr ⟨target, h, rfl⟩
  simp [drawLink, rxValidityNodes, ht]

/-- The source comparator tests the complete word, including non-low valid lanes. -/
def rxDebugValid {width : Nat} (word : BitVec width) : Bool := decide (word ≠ 0)

theorem rxDebugValid_nonzero {width : Nat} (word : BitVec width) :
    rxDebugValid word = true ↔ word ≠ 0 := by simp [rxDebugValid]

theorem rxDebugValid_zero (width : Nat) : rxDebugValid (0 : BitVec width) = false := by
  simp [rxDebugValid]

theorem rxDebugValid_all_four_lanes :
    ∀ lane : Fin 4, rxDebugValid (BitVec.ofNat 4 (2 ^ lane.val)) = true := by decide

/-- ASCII alphanumeric predicate shared by the MATLAB and Python regexes. -/
def gatewayNameStep (state : List Char × Bool) (c : Char) : List Char × Bool :=
  if c.isAlphanum then
    (state.1 ++ (if state.2 then ['_', c] else [c]), false)
  else (state.1, !state.1.isEmpty)

/-- Collapse each maximal non-alphanumeric run, suppressing leading/trailing runs. -/
def clearGatewayName (name : String) : String :=
  String.ofList ((name.toList.foldl gatewayNameStep ([], false)).1)

def matlabGatewayName (path suffix : String) : String :=
  clearGatewayName (path ++ "_" ++ suffix)

def jasperGatewayName (path suffix : String) : String :=
  clearGatewayName (path ++ "_" ++ suffix)

/-- CASPER-176: both frontends normalize the complete path/suffix concatenation. -/
theorem gateway_names_agree (path suffix : String) :
    jasperGatewayName path suffix = matlabGatewayName path suffix := rfl

theorem repeated_underscore_gateway_name :
    jasperGatewayName "///board___gbe__" "tx__valid" = "board_gbe_tx_valid" ∧
    matlabGatewayName "///board___gbe__" "tx__valid" = "board_gbe_tx_valid" := by
  decide

end Casper.OneHundredGbe
