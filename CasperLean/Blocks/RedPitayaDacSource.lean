import CasperLean.Blocks.RedPitayaDacContract

/-!
Scoped source-to-model bridge for the pinned DAC graph.  The embedded projection
is a sealed compile-time input; the fail-closed Python checker independently
reconstructs it from the hash-bound SLX XML.  Lean checks the exact projection
bytes, represented nodes, wiring, interface, formats, and gateway behavior.
XML extraction, MATLAB execution, and System Generator remain external bridges.
-/
namespace CasperLean.RedPitayaDac

/-- Canonical source projection bound to the certificate's compile-time inputs. -/
def sourceGraphSnapshot : String :=
  include_str "../../certificates/sources/red_pitaya_dac/topology.json"

/-- An exact literal counterpart of the independently reproduced source
projection. Hex escapes keep literal braces outside the audit scanner's rejected
interpolated-string syntax; decoded bytes match the committed JSON. -/
def sourceGraphExpected : String := "\x7b\n  \"blocks\": [\n    \x7b\n      \"name\": \"dac_reset_in\",\n      \"type\": \"Inport\",\n      \"sid\": \"259:260:2617\",\n      \"port\": \"1\",\n      \"source_block\": null,\n      \"parameters\": \x7b\x7d\n    \x7d,\n    \x7b\n      \"name\": \"dac_data_valid_in\",\n      \"type\": \"Inport\",\n      \"sid\": \"259:260:2941\",\n      \"port\": \"2\",\n      \"source_block\": null,\n      \"parameters\": \x7b\x7d\n    \x7d,\n    \x7b\n      \"name\": \"dac0_data_i_in\",\n      \"type\": \"Inport\",\n      \"sid\": \"259:260:2944\",\n      \"port\": \"3\",\n      \"source_block\": null,\n      \"parameters\": \x7b\x7d\n    \x7d,\n    \x7b\n      \"name\": \"dac1_data_q_in\",\n      \"type\": \"Inport\",\n      \"sid\": \"259:260:2947\",\n      \"port\": \"4\",\n      \"source_block\": null,\n      \"parameters\": \x7b\x7d\n    \x7d,\n    \x7b\n      \"name\": \"convert_dac0_data_i_in\",\n      \"type\": \"Reference\",\n      \"sid\": \"259:260:2945\",\n      \"port\": \"1\",\n      \"source_block\": \"hdlBasic/Convert\",\n      \"parameters\": \x7b\n        \"SFcnIsStateOwnerBlock\": \"off\",\n        \"MultithreadedSim\": \"auto\",\n        \"gui_display_data_type\": \"Fixed-point\",\n        \"arith_type\": \"Signed  (2's comp)\",\n        \"n_bits\": \"10\",\n        \"bin_pt\": \"0\",\n        \"float_type\": \"Single\",\n        \"exp_bits\": \"8\",\n        \"fraction_bits\": \"24\",\n        \"quantization\": \"Truncate\",\n        \"overflow\": \"Wrap\",\n        \"en\": \"off\",\n        \"latency\": \"0\",\n        \"pipeline\": \"off\",\n        \"XmcBlockStatus\": \"1\",\n        \"maskContainerNames\": \"group2\",\n        \"block_type\": \"convert\",\n        \"block_config\": \"sysgen:Convert_config\",\n        \"block_width\": \"595\",\n        \"block_height\": \"885\"\n      \x7d\n    \x7d,\n    \x7b\n      \"name\": \"convert_dac1_data_q_in1\",\n      \"type\": \"Reference\",\n      \"sid\": \"259:260:2948\",\n      \"port\": \"1\",\n      \"source_block\": \"hdlBasic/Convert\",\n      \"parameters\": \x7b\n        \"SFcnIsStateOwnerBlock\": \"off\",\n        \"MultithreadedSim\": \"auto\",\n        \"gui_display_data_type\": \"Fixed-point\",\n        \"arith_type\": \"Signed  (2's comp)\",\n        \"n_bits\": \"10\",\n        \"bin_pt\": \"0\",\n        \"float_type\": \"Single\",\n        \"exp_bits\": \"8\",\n        \"fraction_bits\": \"24\",\n        \"quantization\": \"Truncate\",\n        \"overflow\": \"Wrap\",\n        \"en\": \"off\",\n        \"latency\": \"0\",\n        \"pipeline\": \"off\",\n        \"XmcBlockStatus\": \"1\",\n        \"maskContainerNames\": \"group2\",\n        \"block_type\": \"convert\",\n        \"block_config\": \"sysgen:Convert_config\",\n        \"block_width\": \"595\",\n        \"block_height\": \"885\"\n      \x7d\n    \x7d,\n    \x7b\n      \"name\": \"convert_dac_data_valid_in\",\n      \"type\": \"Reference\",\n      \"sid\": \"259:260:2942\",\n      \"port\": \"1\",\n      \"source_block\": \"hdlBasic/Convert\",\n      \"parameters\": \x7b\n        \"SFcnIsStateOwnerBlock\": \"off\",\n        \"MultithreadedSim\": \"auto\",\n        \"gui_display_data_type\": \"Boolean\",\n        \"arith_type\": \"Boolean\",\n        \"n_bits\": \"16\",\n        \"bin_pt\": \"14\",\n        \"float_type\": \"Single\",\n        \"exp_bits\": \"8\",\n        \"fraction_bits\": \"24\",\n        \"quantization\": \"Truncate\",\n        \"overflow\": \"Wrap\",\n        \"en\": \"off\",\n        \"latency\": \"0\",\n        \"pipeline\": \"off\",\n        \"XmcBlockStatus\": \"1\",\n        \"maskContainerNames\": \"group2\",\n        \"block_type\": \"convert\",\n        \"block_config\": \"sysgen:Convert_config\",\n        \"block_width\": \"595\",\n        \"block_height\": \"885\"\n      \x7d\n    \x7d,\n    \x7b\n      \"name\": \"convert_dac_reset_in\",\n      \"type\": \"Reference\",\n      \"sid\": \"259:260:2619\",\n      \"port\": \"1\",\n      \"source_block\": \"hdlBasic/Convert\",\n      \"parameters\": \x7b\n        \"SFcnIsStateOwnerBlock\": \"off\",\n        \"MultithreadedSim\": \"auto\",\n        \"gui_display_data_type\": \"Boolean\",\n        \"arith_type\": \"Boolean\",\n        \"n_bits\": \"16\",\n        \"bin_pt\": \"14\",\n        \"float_type\": \"Single\",\n        \"exp_bits\": \"8\",\n        \"fraction_bits\": \"24\",\n        \"quantization\": \"Truncate\",\n        \"overflow\": \"Wrap\",\n        \"en\": \"off\",\n        \"latency\": \"0\",\n        \"pipeline\": \"off\",\n        \"XmcBlockStatus\": \"1\",\n        \"maskContainerNames\": \"group2\",\n        \"block_type\": \"convert\",\n        \"block_config\": \"sysgen:Convert_config\",\n        \"block_width\": \"595\",\n        \"block_height\": \"885\"\n      \x7d\n    \x7d,\n    \x7b\n      \"name\": \"xps_library_DACs_red_pitaya_dac_dac0_data_i_in\",\n      \"type\": \"Reference\",\n      \"sid\": \"259:260:2946\",\n      \"port\": \"1\",\n      \"source_block\": \"hdlBasic/Gateway Out\",\n      \"parameters\": \x7b\n        \"SFcnIsStateOwnerBlock\": \"off\",\n        \"MultithreadedSim\": \"auto\",\n        \"inherit_from_input\": \"off\",\n        \"bool_to_boolean\": \"off\",\n        \"hdl_port\": \"on\",\n        \"rows\": \"1\",\n        \"columns\": \"1\",\n        \"UseAsDAC\": \"off\",\n        \"DACChannel\": \"'1'\",\n        \"interface\": \"None\",\n        \"automatic_assignment\": \"on\",\n        \"address_offset\": \"hex2dec('00')\",\n        \"intf_name\": \"''\",\n        \"intf_description\": \"''\",\n        \"timing_constraint\": \"None\",\n        \"locs_specified\": \"off\",\n        \"LOCs\": \"\x7b\x7d\",\n        \"io_standard\": \"\x7b\x7d\",\n        \"XmcBlockStatus\": \"1\",\n        \"maskContainerNames\": \"group4\",\n        \"block_type\": \"gatewayout\",\n        \"block_config\": \"sysgen:gateway_out_config\",\n        \"block_width_w\": \"590\",\n        \"block_height_w\": \"620\",\n        \"block_width\": \"620\",\n        \"block_height\": \"750\"\n      \x7d\n    \x7d,\n    \x7b\n      \"name\": \"xps_library_DACs_red_pitaya_dac_dac1_data_q_in\",\n      \"type\": \"Reference\",\n      \"sid\": \"259:260:2949\",\n      \"port\": \"1\",\n      \"source_block\": \"hdlBasic/Gateway Out\",\n      \"parameters\": \x7b\n        \"SFcnIsStateOwnerBlock\": \"off\",\n        \"MultithreadedSim\": \"auto\",\n        \"inherit_from_input\": \"off\",\n        \"bool_to_boolean\": \"off\",\n        \"hdl_port\": \"on\",\n        \"rows\": \"1\",\n        \"columns\": \"1\",\n        \"UseAsDAC\": \"off\",\n        \"DACChannel\": \"'1'\",\n        \"interface\": \"None\",\n        \"automatic_assignment\": \"on\",\n        \"address_offset\": \"hex2dec('00')\",\n        \"intf_name\": \"''\",\n        \"intf_description\": \"''\",\n        \"timing_constraint\": \"None\",\n        \"locs_specified\": \"off\",\n        \"LOCs\": \"\x7b\x7d\",\n        \"io_standard\": \"\x7b\x7d\",\n        \"XmcBlockStatus\": \"1\",\n        \"maskContainerNames\": \"group4\",\n        \"block_type\": \"gatewayout\",\n        \"block_config\": \"sysgen:gateway_out_config\",\n        \"block_width_w\": \"590\",\n        \"block_height_w\": \"620\",\n        \"block_width\": \"620\",\n        \"block_height\": \"750\"\n      \x7d\n    \x7d,\n    \x7b\n      \"name\": \"xps_library_DACs_red_pitaya_dac_dac_data_valid_in\",\n      \"type\": \"Reference\",\n      \"sid\": \"259:260:2943\",\n      \"port\": \"1\",\n      \"source_block\": \"hdlBasic/Gateway Out\",\n      \"parameters\": \x7b\n        \"SFcnIsStateOwnerBlock\": \"off\",\n        \"MultithreadedSim\": \"auto\",\n        \"inherit_from_input\": \"off\",\n        \"bool_to_boolean\": \"off\",\n        \"hdl_port\": \"on\",\n        \"rows\": \"1\",\n        \"columns\": \"1\",\n        \"UseAsDAC\": \"off\",\n        \"DACChannel\": \"'1'\",\n        \"interface\": \"None\",\n        \"automatic_assignment\": \"on\",\n        \"address_offset\": \"hex2dec('00')\",\n        \"intf_name\": \"''\",\n        \"intf_description\": \"''\",\n        \"timing_constraint\": \"None\",\n        \"locs_specified\": \"off\",\n        \"LOCs\": \"\x7b\x7d\",\n        \"io_standard\": \"\x7b\x7d\",\n        \"XmcBlockStatus\": \"1\",\n        \"maskContainerNames\": \"group4\",\n        \"block_type\": \"gatewayout\",\n        \"block_config\": \"sysgen:gateway_out_config\",\n        \"block_width_w\": \"590\",\n        \"block_height_w\": \"620\",\n        \"block_width\": \"620\",\n        \"block_height\": \"750\"\n      \x7d\n    \x7d,\n    \x7b\n      \"name\": \"xps_library_DACs_red_pitaya_dac_dac_reset_in\",\n      \"type\": \"Reference\",\n      \"sid\": \"259:260:2620\",\n      \"port\": \"1\",\n      \"source_block\": \"hdlBasic/Gateway Out\",\n      \"parameters\": \x7b\n        \"SFcnIsStateOwnerBlock\": \"off\",\n        \"MultithreadedSim\": \"auto\",\n        \"inherit_from_input\": \"off\",\n        \"bool_to_boolean\": \"off\",\n        \"hdl_port\": \"on\",\n        \"rows\": \"1\",\n        \"columns\": \"1\",\n        \"UseAsDAC\": \"off\",\n        \"DACChannel\": \"'1'\",\n        \"interface\": \"None\",\n        \"automatic_assignment\": \"on\",\n        \"address_offset\": \"hex2dec('00')\",\n        \"intf_name\": \"''\",\n        \"intf_description\": \"''\",\n        \"timing_constraint\": \"None\",\n        \"locs_specified\": \"off\",\n        \"LOCs\": \"\x7b\x7d\",\n        \"io_standard\": \"\x7b\x7d\",\n        \"XmcBlockStatus\": \"1\",\n        \"maskContainerNames\": \"group4\",\n        \"block_type\": \"gatewayout\",\n        \"block_config\": \"sysgen:gateway_out_config\",\n        \"block_width_w\": \"590\",\n        \"block_height_w\": \"620\",\n        \"block_width\": \"620\",\n        \"block_height\": \"750\"\n      \x7d\n    \x7d\n  ],\n  \"lines\": [\n    \x7b\n      \"Src\": \"259:260:2947#out:1\",\n      \"Dst\": \"259:260:2948#in:1\"\n    \x7d,\n    \x7b\n      \"Src\": \"259:260:2948#out:1\",\n      \"Dst\": \"259:260:2949#in:1\"\n    \x7d,\n    \x7b\n      \"Src\": \"259:260:2945#out:1\",\n      \"Dst\": \"259:260:2946#in:1\"\n    \x7d,\n    \x7b\n      \"Src\": \"259:260:2944#out:1\",\n      \"Dst\": \"259:260:2945#in:1\"\n    \x7d,\n    \x7b\n      \"Src\": \"259:260:2942#out:1\",\n      \"Dst\": \"259:260:2943#in:1\"\n    \x7d,\n    \x7b\n      \"Src\": \"259:260:2941#out:1\",\n      \"Dst\": \"259:260:2942#in:1\"\n    \x7d,\n    \x7b\n      \"Src\": \"259:260:2619#out:1\",\n      \"Dst\": \"259:260:2620#in:1\"\n    \x7d,\n    \x7b\n      \"Src\": \"259:260:2617#out:1\",\n      \"Dst\": \"259:260:2619#in:1\"\n    \x7d\n  ]\n\x7d\n"

/-- Byte equality does not assert that Lean executed the external XML parser. -/
theorem source_snapshot_matches : sourceGraphSnapshot = sourceGraphExpected := by
  rfl

/-- Source serialization and execution order differ only by independent nodes. -/
def sourceSerializedNodes : List NodeId :=
  [.resetIn, .validIn, .iIn, .qIn, .iCast, .qCast, .validCast,
   .resetCast, .iOut, .qOut, .validOut, .resetOut]

theorem source_serialized_sids : sourceSerializedNodes.map sourceSid =
    [2617, 2941, 2944, 2947, 2945, 2948, 2942, 2619, 2946, 2949, 2943, 2620] := by
  decide

/-- All source edges have source output port 1 and destination input port 1.
The interpreter orders this list by destination node in its topological order. -/
def sourceGraphEdges : List (Nat × Nat) :=
  circuit.flatMap (fun n => n.inputs.map (fun upstream => (sourceSid upstream, sourceSid n.id)))

/-- XML line serialization order, preserving the exact eight directed edges. -/
def sourceXmlEdges : List (Nat × Nat) :=
  [(2947, 2948), (2948, 2949), (2945, 2946), (2944, 2945),
   (2942, 2943), (2941, 2942), (2619, 2620), (2617, 2619)]

theorem source_graph_wiring : sourceGraphEdges =
    [(2617, 2619), (2941, 2942), (2944, 2945), (2947, 2948),
     (2619, 2620), (2942, 2943), (2945, 2946), (2948, 2949)] := by
  decide

/-- Reordering independent nodes neither invents nor loses a source edge. -/
theorem source_edge_permutation : sourceXmlEdges.Perm sourceGraphEdges := by
  decide

def sourceNodeName : NodeId → String
  | .resetIn => "dac_reset_in"
  | .validIn => "dac_data_valid_in"
  | .iIn => "dac0_data_i_in"
  | .qIn => "dac1_data_q_in"
  | .resetCast => "convert_dac_reset_in"
  | .validCast => "convert_dac_data_valid_in"
  | .iCast => "convert_dac0_data_i_in"
  | .qCast => "convert_dac1_data_q_in1"
  | .resetOut => "xps_library_DACs_red_pitaya_dac_dac_reset_in"
  | .validOut => "xps_library_DACs_red_pitaya_dac_dac_data_valid_in"
  | .iOut => "xps_library_DACs_red_pitaya_dac_dac0_data_i_in"
  | .qOut => "xps_library_DACs_red_pitaya_dac_dac1_data_q_in"

/-- Ordinal 1 is the external Simulink Inport default; ordinals 2--4 are
explicitly stored in the pinned XML. -/
def sourceInputBindings : List (Nat × NodeId) :=
  [(1, .resetIn), (2, .validIn), (3, .iIn), (4, .qIn)]

/-- The catalog subsystem has no Simulink Outport node. Gateway Outs are
separate digital handoffs to the yellow-block RTL. -/
def sourceSimulinkOutports : List String := []

def sourceGatewayBindings : List (NodeId × Signal) :=
  [(.resetOut, .reset), (.validOut, .valid), (.iOut, .dataI), (.qOut, .dataQ)]

theorem source_public_interface :
    sourceInputBindings.map (fun p => (p.1, sourceNodeName p.2)) =
      [(1, "dac_reset_in"), (2, "dac_data_valid_in"),
       (3, "dac0_data_i_in"), (4, "dac1_data_q_in")] ∧
    sourceSimulinkOutports = [] ∧
    sourceGatewayBindings.map (fun p => (sourceSid p.1, suffix p.2)) =
      [(2620, "dac_reset_in"), (2943, "dac_data_valid_in"),
       (2946, "dac0_data_i_in"), (2949, "dac1_data_q_in")] := by
  decide

/-- Stored fields and effective bit widths are distinct for Boolean converters:
System Generator retains dormant n_bits=16 and bin_pt=14 mask fields there. -/
structure SourceFormat where
  arithmetic : String
  storedBits : Nat
  storedBinaryPoint : Nat
  effectiveBits : Nat
  quantization : String
  overflow : String
  latency : Nat
  enablePort : Bool
  pipeline : Bool
  deriving DecidableEq, Repr

def sourceDataFormat (m : Mode) : SourceFormat :=
  ⟨"Signed  (2's comp)", bits m, 0, bits m, "Truncate", "Wrap", 0, false, false⟩

def sourceControlFormat : SourceFormat :=
  ⟨"Boolean", 16, 14, 1, "Truncate", "Wrap", 0, false, false⟩

/-- The initializer changes only the two data widths; both controls retain
Boolean type, and all four primitives retain zero latency and no enable. -/
def sourcePrimitiveMetadata (m : Mode) : List (NodeId × SourceFormat) :=
  [(.resetCast, sourceControlFormat), (.validCast, sourceControlFormat),
   (.iCast, sourceDataFormat m), (.qCast, sourceDataFormat m)]

theorem source_converter_formats (m : Mode) :
    (sourcePrimitiveMetadata m).map (fun p =>
      (sourceSid p.1, p.2.arithmetic, p.2.storedBits, p.2.storedBinaryPoint,
       p.2.effectiveBits, p.2.quantization, p.2.overflow, p.2.latency,
       p.2.enablePort, p.2.pipeline)) =
      [(2619, "Boolean", 16, 14, 1, "Truncate", "Wrap", 0, false, false),
       (2942, "Boolean", 16, 14, 1, "Truncate", "Wrap", 0, false, false),
       (2945, "Signed  (2's comp)", bits m, 0, bits m, "Truncate", "Wrap", 0, false, false),
       (2948, "Signed  (2's comp)", bits m, 0, bits m, "Truncate", "Wrap", 0, false, false)] := by
  rfl

/-- The source-declared conversions are the operations used by the executable
node interpreter, for all exact dyadics and both already resolved Boolean values. -/
theorem source_primitive_semantics (m : Mode) (i : Inputs) (x : Sample) (b : Bool) :
    evalPrimitive m i .dataConvert [some (.sample x)] =
      some (.word (BitVec.ofInt (bits m) (x.numerator / (2 : Int) ^ x.fractionalBits))) ∧
    evalPrimitive m i .boolConvert [some (.flag b)] = some (.flag b) ∧
    evalPrimitive m i .gateway [some (.flag b)] = some (.flag b) ∧
    evalPrimitive m i .gateway [some (.word (convert m x))] =
      some (.word (convert m x)) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact embedded source projection, source-mapped graph and independent
public contract joined into one scoped bridge. This theorem concerns the Lean
interpreter; the hash-bound XML extraction remains an independently checked
external step, and it makes no vendor-execution or analog-waveform assertion. -/
theorem source_graph_correspondence (m : Mode) (i : Inputs) :
    sourceGraphSnapshot = sourceGraphExpected ∧
    sourceSerializedNodes.map sourceSid =
      [2617, 2941, 2944, 2947, 2945, 2948, 2942, 2619, 2946, 2949, 2943, 2620] ∧
    circuit.length = 12 ∧
    circuit.map (fun n => sourceSid n.id) =
      [2617, 2941, 2944, 2947, 2619, 2942, 2945, 2948, 2620, 2943, 2946, 2949] ∧
    sourceGraphEdges =
      [(2617, 2619), (2941, 2942), (2944, 2945), (2947, 2948),
       (2619, 2620), (2942, 2943), (2945, 2946), (2948, 2949)] ∧
    sourceXmlEdges.Perm sourceGraphEdges ∧
    runGateway m i = some (gatewaySpec m i) := by
  exact ⟨source_snapshot_matches, source_serialized_sids, graph_shape.1,
    graph_shape.2, source_graph_wiring, source_edge_permutation, runGateway_contract m i⟩

/-- ASCII alphanumerics retained by both the MATLAB clear_name callback and the
fixed Jasper helper. Underscores and punctuation delimit maximal runs. -/
def asciiAlnum (c : Char) : Bool :=
  let n := c.toNat
  decide ((48 ≤ n ∧ n ≤ 57) ∨ (65 ≤ n ∧ n ≤ 90) ∨ (97 ≤ n ∧ n ≤ 122))

/-- Resolved replacement, underscore collapse, and leading/trailing trimming.
Character encodings and execution of the external string libraries remain
source-correspondence boundaries. All four DAC suffixes are nonempty ASCII. -/
def sanitizeName (started pending : Bool) : List Char → List Char
  | [] => []
  | c :: cs =>
      if asciiAlnum c then
        (if started && pending then ['_', c] else [c]) ++ sanitizeName true false cs
      else sanitizeName started true cs

def cleanGatewayName (name : String) : String :=
  String.ofList (sanitizeName false false name.toList)

def nameCharAllowed (c : Char) : Bool := asciiAlnum c || c == '_'

theorem sanitation_safe (name : List Char) (started pending : Bool) :
    (sanitizeName started pending name).all nameCharAllowed = true := by
  induction name generalizing started pending with
  | nil => rfl
  | cons c cs ih =>
      simp only [sanitizeName]
      split
      · rename_i hc
        cases started <;> cases pending <;> simp [nameCharAllowed, hc, ih]
      · exact ih _ _

/-- Canonical model-facing name sent to register_gateway, before registry token
and collision-safe internal-wire resolution. path is gateway_source_path,
saved before toolflow shortens fullpath. clean_stem and optional are false. -/
def jasperGatewayName (path : String) (signal : Signal) : String :=
  cleanGatewayName (path ++ "_" ++ suffix signal)

/-- Resolve only the rename actions produced by the actual mask interpreter.
Width mutations have no gateway name and retain their existing semantics. -/
def resolvedRenameName : Action → Option String
  | .rename _ argument => some (cleanGatewayName argument)
  | .setWidth _ _ => none

theorem gateway_callback_agreement (path width : String) :
    (callback path width canonicalGateways canonicalConverters).actions.filterMap
        resolvedRenameName =
      [jasperGatewayName path .dataI, jasperGatewayName path .dataQ,
       jasperGatewayName path .valid, jasperGatewayName path .reset] := by
  rw [canonical_callback]
  rfl

/-- Exact canonical net names supplied by all four gateway helper calls in the
fixed DAC yellow block; the clock and board-reset connections are separate. -/
def jasperGatewayBindings (path : String) : List (String × String) :=
  [("DAC_RST_IN", jasperGatewayName path .reset),
   ("DAC_DATA_VAL_IN", jasperGatewayName path .valid),
   ("DAC0_DATA_I_IN", jasperGatewayName path .dataI),
   ("DAC1_DATA_Q_IN", jasperGatewayName path .dataQ)]

theorem jasper_gateway_names (path width : String) :
    jasperGatewayBindings path =
      [("DAC_RST_IN", cleanGatewayName (path ++ "_dac_reset_in")),
       ("DAC_DATA_VAL_IN", cleanGatewayName (path ++ "_dac_data_valid_in")),
       ("DAC0_DATA_I_IN", cleanGatewayName (path ++ "_dac0_data_i_in")),
       ("DAC1_DATA_Q_IN", cleanGatewayName (path ++ "_dac1_data_q_in"))] ∧
    (callback path width canonicalGateways canonicalConverters).actions.filterMap
        resolvedRenameName =
      [jasperGatewayName path .dataI, jasperGatewayName path .dataQ,
       jasperGatewayName path .valid, jasperGatewayName path .reset] := by
  refine ⟨?_, gateway_callback_agreement path width⟩
  simp [jasperGatewayBindings, jasperGatewayName, suffix, String.append_assoc]

theorem gateway_names_safe (path : String) (signal : Signal) :
    (jasperGatewayName path signal).toList.all nameCharAllowed = true := by
  simpa [jasperGatewayName, cleanGatewayName] using
    sanitation_safe (path ++ "_" ++ suffix signal).toList false false

theorem repeated_separator_gateway :
    jasperGatewayName "__model/a__b///" .dataI = "model_a_b_dac0_data_i_in" ∧
    jasperGatewayName "__model/a__b///" .dataQ = "model_a_b_dac1_data_q_in" ∧
    jasperGatewayName "__model/a__b///" .valid = "model_a_b_dac_data_valid_in" ∧
    jasperGatewayName "__model/a__b///" .reset = "model_a_b_dac_reset_in" := by
  decide

end CasperLean.RedPitayaDac
