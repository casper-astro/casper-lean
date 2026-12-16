import Std

/-!
# Pinned structure of `casper_library_multipliers/cmult_dsp48e`

This family-local model records all 48 source nodes and 50 flattened wire edges of
`casper_library_multipliers.slx`, `simulink/systems/system_148.xml`, at source commit
`ae0a1f9e9c6024a59410d6ca41f0443e9f646898`. It retains operational parameters;
GUI positions, icon drawings, unused floating-point selections and area estimates
remain in the exact XML snapshot. Input/output port 1 comes from `bddefaults.xml`.

These are Lean facts about the explicit structure below. The companion source
checker compares the stored snapshots to the pinned source and checks the source
mapping. This does not certify the external System Generator primitive code or
hardware startup values. Four DSP primitives, their two cascades, signed
converters, reinterpreters and constants are represented here; there are no CASPER
arithmetic child blocks and no public enable, reset or validity ports.
-/

namespace Casper.CmultDsp48e.Structure

inductive Kind where
  | inport | outport | convert | reinterpret | dsp48e | constant | terminator
  deriving DecidableEq, Repr

structure Node where
  name : String
  sid : Nat
  kind : Kind
  inputs : Nat
  outputs : Nat
  parameters : List (String × String)
  deriving DecidableEq, Repr

structure Edge where
  source : String
  sourcePort : Nat
  target : String
  targetPort : Nat
  deriving DecidableEq, Repr

/-- The exact upstream library names for each primitive kind. -/
def sourceBlock : Kind → String
  | .inport => "simulink/Inport"
  | .outport => "simulink/Outport"
  | .convert => "xbsIndex_r4/Convert"
  | .reinterpret => "xbsIndex_r4/Reinterpret"
  | .dsp48e => "xbsIndex_r4/DSP48E"
  | .constant => "xbsIndex_r4/Constant"
  | .terminator => "simulink/Terminator"

def onOff (enabled : Bool) : String := if enabled then "on" else "off"

/-- Every saved converter is explicitly signed, truncating, wrapping and ungated. -/
def convertParameters (width binaryPoint latency : Nat) : List (String × String) :=
  [("gui_display_data_type", "Fixed-point"), ("arith_type", "Signed  (2's comp)"),
   ("n_bits", toString width), ("bin_pt", toString binaryPoint),
   ("quantization", "Truncate"), ("overflow", "Wrap"), ("en", "off"),
   ("latency", toString latency), ("pipeline", "on"), ("dbl_ovrd", "off")]

def convertNode (name : String) (sid width binaryPoint latency : Nat) : Node :=
  ⟨name, sid, .convert, 1, 1, convertParameters width binaryPoint latency⟩

def reinterpretParameters (binaryPoint : Nat) : List (String × String) :=
  [("force_arith_type", "on"), ("arith_type", "Signed  (2's comp)"),
   ("force_bin_pt", "on"), ("bin_pt", toString binaryPoint)]

def reinterpretNode (name : String) (sid binaryPoint : Nat) : Node :=
  ⟨name, sid, .reinterpret, 1, 1, reinterpretParameters binaryPoint⟩

/-- All operational DSP attributes are explicit in the library instance. -/
def dspParameters (inputRegisters : Nat) (pcin pcout : Bool) : List (String × String) :=
  [("use_a", "Direct from A Port"), ("use_b", "Direct from B Port"),
   ("reset_preg", "off"), ("pattern_from_creg", "off"),
   ("pattern", "'000000000000'"), ("mask_from_creg", "off"),
   ("pattern_mask", "'3FFFFFFFFFFF'"), ("sel_rounding_mask", "Select mask"),
   ("use_op", "off"), ("use_creg", "off"), ("rst_all", "off"), ("en_all", "off"),
   ("use_pcin", onOff pcin), ("use_carrycascin", "off"), ("use_multsignin", "off"),
   ("use_carryout", "off"), ("use_patterndetect", "off"),
   ("use_patternbdetect", "off"), ("use_overflow", "off"), ("use_underflow", "off"),
   ("use_acout", "off"), ("use_bcout", "off"), ("use_pcout", onOff pcout),
   ("use_multsignout", "off"), ("use_carrycascout", "off"),
   ("pipeline_a", toString inputRegisters), ("pipeline_b", toString inputRegisters),
   ("pipeline_acout", "1"), ("pipeline_bcout", "1"), ("pipeline_c", "on"),
   ("pipeline_p", "on"), ("pipeline_mult", "on"), ("pipeline_opmode", "on"),
   ("pipeline_alumode", "on"), ("pipeline_carryin", "on"),
   ("pipeline_carryinsel", "on"), ("rst_a", "off"), ("rst_b", "off"),
   ("rst_c", "off"), ("rst_mult", "off"), ("rst_p", "off"),
   ("rst_carry_in", "off"), ("rst_alumode", "off"), ("rst_ctrl", "off"),
   ("en_a1", "off"), ("en_a2", "off"), ("en_b1", "off"), ("en_b2", "off"),
   ("en_c", "off"), ("en_mult", "off"), ("en_p", "off"),
   ("en_carry_in", "off"), ("en_alumode", "off"), ("en_multcarryin", "off"),
   ("en_ctrl", "off"), ("use_synth_model", "off"),
   ("addsub_mode", "ONE48"), ("xl_useadderonly", "off")]

def dspNode (name : String) (sid inputRegisters : Nat) (pcin pcout : Bool) : Node :=
  ⟨name, sid, .dsp48e, if pcin then 7 else 6, if pcout then 2 else 1,
   dspParameters inputRegisters pcin pcout⟩

def constantParameters (width value : Nat) : List (String × String) :=
  [("const", toString value), ("gui_display_data_type", "Fixed-point"),
   ("arith_type", "Unsigned"), ("n_bits", toString width), ("bin_pt", "0"),
   ("explicit_period", "off"), ("period", "1"), ("dbl_ovrd", "off")]

def constantNode (name : String) (sid width value : Nat) : Node :=
  ⟨name, sid, .constant, 0, 1, constantParameters width value⟩

/-- Source declaration order, SIDs 148:1 through 148:48. -/
def nodes : List Node :=
  [
   ⟨"a_re", 1, .inport, 0, 1, [("Port", "1")]⟩,
   ⟨"a_im", 2, .inport, 0, 1, [("Port", "2")]⟩,
   ⟨"b_re", 3, .inport, 0, 1, [("Port", "3")]⟩,
   ⟨"b_im", 4, .inport, 0, 1, [("Port", "4")]⟩,
   convertNode "Convert" 5 30 0 0,
   convertNode "Convert1" 6 30 0 0,
   convertNode "Convert2" 7 30 0 0,
   convertNode "Convert3" 8 18 0 0,
   convertNode "Convert4" 9 18 0 0,
   convertNode "Convert5" 10 30 0 0,
   convertNode "Convert6" 11 18 0 0,
   convertNode "Convert7" 12 18 0 0,
   dspNode "DSP48E_0" 13 1 false true,
   dspNode "DSP48E_1" 14 2 true false,
   dspNode "DSP48E_2" 15 1 false true,
   dspNode "DSP48E_3" 16 2 true false,
   ⟨"Terminator", 17, .terminator, 1, 0, []⟩,
   ⟨"Terminator1", 18, .terminator, 1, 0, []⟩,
   constantNode "alumode0" 19 4 0,
   constantNode "alumode1" 20 4 0,
   constantNode "alumode2" 21 4 0,
   constantNode "alumode3" 22 4 3,
   constantNode "carryin0" 23 1 0,
   constantNode "carryin1" 24 1 0,
   constantNode "carryin2" 25 1 0,
   constantNode "carryin3" 26 1 0,
   constantNode "carryinsel0" 27 3 0,
   constantNode "carryinsel1" 28 3 0,
   constantNode "carryinsel2" 29 3 0,
   constantNode "carryinsel3" 30 3 0,
   convertNode "cast_c_im" 31 37 34 0,
   convertNode "cast_c_re" 32 37 34 0,
   constantNode "opmode0" 33 7 5,
   constantNode "opmode1" 34 7 21,
   constantNode "opmode2" 35 7 5,
   constantNode "opmode3" 36 7 21,
   convertNode "realign_a_im" 37 18 17 0,
   convertNode "realign_a_re" 38 18 17 0,
   convertNode "realign_b_im" 39 18 17 0,
   convertNode "realign_b_re" 40 18 17 0,
   reinterpretNode "reinterp_a_im" 41 0,
   reinterpretNode "reinterp_a_re" 42 0,
   reinterpretNode "reinterp_b_im" 43 0,
   reinterpretNode "reinterp_b_re" 44 0,
   reinterpretNode "reinterp_c_im" 45 34,
   reinterpretNode "reinterp_c_re" 46 34,
   ⟨"c_re", 47, .outport, 1, 0, [("Port", "1"), ("VectorParamsAs1DForOutWhenUnconnected", "off")]⟩,
   ⟨"c_im", 48, .outport, 1, 0, [("Port", "2"), ("VectorParamsAs1DForOutWhenUnconnected", "off")]⟩]

/-- Every source line branch is expanded into one explicit edge. -/
def wires : List Edge :=
  [
   ⟨"b_im", 1, "realign_b_im", 1⟩,
   ⟨"b_re", 1, "realign_b_re", 1⟩,
   ⟨"a_im", 1, "realign_a_im", 1⟩,
   ⟨"a_re", 1, "realign_a_re", 1⟩,
   ⟨"cast_c_im", 1, "c_im", 1⟩,
   ⟨"cast_c_re", 1, "c_re", 1⟩,
   ⟨"reinterp_b_im", 1, "Convert3", 1⟩,
   ⟨"reinterp_b_im", 1, "Convert7", 1⟩,
   ⟨"reinterp_b_re", 1, "Convert6", 1⟩,
   ⟨"reinterp_b_re", 1, "Convert4", 1⟩,
   ⟨"reinterp_a_im", 1, "Convert", 1⟩,
   ⟨"reinterp_a_im", 1, "Convert1", 1⟩,
   ⟨"reinterp_a_re", 1, "Convert5", 1⟩,
   ⟨"reinterp_a_re", 1, "Convert2", 1⟩,
   ⟨"realign_b_im", 1, "reinterp_b_im", 1⟩,
   ⟨"realign_b_re", 1, "reinterp_b_re", 1⟩,
   ⟨"realign_a_im", 1, "reinterp_a_im", 1⟩,
   ⟨"realign_a_re", 1, "reinterp_a_re", 1⟩,
   ⟨"Convert", 1, "DSP48E_3", 1⟩,
   ⟨"DSP48E_2", 1, "Terminator", 1⟩,
   ⟨"DSP48E_2", 2, "DSP48E_3", 3⟩,
   ⟨"opmode3", 1, "DSP48E_3", 4⟩,
   ⟨"alumode3", 1, "DSP48E_3", 5⟩,
   ⟨"carryin3", 1, "DSP48E_3", 6⟩,
   ⟨"carryinsel3", 1, "DSP48E_3", 7⟩,
   ⟨"Convert3", 1, "DSP48E_3", 2⟩,
   ⟨"Convert2", 1, "DSP48E_2", 1⟩,
   ⟨"Convert4", 1, "DSP48E_2", 2⟩,
   ⟨"opmode2", 1, "DSP48E_2", 3⟩,
   ⟨"alumode2", 1, "DSP48E_2", 4⟩,
   ⟨"carryin2", 1, "DSP48E_2", 5⟩,
   ⟨"carryinsel2", 1, "DSP48E_2", 6⟩,
   ⟨"reinterp_c_re", 1, "cast_c_re", 1⟩,
   ⟨"DSP48E_3", 1, "reinterp_c_re", 1⟩,
   ⟨"Convert1", 1, "DSP48E_1", 1⟩,
   ⟨"DSP48E_0", 1, "Terminator1", 1⟩,
   ⟨"DSP48E_0", 2, "DSP48E_1", 3⟩,
   ⟨"opmode1", 1, "DSP48E_1", 4⟩,
   ⟨"alumode1", 1, "DSP48E_1", 5⟩,
   ⟨"carryin1", 1, "DSP48E_1", 6⟩,
   ⟨"carryinsel1", 1, "DSP48E_1", 7⟩,
   ⟨"Convert6", 1, "DSP48E_1", 2⟩,
   ⟨"Convert5", 1, "DSP48E_0", 1⟩,
   ⟨"Convert7", 1, "DSP48E_0", 2⟩,
   ⟨"opmode0", 1, "DSP48E_0", 3⟩,
   ⟨"alumode0", 1, "DSP48E_0", 4⟩,
   ⟨"carryin0", 1, "DSP48E_0", 5⟩,
   ⟨"carryinsel0", 1, "DSP48E_0", 6⟩,
   ⟨"DSP48E_1", 1, "reinterp_c_im", 1⟩,
   ⟨"reinterp_c_im", 1, "cast_c_im", 1⟩]


def inputNames : List String := (nodes.filter (fun n => n.kind == .inport)).map Node.name

def outputNames : List String := (nodes.filter (fun n => n.kind == .outport)).map Node.name

def connected (source : String) (sourcePort : Nat) (target : String) (targetPort : Nat) : Prop :=
  Edge.mk source sourcePort target targetPort ∈ wires

def edgeWellFormed (e : Edge) : Bool :=
  nodes.any (fun n => n.name == e.source && 0 < e.sourcePort && e.sourcePort ≤ n.outputs) &&
  nodes.any (fun n => n.name == e.target && 0 < e.targetPort && e.targetPort ≤ n.inputs)

def everyInputConnected : Bool := nodes.all fun n =>
  (List.range n.inputs).all fun p =>
    wires.any fun e => e.target == n.name && e.targetPort == p + 1

/-- Full parameter schema and concrete fallback values, also the saved mask defaults. -/
def maskDefaults : List (String × String) :=
  [("n_bits_a", "18"), ("bin_pt_a", "17"), ("n_bits_b", "18"), ("bin_pt_b", "17"),
   ("conjugated", "off"), ("full_precision", "on"), ("n_bits_c", "37"),
   ("bin_pt_c", "34"), ("quantization", "Truncate"), ("overflow", "Wrap"),
   ("cast_latency", "0")]

def quantizationChoices : List String :=
  ["Truncate", "Round  (unbiased: +/- Inf)", "Round  (unbiased: Even Values)"]

def overflowChoices : List String := ["Wrap", "Saturate", "Flag as error"]

/-- Full precision disables these UI controls. Latency is still validated and used. -/
def disabledWhenFullPrecision : List String :=
  ["n_bits_c", "bin_pt_c", "quantization", "overflow", "cast_latency"]

/-- All child parameter names written by the initializer, in source order.
The two ALUMODE target values vary with conjugation; their names do not. -/
def initializerWrites : List (String × List String) :=
  [("realign_a_re", ["n_bits", "bin_pt"]), ("realign_a_im", ["n_bits", "bin_pt"]),
   ("realign_b_re", ["n_bits", "bin_pt"]), ("realign_b_im", ["n_bits", "bin_pt"]),
   ("reinterp_c_re", ["bin_pt"]), ("reinterp_c_im", ["bin_pt"]),
   ("cast_c_re", ["n_bits", "bin_pt", "quantization", "overflow", "latency"]),
   ("cast_c_im", ["n_bits", "bin_pt", "quantization", "overflow", "latency"]),
   ("alumode0", ["const"]), ("alumode3", ["const"])]

/-- A metadata update changes only parameters, never topology or the interface. -/
def replaceParameters (updates : String → List (String × String) → List (String × String))
    (n : Node) : Node := { n with parameters := updates n.name n.parameters }

def configuredNodes (updates : String → List (String × String) → List (String × String)) :
    List Node := nodes.map (replaceParameters updates)

def aluModes (conjugated : Bool) : List Nat :=
  [if conjugated then 3 else 0, 0, 0, if conjugated then 0 else 3]

def opModes : List Nat := [5, 21, 5, 21]

def carryInputs : List Nat := [0, 0, 0, 0]

def carrySelectors : List Nat := [0, 0, 0, 0]

/-- A/B, multiplier and P registers along one multiply path. -/
structure RegisterPath where
  input : Nat
  multiply : Nat
  output : Nat
  deriving DecidableEq, Repr

def RegisterPath.cycles (p : RegisterPath) : Nat := p.input + p.multiply + p.output

def firstDSPPath : RegisterPath := ⟨1, 1, 1⟩

def secondDSPPath : RegisterPath := ⟨2, 1, 1⟩

/-- The first DSP contributes PCOUT after its P register; the receiving DSP
adds one P register. Its separate A/B path has one extra input register. -/
def cascadeCycles : Nat := firstDSPPath.cycles + secondDSPPath.output

def totalCycles (castLatency : Nat) : Nat := cascadeCycles + castLatency

theorem node_count : nodes.length = 48 := rfl

theorem edge_count : wires.length = 50 := rfl

theorem node_names_unique : (nodes.map Node.name).Nodup := by decide

theorem node_sids_contiguous : nodes.map Node.sid = (List.range 48).map (· + 1) := by decide

theorem public_interface :
    inputNames = ["a_re", "a_im", "b_re", "b_im"] ∧ outputNames = ["c_re", "c_im"] := by
  decide

theorem all_edges_well_formed : wires.all edgeWellFormed = true := by decide

theorem all_input_ports_connected : everyInputConnected = true := by decide

theorem input_ports_have_unique_drivers :
    (wires.map (fun e => (e.target, e.targetPort))).Nodup := by decide

/-- Each complex operand reaches both of its intended DSP products. -/
theorem operand_routing :
    connected "reinterp_a_re" 1 "Convert2" 1 ∧
    connected "Convert2" 1 "DSP48E_2" 1 ∧
    connected "reinterp_a_re" 1 "Convert5" 1 ∧
    connected "Convert5" 1 "DSP48E_0" 1 ∧
    connected "reinterp_a_im" 1 "Convert" 1 ∧
    connected "Convert" 1 "DSP48E_3" 1 ∧
    connected "reinterp_a_im" 1 "Convert1" 1 ∧
    connected "Convert1" 1 "DSP48E_1" 1 ∧
    connected "reinterp_b_re" 1 "Convert4" 1 ∧
    connected "Convert4" 1 "DSP48E_2" 2 ∧
    connected "reinterp_b_re" 1 "Convert6" 1 ∧
    connected "Convert6" 1 "DSP48E_1" 2 ∧
    connected "reinterp_b_im" 1 "Convert3" 1 ∧
    connected "Convert3" 1 "DSP48E_3" 2 ∧
    connected "reinterp_b_im" 1 "Convert7" 1 ∧
    connected "Convert7" 1 "DSP48E_0" 2 := by
  unfold connected
  decide

/-- Separate real/imaginary PCOUT-to-PCIN cascades and external cast routes. -/
theorem cascade_output_routing :
    connected "DSP48E_0" 2 "DSP48E_1" 3 ∧
    connected "DSP48E_2" 2 "DSP48E_3" 3 ∧
    connected "DSP48E_1" 1 "reinterp_c_im" 1 ∧
    connected "reinterp_c_im" 1 "cast_c_im" 1 ∧
    connected "cast_c_im" 1 "c_im" 1 ∧
    connected "DSP48E_3" 1 "reinterp_c_re" 1 ∧
    connected "reinterp_c_re" 1 "cast_c_re" 1 ∧
    connected "cast_c_re" 1 "c_re" 1 := by
  unfold connected
  decide

theorem four_dsp_nodes :
    (nodes.filter (fun n => n.kind == .dsp48e)).map Node.name =
      ["DSP48E_0", "DSP48E_1", "DSP48E_2", "DSP48E_3"] := by decide

theorem two_unused_p_outputs_terminate :
    connected "DSP48E_0" 1 "Terminator1" 1 ∧
    connected "DSP48E_2" 1 "Terminator" 1 := by
  unfold connected
  decide

theorem mask_parameter_count : maskDefaults.length = 11 := rfl

theorem all_popup_modes_retained :
    quantizationChoices.length = 3 ∧ overflowChoices.length = 3 := by decide

theorem both_casts_written :
    initializerWrites.filter (fun item => item.2.contains "quantization" || item.2.contains "overflow") =
      [("cast_c_re", ["n_bits", "bin_pt", "quantization", "overflow", "latency"]),
       ("cast_c_im", ["n_bits", "bin_pt", "quantization", "overflow", "latency"])] := by decide

theorem configured_topology_preserved
    (updates : String → List (String × String) → List (String × String)) :
    (configuredNodes updates).map (fun n => (n.name, n.sid, n.kind, n.inputs, n.outputs)) =
      nodes.map (fun n => (n.name, n.sid, n.kind, n.inputs, n.outputs)) := by
  simp [configuredNodes, replaceParameters, List.map_map]

theorem conjugation_controls :
    aluModes false = [0, 0, 0, 3] ∧ aluModes true = [3, 0, 0, 0] ∧
    opModes = [5, 21, 5, 21] ∧ carryInputs = [0, 0, 0, 0] ∧
    carrySelectors = [0, 0, 0, 0] := by decide

theorem dsp_register_alignment :
    firstDSPPath.cycles = 3 ∧ secondDSPPath.cycles = 4 ∧
    cascadeCycles = secondDSPPath.cycles ∧ cascadeCycles = 4 := by decide

theorem latency_for_every_cast (castLatency : Nat) :
    totalCycles castLatency = 4 + castLatency := rfl

/-- The independent receiving-port schedule. Source port 2 is PCOUT. -/
def driverTable : List (String × List (String × Nat)) :=
  [("realign_a_re", [("a_re", 1)]), ("realign_a_im", [("a_im", 1)]),
   ("realign_b_re", [("b_re", 1)]), ("realign_b_im", [("b_im", 1)]),
   ("reinterp_a_re", [("realign_a_re", 1)]), ("reinterp_a_im", [("realign_a_im", 1)]),
   ("reinterp_b_re", [("realign_b_re", 1)]), ("reinterp_b_im", [("realign_b_im", 1)]),
   ("Convert", [("reinterp_a_im", 1)]), ("Convert1", [("reinterp_a_im", 1)]),
   ("Convert2", [("reinterp_a_re", 1)]), ("Convert3", [("reinterp_b_im", 1)]),
   ("Convert4", [("reinterp_b_re", 1)]), ("Convert5", [("reinterp_a_re", 1)]),
   ("Convert6", [("reinterp_b_re", 1)]), ("Convert7", [("reinterp_b_im", 1)]),
   ("DSP48E_0", [("Convert5", 1), ("Convert7", 1), ("opmode0", 1), ("alumode0", 1),
     ("carryin0", 1), ("carryinsel0", 1)]),
   ("DSP48E_1", [("Convert1", 1), ("Convert6", 1), ("DSP48E_0", 2), ("opmode1", 1),
     ("alumode1", 1), ("carryin1", 1), ("carryinsel1", 1)]),
   ("DSP48E_2", [("Convert2", 1), ("Convert4", 1), ("opmode2", 1), ("alumode2", 1),
     ("carryin2", 1), ("carryinsel2", 1)]),
   ("DSP48E_3", [("Convert", 1), ("Convert3", 1), ("DSP48E_2", 2), ("opmode3", 1),
     ("alumode3", 1), ("carryin3", 1), ("carryinsel3", 1)]),
   ("Terminator", [("DSP48E_2", 1)]), ("Terminator1", [("DSP48E_0", 1)]),
   ("reinterp_c_re", [("DSP48E_3", 1)]), ("reinterp_c_im", [("DSP48E_1", 1)]),
   ("cast_c_re", [("reinterp_c_re", 1)]), ("cast_c_im", [("reinterp_c_im", 1)]),
   ("c_re", [("cast_c_re", 1)]), ("c_im", [("cast_c_im", 1)])]

def requiredEdges : List Edge := driverTable.flatMap fun (target, drivers) =>
  drivers.zipIdx.map fun ((src, port), i) => ⟨src, port, target, i + 1⟩

theorem complete_routes :
    requiredEdges.length = 50 ∧ requiredEdges.Nodup ∧
    requiredEdges.all (fun e => wires.contains e) = true ∧
    wires.all (fun e => requiredEdges.contains e) = true := by
  constructor
  · rfl
  · exact ⟨by decide, by decide, by decide⟩

theorem primitive_identities :
    [Kind.inport, .outport, .convert, .reinterpret, .dsp48e, .constant, .terminator].map sourceBlock =
      ["simulink/Inport", "simulink/Outport", "xbsIndex_r4/Convert", "xbsIndex_r4/Reinterpret",
       "xbsIndex_r4/DSP48E", "xbsIndex_r4/Constant", "simulink/Terminator"] := rfl

theorem dsp_configuration (n : Nat) (i o : Bool) :
    dspParameters n i o =
[("use_a", "Direct from A Port"), ("use_b", "Direct from B Port"),
   ("reset_preg", "off"), ("pattern_from_creg", "off"),
   ("pattern", "'000000000000'"), ("mask_from_creg", "off"),
   ("pattern_mask", "'3FFFFFFFFFFF'"), ("sel_rounding_mask", "Select mask"),
   ("use_op", "off"), ("use_creg", "off"), ("rst_all", "off"), ("en_all", "off"),
   ("use_pcin", if i then "on" else "off"), ("use_carrycascin", "off"), ("use_multsignin", "off"),
   ("use_carryout", "off"), ("use_patterndetect", "off"),
   ("use_patternbdetect", "off"), ("use_overflow", "off"), ("use_underflow", "off"),
   ("use_acout", "off"), ("use_bcout", "off"), ("use_pcout", if o then "on" else "off"),
   ("use_multsignout", "off"), ("use_carrycascout", "off"),
   ("pipeline_a", toString n), ("pipeline_b", toString n),
   ("pipeline_acout", "1"), ("pipeline_bcout", "1"), ("pipeline_c", "on"),
   ("pipeline_p", "on"), ("pipeline_mult", "on"), ("pipeline_opmode", "on"),
   ("pipeline_alumode", "on"), ("pipeline_carryin", "on"),
   ("pipeline_carryinsel", "on"), ("rst_a", "off"), ("rst_b", "off"),
   ("rst_c", "off"), ("rst_mult", "off"), ("rst_p", "off"),
   ("rst_carry_in", "off"), ("rst_alumode", "off"), ("rst_ctrl", "off"),
   ("en_a1", "off"), ("en_a2", "off"), ("en_b1", "off"), ("en_b2", "off"),
   ("en_c", "off"), ("en_mult", "off"), ("en_p", "off"),
   ("en_carry_in", "off"), ("en_alumode", "off"), ("en_multcarryin", "off"),
   ("en_ctrl", "off"), ("use_synth_model", "off"),
   ("addsub_mode", "ONE48"), ("xl_useadderonly", "off")] := rfl

end Casper.CmultDsp48e.Structure
