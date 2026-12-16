import Std

namespace Casper.Blocks.Tt800Uprng

/-- Static source inventory. IDs are the numeric suffixes of pinned SLX SIDs.
The inner root has parent 0; other parent IDs name their enclosing subsystem.
No vendor execution or bitvector interpretation is asserted by these tables. -/
abbrev SourceNode := Nat × Nat × String × String × Nat × Nat
abbrev SourceWire := Nat × Nat × Nat × Nat × Nat
abbrev SourceParameter := Nat × String × String

def sourceCatalogEntry : String := "casper_library_sources/tt800_uprng"
def sourcePublicParameters : List String := ["seed"]
def sourceDefaultSeed : Nat := 0x12345678
def sourceSeedPolynomial : Nat := 0xC0000401
def sourceTwistConstant : Nat := 0x8EBFD028
def sourceTemperMaskB : Nat := 0x2B5B2500
def sourceTemperMaskC : Nat := 0xDB8B0000
def sourceStateDelayBeforeTap : Nat := 15
def sourceStateDelayAfterTap : Nat := 7
def sourceBootstrapLength : Nat := 25
def sourceExtensionLength : Nat := 24
def sourceTemperLatency : Nat := 4
def sourceSubtrees : List Nat := [0, 3, 18, 37, 42, 47, 53]

def sourceNodes0 : List SourceNode := [
  (0, 1, "seed", "Inport", 0, 1),
  (0, 2, "ld", "Inport", 0, 1),
  (0, 3, "tt800_engine", "SubSystem", 2, 1),
  (0, 37, "tt800_seed_gen", "SubSystem", 2, 2),
  (0, 60, "u", "Outport", 1, 0)]

def sourceParameters0 : List SourceParameter := [
  (2, "Port", "2")]

def sourceWires0 : List SourceWire := [
  (0, 2, 1, 37, 2),
  (0, 3, 1, 60, 1),
  (0, 1, 1, 37, 1),
  (0, 37, 2, 3, 2),
  (0, 37, 1, 3, 1)]

def sourceNodes3 : List SourceNode := [
  (3, 4, "seed", "Inport", 0, 1),
  (3, 5, "seed_en", "Inport", 0, 1),
  (3, 6, "Constant3", "xbsIndex_r4/Constant", 0, 1),
  (3, 7, "Gateway Out1", "xbsIndex_r4/Gateway Out", 1, 1),
  (3, 8, "Gateway Out2", "xbsIndex_r4/Gateway Out", 1, 1),
  (3, 9, "Gateway Out3", "xbsIndex_r4/Gateway Out", 1, 1),
  (3, 10, "Gateway Out4", "xbsIndex_r4/Gateway Out", 1, 1),
  (3, 11, "Logical", "xbsIndex_r4/Logical", 3, 1),
  (3, 12, "Mux", "xbsIndex_r4/Mux", 3, 1),
  (3, 13, "Mux1", "xbsIndex_r4/Mux", 3, 1),
  (3, 14, "Scope", "Scope", 4, 0),
  (3, 15, "a", "xbsIndex_r4/Constant", 0, 1),
  (3, 16, "delay", "xbsIndex_r4/Delay", 1, 1),
  (3, 17, "lsb", "xbsIndex_r4/Slice", 1, 1),
  (3, 18, "output", "SubSystem", 1, 1),
  (3, 31, "rshift_1", "xbsIndex_r4/Shift", 1, 1),
  (3, 32, "x_l", "xbsIndex_r4/Delay", 1, 1),
  (3, 33, "x_l_m", "xbsIndex_r4/Delay", 1, 1),
  (3, 34, "u", "Outport", 1, 0)]

def sourceParameters3 : List SourceParameter := [
  (5, "Port", "2"),
  (6, "const", "0"),
  (6, "gui_display_data_type", "Fixed-point"),
  (6, "arith_type", "Unsigned"),
  (6, "n_bits", "32"),
  (6, "bin_pt", "0"),
  (6, "explicit_period", "off"),
  (6, "period", "1"),
  (7, "inherit_from_input", "off"),
  (7, "hdl_port", "off"),
  (7, "rows", "1"),
  (7, "columns", "1"),
  (7, "UseAsDAC", "off"),
  (7, "DACChannel", "'1'"),
  (7, "interface", "None"),
  (8, "inherit_from_input", "off"),
  (8, "hdl_port", "off"),
  (8, "rows", "1"),
  (8, "columns", "1"),
  (8, "UseAsDAC", "off"),
  (8, "DACChannel", "'1'"),
  (8, "interface", "None"),
  (9, "inherit_from_input", "off"),
  (9, "hdl_port", "off"),
  (9, "rows", "1"),
  (9, "columns", "1"),
  (9, "UseAsDAC", "off"),
  (9, "DACChannel", "'1'"),
  (9, "interface", "None"),
  (10, "inherit_from_input", "off"),
  (10, "hdl_port", "off"),
  (10, "rows", "1"),
  (10, "columns", "1"),
  (10, "UseAsDAC", "off"),
  (10, "DACChannel", "'1'"),
  (10, "interface", "None"),
  (11, "logical_function", "XOR"),
  (11, "inputs", "3"),
  (11, "en", "off"),
  (11, "latency", "1"),
  (11, "precision", "Full"),
  (11, "arith_type", "Unsigned"),
  (11, "n_bits", "8"),
  (11, "bin_pt", "2"),
  (11, "align_bp", "off"),
  (12, "inputs", "2"),
  (12, "en", "off"),
  (12, "latency", "1"),
  (12, "precision", "Full"),
  (12, "arith_type", "Signed  (2's comp)"),
  (12, "n_bits", "8"),
  (12, "bin_pt", "2"),
  (12, "quantization", "Truncate"),
  (12, "overflow", "Wrap"),
  (13, "inputs", "2"),
  (13, "en", "off"),
  (13, "latency", "1"),
  (13, "precision", "Full"),
  (13, "arith_type", "Signed  (2's comp)"),
  (13, "n_bits", "8"),
  (13, "bin_pt", "2"),
  (13, "quantization", "Truncate"),
  (13, "overflow", "Wrap"),
  (15, "const", "hex2dec('8EBFD028')"),
  (15, "gui_display_data_type", "Fixed-point"),
  (15, "arith_type", "Unsigned"),
  (15, "n_bits", "32"),
  (15, "bin_pt", "0"),
  (15, "explicit_period", "off"),
  (15, "period", "1"),
  (16, "rst", "off"),
  (16, "en", "off"),
  (16, "latency", "1"),
  (16, "reg_retiming", "off"),
  (17, "nbits", "1"),
  (17, "boolean_output", "off"),
  (17, "mode", "Lower Bit Location + Width"),
  (17, "bit1", "0"),
  (17, "base1", "MSB of Input"),
  (17, "bit0", "0"),
  (17, "base0", "LSB of Input"),
  (31, "shift_dir", "Right"),
  (31, "shift_bits", "1"),
  (31, "en", "off"),
  (31, "latency", "1"),
  (31, "precision", "User Defined"),
  (31, "arith_type", "Unsigned"),
  (31, "n_bits", "32"),
  (31, "bin_pt", "0"),
  (31, "quantization", "Truncate"),
  (31, "overflow", "Wrap"),
  (32, "rst", "off"),
  (32, "en", "off"),
  (32, "latency", "7"),
  (32, "reg_retiming", "off"),
  (33, "rst", "off"),
  (33, "en", "off"),
  (33, "latency", "25-7-3"),
  (33, "reg_retiming", "off")]

def sourceWires3 : List SourceWire := [
  (3, 33, 1, 32, 1),
  (3, 33, 1, 16, 1),
  (3, 32, 1, 17, 1),
  (3, 32, 1, 31, 1),
  (3, 32, 1, 18, 1),
  (3, 17, 1, 12, 1),
  (3, 6, 1, 12, 2),
  (3, 15, 1, 12, 3),
  (3, 31, 1, 11, 2),
  (3, 12, 1, 11, 3),
  (3, 11, 1, 9, 1),
  (3, 11, 1, 13, 2),
  (3, 13, 1, 33, 1),
  (3, 13, 1, 8, 1),
  (3, 5, 1, 7, 1),
  (3, 5, 1, 13, 1),
  (3, 4, 1, 10, 1),
  (3, 4, 1, 13, 3),
  (3, 7, 1, 14, 1),
  (3, 10, 1, 14, 2),
  (3, 8, 1, 14, 3),
  (3, 9, 1, 14, 4),
  (3, 18, 1, 34, 1),
  (3, 16, 1, 11, 1)]

def sourceNodes18 : List SourceNode := [
  (18, 19, "in", "Inport", 0, 1),
  (18, 20, "Logical1", "xbsIndex_r4/Logical", 2, 1),
  (18, 21, "Logical2", "xbsIndex_r4/Logical", 2, 1),
  (18, 22, "Logical3", "xbsIndex_r4/Logical", 2, 1),
  (18, 23, "Logical4", "xbsIndex_r4/Logical", 2, 1),
  (18, 24, "b", "xbsIndex_r4/Constant", 0, 1),
  (18, 25, "c", "xbsIndex_r4/Constant", 0, 1),
  (18, 26, "delay", "xbsIndex_r4/Delay", 1, 1),
  (18, 27, "delay1", "xbsIndex_r4/Delay", 1, 1),
  (18, 28, "lshift_s", "xbsIndex_r4/Shift", 1, 1),
  (18, 29, "lshift_t", "xbsIndex_r4/Shift", 1, 1),
  (18, 30, "out", "Outport", 1, 0)]

def sourceParameters18 : List SourceParameter := [
  (20, "logical_function", "XOR"),
  (20, "inputs", "2"),
  (20, "en", "off"),
  (20, "latency", "1"),
  (20, "precision", "Full"),
  (20, "arith_type", "Unsigned"),
  (20, "n_bits", "8"),
  (20, "bin_pt", "2"),
  (20, "align_bp", "off"),
  (21, "logical_function", "XOR"),
  (21, "inputs", "2"),
  (21, "en", "off"),
  (21, "latency", "1"),
  (21, "precision", "Full"),
  (21, "arith_type", "Unsigned"),
  (21, "n_bits", "8"),
  (21, "bin_pt", "2"),
  (21, "align_bp", "off"),
  (22, "logical_function", "AND"),
  (22, "inputs", "2"),
  (22, "en", "off"),
  (22, "latency", "1"),
  (22, "precision", "Full"),
  (22, "arith_type", "Unsigned"),
  (22, "n_bits", "8"),
  (22, "bin_pt", "2"),
  (22, "align_bp", "off"),
  (23, "logical_function", "AND"),
  (23, "inputs", "2"),
  (23, "en", "off"),
  (23, "latency", "1"),
  (23, "precision", "Full"),
  (23, "arith_type", "Unsigned"),
  (23, "n_bits", "8"),
  (23, "bin_pt", "2"),
  (23, "align_bp", "off"),
  (24, "const", "hex2dec('2B5B2500')"),
  (24, "gui_display_data_type", "Fixed-point"),
  (24, "arith_type", "Unsigned"),
  (24, "n_bits", "32"),
  (24, "bin_pt", "0"),
  (24, "explicit_period", "off"),
  (24, "period", "1"),
  (25, "const", "hex2dec('DB8B0000')"),
  (25, "gui_display_data_type", "Fixed-point"),
  (25, "arith_type", "Unsigned"),
  (25, "n_bits", "32"),
  (25, "bin_pt", "0"),
  (25, "explicit_period", "off"),
  (25, "period", "1"),
  (26, "rst", "off"),
  (26, "en", "off"),
  (26, "latency", "1"),
  (26, "reg_retiming", "off"),
  (27, "rst", "off"),
  (27, "en", "off"),
  (27, "latency", "1"),
  (27, "reg_retiming", "off"),
  (28, "shift_dir", "Left"),
  (28, "shift_bits", "7"),
  (28, "en", "off"),
  (28, "latency", "0"),
  (28, "precision", "User Defined"),
  (28, "arith_type", "Unsigned"),
  (28, "n_bits", "32"),
  (28, "bin_pt", "0"),
  (28, "quantization", "Truncate"),
  (28, "overflow", "Wrap"),
  (29, "shift_dir", "Left"),
  (29, "shift_bits", "15"),
  (29, "en", "off"),
  (29, "latency", "0"),
  (29, "precision", "User Defined"),
  (29, "arith_type", "Unsigned"),
  (29, "n_bits", "32"),
  (29, "bin_pt", "0"),
  (29, "quantization", "Truncate"),
  (29, "overflow", "Wrap")]

def sourceWires18 : List SourceWire := [
  (18, 26, 1, 20, 1),
  (18, 28, 1, 22, 1),
  (18, 24, 1, 22, 2),
  (18, 22, 1, 20, 2),
  (18, 20, 1, 27, 1),
  (18, 20, 1, 29, 1),
  (18, 29, 1, 23, 1),
  (18, 25, 1, 23, 2),
  (18, 27, 1, 21, 1),
  (18, 23, 1, 21, 2),
  (18, 19, 1, 26, 1),
  (18, 19, 1, 28, 1),
  (18, 21, 1, 30, 1)]

def sourceNodes37 : List SourceNode := [
  (37, 38, "seed_in", "Inport", 0, 1),
  (37, 39, "ld", "Inport", 0, 1),
  (37, 40, "Expression", "xbsIndex_r4/Expression", 3, 1),
  (37, 41, "LFSR", "xbsIndex_r4/LFSR", 2, 1),
  (37, 42, "bootstrap", "SubSystem", 0, 1),
  (37, 47, "p24_extender", "SubSystem", 1, 1),
  (37, 53, "r_edge_detect", "SubSystem", 1, 1),
  (37, 58, "seed_out", "Outport", 1, 0),
  (37, 59, "seed_en", "Outport", 1, 0)]

def sourceParameters37 : List SourceParameter := [
  (39, "Port", "2"),
  (40, "expression", "(bootstrap | ld | ld_ext)"),
  (40, "align_bp", "on"),
  (40, "en", "off"),
  (40, "latency", "1"),
  (40, "precision", "Full"),
  (40, "arith_type", "Unsigned"),
  (40, "n_bits", "8"),
  (40, "bin_pt", "2"),
  (41, "lfsr_type", "Fibonacci"),
  (41, "gate_type", "XOR"),
  (41, "n_bits", "32"),
  (41, "maxpolynomial", "off"),
  (41, "polynomial", "'C0000401'"),
  (41, "rst_value", "'12345678'"),
  (41, "rst", "off"),
  (41, "en", "off"),
  (41, "reloadable_seed", "on"),
  (41, "input_type", "on"),
  (41, "output_type", "on"),
  (41, "arith_type", "Unsigned"),
  (41, "bin_pt", "0"),
  (41, "explicit_period", "on"),
  (41, "period", "1"),
  (59, "Port", "2")]

def sourceWires37 : List SourceWire := [
  (37, 47, 1, 40, 3),
  (37, 42, 1, 40, 1),
  (37, 41, 1, 58, 1),
  (37, 38, 1, 41, 1),
  (37, 40, 1, 59, 1),
  (37, 39, 1, 40, 2),
  (37, 39, 1, 53, 1),
  (37, 39, 1, 41, 2),
  (37, 53, 1, 47, 1)]

def sourceNodes42 : List SourceNode := [
  (42, 43, "Constant3", "xbsIndex_r4/Constant", 0, 1),
  (42, 44, "Delay", "xbsIndex_r4/Delay", 1, 1),
  (42, 45, "Register", "xbsIndex_r4/Register", 3, 1),
  (42, 46, "out", "Outport", 1, 0)]

def sourceParameters42 : List SourceParameter := [
  (43, "const", "1"),
  (43, "gui_display_data_type", "Fixed-point"),
  (43, "arith_type", "Boolean"),
  (43, "n_bits", "1"),
  (43, "bin_pt", "0"),
  (43, "explicit_period", "on"),
  (43, "period", "1"),
  (44, "rst", "off"),
  (44, "en", "off"),
  (44, "latency", "25"),
  (44, "reg_retiming", "off"),
  (45, "init", "0"),
  (45, "rst", "on"),
  (45, "en", "on")]

def sourceWires42 : List SourceWire := [
  (42, 45, 1, 46, 1),
  (42, 43, 1, 45, 3),
  (42, 43, 1, 44, 1),
  (42, 43, 1, 45, 1),
  (42, 44, 1, 45, 2)]

def sourceNodes47 : List SourceNode := [
  (47, 48, "in", "Inport", 0, 1),
  (47, 49, "Constant3", "xbsIndex_r4/Constant", 0, 1),
  (47, 50, "Delay", "xbsIndex_r4/Delay", 1, 1),
  (47, 51, "Register", "xbsIndex_r4/Register", 3, 1),
  (47, 52, "out", "Outport", 1, 0)]

def sourceParameters47 : List SourceParameter := [
  (49, "const", "1"),
  (49, "gui_display_data_type", "Fixed-point"),
  (49, "arith_type", "Boolean"),
  (49, "n_bits", "1"),
  (49, "bin_pt", "0"),
  (49, "explicit_period", "on"),
  (49, "period", "1"),
  (50, "rst", "off"),
  (50, "en", "off"),
  (50, "latency", "24"),
  (50, "reg_retiming", "off"),
  (51, "init", "0"),
  (51, "rst", "on"),
  (51, "en", "on")]

def sourceWires47 : List SourceWire := [
  (47, 51, 1, 52, 1),
  (47, 49, 1, 51, 1),
  (47, 50, 1, 51, 2),
  (47, 48, 1, 51, 3),
  (47, 48, 1, 50, 1)]

def sourceNodes53 : List SourceNode := [
  (53, 54, "in", "Inport", 0, 1),
  (53, 55, "Delay", "xbsIndex_r4/Delay", 1, 1),
  (53, 56, "Expression", "xbsIndex_r4/Expression", 2, 1),
  (53, 57, "out", "Outport", 1, 0)]

def sourceParameters53 : List SourceParameter := [
  (55, "rst", "off"),
  (55, "en", "off"),
  (55, "latency", "1"),
  (55, "reg_retiming", "off"),
  (56, "expression", "curr & ~prev"),
  (56, "align_bp", "on"),
  (56, "en", "off"),
  (56, "latency", "0"),
  (56, "precision", "Full"),
  (56, "arith_type", "Unsigned"),
  (56, "n_bits", "16"),
  (56, "bin_pt", "0")]

def sourceWires53 : List SourceWire := [
  (53, 56, 1, 57, 1),
  (53, 55, 1, 56, 2),
  (53, 54, 1, 56, 1),
  (53, 54, 1, 55, 1)]

def sourceNodes : List SourceNode :=
  sourceNodes0 ++ sourceNodes3 ++ sourceNodes18 ++ sourceNodes37 ++ sourceNodes42 ++ sourceNodes47 ++ sourceNodes53

def sourceParameters : List SourceParameter :=
  sourceParameters0 ++ sourceParameters3 ++ sourceParameters18 ++ sourceParameters37 ++ sourceParameters42 ++ sourceParameters47 ++ sourceParameters53

def sourceWires : List SourceWire :=
  sourceWires0 ++ sourceWires3 ++ sourceWires18 ++ sourceWires37 ++ sourceWires42 ++ sourceWires47 ++ sourceWires53

/-- Every resolved configuration has the same public ports and fixed bit width. -/
def sourcePublicPorts : List (String × String × Nat × Nat) := [
  ("seed", "input", 1, 32), ("ld", "input", 2, 1), ("u", "output", 1, 32)]

/-- The source inventory has exactly one configurable mask field. -/
theorem source_configuration_inventory :
    sourcePublicParameters = ["seed"] ∧ sourceDefaultSeed = 305419896 ∧
    sourceSeedPolynomial = 3221226497 := by decide

/-- All nested source blocks and connections are inventoried, including observers. -/
theorem source_inventory_sizes :
    sourceNodes.length = 58 ∧ sourceWires.length = 65 ∧
    sourceSubtrees.length = 7 := by decide

/-- Each source edge has existing endpoints and valid numbered ports in its subsystem. -/
theorem source_wiring_closed :
    sourceWires.all (fun (parent, src, sp, dst, dp) =>
      sourceNodes.any (fun (p, id, _, _, _, outs) =>
        p == parent && id == src && sp != 0 && decide (sp ≤ outs)) &&
      sourceNodes.any (fun (p, id, _, _, ins, _) =>
        p == parent && id == dst && dp != 0 && decide (dp ≤ ins))) = true := by decide

/-- No destination port is driven twice in the pinned source graph. -/
theorem source_single_drivers :
    (sourceWires.map (fun (parent, _, _, dst, dp) => (parent, dst, dp))).Nodup := by
  decide

/-- Every declared input port has a driver; there are no missing child inputs. -/
theorem source_all_inputs_wired :
    sourceNodes.all (fun (parent, id, _, _, ins, _) =>
      (List.range ins).all (fun port =>
        sourceWires.any (fun (p, _, _, dst, dp) =>
          p == parent && dst == id && dp == port + 1))) = true := by decide

/-- The feedback loops reproduce the source's 25-word and 7-word tap geometry. -/
theorem source_feedback_timing :
    1 + sourceStateDelayBeforeTap + sourceStateDelayAfterTap + 1 + 1 = 25 ∧
    1 + sourceStateDelayBeforeTap + 1 + 1 = 18 ∧
    sourceStateDelayAfterTap = 7 := by decide

/-- The public output is 26 samples after the registered injection-mux output. -/
theorem source_output_timing :
    sourceStateDelayBeforeTap + sourceStateDelayAfterTap + sourceTemperLatency = 26 ∧
    1 + 1 + sourceStateDelayBeforeTap + sourceStateDelayAfterTap +
      sourceTemperLatency = 28 := by decide

/-- Exact source temper/twist constants, without adding any third tempering stage. -/
theorem source_word_constants :
    sourceTwistConstant = 2394935336 ∧
    sourceTemperMaskB = 727393536 ∧
    sourceTemperMaskC = 3683319808 := by decide

end Casper.Blocks.Tt800Uprng
