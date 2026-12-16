import CasperLean.Core.Ports
import CasperLean.Blocks.FirstTapArithmetic
import CasperLean.Blocks.FirstTapDelay
import CasperLean.Blocks.FirstTapSync

/-! Executable composition of the pinned complex first-tap graph.
The interpreter is `runCircuit`, not the repository's unrelated Netlist.run.
Its RAM, two multiplier pipelines and countdown have discharged child
semantics; `countdown_finite_counter` ties the countdown to the source's
`BitWidth`-bit modular counter. Origin fields are ghost evidence, not additional physical ports. -/
namespace Casper.FirstTap

/-- Node settings retain live expression strings, including inactive slice
and multiplier fields. The graph also carries the resolved bindings below. -/
structure Node where
  name : String
  source : String
  params : List (String × String)
  deriving DecidableEq, Repr

structure Network where
  nodes : List Node
  wires : List (String × Nat × String × Nat)
  deriving DecidableEq, Repr

def addressWidth (d : Nat) := max (Nat.log2 (d - 1) + 1) 2

theorem physical_address (d a : Nat) (ha : a < d) :
    d ≤ 2 ^ addressWidth d ∧ (BitVec.ofNat (addressWidth d) a).toNat = a := by
  have h : d - 1 < 2 ^ (Nat.log2 (d - 1) + 1) := Nat.lt_log2_self
  have hp : 2 ^ (Nat.log2 (d - 1) + 1) ≤ 2 ^ addressWidth d :=
    Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_max_left _ _)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega,rfl⟩

def bypassNetwork : Network :=
  ⟨[⟨"din","built-in/inport",[("Port","1"),("Position","[40 113 70 127]")]⟩,
    ⟨"dout","built-in/outport",[("Port","1"),("Position","[240 113 270 127]")]⟩],
    [("din",1,"dout",1)]⟩

theorem bypass_wiring : bypassNetwork =
  ⟨[⟨"din","built-in/inport",[("Port","1"),("Position","[40 113 70 127]")]⟩,
    ⟨"dout","built-in/outport",[("Port","1"),("Position","[240 113 270 127]")]⟩],
    [("din",1,"dout",1)]⟩ := rfl

def bramNetwork (d : Nat) : Network :=
  ⟨[
    ⟨"din","built-in/inport",[("Port","1"),("Position","[40 113 70 127]")]⟩,
    ⟨"constant","xbsIndex_r4/Constant",[
      ("gui_display_data_type","Boolean"),("arith_type","Boolean"),("n_bits","1"),
      ("bin_pt","0"),("const","1"),("explicit_period","on"),("period","1"),
      ("Position","[95 148 130 172]")]⟩,
    ⟨"counter","xbsIndex_r4/Counter",[
      ("cnt_type","Count Limited"),("operation","Up"),
      ("cnt_to","double(DelayLen) - double(bram_latency) - 1"),
      ("start_count","0"),("cnt_by_val","1"),("en","off"),("use_behavioral_HDL","on"),
      ("n_bits",toString (addressWidth d)),("bin_pt","0"),("use_rpm","off"),
      ("implementation","Fabric"),("Position","[95 64 130 96]"),("rst","off"),("load_pin","off")]⟩,
    ⟨"ram","xbsIndex_r4/Single Port RAM",[
      ("depth","2^" ++ toString (addressWidth d)),("initVector","0"),("distributed_mem","Block RAM"),
      ("write_mode","Read Before Write"),("en","off"),("optimize","Area"),
      ("latency","double(bram_latency)"),("Position","[150 62 215 178]")]⟩,
    ⟨"dout","built-in/outport",[("Port","1"),("Position","[240 113 270 127]")]⟩],
    [("counter",1,"ram",1),("din",1,"ram",2),("constant",1,"ram",3),("ram",1,"dout",1)]⟩

theorem bram_drawing (d : Nat) : bramNetwork d =
  ⟨[
    ⟨"din","built-in/inport",[("Port","1"),("Position","[40 113 70 127]")]⟩,
    ⟨"constant","xbsIndex_r4/Constant",[
      ("gui_display_data_type","Boolean"),("arith_type","Boolean"),("n_bits","1"),
      ("bin_pt","0"),("const","1"),("explicit_period","on"),("period","1"),
      ("Position","[95 148 130 172]")]⟩,
    ⟨"counter","xbsIndex_r4/Counter",[
      ("cnt_type","Count Limited"),("operation","Up"),
      ("cnt_to","double(DelayLen) - double(bram_latency) - 1"),
      ("start_count","0"),("cnt_by_val","1"),("en","off"),("use_behavioral_HDL","on"),
      ("n_bits",toString (max (Nat.log2 (d - 1) + 1) 2)),("bin_pt","0"),("use_rpm","off"),
      ("implementation","Fabric"),("Position","[95 64 130 96]"),("rst","off"),("load_pin","off")]⟩,
    ⟨"ram","xbsIndex_r4/Single Port RAM",[
      ("depth","2^" ++ toString (max (Nat.log2 (d - 1) + 1) 2)),("initVector","0"),("distributed_mem","Block RAM"),
      ("write_mode","Read Before Write"),("en","off"),("optimize","Area"),
      ("latency","double(bram_latency)"),("Position","[150 62 215 178]")]⟩,
    ⟨"dout","built-in/outport",[("Port","1"),("Position","[240 113 270 127]")]⟩],
    [("counter",1,"ram",1),("din",1,"ram",2),("constant",1,"ram",3),("ram",1,"dout",1)]⟩ := rfl

def topNodes (c : Config) : List Node :=
  [
    ⟨"din", "Inport", [("Port", "1")]⟩,
    ⟨"sync", "Inport", [("Port", "2")]⟩,
    ⟨"coeffs", "Inport", [("Port", "3")]⟩,
    ⟨"Mult", "xbsIndex_r4/Mult", [("precision", "Full"), ("arith_type", "Signed  (2's comp)"), ("n_bits", "8"),
      ("bin_pt", "2"), ("quantization", "Truncate"), ("overflow", "Wrap"),
      ("en", "off"), ("latency", "mult_latency"), ("use_behavioral_HDL", Mask.onOff c.raw.useHDL),
      ("opt", "Speed"), ("use_embedded", Mask.onOff c.raw.useEmbedded), ("optimum_pipeline", "off"),
      ("pipeline", "on"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
      ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("use_rpm", "on"), ("placement_style", "Rectangular shape")]⟩,
    ⟨"Mult1", "xbsIndex_r4/Mult", [("precision", "Full"), ("arith_type", "Signed  (2's comp)"), ("n_bits", "8"),
      ("bin_pt", "2"), ("quantization", "Truncate"), ("overflow", "Wrap"),
      ("en", "off"), ("latency", "mult_latency"), ("use_behavioral_HDL", Mask.onOff c.raw.useHDL),
      ("opt", "Speed"), ("use_embedded", Mask.onOff c.raw.useEmbedded), ("optimum_pipeline", "off"),
      ("pipeline", "on"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
      ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("use_rpm", "on"), ("placement_style", "Rectangular shape")]⟩,
    ⟨"Reinterpret", "xbsIndex_r4/Reinterpret", [("force_arith_type", "on"), ("arith_type", "Signed  (2's comp)"), ("force_bin_pt", "on"),
      ("bin_pt", "CoeffBitWidth - 1")]⟩,
    ⟨"Slice", "xbsIndex_r4/Slice", [("nbits", "CoeffBitWidth"), ("boolean_output", "off"), ("mode", "Lower Bit Location + Width"),
      ("bit1", "0"), ("base1", "MSB of Input"), ("bit0", "0"),
      ("base0", "LSB of Input"), ("dbl_ovrd", "off")]⟩,
    ⟨"Slice1", "xbsIndex_r4/Slice", [("nbits", "CoeffBitWidth * (TotalTaps - 1)"), ("boolean_output", "off"), ("mode", "Two Bit Locations"),
      ("bit1", "0"), ("base1", "MSB of Input"), ("bit0", "CoeffBitWidth"),
      ("base0", "LSB of Input"), ("dbl_ovrd", "off")]⟩,
    ⟨"c_to_ri", "casper_library_misc/c_to_ri", [("n_bits", "BitWidthIn"), ("bin_pt", "BitWidthIn-1")]⟩,
    ⟨"delay_bram", "casper_library_delays/delay_bram", [("DelayLen", "2^(PFBSize-n_inputs)"), ("bram_latency", "bram_latency"), ("use_dsp48", "off"),
      ("async", "off")]⟩,
    ⟨"ri_to_c", "SubSystem", []⟩,
    ⟨"sync_delay", "casper_library_delays/sync_delay", [("DelayLen", "2^(PFBSize-n_inputs)")]⟩,
    ⟨"dout", "Outport", [("Port", "1")]⟩,
    ⟨"sync_out", "Outport", [("Port", "2")]⟩,
    ⟨"coeff_out", "Outport", [("Port", "3")]⟩,
    ⟨"taps_out", "Outport", [("Port", "4")]⟩]

def splitterNetwork : Network :=
  ⟨[
    ⟨"c", "Inport", [("Port", "1")]⟩,
    ⟨"force_im", "xbsIndex_r4/Reinterpret", [("force_arith_type", "on"), ("arith_type", "Signed  (2's comp)"), ("force_bin_pt", "on"),
      ("bin_pt", "bin_pt")]⟩,
    ⟨"force_re", "xbsIndex_r4/Reinterpret", [("force_arith_type", "on"), ("arith_type", "Signed  (2's comp)"), ("force_bin_pt", "on"),
      ("bin_pt", "bin_pt")]⟩,
    ⟨"slice_im", "xbsIndex_r4/Slice", [("nbits", "n_bits"), ("boolean_output", "off"), ("mode", "Lower Bit Location + Width"),
      ("bit1", "0"), ("base1", "MSB of Input"), ("bit0", "0"),
      ("base0", "LSB of Input"), ("dbl_ovrd", "off")]⟩,
    ⟨"slice_re", "xbsIndex_r4/Slice", [("nbits", "n_bits"), ("boolean_output", "off"), ("mode", "Upper Bit Location + Width"),
      ("bit1", "0"), ("base1", "MSB of Input"), ("bit0", "0"),
      ("base0", "LSB of Input"), ("dbl_ovrd", "off")]⟩,
    ⟨"re", "Outport", [("Port", "1")]⟩,
    ⟨"im", "Outport", [("Port", "2")]⟩], [
    ("c", 1, "slice_im", 1),
    ("c", 1, "slice_re", 1),
    ("force_im", 1, "im", 1),
    ("force_re", 1, "re", 1),
    ("slice_im", 1, "force_im", 1),
    ("slice_re", 1, "force_re", 1)]⟩

def packerNetwork : Network :=
  ⟨[
    ⟨"re", "Inport", [("Port", "1")]⟩,
    ⟨"im", "Inport", [("Port", "2")]⟩,
    ⟨"Concat", "xbsIndex_r4/Concat", [("num_inputs", "2"), ("dbl_ovrd", "off")]⟩,
    ⟨"Reinterpret", "xbsIndex_r4/Reinterpret", [("force_arith_type", "on"), ("arith_type", "Unsigned"), ("force_bin_pt", "on"),
      ("bin_pt", "0")]⟩,
    ⟨"Reinterpret1", "xbsIndex_r4/Reinterpret", [("force_arith_type", "on"), ("arith_type", "Unsigned"), ("force_bin_pt", "on"),
      ("bin_pt", "0")]⟩,
    ⟨"c", "Outport", [("Port", "1")]⟩], [
    ("im", 1, "Reinterpret1", 1),
    ("Concat", 1, "c", 1),
    ("re", 1, "Reinterpret", 1),
    ("Reinterpret1", 1, "Concat", 2),
    ("Reinterpret", 1, "Concat", 1)]⟩

def countdownNetwork : Network :=
  ⟨[
    ⟨"In", "Inport", [("Port", "1")]⟩,
    ⟨"Constant", "xbsIndex_r4/Constant", [("const", "1"), ("gui_display_data_type", "Fixed-point"), ("arith_type", "Unsigned"),
      ("n_bits", "BitWidth"), ("bin_pt", "0"), ("preci_type", "Single"),
      ("exp_width", "8"), ("frac_width", "24"), ("explicit_period", "on"),
      ("period", "1"), ("equ", "P=C"), ("opselect", "C"),
      ("inp2", "PCIN>>17"), ("opr", "+"), ("inp1", "P"),
      ("carry", "CIN"), ("dbl_ovrd", "off")]⟩,
    ⟨"Constant1", "xbsIndex_r4/Constant", [("const", "0"), ("gui_display_data_type", "Fixed-point"), ("arith_type", "Unsigned"),
      ("n_bits", "BitWidth"), ("bin_pt", "0"), ("preci_type", "Single"),
      ("exp_width", "8"), ("frac_width", "24"), ("explicit_period", "on"),
      ("period", "1"), ("equ", "P=C"), ("opselect", "C"),
      ("inp2", "PCIN>>17"), ("opr", "+"), ("inp1", "P"),
      ("carry", "CIN"), ("dbl_ovrd", "off")]⟩,
    ⟨"Constant2", "xbsIndex_r4/Constant", [("const", "DelayLen"), ("gui_display_data_type", "Fixed-point"), ("arith_type", "Unsigned"),
      ("n_bits", "BitWidth"), ("bin_pt", "0"), ("preci_type", "Single"),
      ("exp_width", "8"), ("frac_width", "24"), ("explicit_period", "on"),
      ("period", "1"), ("equ", "P=C"), ("opselect", "C"),
      ("inp2", "PCIN>>17"), ("opr", "+"), ("inp1", "P"),
      ("carry", "CIN"), ("dbl_ovrd", "off")]⟩,
    ⟨"Constant3", "xbsIndex_r4/Constant", [("const", "UseCounter"), ("gui_display_data_type", "Fixed-point"), ("arith_type", "Unsigned"),
      ("n_bits", "1"), ("bin_pt", "0"), ("preci_type", "Single"),
      ("exp_width", "8"), ("frac_width", "24"), ("explicit_period", "on"),
      ("period", "1"), ("equ", "P=C"), ("opselect", "C"),
      ("inp2", "PCIN>>17"), ("opr", "+"), ("inp1", "P"),
      ("carry", "CIN"), ("dbl_ovrd", "off")]⟩,
    ⟨"Counter", "xbsIndex_r4/Counter", [("cnt_type", "Free Running"), ("cnt_to", "Inf"), ("operation", "Down"),
      ("start_count", "0"), ("cnt_by_val", "1"), ("arith_type", "Unsigned"),
      ("n_bits", "BitWidth"), ("bin_pt", "0"), ("load_pin", "on"),
      ("rst", "off"), ("en", "on"), ("explicit_period", "on"),
      ("period", "1"), ("use_behavioral_HDL", "off"), ("implementation", "Fabric"),
      ("use_rpm", "on"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
      ("xl_area", "[0, 0, 0, 0, 0, 0, 0]")]⟩,
    ⟨"Logical", "xbsIndex_r4/Logical", [("logical_function", "OR"), ("inputs", "2"), ("en", "off"),
      ("latency", "0"), ("precision", "Full"), ("arith_type", "Unsigned"),
      ("n_bits", "8"), ("bin_pt", "2"), ("align_bp", "on"),
      ("dbl_ovrd", "off"), ("xl_use_area", "off"), ("xl_area", "[0, 0, 0, 0, 0, 0, 0]")]⟩,
    ⟨"Mux", "xbsIndex_r4/Mux", [("inputs", "2"), ("en", "off"), ("latency", "0"),
      ("precision", "Full"), ("arith_type", "Signed  (2's comp)"), ("n_bits", "8"),
      ("bin_pt", "2"), ("quantization", "Truncate"), ("overflow", "Wrap"),
      ("dbl_ovrd", "off"), ("xl_use_area", "off"), ("xl_area", "[0, 0, 0, 0, 0, 0, 0]")]⟩,
    ⟨"Relational", "xbsIndex_r4/Relational", [("mode", "a=b"), ("op_type", "Bool"), ("en", "off"),
      ("latency", "0"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
      ("xl_area", "[0, 0, 0, 0, 0, 0, 0]")]⟩,
    ⟨"Relational1", "xbsIndex_r4/Relational", [("mode", "a!=b"), ("op_type", "Bool"), ("en", "off"),
      ("latency", "0"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
      ("xl_area", "[0, 0, 0, 0, 0, 0, 0]")]⟩,
    ⟨"warn period Logical0", "xbsReplacements_r4/Warning", [("period", "1")]⟩,
    ⟨"warn period Relational10", "xbsReplacements_r4/Warning", [("period", "1")]⟩,
    ⟨"Out", "Outport", [("Port", "1")]⟩], [
    ("Counter", 1, "Relational1", 1),
    ("Counter", 1, "Relational", 2),
    ("Constant1", 1, "Relational1", 2),
    ("Constant", 1, "Relational", 1),
    ("Constant2", 1, "Counter", 2),
    ("In", 1, "Counter", 1),
    ("In", 1, "Logical", 1),
    ("In", 1, "Mux", 2),
    ("Logical", 1, "Counter", 3),
    ("Relational1", 1, "Logical", 2),
    ("Relational", 1, "Mux", 3),
    ("Constant3", 1, "Mux", 1),
    ("Mux", 1, "Out", 1)]⟩

structure Graph where
  top : List Node
  splitter : Network
  packer : Network
  countdown : Network
  ram : Network
  inputs : List String
  outputs : List String
  wires : List (String × Nat × String × Nat)
  delay : Nat
  ramLatency : Nat
  ramRingLength : Nat
  counterTerminal : Nat
  multiplierLatency : Nat
  useHDL : Bool
  useEmbedded : Bool
  dataBits : Nat
  coefficientBits : Nat
  deriving DecidableEq, Repr

def generatedGraph (c : Config) : Graph where
  top := topNodes c
  splitter := splitterNetwork
  packer := packerNetwork
  countdown := countdownNetwork
  ram := bramNetwork c.D
  inputs := ["din", "sync", "coeffs"]
  outputs := ["dout", "sync_out", "coeff_out", "taps_out"]
  wires := [
    ("din", 1, "delay_bram", 1), ("din", 1, "c_to_ri", 1),
    ("sync", 1, "sync_delay", 1), ("coeffs", 1, "Slice", 1),
    ("coeffs", 1, "Slice1", 1), ("Slice", 1, "Reinterpret", 1),
    ("Reinterpret", 1, "Mult", 2), ("Reinterpret", 1, "Mult1", 2),
    ("c_to_ri", 1, "Mult1", 1), ("c_to_ri", 2, "Mult", 1),
    ("Mult1", 1, "ri_to_c", 1), ("Mult", 1, "ri_to_c", 2),
    ("delay_bram", 1, "dout", 1), ("sync_delay", 1, "sync_out", 1),
    ("Slice1", 1, "coeff_out", 1), ("ri_to_c", 1, "taps_out", 1)]
  delay := c.D
  ramLatency := c.L
  ramRingLength := c.D - c.L
  counterTerminal := c.D - c.L - 1
  multiplierLatency := c.M
  useHDL := c.raw.useHDL
  useEmbedded := c.raw.useEmbedded
  dataBits := c.B
  coefficientBits := c.C

theorem top_inventory (c : Config) : (generatedGraph c).top =
  [
    ⟨"din", "Inport", [("Port", "1")]⟩,
    ⟨"sync", "Inport", [("Port", "2")]⟩,
    ⟨"coeffs", "Inport", [("Port", "3")]⟩,
    ⟨"Mult", "xbsIndex_r4/Mult", [("precision", "Full"), ("arith_type", "Signed  (2's comp)"), ("n_bits", "8"),
      ("bin_pt", "2"), ("quantization", "Truncate"), ("overflow", "Wrap"),
      ("en", "off"), ("latency", "mult_latency"), ("use_behavioral_HDL", if c.raw.useHDL then "on" else "off"),
      ("opt", "Speed"), ("use_embedded", if c.raw.useEmbedded then "on" else "off"), ("optimum_pipeline", "off"),
      ("pipeline", "on"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
      ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("use_rpm", "on"), ("placement_style", "Rectangular shape")]⟩,
    ⟨"Mult1", "xbsIndex_r4/Mult", [("precision", "Full"), ("arith_type", "Signed  (2's comp)"), ("n_bits", "8"),
      ("bin_pt", "2"), ("quantization", "Truncate"), ("overflow", "Wrap"),
      ("en", "off"), ("latency", "mult_latency"), ("use_behavioral_HDL", if c.raw.useHDL then "on" else "off"),
      ("opt", "Speed"), ("use_embedded", if c.raw.useEmbedded then "on" else "off"), ("optimum_pipeline", "off"),
      ("pipeline", "on"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
      ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("use_rpm", "on"), ("placement_style", "Rectangular shape")]⟩,
    ⟨"Reinterpret", "xbsIndex_r4/Reinterpret", [("force_arith_type", "on"), ("arith_type", "Signed  (2's comp)"), ("force_bin_pt", "on"),
      ("bin_pt", "CoeffBitWidth - 1")]⟩,
    ⟨"Slice", "xbsIndex_r4/Slice", [("nbits", "CoeffBitWidth"), ("boolean_output", "off"), ("mode", "Lower Bit Location + Width"),
      ("bit1", "0"), ("base1", "MSB of Input"), ("bit0", "0"),
      ("base0", "LSB of Input"), ("dbl_ovrd", "off")]⟩,
    ⟨"Slice1", "xbsIndex_r4/Slice", [("nbits", "CoeffBitWidth * (TotalTaps - 1)"), ("boolean_output", "off"), ("mode", "Two Bit Locations"),
      ("bit1", "0"), ("base1", "MSB of Input"), ("bit0", "CoeffBitWidth"),
      ("base0", "LSB of Input"), ("dbl_ovrd", "off")]⟩,
    ⟨"c_to_ri", "casper_library_misc/c_to_ri", [("n_bits", "BitWidthIn"), ("bin_pt", "BitWidthIn-1")]⟩,
    ⟨"delay_bram", "casper_library_delays/delay_bram", [("DelayLen", "2^(PFBSize-n_inputs)"), ("bram_latency", "bram_latency"), ("use_dsp48", "off"),
      ("async", "off")]⟩,
    ⟨"ri_to_c", "SubSystem", []⟩,
    ⟨"sync_delay", "casper_library_delays/sync_delay", [("DelayLen", "2^(PFBSize-n_inputs)")]⟩,
    ⟨"dout", "Outport", [("Port", "1")]⟩,
    ⟨"sync_out", "Outport", [("Port", "2")]⟩,
    ⟨"coeff_out", "Outport", [("Port", "3")]⟩,
    ⟨"taps_out", "Outport", [("Port", "4")]⟩] := rfl

theorem splitter_inventory (c : Config) : (generatedGraph c).splitter =
  ⟨[
    ⟨"c", "Inport", [("Port", "1")]⟩,
    ⟨"force_im", "xbsIndex_r4/Reinterpret", [("force_arith_type", "on"), ("arith_type", "Signed  (2's comp)"), ("force_bin_pt", "on"),
      ("bin_pt", "bin_pt")]⟩,
    ⟨"force_re", "xbsIndex_r4/Reinterpret", [("force_arith_type", "on"), ("arith_type", "Signed  (2's comp)"), ("force_bin_pt", "on"),
      ("bin_pt", "bin_pt")]⟩,
    ⟨"slice_im", "xbsIndex_r4/Slice", [("nbits", "n_bits"), ("boolean_output", "off"), ("mode", "Lower Bit Location + Width"),
      ("bit1", "0"), ("base1", "MSB of Input"), ("bit0", "0"),
      ("base0", "LSB of Input"), ("dbl_ovrd", "off")]⟩,
    ⟨"slice_re", "xbsIndex_r4/Slice", [("nbits", "n_bits"), ("boolean_output", "off"), ("mode", "Upper Bit Location + Width"),
      ("bit1", "0"), ("base1", "MSB of Input"), ("bit0", "0"),
      ("base0", "LSB of Input"), ("dbl_ovrd", "off")]⟩,
    ⟨"re", "Outport", [("Port", "1")]⟩,
    ⟨"im", "Outport", [("Port", "2")]⟩], [
    ("c", 1, "slice_im", 1),
    ("c", 1, "slice_re", 1),
    ("force_im", 1, "im", 1),
    ("force_re", 1, "re", 1),
    ("slice_im", 1, "force_im", 1),
    ("slice_re", 1, "force_re", 1)]⟩ := rfl

theorem packer_inventory (c : Config) : (generatedGraph c).packer =
  ⟨[
    ⟨"re", "Inport", [("Port", "1")]⟩,
    ⟨"im", "Inport", [("Port", "2")]⟩,
    ⟨"Concat", "xbsIndex_r4/Concat", [("num_inputs", "2"), ("dbl_ovrd", "off")]⟩,
    ⟨"Reinterpret", "xbsIndex_r4/Reinterpret", [("force_arith_type", "on"), ("arith_type", "Unsigned"), ("force_bin_pt", "on"),
      ("bin_pt", "0")]⟩,
    ⟨"Reinterpret1", "xbsIndex_r4/Reinterpret", [("force_arith_type", "on"), ("arith_type", "Unsigned"), ("force_bin_pt", "on"),
      ("bin_pt", "0")]⟩,
    ⟨"c", "Outport", [("Port", "1")]⟩], [
    ("im", 1, "Reinterpret1", 1),
    ("Concat", 1, "c", 1),
    ("re", 1, "Reinterpret", 1),
    ("Reinterpret1", 1, "Concat", 2),
    ("Reinterpret", 1, "Concat", 1)]⟩ := rfl

theorem countdown_inventory (c : Config) : (generatedGraph c).countdown =
  ⟨[
    ⟨"In", "Inport", [("Port", "1")]⟩,
    ⟨"Constant", "xbsIndex_r4/Constant", [("const", "1"), ("gui_display_data_type", "Fixed-point"), ("arith_type", "Unsigned"),
      ("n_bits", "BitWidth"), ("bin_pt", "0"), ("preci_type", "Single"),
      ("exp_width", "8"), ("frac_width", "24"), ("explicit_period", "on"),
      ("period", "1"), ("equ", "P=C"), ("opselect", "C"),
      ("inp2", "PCIN>>17"), ("opr", "+"), ("inp1", "P"),
      ("carry", "CIN"), ("dbl_ovrd", "off")]⟩,
    ⟨"Constant1", "xbsIndex_r4/Constant", [("const", "0"), ("gui_display_data_type", "Fixed-point"), ("arith_type", "Unsigned"),
      ("n_bits", "BitWidth"), ("bin_pt", "0"), ("preci_type", "Single"),
      ("exp_width", "8"), ("frac_width", "24"), ("explicit_period", "on"),
      ("period", "1"), ("equ", "P=C"), ("opselect", "C"),
      ("inp2", "PCIN>>17"), ("opr", "+"), ("inp1", "P"),
      ("carry", "CIN"), ("dbl_ovrd", "off")]⟩,
    ⟨"Constant2", "xbsIndex_r4/Constant", [("const", "DelayLen"), ("gui_display_data_type", "Fixed-point"), ("arith_type", "Unsigned"),
      ("n_bits", "BitWidth"), ("bin_pt", "0"), ("preci_type", "Single"),
      ("exp_width", "8"), ("frac_width", "24"), ("explicit_period", "on"),
      ("period", "1"), ("equ", "P=C"), ("opselect", "C"),
      ("inp2", "PCIN>>17"), ("opr", "+"), ("inp1", "P"),
      ("carry", "CIN"), ("dbl_ovrd", "off")]⟩,
    ⟨"Constant3", "xbsIndex_r4/Constant", [("const", "UseCounter"), ("gui_display_data_type", "Fixed-point"), ("arith_type", "Unsigned"),
      ("n_bits", "1"), ("bin_pt", "0"), ("preci_type", "Single"),
      ("exp_width", "8"), ("frac_width", "24"), ("explicit_period", "on"),
      ("period", "1"), ("equ", "P=C"), ("opselect", "C"),
      ("inp2", "PCIN>>17"), ("opr", "+"), ("inp1", "P"),
      ("carry", "CIN"), ("dbl_ovrd", "off")]⟩,
    ⟨"Counter", "xbsIndex_r4/Counter", [("cnt_type", "Free Running"), ("cnt_to", "Inf"), ("operation", "Down"),
      ("start_count", "0"), ("cnt_by_val", "1"), ("arith_type", "Unsigned"),
      ("n_bits", "BitWidth"), ("bin_pt", "0"), ("load_pin", "on"),
      ("rst", "off"), ("en", "on"), ("explicit_period", "on"),
      ("period", "1"), ("use_behavioral_HDL", "off"), ("implementation", "Fabric"),
      ("use_rpm", "on"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
      ("xl_area", "[0, 0, 0, 0, 0, 0, 0]")]⟩,
    ⟨"Logical", "xbsIndex_r4/Logical", [("logical_function", "OR"), ("inputs", "2"), ("en", "off"),
      ("latency", "0"), ("precision", "Full"), ("arith_type", "Unsigned"),
      ("n_bits", "8"), ("bin_pt", "2"), ("align_bp", "on"),
      ("dbl_ovrd", "off"), ("xl_use_area", "off"), ("xl_area", "[0, 0, 0, 0, 0, 0, 0]")]⟩,
    ⟨"Mux", "xbsIndex_r4/Mux", [("inputs", "2"), ("en", "off"), ("latency", "0"),
      ("precision", "Full"), ("arith_type", "Signed  (2's comp)"), ("n_bits", "8"),
      ("bin_pt", "2"), ("quantization", "Truncate"), ("overflow", "Wrap"),
      ("dbl_ovrd", "off"), ("xl_use_area", "off"), ("xl_area", "[0, 0, 0, 0, 0, 0, 0]")]⟩,
    ⟨"Relational", "xbsIndex_r4/Relational", [("mode", "a=b"), ("op_type", "Bool"), ("en", "off"),
      ("latency", "0"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
      ("xl_area", "[0, 0, 0, 0, 0, 0, 0]")]⟩,
    ⟨"Relational1", "xbsIndex_r4/Relational", [("mode", "a!=b"), ("op_type", "Bool"), ("en", "off"),
      ("latency", "0"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
      ("xl_area", "[0, 0, 0, 0, 0, 0, 0]")]⟩,
    ⟨"warn period Logical0", "xbsReplacements_r4/Warning", [("period", "1")]⟩,
    ⟨"warn period Relational10", "xbsReplacements_r4/Warning", [("period", "1")]⟩,
    ⟨"Out", "Outport", [("Port", "1")]⟩], [
    ("Counter", 1, "Relational1", 1),
    ("Counter", 1, "Relational", 2),
    ("Constant1", 1, "Relational1", 2),
    ("Constant", 1, "Relational", 1),
    ("Constant2", 1, "Counter", 2),
    ("In", 1, "Counter", 1),
    ("In", 1, "Logical", 1),
    ("In", 1, "Mux", 2),
    ("Logical", 1, "Counter", 3),
    ("Relational1", 1, "Logical", 2),
    ("Relational", 1, "Mux", 3),
    ("Constant3", 1, "Mux", 1),
    ("Mux", 1, "Out", 1)]⟩ := rfl

theorem resolved_bindings (c : Config) :
    (generatedGraph c).ram = bramNetwork c.D ∧
    (generatedGraph c).delay = c.D ∧ (generatedGraph c).ramLatency = c.L ∧
    (generatedGraph c).ramRingLength = c.D - c.L ∧
    (generatedGraph c).counterTerminal = c.D - c.L - 1 ∧
    (generatedGraph c).dataBits = c.B ∧ (generatedGraph c).coefficientBits = c.C :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem graph_interface (c : Config) :
    (generatedGraph c).inputs = ["din", "sync", "coeffs"] ∧
    (generatedGraph c).outputs = ["dout", "sync_out", "coeff_out", "taps_out"] ∧
    (generatedGraph c).wires.length = 16 := ⟨rfl, rfl, rfl⟩

theorem graph_wiring (c : Config) :
    (generatedGraph c).wires = [
    ("din", 1, "delay_bram", 1), ("din", 1, "c_to_ri", 1),
    ("sync", 1, "sync_delay", 1), ("coeffs", 1, "Slice", 1),
    ("coeffs", 1, "Slice1", 1), ("Slice", 1, "Reinterpret", 1),
    ("Reinterpret", 1, "Mult", 2), ("Reinterpret", 1, "Mult1", 2),
    ("c_to_ri", 1, "Mult1", 1), ("c_to_ri", 2, "Mult", 1),
    ("Mult1", 1, "ri_to_c", 1), ("Mult", 1, "ri_to_c", 2),
    ("delay_bram", 1, "dout", 1), ("sync_delay", 1, "sync_out", 1),
    ("Slice1", 1, "coeff_out", 1), ("ri_to_c", 1, "taps_out", 1)] := rfl

theorem graph_child_parameters (c : Config) :
    (generatedGraph c).ramRingLength + (generatedGraph c).ramLatency = c.D ∧
    1 < (generatedGraph c).ramRingLength ∧
    (generatedGraph c).counterTerminal + 1 = (generatedGraph c).ramRingLength ∧
    (generatedGraph c).multiplierLatency = c.M ∧
    (generatedGraph c).useHDL = c.raw.useHDL ∧
    (generatedGraph c).useEmbedded = c.raw.useEmbedded := by
  have h := c.delay_gt_latency
  simp only [generatedGraph]
  refine ⟨by omega, by omega, by omega, ?_⟩ <;> simp

def zeroWord (width : Nat) : Word width := ⟨0, false, 0⟩

structure State (c : Config) where
  data : BramDelay.State (c.D - c.L) c.L (Nat × Word c.N)
  real : CasperLean.LastTapReal.Pipeline.Registers c.M (Nat × BitVec (c.B + c.C))
  imag : CasperLean.LastTapReal.Pipeline.Registers c.M (Nat × BitVec (c.B + c.C))
  countdown : Nat

def initialState (c : Config) : State c :=
  ⟨BramDelay.initialState _ _, CasperLean.LastTapReal.Pipeline.initial,
   CasperLean.LastTapReal.Pipeline.initial, 0⟩

def transition (c : Config) (s : State c) (t : Nat) (i : Input c) : State c :=
  ⟨BramDelay.transition _ _ s.data (t, i.din),
   CasperLean.LastTapReal.Pipeline.shift s.real (t, realProduct c i),
   CasperLean.LastTapReal.Pipeline.shift s.imag (t, imagProduct c i),
   if i.sync then c.D else s.countdown - 1⟩

def stateAfter (c : Config) (input : Nat → Input c) (t : Nat) : State c :=
  ⟨BramDelay.stateAfter _ _ (fun n => (n, (input n).din)) t,
   CasperLean.LastTapReal.Pipeline.states c.M (fun n => (n, realProduct c (input n))) t,
   CasperLean.LastTapReal.Pipeline.states c.M (fun n => (n, imagProduct c (input n))) t,
   syncCounter c.D (fun n => (input n).sync) t⟩

theorem state_initial (c : Config) (input : Nat → Input c) :
    stateAfter c input 0 = initialState c := rfl

theorem state_transition (c : Config) (input : Nat → Input c) (t : Nat) :
    stateAfter c input (t + 1) = transition c (stateAfter c input t) t (input t) := by
  unfold stateAfter transition
  rw [BramDelay.stateAfter_succ]
  rfl

structure Output (c : Config) where
  dout : Word c.N
  syncOut : Bool
  coeffOut : Word (c.K - c.C)
  tapsOut : Word ((c.B + c.C) + (c.B + c.C))
  dataOrigin : Option Nat
  realOrigin : Option Nat
  imagOrigin : Option Nat
  coeffOrigin : Nat
  deriving DecidableEq, Repr

def observe (c : Config) (s : State c) (t : Nat) (i : Input c) : Output c :=
  let d := BramDelay.observe s.data (t, i.din)
  let r := CasperLean.LastTapReal.Pipeline.read s.real (t, realProduct c i)
  let im := CasperLean.LastTapReal.Pipeline.read s.imag (t, imagProduct c i)
  ⟨(d.map Prod.snd).getD (zeroWord c.N), decide (s.countdown = 1),
   ⟨coefficientTail c i.coeffs.bits, false, 0⟩,
   ⟨pack ((r.map Prod.snd).getD 0) ((im.map Prod.snd).getD 0), false, 0⟩,
   d.map Prod.fst, r.map Prod.fst, im.map Prod.fst, t⟩

def runCircuit (c : Config) (input : Nat → Input c) (t : Nat) : Output c :=
  observe c (stateAfter c input t) t (input t)

def dataEvent (c : Config) (input : Nat → Input c) (t : Nat) :
    Option (Nat × Word c.N) :=
  BramDelay.run (c.D - c.L) c.L (fun n => (n, (input n).din)) t

theorem data_event_closed (c : Config) (input : Nat → Input c) (t : Nat) :
    dataEvent c input t =
      if c.D ≤ t then some (t - c.D, (input (t - c.D)).din) else none :=
  BramDelay.configured_closed c.D c.L c.delay_gt_latency _ t

theorem data_output_closed (c : Config) (input : Nat → Input c) (t : Nat) :
    (runCircuit c input t).dout =
      if c.D ≤ t then (input (t - c.D)).din else zeroWord c.N := by
  change ((dataEvent c input t).map Prod.snd).getD _ = _
  rw [data_event_closed]
  split <;> rfl

theorem data_origin_closed (c : Config) (input : Nat → Input c) (t : Nat) :
    (runCircuit c input t).dataOrigin =
      if c.D ≤ t then some (t - c.D) else none := by
  change (dataEvent c input t).map Prod.fst = _
  rw [data_event_closed]
  split <;> rfl

theorem product_output_closed (c : Config) (input : Nat → Input c) (t : Nat) :
    (runCircuit c input t).tapsOut =
      ⟨if c.M ≤ t then arithmeticSpec c (input (t - c.M)) else 0, false, 0⟩ := by
  unfold runCircuit observe stateAfter
  rw [CasperLean.LastTapReal.Pipeline.read_states, CasperLean.LastTapReal.Pipeline.read_states]
  by_cases h : c.M ≤ t
  · simp only [h, ↓reduceIte, Option.map_some, Option.getD_some]
    rw [show pack (realProduct c (input (t - c.M)))
        (imagProduct c (input (t - c.M))) = arithmeticSpec c (input (t - c.M)) from
      datapath_contract c (input (t - c.M))]
  · simp [h, pack]

theorem product_origin_closed (c : Config) (input : Nat → Input c) (t : Nat) :
    (runCircuit c input t).realOrigin = (if c.M ≤ t then some (t - c.M) else none) ∧
    (runCircuit c input t).imagOrigin = (if c.M ≤ t then some (t - c.M) else none) := by
  unfold runCircuit observe stateAfter
  rw [CasperLean.LastTapReal.Pipeline.read_states, CasperLean.LastTapReal.Pipeline.read_states]
  by_cases h : c.M ≤ t <;> simp [h]

theorem sync_output_closed (c : Config) (input : Nat → Input c) (t : Nat) :
    (runCircuit c input t).syncOut = syncOutput c.D (fun n => (input n).sync) t := by
  have h : c.D ≠ 0 := Nat.ne_of_gt c.D_pos
  simp only [runCircuit, observe, stateAfter, syncOutput, h, ↓reduceIte]
  exact decide_eq_decide.mpr Iff.rfl

/-- The live `sync_delay` mask width `BitWidth = max(2, ceil(log2(DelayLen+1)))`
at `DelayLen = D = 2^exponent`; `syncBitWidth_ceil_log2` identifies
`exponent+1` as that ceiling. -/
def syncBitWidth (c : Config) : Nat := max 2 (c.exponent + 1)

/-- `exponent+1` is the least `n` with `D+1 ≤ 2^n`, i.e. `ceil(log2(D+1))`. -/
theorem syncBitWidth_ceil_log2 (c : Config) :
    c.D + 1 ≤ 2 ^ (c.exponent + 1) ∧ ∀ n, n ≤ c.exponent → 2 ^ n < c.D + 1 := by
  refine ⟨?_, ?_⟩
  · have hpos := Nat.pow_pos (n := c.exponent) (Nat.zero_lt_two)
    simp only [Config.D, Nat.pow_succ]
    omega
  · intro n hn
    have := Nat.pow_le_pow_right (Nat.zero_lt_two) hn
    simp only [Config.D]
    omega

/-- Width is sufficient: the loaded delay fits the unsigned source counter. -/
theorem syncBitWidth_fits (c : Config) : c.D < 2 ^ syncBitWidth c := by
  have h1 := (syncBitWidth_ceil_log2 c).1
  have h2 : 2 ^ (c.exponent + 1) ≤ 2 ^ syncBitWidth c :=
    Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_max_right _ _)
  omega

/-- Finite counter refinement at the circuit level: the circuit's `countdown`
state equals the modular `BitWidth`-bit source counter for every history. -/
theorem countdown_finite_counter (c : Config) (input : Nat → Input c) (t : Nat) :
    (stateAfter c input t).countdown =
      syncWordCounter (2 ^ syncBitWidth c) c.D (fun n => (input n).sync) t :=
  (syncWordCounter_eq _ _ _ t (syncBitWidth_fits c)).symm

/-- Each circuit countdown transition is exactly one finite primitive step. -/
theorem countdown_transition_primitive (c : Config) (input : Nat → Input c) (t : Nat) :
    (transition c (stateAfter c input t) t (input t)).countdown =
      syncPrimitiveStep (2 ^ syncBitWidth c) c.D (stateAfter c input t).countdown
        (input t).sync := by
  have h := syncCounter_primitive_refinement (2 ^ syncBitWidth c) c.D
    (fun n => (input n).sync) t (syncBitWidth_fits c)
  rw [← state_transition]
  exact h.symm

theorem coefficient_output_closed (c : Config) (input : Nat → Input c) (t : Nat) :
    (runCircuit c input t).coeffOut =
      ⟨(input t).coeffs.bits.extractLsb' c.C (c.K - c.C), false, 0⟩ ∧
    (runCircuit c input t).coeffOrigin = t := ⟨rfl, rfl⟩

/-- Independent four-port contract, with explicit identity evidence. No circuit
state, interpreter, primitive pipeline, or executable multiplier is called here. -/
def PublicContract (c : Config) (input : Nat → Input c) (t : Nat) (o : Output c) : Prop :=
  o.dout = (if c.D ≤ t then (input (t - c.D)).din else zeroWord c.N) ∧
  (o.syncOut = true ↔ SyncPulse c.D (fun n => (input n).sync) t) ∧
  o.coeffOut = ⟨(input t).coeffs.bits.extractLsb' c.C (c.K - c.C), false, 0⟩ ∧
  o.tapsOut = ⟨if c.M ≤ t then arithmeticSpec c (input (t - c.M)) else 0, false, 0⟩ ∧
  o.dataOrigin = (if c.D ≤ t then some (t - c.D) else none) ∧
  o.realOrigin = (if c.M ≤ t then some (t - c.M) else none) ∧
  o.imagOrigin = (if c.M ≤ t then some (t - c.M) else none) ∧
  o.coeffOrigin = t

/-- Complete executable-to-independent-specification theorem for every supported
configuration and every clock of every arbitrary infinite input history. -/
theorem complete_contract (c : Config) (input : Nat → Input c) (t : Nat) :
    PublicContract c input t (runCircuit c input t) := by
  refine ⟨data_output_closed c input t, ?_, (coefficient_output_closed c input t).1,
    product_output_closed c input t, data_origin_closed c input t,
    (product_origin_closed c input t).1, (product_origin_closed c input t).2,
    (coefficient_output_closed c input t).2⟩
  rw [sync_output_closed]
  exact syncOutput_contract c.D (fun n => (input n).sync) t

def run (c : Config) (input : Nat → Input c) (clocks : Nat) : List (Output c) :=
  (List.range clocks).map (runCircuit c input)

theorem run_length (c : Config) (input : Nat → Input c) (clocks : Nat) :
    (run c input clocks).length = clocks := by simp [run]

theorem every_finite_prefix (c : Config) (input : Nat → Input c) (clocks : Nat) :
    ∀ t, t < clocks → PublicContract c input t (runCircuit c input t) := by
  intro t _
  exact complete_contract c input t

end Casper.FirstTap

namespace Casper.FirstTap
namespace Simulink
open Casper.Simulink

def inputs (c : Config) : Ports :=
  join (single (packed c.N)) (single (packed c.K))

def outputs (c : Config) : Ports :=
  join (single (packed c.N)) (join (single (packed (c.K - c.C)))
    (single (packed ((c.B + c.C) + (c.B + c.C)))))

def encode (c : Config) (x : Stream (inputs c)) (t : Nat) : Input c :=
  ⟨⟨(x t).data (.inl ()), false, 0⟩, (x t).sync, ⟨(x t).data (.inr ()), false, 0⟩⟩

def decode (c : Config) (y : Output c) : PortFrame (outputs c) :=
  ⟨Casper.Simulink.sumCase (fun _ => y.dout.bits) (Casper.Simulink.sumCase (fun _ => y.coeffOut.bits)
    (fun _ => y.tapsOut.bits)), y.syncOut⟩

def block (c : Config) : SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x t => decode c (runCircuit c (encode c x) t)⟩

theorem spec (c : Config) (x : Stream (inputs c)) (t : Nat) :
    ∃ y, (block c).run x t = decode c y ∧ PublicContract c (encode c x) t y :=
  ⟨_, rfl, complete_contract c (encode c x) t⟩

end Simulink
end Casper.FirstTap
