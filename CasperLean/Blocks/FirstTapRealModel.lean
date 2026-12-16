import CasperLean.Core.Ports
import CasperLean.Blocks.FirstTapRealArithmetic
import CasperLean.Blocks.FirstTapDelay
import CasperLean.Blocks.FirstTapSync

/-!
# Executable real first-tap circuit and full netlist inventory

`execState` is the recursive transition interpreter of the represented fixed
graph. Its independently indexed public contract covers every finite prefix
of arbitrary unbounded input histories. The reused ring RAM, shift registers,
signed multiplier and retrigger counter have kernel-checked child proofs.
None is an assumed StepContract.

Direct compilation-failure contracts (`top_inventory`, `countdown_inventory`,
`bram_drawing`, `bypass_wiring`, `graph_structure`, `graph_child_parameters`)
pin every modeled top-level block, child subsystem node, wire, and parameter.

An optional `tapsOut` during fill denotes an unspecified startup value, not an
extra valid wire. RAM startup is explicitly zero. Origin fields are ghost
input-clock identities. No reset, stall, enable or backpressure port exists.
-/
namespace Casper.FirstTapReal

structure Node where
  name : String
  source : String
  params : List (String × String)
  deriving DecidableEq, Repr

structure Network where
  nodes : List Node
  wires : List (String × Nat × String × Nat)
  deriving DecidableEq, Repr

/-- Exact `delay_bram_graph.m` address width `max(ceil(log2(DelayLen)), 2)`. -/
def addressWidth (d : Nat) : Nat := max (Nat.log2 (d - 1) + 1) 2

theorem physical_address (d a : Nat) (ha : a < d) :
    d ≤ 2 ^ addressWidth d ∧ (BitVec.ofNat (addressWidth d) a).toNat = a := by
  have h : d - 1 < 2 ^ (Nat.log2 (d - 1) + 1) := Nat.lt_log2_self
  have hp : 2 ^ (Nat.log2 (d - 1) + 1) ≤ 2 ^ addressWidth d :=
    Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_max_left _ _)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, rfl⟩

/-- CASPER-204 fixed zero-delay tap-child bypass drawn by `delay_bram_init.m`
when `DelayLen == 0` and `tap_child == true` (including `first_tap_real`). -/
def bypassNetwork : Network :=
  ⟨[⟨"din", "built-in/inport", [("Port", "1"), ("Position", "[40 113 70 127]")]⟩,
    ⟨"dout", "built-in/outport", [("Port", "1"), ("Position", "[240 113 270 127]")]⟩],
   [("din", 1, "dout", 1)]⟩

theorem bypass_wiring : bypassNetwork =
    ⟨[⟨"din", "built-in/inport", [("Port", "1"), ("Position", "[40 113 70 127]")]⟩,
      ⟨"dout", "built-in/outport", [("Port", "1"), ("Position", "[240 113 270 127]")]⟩],
     [("din", 1, "dout", 1)]⟩ := rfl

/-- Stock synchronous `delay_bram_graph.m` drawing (`async = 'off'`, `use_dsp48 = 'off'`). -/
def bramNetwork (d : Nat) : Network :=
  ⟨[
    ⟨"din", "built-in/inport", [("Port", "1"), ("Position", "[40 113 70 127]")]⟩,
    ⟨"constant", "xbsIndex_r4/Constant", [
      ("gui_display_data_type", "Boolean"), ("arith_type", "Boolean"), ("n_bits", "1"),
      ("bin_pt", "0"), ("const", "1"), ("explicit_period", "on"), ("period", "1"),
      ("Position", "[95 148 130 172]")]⟩,
    ⟨"counter", "xbsIndex_r4/Counter", [
      ("cnt_type", "Count Limited"), ("operation", "Up"),
      ("cnt_to", "double(DelayLen) - double(bram_latency) - 1"),
      ("start_count", "0"), ("cnt_by_val", "1"), ("en", "off"), ("use_behavioral_HDL", "on"),
      ("n_bits", toString (addressWidth d)), ("bin_pt", "0"), ("use_rpm", "off"),
      ("implementation", "Fabric"), ("Position", "[95 64 130 96]"),
      ("rst", "off"), ("load_pin", "off")]⟩,
    ⟨"ram", "xbsIndex_r4/Single Port RAM", [
      ("depth", "2^" ++ toString (addressWidth d)), ("initVector", "0"),
      ("distributed_mem", "Block RAM"), ("write_mode", "Read Before Write"),
      ("en", "off"), ("optimize", "Area"), ("latency", "double(bram_latency)"),
      ("Position", "[150 62 215 178]")]⟩,
    ⟨"dout", "built-in/outport", [("Port", "1"), ("Position", "[240 113 270 127]")]⟩],
   [("counter", 1, "ram", 1), ("din", 1, "ram", 2),
    ("constant", 1, "ram", 3), ("ram", 1, "dout", 1)]⟩

theorem bram_drawing (d : Nat) : bramNetwork d =
    ⟨[
      ⟨"din", "built-in/inport", [("Port", "1"), ("Position", "[40 113 70 127]")]⟩,
      ⟨"constant", "xbsIndex_r4/Constant", [
        ("gui_display_data_type", "Boolean"), ("arith_type", "Boolean"), ("n_bits", "1"),
        ("bin_pt", "0"), ("const", "1"), ("explicit_period", "on"), ("period", "1"),
        ("Position", "[95 148 130 172]")]⟩,
      ⟨"counter", "xbsIndex_r4/Counter", [
        ("cnt_type", "Count Limited"), ("operation", "Up"),
        ("cnt_to", "double(DelayLen) - double(bram_latency) - 1"),
        ("start_count", "0"), ("cnt_by_val", "1"), ("en", "off"), ("use_behavioral_HDL", "on"),
        ("n_bits", toString (max (Nat.log2 (d - 1) + 1) 2)), ("bin_pt", "0"), ("use_rpm", "off"),
        ("implementation", "Fabric"), ("Position", "[95 64 130 96]"),
        ("rst", "off"), ("load_pin", "off")]⟩,
      ⟨"ram", "xbsIndex_r4/Single Port RAM", [
        ("depth", "2^" ++ toString (max (Nat.log2 (d - 1) + 1) 2)), ("initVector", "0"),
        ("distributed_mem", "Block RAM"), ("write_mode", "Read Before Write"),
        ("en", "off"), ("optimize", "Area"), ("latency", "double(bram_latency)"),
        ("Position", "[150 62 215 178]")]⟩,
      ⟨"dout", "built-in/outport", [("Port", "1"), ("Position", "[240 113 270 127]")]⟩],
     [("counter", 1, "ram", 1), ("din", 1, "ram", 2),
      ("constant", 1, "ram", 3), ("ram", 1, "dout", 1)]⟩ := rfl

/-- Complete top-level node and parameter inventory of `first_tap_real` (SID 82). -/
def topNodes (c : Config) : List Node :=
  [
    ⟨"din", "Inport", [("Port", "1")]⟩,
    ⟨"sync", "Inport", [("Port", "2")]⟩,
    ⟨"coeffs", "Inport", [("Port", "3")]⟩,
    ⟨"Mult", "xbsIndex_r4/Mult", [
      ("precision", "Full"), ("arith_type", "Signed  (2's comp)"), ("n_bits", "8"),
      ("bin_pt", "2"), ("quantization", "Truncate"), ("overflow", "Wrap"),
      ("en", "off"), ("latency", "mult_latency"),
      ("use_behavioral_HDL", Mask.onOff c.raw.useHDL), ("opt", "Speed"),
      ("use_embedded", Mask.onOff c.raw.useEmbedded), ("optimum_pipeline", "off"),
      ("pipeline", "on"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
      ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("use_rpm", "on"),
      ("placement_style", "Rectangular shape")]⟩,
    ⟨"Reinterpret", "xbsIndex_r4/Reinterpret", [
      ("force_arith_type", "on"), ("arith_type", "Signed  (2's comp)"),
      ("force_bin_pt", "on"), ("bin_pt", "CoeffBitWidth - 1")]⟩,
    ⟨"Reinterpret2", "xbsIndex_r4/Reinterpret", [
      ("force_arith_type", "on"), ("arith_type", "Signed  (2's comp)"),
      ("force_bin_pt", "on"), ("bin_pt", "BitWidthIn - 1")]⟩,
    ⟨"Slice", "xbsIndex_r4/Slice", [
      ("nbits", "CoeffBitWidth"), ("boolean_output", "off"),
      ("mode", "Lower Bit Location + Width"), ("bit1", "0"),
      ("base1", "MSB of Input"), ("bit0", "0"), ("base0", "LSB of Input"),
      ("dbl_ovrd", "off")]⟩,
    ⟨"Slice1", "xbsIndex_r4/Slice", [
      ("nbits", "CoeffBitWidth * (TotalTaps - 1)"), ("boolean_output", "off"),
      ("mode", "Two Bit Locations"), ("bit1", "0"), ("base1", "MSB of Input"),
      ("bit0", "CoeffBitWidth"), ("base0", "LSB of Input"), ("dbl_ovrd", "off")]⟩,
    ⟨"delay_bram", "casper_library_delays/delay_bram", [
      ("DelayLen", "2^(PFBSize-n_inputs) * n_pol_blocks"),
      ("bram_latency", "bram_latency"), ("use_dsp48", "off"), ("async", "off")]⟩,
    ⟨"sync_delay", "casper_library_delays/sync_delay", [
      ("DelayLen", "2^(PFBSize-n_inputs) * n_pol_blocks")]⟩,
    ⟨"dout", "Outport", [("Port", "1")]⟩,
    ⟨"sync_out", "Outport", [("Port", "2")]⟩,
    ⟨"coeff_out", "Outport", [("Port", "3")]⟩,
    ⟨"taps_out", "Outport", [("Port", "4")]⟩]

/-- Complete static `sync_delay` child network (`casper_library_delays.slx!system_237.xml`). -/
def countdownNetwork : Network :=
  ⟨[
    ⟨"In", "Inport", [("Port", "1")]⟩,
    ⟨"Constant", "xbsIndex_r4/Constant", [
      ("const", "1"), ("gui_display_data_type", "Fixed-point"), ("arith_type", "Unsigned"),
      ("n_bits", "BitWidth"), ("bin_pt", "0"), ("preci_type", "Single"),
      ("exp_width", "8"), ("frac_width", "24"), ("explicit_period", "on"),
      ("period", "1"), ("equ", "P=C"), ("opselect", "C"),
      ("inp2", "PCIN>>17"), ("opr", "+"), ("inp1", "P"),
      ("carry", "CIN"), ("dbl_ovrd", "off")]⟩,
    ⟨"Constant1", "xbsIndex_r4/Constant", [
      ("const", "0"), ("gui_display_data_type", "Fixed-point"), ("arith_type", "Unsigned"),
      ("n_bits", "BitWidth"), ("bin_pt", "0"), ("preci_type", "Single"),
      ("exp_width", "8"), ("frac_width", "24"), ("explicit_period", "on"),
      ("period", "1"), ("equ", "P=C"), ("opselect", "C"),
      ("inp2", "PCIN>>17"), ("opr", "+"), ("inp1", "P"),
      ("carry", "CIN"), ("dbl_ovrd", "off")]⟩,
    ⟨"Constant2", "xbsIndex_r4/Constant", [
      ("const", "DelayLen"), ("gui_display_data_type", "Fixed-point"), ("arith_type", "Unsigned"),
      ("n_bits", "BitWidth"), ("bin_pt", "0"), ("preci_type", "Single"),
      ("exp_width", "8"), ("frac_width", "24"), ("explicit_period", "on"),
      ("period", "1"), ("equ", "P=C"), ("opselect", "C"),
      ("inp2", "PCIN>>17"), ("opr", "+"), ("inp1", "P"),
      ("carry", "CIN"), ("dbl_ovrd", "off")]⟩,
    ⟨"Constant3", "xbsIndex_r4/Constant", [
      ("const", "UseCounter"), ("gui_display_data_type", "Fixed-point"), ("arith_type", "Unsigned"),
      ("n_bits", "1"), ("bin_pt", "0"), ("preci_type", "Single"),
      ("exp_width", "8"), ("frac_width", "24"), ("explicit_period", "on"),
      ("period", "1"), ("equ", "P=C"), ("opselect", "C"),
      ("inp2", "PCIN>>17"), ("opr", "+"), ("inp1", "P"),
      ("carry", "CIN"), ("dbl_ovrd", "off")]⟩,
    ⟨"Counter", "xbsIndex_r4/Counter", [
      ("cnt_type", "Free Running"), ("cnt_to", "Inf"), ("operation", "Down"),
      ("start_count", "0"), ("cnt_by_val", "1"), ("arith_type", "Unsigned"),
      ("n_bits", "BitWidth"), ("bin_pt", "0"), ("load_pin", "on"),
      ("rst", "off"), ("en", "on"), ("explicit_period", "on"),
      ("period", "1"), ("use_behavioral_HDL", "off"), ("implementation", "Fabric"),
      ("use_rpm", "on"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
      ("xl_area", "[0, 0, 0, 0, 0, 0, 0]")]⟩,
    ⟨"Logical", "xbsIndex_r4/Logical", [
      ("logical_function", "OR"), ("inputs", "2"), ("en", "off"),
      ("latency", "0"), ("precision", "Full"), ("arith_type", "Unsigned"),
      ("n_bits", "8"), ("bin_pt", "2"), ("align_bp", "on"),
      ("dbl_ovrd", "off"), ("xl_use_area", "off"), ("xl_area", "[0, 0, 0, 0, 0, 0, 0]")]⟩,
    ⟨"Mux", "xbsIndex_r4/Mux", [
      ("inputs", "2"), ("en", "off"), ("latency", "0"),
      ("precision", "Full"), ("arith_type", "Signed  (2's comp)"), ("n_bits", "8"),
      ("bin_pt", "2"), ("quantization", "Truncate"), ("overflow", "Wrap"),
      ("dbl_ovrd", "off"), ("xl_use_area", "off"), ("xl_area", "[0, 0, 0, 0, 0, 0, 0]")]⟩,
    ⟨"Relational", "xbsIndex_r4/Relational", [
      ("mode", "a=b"), ("op_type", "Bool"), ("en", "off"),
      ("latency", "0"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
      ("xl_area", "[0, 0, 0, 0, 0, 0, 0]")]⟩,
    ⟨"Relational1", "xbsIndex_r4/Relational", [
      ("mode", "a!=b"), ("op_type", "Bool"), ("en", "off"),
      ("latency", "0"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
      ("xl_area", "[0, 0, 0, 0, 0, 0, 0]")]⟩,
    ⟨"warn period Logical0", "xbsReplacements_r4/Warning", [("period", "1")]⟩,
    ⟨"warn period Relational10", "xbsReplacements_r4/Warning", [("period", "1")]⟩,
    ⟨"Out", "Outport", [("Port", "1")]⟩],
   [("Counter", 1, "Relational1", 1),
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
  countdown : Network
  ram : Network
  inputs : List (String × Nat)
  outputs : List (String × Nat)
  nodes : List (String × String)
  wires : List (String × Nat × String × Nat)
  attributes : List (String × String × String)
  dataDelay : Nat
  ramLatency : Nat
  ringLength : Nat
  counterTerminal : Nat
  multiplierLatency : Nat
  dataBits : Nat
  coefficientBits : Nat
  tailBits : Nat
  dataBP : Int
  coeffBP : Int
  useHDL : Bool
  useEmbedded : Bool
  deriving DecidableEq, Repr

def generatedGraph (c : Config) : Graph where
  top := topNodes c
  countdown := countdownNetwork
  ram := bramNetwork c.D
  inputs := [("din", 1), ("sync", 2), ("coeffs", 3)]
  outputs := [("dout", 1), ("sync_out", 2), ("coeff_out", 3), ("taps_out", 4)]
  nodes := [("Mult", "xbsIndex_r4/Mult"), ("Reinterpret", "xbsIndex_r4/Reinterpret"),
    ("Reinterpret2", "xbsIndex_r4/Reinterpret"), ("Slice", "xbsIndex_r4/Slice"),
    ("Slice1", "xbsIndex_r4/Slice"), ("delay_bram", "casper_library_delays/delay_bram"),
    ("sync_delay", "casper_library_delays/sync_delay")]
  wires := [("sync", 1, "sync_delay", 1), ("din", 1, "delay_bram", 1),
    ("din", 1, "Reinterpret2", 1), ("Mult", 1, "taps_out", 1),
    ("delay_bram", 1, "dout", 1), ("sync_delay", 1, "sync_out", 1),
    ("Slice1", 1, "coeff_out", 1), ("Slice", 1, "Reinterpret", 1),
    ("Reinterpret", 1, "Mult", 2), ("Reinterpret2", 1, "Mult", 1),
    ("coeffs", 1, "Slice", 1), ("coeffs", 1, "Slice1", 1)]
  attributes := [("Mult", "precision", "Full"), ("Mult", "en", "off"),
    ("Mult", "pipeline", "on"), ("Mult", "optimum_pipeline", "off"),
    ("Slice", "mode", "Lower Bit Location + Width"),
    ("Slice1", "mode", "Two Bit Locations"),
    ("delay_bram", "async", "off"), ("delay_bram", "use_dsp48", "off")]
  dataDelay := c.D
  ramLatency := c.L
  ringLength := c.D - c.L
  counterTerminal := c.D - c.L - 1
  multiplierLatency := c.M
  dataBits := c.N
  coefficientBits := c.C
  tailBits := c.K - c.C
  dataBP := c.inputBP
  coeffBP := c.coeffBP
  useHDL := c.raw.useHDL
  useEmbedded := c.raw.useEmbedded

theorem top_inventory (c : Config) : (generatedGraph c).top =
    [
      ⟨"din", "Inport", [("Port", "1")]⟩,
      ⟨"sync", "Inport", [("Port", "2")]⟩,
      ⟨"coeffs", "Inport", [("Port", "3")]⟩,
      ⟨"Mult", "xbsIndex_r4/Mult", [
        ("precision", "Full"), ("arith_type", "Signed  (2's comp)"), ("n_bits", "8"),
        ("bin_pt", "2"), ("quantization", "Truncate"), ("overflow", "Wrap"),
        ("en", "off"), ("latency", "mult_latency"),
        ("use_behavioral_HDL", if c.raw.useHDL then "on" else "off"), ("opt", "Speed"),
        ("use_embedded", if c.raw.useEmbedded then "on" else "off"), ("optimum_pipeline", "off"),
        ("pipeline", "on"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
        ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("use_rpm", "on"),
        ("placement_style", "Rectangular shape")]⟩,
      ⟨"Reinterpret", "xbsIndex_r4/Reinterpret", [
        ("force_arith_type", "on"), ("arith_type", "Signed  (2's comp)"),
        ("force_bin_pt", "on"), ("bin_pt", "CoeffBitWidth - 1")]⟩,
      ⟨"Reinterpret2", "xbsIndex_r4/Reinterpret", [
        ("force_arith_type", "on"), ("arith_type", "Signed  (2's comp)"),
        ("force_bin_pt", "on"), ("bin_pt", "BitWidthIn - 1")]⟩,
      ⟨"Slice", "xbsIndex_r4/Slice", [
        ("nbits", "CoeffBitWidth"), ("boolean_output", "off"),
        ("mode", "Lower Bit Location + Width"), ("bit1", "0"),
        ("base1", "MSB of Input"), ("bit0", "0"), ("base0", "LSB of Input"),
        ("dbl_ovrd", "off")]⟩,
      ⟨"Slice1", "xbsIndex_r4/Slice", [
        ("nbits", "CoeffBitWidth * (TotalTaps - 1)"), ("boolean_output", "off"),
        ("mode", "Two Bit Locations"), ("bit1", "0"), ("base1", "MSB of Input"),
        ("bit0", "CoeffBitWidth"), ("base0", "LSB of Input"), ("dbl_ovrd", "off")]⟩,
      ⟨"delay_bram", "casper_library_delays/delay_bram", [
        ("DelayLen", "2^(PFBSize-n_inputs) * n_pol_blocks"),
        ("bram_latency", "bram_latency"), ("use_dsp48", "off"), ("async", "off")]⟩,
      ⟨"sync_delay", "casper_library_delays/sync_delay", [
        ("DelayLen", "2^(PFBSize-n_inputs) * n_pol_blocks")]⟩,
      ⟨"dout", "Outport", [("Port", "1")]⟩,
      ⟨"sync_out", "Outport", [("Port", "2")]⟩,
      ⟨"coeff_out", "Outport", [("Port", "3")]⟩,
      ⟨"taps_out", "Outport", [("Port", "4")]⟩] := rfl

theorem countdown_inventory (c : Config) : (generatedGraph c).countdown =
    ⟨[
      ⟨"In", "Inport", [("Port", "1")]⟩,
      ⟨"Constant", "xbsIndex_r4/Constant", [
        ("const", "1"), ("gui_display_data_type", "Fixed-point"), ("arith_type", "Unsigned"),
        ("n_bits", "BitWidth"), ("bin_pt", "0"), ("preci_type", "Single"),
        ("exp_width", "8"), ("frac_width", "24"), ("explicit_period", "on"),
        ("period", "1"), ("equ", "P=C"), ("opselect", "C"),
        ("inp2", "PCIN>>17"), ("opr", "+"), ("inp1", "P"),
        ("carry", "CIN"), ("dbl_ovrd", "off")]⟩,
      ⟨"Constant1", "xbsIndex_r4/Constant", [
        ("const", "0"), ("gui_display_data_type", "Fixed-point"), ("arith_type", "Unsigned"),
        ("n_bits", "BitWidth"), ("bin_pt", "0"), ("preci_type", "Single"),
        ("exp_width", "8"), ("frac_width", "24"), ("explicit_period", "on"),
        ("period", "1"), ("equ", "P=C"), ("opselect", "C"),
        ("inp2", "PCIN>>17"), ("opr", "+"), ("inp1", "P"),
        ("carry", "CIN"), ("dbl_ovrd", "off")]⟩,
      ⟨"Constant2", "xbsIndex_r4/Constant", [
        ("const", "DelayLen"), ("gui_display_data_type", "Fixed-point"), ("arith_type", "Unsigned"),
        ("n_bits", "BitWidth"), ("bin_pt", "0"), ("preci_type", "Single"),
        ("exp_width", "8"), ("frac_width", "24"), ("explicit_period", "on"),
        ("period", "1"), ("equ", "P=C"), ("opselect", "C"),
        ("inp2", "PCIN>>17"), ("opr", "+"), ("inp1", "P"),
        ("carry", "CIN"), ("dbl_ovrd", "off")]⟩,
      ⟨"Constant3", "xbsIndex_r4/Constant", [
        ("const", "UseCounter"), ("gui_display_data_type", "Fixed-point"), ("arith_type", "Unsigned"),
        ("n_bits", "1"), ("bin_pt", "0"), ("preci_type", "Single"),
        ("exp_width", "8"), ("frac_width", "24"), ("explicit_period", "on"),
        ("period", "1"), ("equ", "P=C"), ("opselect", "C"),
        ("inp2", "PCIN>>17"), ("opr", "+"), ("inp1", "P"),
        ("carry", "CIN"), ("dbl_ovrd", "off")]⟩,
      ⟨"Counter", "xbsIndex_r4/Counter", [
        ("cnt_type", "Free Running"), ("cnt_to", "Inf"), ("operation", "Down"),
        ("start_count", "0"), ("cnt_by_val", "1"), ("arith_type", "Unsigned"),
        ("n_bits", "BitWidth"), ("bin_pt", "0"), ("load_pin", "on"),
        ("rst", "off"), ("en", "on"), ("explicit_period", "on"),
        ("period", "1"), ("use_behavioral_HDL", "off"), ("implementation", "Fabric"),
        ("use_rpm", "on"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
        ("xl_area", "[0, 0, 0, 0, 0, 0, 0]")]⟩,
      ⟨"Logical", "xbsIndex_r4/Logical", [
        ("logical_function", "OR"), ("inputs", "2"), ("en", "off"),
        ("latency", "0"), ("precision", "Full"), ("arith_type", "Unsigned"),
        ("n_bits", "8"), ("bin_pt", "2"), ("align_bp", "on"),
        ("dbl_ovrd", "off"), ("xl_use_area", "off"), ("xl_area", "[0, 0, 0, 0, 0, 0, 0]")]⟩,
      ⟨"Mux", "xbsIndex_r4/Mux", [
        ("inputs", "2"), ("en", "off"), ("latency", "0"),
        ("precision", "Full"), ("arith_type", "Signed  (2's comp)"), ("n_bits", "8"),
        ("bin_pt", "2"), ("quantization", "Truncate"), ("overflow", "Wrap"),
        ("dbl_ovrd", "off"), ("xl_use_area", "off"), ("xl_area", "[0, 0, 0, 0, 0, 0, 0]")]⟩,
      ⟨"Relational", "xbsIndex_r4/Relational", [
        ("mode", "a=b"), ("op_type", "Bool"), ("en", "off"),
        ("latency", "0"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
        ("xl_area", "[0, 0, 0, 0, 0, 0, 0]")]⟩,
      ⟨"Relational1", "xbsIndex_r4/Relational", [
        ("mode", "a!=b"), ("op_type", "Bool"), ("en", "off"),
        ("latency", "0"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
        ("xl_area", "[0, 0, 0, 0, 0, 0, 0]")]⟩,
      ⟨"warn period Logical0", "xbsReplacements_r4/Warning", [("period", "1")]⟩,
      ⟨"warn period Relational10", "xbsReplacements_r4/Warning", [("period", "1")]⟩,
      ⟨"Out", "Outport", [("Port", "1")]⟩],
     [("Counter", 1, "Relational1", 1),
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

theorem graph_structure (c : Config) :
    (generatedGraph c).inputs = [("din", 1), ("sync", 2), ("coeffs", 3)] ∧
    (generatedGraph c).outputs =
      [("dout", 1), ("sync_out", 2), ("coeff_out", 3), ("taps_out", 4)] ∧
    (generatedGraph c).nodes =
      [("Mult", "xbsIndex_r4/Mult"), ("Reinterpret", "xbsIndex_r4/Reinterpret"),
       ("Reinterpret2", "xbsIndex_r4/Reinterpret"), ("Slice", "xbsIndex_r4/Slice"),
       ("Slice1", "xbsIndex_r4/Slice"), ("delay_bram", "casper_library_delays/delay_bram"),
       ("sync_delay", "casper_library_delays/sync_delay")] ∧
    (generatedGraph c).wires =
      [("sync", 1, "sync_delay", 1), ("din", 1, "delay_bram", 1),
       ("din", 1, "Reinterpret2", 1), ("Mult", 1, "taps_out", 1),
       ("delay_bram", 1, "dout", 1), ("sync_delay", 1, "sync_out", 1),
       ("Slice1", 1, "coeff_out", 1), ("Slice", 1, "Reinterpret", 1),
       ("Reinterpret", 1, "Mult", 2), ("Reinterpret2", 1, "Mult", 1),
       ("coeffs", 1, "Slice", 1), ("coeffs", 1, "Slice1", 1)] ∧
    (generatedGraph c).attributes =
      [("Mult", "precision", "Full"), ("Mult", "en", "off"),
       ("Mult", "pipeline", "on"), ("Mult", "optimum_pipeline", "off"),
       ("Slice", "mode", "Lower Bit Location + Width"),
       ("Slice1", "mode", "Two Bit Locations"),
       ("delay_bram", "async", "off"), ("delay_bram", "use_dsp48", "off")] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem graph_child_parameters (c : Config) :
    (generatedGraph c).ram = bramNetwork c.D ∧
    (generatedGraph c).dataDelay = c.D ∧
    (generatedGraph c).ramLatency = c.L ∧
    (generatedGraph c).ringLength = c.D - c.L ∧
    (generatedGraph c).ringLength + (generatedGraph c).ramLatency = c.D ∧
    1 < (generatedGraph c).ringLength ∧
    (generatedGraph c).counterTerminal + 1 = (generatedGraph c).ringLength ∧
    (generatedGraph c).multiplierLatency = c.M ∧
    (generatedGraph c).dataBits = c.N ∧
    (generatedGraph c).coefficientBits = c.C ∧
    (generatedGraph c).tailBits = c.K - c.C ∧
    (generatedGraph c).dataBP = c.raw.bitWidthIn - 1 ∧
    (generatedGraph c).coeffBP = c.raw.coeffBitWidth - 1 ∧
    (generatedGraph c).useHDL = c.raw.useHDL ∧
    (generatedGraph c).useEmbedded = c.raw.useEmbedded := by
  have h := c.delay_gt_latency
  simp [generatedGraph, Config.inputBP, Config.coeffBP]
  omega

def zeroWord (width : Nat) : Word width := ⟨0, false, 0⟩

structure State (c : Config) where
  data : Casper.FirstTap.BramDelay.State (c.D - c.L) c.L (Nat × Word c.N)
  mult : CasperLean.LastTapReal.Pipeline.Registers c.M (Nat × BitVec (c.N + c.C))
  countdown : Nat

def initialState (c : Config) : State c :=
  ⟨Casper.FirstTap.BramDelay.initialState _ _, CasperLean.LastTapReal.Pipeline.initial, 0⟩

def transition (c : Config) (s : State c) (t : Nat) (i : Input c) : State c :=
  ⟨Casper.FirstTap.BramDelay.transition _ _ s.data (t, i.din),
   CasperLean.LastTapReal.Pipeline.shift s.mult (t, datapath c i),
   if i.sync then c.D else s.countdown - 1⟩

def execState (c : Config) (input : Nat → Input c) : Nat → State c
  | 0 => initialState c
  | t + 1 => transition c (execState c input t) t (input t)

/-- Component recurrence, used to discharge the composite interpreter. -/
def stateAfter (c : Config) (input : Nat → Input c) (t : Nat) : State c :=
  ⟨Casper.FirstTap.BramDelay.stateAfter _ _ (fun n => (n, (input n).din)) t,
   CasperLean.LastTapReal.Pipeline.states c.M (fun n => (n, datapath c (input n))) t,
   Casper.FirstTap.syncCounter c.D (fun n => (input n).sync) t⟩

theorem state_initial (c : Config) (input : Nat → Input c) :
    execState c input 0 = initialState c := rfl

theorem state_transition (c : Config) (input : Nat → Input c) (t : Nat) :
    execState c input (t + 1) = transition c (execState c input t) t (input t) := rfl

theorem stateAfter_transition (c : Config) (input : Nat → Input c) (t : Nat) :
    stateAfter c input (t + 1) = transition c (stateAfter c input t) t (input t) := by
  unfold stateAfter transition
  rw [Casper.FirstTap.BramDelay.stateAfter_succ]
  rfl

/-- Actual composite execution equals the proved child composition. -/
theorem execState_eq_stateAfter (c : Config) (input : Nat → Input c) (t : Nat) :
    execState c input t = stateAfter c input t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [state_transition, ih, ← stateAfter_transition]

structure Output (c : Config) where
  dout : Word c.N
  syncOut : Bool
  coeffOut : Word (c.K - c.C)
  tapsOut : Option (Word (c.N + c.C))
  dataOrigin : Option Nat
  productOrigin : Option Nat
  coeffOrigin : Nat
  deriving DecidableEq, Repr

def observe (c : Config) (s : State c) (t : Nat) (i : Input c) : Output c :=
  let d := Casper.FirstTap.BramDelay.observe s.data (t, i.din)
  let p := CasperLean.LastTapReal.Pipeline.read s.mult (t, datapath c i)
  ⟨(d.map Prod.snd).getD (zeroWord c.N), decide (s.countdown = 1),
   ⟨coefficientTail c i.coeffs.bits, false, 0⟩,
   p.map (fun event => ⟨event.2, true, c.productBP⟩),
   d.map Prod.fst, p.map Prod.fst, t⟩

def runCircuit (c : Config) (input : Nat → Input c) (t : Nat) : Output c :=
  observe c (execState c input t) t (input t)

theorem data_output_closed (c : Config) (input : Nat → Input c) (t : Nat) :
    (runCircuit c input t).dout =
      if c.D ≤ t then (input (t - c.D)).din else zeroWord c.N := by
  unfold runCircuit
  rw [execState_eq_stateAfter]
  change ((Casper.FirstTap.BramDelay.run (c.D - c.L) c.L
    (fun n => (n, (input n).din)) t).map Prod.snd).getD _ = _
  rw [Casper.FirstTap.BramDelay.configured_closed c.D c.L c.delay_gt_latency]
  split <;> rfl

theorem data_origin_closed (c : Config) (input : Nat → Input c) (t : Nat) :
    (runCircuit c input t).dataOrigin =
      if c.D ≤ t then some (t - c.D) else none := by
  unfold runCircuit
  rw [execState_eq_stateAfter]
  change (Casper.FirstTap.BramDelay.run (c.D - c.L) c.L
    (fun n => (n, (input n).din)) t).map Prod.fst = _
  rw [Casper.FirstTap.BramDelay.configured_closed c.D c.L c.delay_gt_latency]
  split <;> rfl

theorem product_output_closed (c : Config) (input : Nat → Input c) (t : Nat) :
    (runCircuit c input t).tapsOut =
      if c.M ≤ t then some ⟨arithmeticSpec c (input (t - c.M)), true, c.productBP⟩
      else none := by
  unfold runCircuit
  rw [execState_eq_stateAfter]
  simp only [observe, stateAfter]
  rw [CasperLean.LastTapReal.Pipeline.read_states]
  split
  · simp only [Option.map_some, datapath_contract]
  · rfl

theorem product_origin_closed (c : Config) (input : Nat → Input c) (t : Nat) :
    (runCircuit c input t).productOrigin =
      if c.M ≤ t then some (t - c.M) else none := by
  unfold runCircuit
  rw [execState_eq_stateAfter]
  simp only [observe, stateAfter]
  rw [CasperLean.LastTapReal.Pipeline.read_states]
  split <;> rfl

theorem sync_output_closed (c : Config) (input : Nat → Input c) (t : Nat) :
    (runCircuit c input t).syncOut =
      Casper.FirstTap.syncOutput c.D (fun n => (input n).sync) t := by
  unfold runCircuit
  rw [execState_eq_stateAfter]
  simp only [observe, stateAfter, Casper.FirstTap.syncOutput,
    Nat.ne_of_gt c.D_pos, ↓reduceIte]
  rfl

theorem coefficient_output_closed (c : Config) (input : Nat → Input c) (t : Nat) :
    (runCircuit c input t).coeffOut =
      ⟨BitVec.ofNat (c.K - c.C) ((input t).coeffs.bits.toNat >>> c.C), false, 0⟩ ∧
    (runCircuit c input t).coeffOrigin = t := ⟨rfl, rfl⟩

/-- Independent input-history window; a same-clock reload does not cancel delivery. -/
def SyncSpec (c : Config) (input : Nat → Input c) (t : Nat) : Prop :=
  c.D ≤ t ∧ (input (t - c.D)).sync = true ∧
    ∀ k, t - c.D < k → k < t → (input k).sync = false

theorem sync_contract (c : Config) (input : Nat → Input c) (t : Nat) :
    (runCircuit c input t).syncOut = true ↔ SyncSpec c input t := by
  rw [sync_output_closed, Casper.FirstTap.syncOutput_contract]
  simp only [Casper.FirstTap.SyncPulse, Nat.ne_of_gt c.D_pos, ↓reduceIte, SyncSpec]

/-- For positive D, `log2(D)+1` is exactly `ceil(log2(D+1))`. -/
def syncBitWidth (c : Config) : Nat := max 2 (c.D.log2 + 1)

theorem sync_ceil_log2 (c : Config) :
    c.D + 1 ≤ 2 ^ (c.D.log2 + 1) ∧
    ∀ k, k < c.D.log2 + 1 → 2 ^ k < c.D + 1 := by
  constructor
  · have h : c.D < 2 ^ (c.D.log2 + 1) := Nat.lt_log2_self
    omega
  · intro k hk
    by_cases hn : 2 ^ k < c.D + 1
    · exact hn
    · have hpow : c.D < 2 ^ k := by omega
      have hl := (Nat.log2_lt (Nat.ne_of_gt c.D_pos)).mpr hpow
      omega

theorem sync_counter_fits (c : Config) : c.D < 2 ^ syncBitWidth c := by
  have h := (sync_ceil_log2 c).1
  have hm : 2 ^ (c.D.log2 + 1) ≤ 2 ^ syncBitWidth c :=
    Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_max_right _ _)
  omega

/-- The executed natural counter is exactly the finite-width source counter;
load, gated decrement and startup are discharged for every history. -/
theorem countdown_finite_counter (c : Config) (input : Nat → Input c) (t : Nat) :
    (execState c input t).countdown =
      Casper.FirstTap.syncWordCounter (2 ^ syncBitWidth c) c.D
        (fun n => (input n).sync) t := by
  rw [execState_eq_stateAfter]
  exact (Casper.FirstTap.syncWordCounter_eq _ _ _ t (sync_counter_fits c)).symm

def ramBitWidth (c : Config) : Nat := max 2 ((c.D - 1).log2 + 1)

theorem ram_ceil_log2 (c : Config) :
    c.D ≤ 2 ^ ((c.D - 1).log2 + 1) ∧
    ∀ k, k < (c.D - 1).log2 + 1 → 2 ^ k < c.D := by
  have hd := c.delay_gt_latency
  constructor
  · have h : c.D - 1 < 2 ^ ((c.D - 1).log2 + 1) := Nat.lt_log2_self
    omega
  · intro k hk
    by_cases hn : 2 ^ k < c.D
    · exact hn
    · have hpow : c.D - 1 < 2 ^ k := by omega
      have hl := (Nat.log2_lt (by omega : c.D - 1 ≠ 0)).mpr hpow
      omega

theorem ram_counter_fits (c : Config) :
    c.D - c.L - 1 < 2 ^ ramBitWidth c ∧ c.D - c.L ≤ 2 ^ ramBitWidth c := by
  have hd := c.delay_gt_latency
  have h := (ram_ceil_log2 c).1
  have hm : 2 ^ ((c.D - 1).log2 + 1) ≤ 2 ^ ramBitWidth c :=
    Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_max_right _ _)
  constructor <;> omega

/-- No call to the interpreter, state machine, RAM or multiplier occurs here. -/
def PublicContract (c : Config) (input : Nat → Input c) (t : Nat) (o : Output c) : Prop :=
  o.dout = (if c.D ≤ t then (input (t - c.D)).din else zeroWord c.N) ∧
  (o.syncOut = true ↔ SyncSpec c input t) ∧
  o.coeffOut =
    ⟨BitVec.ofNat (c.K - c.C) ((input t).coeffs.bits.toNat >>> c.C), false, 0⟩ ∧
  o.tapsOut = (if c.M ≤ t then
    some ⟨arithmeticSpec c (input (t - c.M)), true, c.productBP⟩ else none) ∧
  o.dataOrigin = (if c.D ≤ t then some (t - c.D) else none) ∧
  o.productOrigin = (if c.M ≤ t then some (t - c.M) else none) ∧
  o.coeffOrigin = t

/-- Complete executable-to-independent-contract theorem, without history bounds. -/
theorem complete_contract (c : Config) (input : Nat → Input c) (t : Nat) :
    PublicContract c input t (runCircuit c input t) :=
  ⟨data_output_closed c input t, sync_contract c input t,
   (coefficient_output_closed c input t).1, product_output_closed c input t,
   data_origin_closed c input t, product_origin_closed c input t,
   (coefficient_output_closed c input t).2⟩

def run (c : Config) (input : Nat → Input c) (clocks : Nat) : List (Output c) :=
  (List.range clocks).map (runCircuit c input)

theorem run_length (c : Config) (input : Nat → Input c) (clocks : Nat) :
    (run c input clocks).length = clocks := by simp [run]

theorem every_finite_prefix (c : Config) (input : Nat → Input c) (clocks : Nat) :
    ∀ t, t < clocks → PublicContract c input t (runCircuit c input t) := by
  intro t _
  exact complete_contract c input t

end Casper.FirstTapReal

namespace Casper.FirstTapReal
namespace Simulink
open Casper.Simulink

def inputs (c : Config) : Ports :=
  join (single (packed c.N)) (single (packed c.K))

def outputs (c : Config) : Ports :=
  join (single (packed c.N)) (join (single (packed (c.K - c.C)))
    (single (signedTy (c.N + c.C) c.productBP)))

def encode (c : Config) (x : Stream (inputs c)) (t : Nat) : Input c :=
  ⟨⟨(x t).data (.inl ()), false, 0⟩, (x t).sync, ⟨(x t).data (.inr ()), false, 0⟩⟩

/-- Resolve the unspecified multiplier fill word to zero. -/
def decode (c : Config) (y : Output c) : PortFrame (outputs c) :=
  ⟨Casper.Simulink.sumCase (fun _ => y.dout.bits) (Casper.Simulink.sumCase (fun _ => y.coeffOut.bits)
    (fun _ => y.tapsOut.elim 0 (·.bits))), y.syncOut⟩

def block (c : Config) : SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x t => decode c (runCircuit c (encode c x) t)⟩

theorem spec (c : Config) (x : Stream (inputs c)) (t : Nat) :
    ∃ y, (block c).run x t = decode c y ∧ PublicContract c (encode c x) t y :=
  ⟨_, rfl, complete_contract c (encode c x) t⟩

end Simulink
end Casper.FirstTapReal
