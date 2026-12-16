import CasperLean.Core.Ports
import CasperLean.Blocks.TapRealArithmetic
import CasperLean.Blocks.FirstTapDelay
import CasperLean.Blocks.FirstTapSync

/-!
# Executable real tap circuit and complete graph inventories

`execState` is the recursive transition interpreter of the represented graph
at `xzackli/mlib_devel@6989d899ee09873333fdad1b6c182869bcfa027f`, covering both:
* positive-delay BRAM operation (`0 < c.D`, `0 < c.L`, `c.L + 1 < c.D`, `c.D ≤ 2^53`),
  where `delay_bram` draws `bramNetwork c.D` and `sync_delay` runs its finite
  down-counter; and
* zero-delay tap bypass (`c.D = 0`, CASPER-204 fix), where `delay_bram` draws
  the direct wire `bypassNetwork` (`din/1 -> dout/1`, zero latency) and
  `sync_delay` sets `UseCounter = 0` to bypass its counter combinationally.

`topNodes`, `bypassNetwork`, `bramNetwork`, `countdownNetwork`, and
`generatedGraph` record every modeled node, parameter, and wire with direct
`rfl` inventory theorems so disconnecting any wire or mutating any modeled
parameter fails Lean compilation.
-/
namespace Casper.TapReal

structure Node where
  name : String
  source : String
  params : List (String × String)
  deriving DecidableEq, Repr

structure Network where
  nodes : List Node
  wires : List (String × Nat × String × Nat)
  deriving DecidableEq, Repr

def addressWidth (d : Nat) : Nat := max (Nat.log2 (d - 1) + 1) 2

theorem physical_address (d a : Nat) (ha : a < d) :
    d ≤ 2 ^ addressWidth d ∧ (BitVec.ofNat (addressWidth d) a).toNat = a := by
  have h : d - 1 < 2 ^ (Nat.log2 (d - 1) + 1) := Nat.lt_log2_self
  have hp : 2 ^ (Nat.log2 (d - 1) + 1) ≤ 2 ^ addressWidth d :=
    Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_max_left _ _)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, rfl⟩

/-- Exact `delay_bram` child drawing at `DelayLen = 0` when `tap_child = true`
(CASPER-204 fix in `delay_bram_init.m` lines 65-78). -/
def bypassNetwork : Network :=
  ⟨[⟨"din", "built-in/inport", [("Port", "1"), ("Position", "[40 113 70 127]")]⟩,
    ⟨"dout", "built-in/outport", [("Port", "1"), ("Position", "[240 113 270 127]")]⟩],
    [("din", 1, "dout", 1)]⟩

theorem bypass_wiring : bypassNetwork =
  ⟨[⟨"din", "built-in/inport", [("Port", "1"), ("Position", "[40 113 70 127]")]⟩,
    ⟨"dout", "built-in/outport", [("Port", "1"), ("Position", "[240 113 270 127]")]⟩],
    [("din", 1, "dout", 1)]⟩ := rfl

/-- Exact stock `delay_bram` child drawing at positive delay (`delay_bram_graph.m`). -/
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
      ("implementation", "Fabric"), ("Position", "[95 64 130 96]"), ("rst", "off"), ("load_pin", "off")]⟩,
    ⟨"ram", "xbsIndex_r4/Single Port RAM", [
      ("depth", "2^" ++ toString (addressWidth d)), ("initVector", "0"), ("distributed_mem", "Block RAM"),
      ("write_mode", "Read Before Write"), ("en", "off"), ("optimize", "Area"),
      ("latency", "double(bram_latency)"), ("Position", "[150 62 215 178]")]⟩,
    ⟨"dout", "built-in/outport", [("Port", "1"), ("Position", "[240 113 270 127]")]⟩],
    [("counter", 1, "ram", 1), ("din", 1, "ram", 2), ("constant", 1, "ram", 3), ("ram", 1, "dout", 1)]⟩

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
      ("implementation", "Fabric"), ("Position", "[95 64 130 96]"), ("rst", "off"), ("load_pin", "off")]⟩,
    ⟨"ram", "xbsIndex_r4/Single Port RAM", [
      ("depth", "2^" ++ toString (max (Nat.log2 (d - 1) + 1) 2)), ("initVector", "0"), ("distributed_mem", "Block RAM"),
      ("write_mode", "Read Before Write"), ("en", "off"), ("optimize", "Area"),
      ("latency", "double(bram_latency)"), ("Position", "[150 62 215 178]")]⟩,
    ⟨"dout", "built-in/outport", [("Port", "1"), ("Position", "[240 113 270 127]")]⟩],
    [("counter", 1, "ram", 1), ("din", 1, "ram", 2), ("constant", 1, "ram", 3), ("ram", 1, "dout", 1)]⟩ := rfl

/-- Complete node and parameter inventory of `tap_real` (`system_39.xml`). -/
def topNodes (c : Config) : List Node :=
  [
    ⟨"din", "Inport", [("Port", "1")]⟩,
    ⟨"sync", "Inport", [("Port", "2")]⟩,
    ⟨"coeff", "Inport", [("Port", "3")]⟩,
    ⟨"Mult", "xbsIndex_r4/Mult", [
      ("precision", "Full"), ("arith_type", "Signed  (2's comp)"), ("n_bits", "8"),
      ("bin_pt", "2"), ("quantization", "Truncate"), ("overflow", "Wrap"),
      ("en", "off"), ("latency", "mult_latency"), ("use_behavioral_HDL", Mask.onOff c.raw.useHDL),
      ("opt", "Speed"), ("use_embedded", Mask.onOff c.raw.useEmbedded), ("optimum_pipeline", "off"),
      ("pipeline", "on"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
      ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("use_rpm", "on"), ("placement_style", "Rectangular shape")]⟩,
    ⟨"Reinterpret", "xbsIndex_r4/Reinterpret", [
      ("force_arith_type", "on"), ("arith_type", "Signed  (2's comp)"), ("force_bin_pt", "on"),
      ("bin_pt", "coeff_frac_width")]⟩,
    ⟨"Reinterpret1", "xbsIndex_r4/Reinterpret", [
      ("force_arith_type", "on"), ("arith_type", "Signed  (2's comp)"), ("force_bin_pt", "on"),
      ("bin_pt", "data_width - 1")]⟩,
    ⟨"Slice", "xbsIndex_r4/Slice", [
      ("nbits", "coeff_width"), ("boolean_output", "off"), ("mode", "Lower Bit Location + Width"),
      ("bit1", "0"), ("base1", "MSB of Input"), ("bit0", "0"),
      ("base0", "LSB of Input"), ("dbl_ovrd", "off")]⟩,
    ⟨"Slice1", "xbsIndex_r4/Slice", [
      ("nbits", "0"), ("boolean_output", "off"), ("mode", "Two Bit Locations"),
      ("bit1", "0"), ("base1", "MSB of Input"), ("bit0", "coeff_width"),
      ("base0", "LSB of Input"), ("dbl_ovrd", "off")]⟩,
    ⟨"delay_bram", "casper_library_delays/delay_bram", [
      ("DelayLen", "delay"), ("bram_latency", "bram_latency"), ("use_dsp48", "off"),
      ("async", "off")]⟩,
    ⟨"sync_delay", "casper_library_delays/sync_delay", [("DelayLen", "delay")]⟩,
    ⟨"dout", "Outport", [("Port", "1")]⟩,
    ⟨"sync_out", "Outport", [("Port", "2")]⟩,
    ⟨"coeff_out", "Outport", [("Port", "3")]⟩,
    ⟨"taps_out", "Outport", [("Port", "4")]⟩]

/-- Complete node, parameter, and wire inventory of `sync_delay` (`system_237.xml`). -/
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
  ram := if c.D = 0 then bypassNetwork else bramNetwork c.D
  inputs := [("din", 1), ("sync", 2), ("coeff", 3)]
  outputs := [("dout", 1), ("sync_out", 2), ("coeff_out", 3), ("taps_out", 4)]
  nodes := [("Mult", "xbsIndex_r4/Mult"), ("Reinterpret", "xbsIndex_r4/Reinterpret"),
    ("Reinterpret1", "xbsIndex_r4/Reinterpret"), ("Slice", "xbsIndex_r4/Slice"),
    ("Slice1", "xbsIndex_r4/Slice"), ("delay_bram", "casper_library_delays/delay_bram"),
    ("sync_delay", "casper_library_delays/sync_delay")]
  wires := [("sync", 1, "sync_delay", 1), ("din", 1, "delay_bram", 1),
    ("din", 1, "Reinterpret1", 1), ("Mult", 1, "taps_out", 1),
    ("delay_bram", 1, "dout", 1), ("sync_delay", 1, "sync_out", 1),
    ("Slice1", 1, "coeff_out", 1), ("Slice", 1, "Reinterpret", 1),
    ("Reinterpret", 1, "Mult", 2), ("Reinterpret1", 1, "Mult", 1),
    ("coeff", 1, "Slice", 1), ("coeff", 1, "Slice1", 1)]
  attributes := [("Mult", "precision", "Full"), ("Mult", "en", "off"),
    ("Mult", "pipeline", "on"), ("Mult", "optimum_pipeline", "off"),
    ("Mult", "arith_type", "Signed  (2's comp)"),
    ("Reinterpret", "force_arith_type", "on"),
    ("Reinterpret", "arith_type", "Signed  (2's comp)"),
    ("Reinterpret", "force_bin_pt", "on"),
    ("Reinterpret1", "force_arith_type", "on"),
    ("Reinterpret1", "arith_type", "Signed  (2's comp)"),
    ("Reinterpret1", "force_bin_pt", "on"),
    ("Slice", "mode", "Lower Bit Location + Width"),
    ("Slice", "bit0", "0"), ("Slice", "base0", "LSB of Input"),
    ("Slice", "boolean_output", "off"),
    ("Slice1", "mode", "Two Bit Locations"),
    ("Slice1", "bit1", "0"), ("Slice1", "base1", "MSB of Input"),
    ("Slice1", "bit0", "coeff_width"), ("Slice1", "base0", "LSB of Input"),
    ("Slice1", "boolean_output", "off"),
    ("delay_bram", "async", "off"), ("delay_bram", "use_dsp48", "off")]
  dataDelay := c.D
  ramLatency := c.ramL
  ringLength := c.R
  counterTerminal := if c.D = 0 then 0 else c.D - c.L - 1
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
    ⟨"coeff", "Inport", [("Port", "3")]⟩,
    ⟨"Mult", "xbsIndex_r4/Mult", [
      ("precision", "Full"), ("arith_type", "Signed  (2's comp)"), ("n_bits", "8"),
      ("bin_pt", "2"), ("quantization", "Truncate"), ("overflow", "Wrap"),
      ("en", "off"), ("latency", "mult_latency"), ("use_behavioral_HDL", if c.raw.useHDL then "on" else "off"),
      ("opt", "Speed"), ("use_embedded", if c.raw.useEmbedded then "on" else "off"), ("optimum_pipeline", "off"),
      ("pipeline", "on"), ("dbl_ovrd", "off"), ("xl_use_area", "off"),
      ("xl_area", "[0, 0, 0, 0, 0, 0, 0]"), ("use_rpm", "on"), ("placement_style", "Rectangular shape")]⟩,
    ⟨"Reinterpret", "xbsIndex_r4/Reinterpret", [
      ("force_arith_type", "on"), ("arith_type", "Signed  (2's comp)"), ("force_bin_pt", "on"),
      ("bin_pt", "coeff_frac_width")]⟩,
    ⟨"Reinterpret1", "xbsIndex_r4/Reinterpret", [
      ("force_arith_type", "on"), ("arith_type", "Signed  (2's comp)"), ("force_bin_pt", "on"),
      ("bin_pt", "data_width - 1")]⟩,
    ⟨"Slice", "xbsIndex_r4/Slice", [
      ("nbits", "coeff_width"), ("boolean_output", "off"), ("mode", "Lower Bit Location + Width"),
      ("bit1", "0"), ("base1", "MSB of Input"), ("bit0", "0"),
      ("base0", "LSB of Input"), ("dbl_ovrd", "off")]⟩,
    ⟨"Slice1", "xbsIndex_r4/Slice", [
      ("nbits", "0"), ("boolean_output", "off"), ("mode", "Two Bit Locations"),
      ("bit1", "0"), ("base1", "MSB of Input"), ("bit0", "coeff_width"),
      ("base0", "LSB of Input"), ("dbl_ovrd", "off")]⟩,
    ⟨"delay_bram", "casper_library_delays/delay_bram", [
      ("DelayLen", "delay"), ("bram_latency", "bram_latency"), ("use_dsp48", "off"),
      ("async", "off")]⟩,
    ⟨"sync_delay", "casper_library_delays/sync_delay", [("DelayLen", "delay")]⟩,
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

theorem ram_inventory (c : Config) :
    (generatedGraph c).ram = if c.D = 0 then bypassNetwork else bramNetwork c.D := rfl

theorem graph_structure (c : Config) :
    (generatedGraph c).inputs = [("din", 1), ("sync", 2), ("coeff", 3)] ∧
    (generatedGraph c).outputs =
      [("dout", 1), ("sync_out", 2), ("coeff_out", 3), ("taps_out", 4)] ∧
    (generatedGraph c).nodes =
      [("Mult", "xbsIndex_r4/Mult"), ("Reinterpret", "xbsIndex_r4/Reinterpret"),
       ("Reinterpret1", "xbsIndex_r4/Reinterpret"), ("Slice", "xbsIndex_r4/Slice"),
       ("Slice1", "xbsIndex_r4/Slice"), ("delay_bram", "casper_library_delays/delay_bram"),
       ("sync_delay", "casper_library_delays/sync_delay")] ∧
    (generatedGraph c).wires =
      [("sync", 1, "sync_delay", 1), ("din", 1, "delay_bram", 1),
       ("din", 1, "Reinterpret1", 1), ("Mult", 1, "taps_out", 1),
       ("delay_bram", 1, "dout", 1), ("sync_delay", 1, "sync_out", 1),
       ("Slice1", 1, "coeff_out", 1), ("Slice", 1, "Reinterpret", 1),
       ("Reinterpret", 1, "Mult", 2), ("Reinterpret1", 1, "Mult", 1),
       ("coeff", 1, "Slice", 1), ("coeff", 1, "Slice1", 1)] :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem graph_attributes_exact (c : Config) :
    (generatedGraph c).attributes =
      [("Mult", "precision", "Full"), ("Mult", "en", "off"),
       ("Mult", "pipeline", "on"), ("Mult", "optimum_pipeline", "off"),
       ("Mult", "arith_type", "Signed  (2's comp)"),
       ("Reinterpret", "force_arith_type", "on"),
       ("Reinterpret", "arith_type", "Signed  (2's comp)"),
       ("Reinterpret", "force_bin_pt", "on"),
       ("Reinterpret1", "force_arith_type", "on"),
       ("Reinterpret1", "arith_type", "Signed  (2's comp)"),
       ("Reinterpret1", "force_bin_pt", "on"),
       ("Slice", "mode", "Lower Bit Location + Width"),
       ("Slice", "bit0", "0"), ("Slice", "base0", "LSB of Input"),
       ("Slice", "boolean_output", "off"),
       ("Slice1", "mode", "Two Bit Locations"),
       ("Slice1", "bit1", "0"), ("Slice1", "base1", "MSB of Input"),
       ("Slice1", "bit0", "coeff_width"), ("Slice1", "base0", "LSB of Input"),
       ("Slice1", "boolean_output", "off"),
       ("delay_bram", "async", "off"), ("delay_bram", "use_dsp48", "off")] := rfl

theorem graph_wire_count (c : Config) : (generatedGraph c).wires.length = 12 := rfl

/-- No optional control port or asynchronous child branch is selected. -/
theorem graph_controls (c : Config) :
    (generatedGraph c).inputs.length = 3 ∧
    ("Mult", "en", "off") ∈ (generatedGraph c).attributes ∧
    ("delay_bram", "async", "off") ∈ (generatedGraph c).attributes ∧
    ("delay_bram", "use_dsp48", "off") ∈ (generatedGraph c).attributes := by
  simp [generatedGraph]

/-- Resolved effect of the only parent mask callback. -/
structure CallbackResult where
  parentLinkInactive : Bool
  useBehavioralHDL : Bool
  useEmbedded : Bool
  deriving DecidableEq, Repr

def applyCallback (hdl embedded : Bool) : CallbackResult := ⟨true, hdl, embedded⟩

theorem callback_contract (c : Config) :
    (applyCallback c.raw.useHDL c.raw.useEmbedded).parentLinkInactive = true ∧
    (applyCallback c.raw.useHDL c.raw.useEmbedded).useBehavioralHDL =
      (generatedGraph c).useHDL ∧
    (applyCallback c.raw.useHDL c.raw.useEmbedded).useEmbedded =
      (generatedGraph c).useEmbedded := ⟨rfl, rfl, rfl⟩

theorem graph_child_parameters (c : Config) (hd : 0 < c.D) :
    (generatedGraph c).ram = bramNetwork c.D ∧
    (generatedGraph c).dataDelay = c.D ∧
    (generatedGraph c).ramLatency = c.L ∧
    (generatedGraph c).ringLength + (generatedGraph c).ramLatency = c.D ∧
    1 < (generatedGraph c).ringLength ∧
    (generatedGraph c).counterTerminal + 1 = (generatedGraph c).ringLength ∧
    (generatedGraph c).multiplierLatency = c.M ∧
    (generatedGraph c).dataBits = c.N ∧
    (generatedGraph c).coefficientBits = c.C ∧
    (generatedGraph c).tailBits = c.K - c.C ∧
    (generatedGraph c).dataBP = c.raw.dataWidth - 1 ∧
    (generatedGraph c).coeffBP = c.raw.coeffFracWidth ∧
    (generatedGraph c).useHDL = c.raw.useHDL ∧
    (generatedGraph c).useEmbedded = c.raw.useEmbedded := by
  have hgt := c.delay_gt_latency hd
  have hne : c.D ≠ 0 := Nat.ne_of_gt hd
  simp only [generatedGraph, hne, ↓reduceIte, Config.R, Config.ramL, Config.inputBP, Config.coeffBP]
  exact ⟨trivial, trivial, trivial, by omega, by omega, by omega,
    trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem graph_bypass_parameters (c : Config) (hz : c.D = 0) :
    (generatedGraph c).ram = bypassNetwork ∧
    (generatedGraph c).dataDelay = 0 ∧
    (generatedGraph c).ramLatency = 0 ∧
    (generatedGraph c).ringLength = 0 ∧
    (generatedGraph c).counterTerminal = 0 ∧
    (generatedGraph c).multiplierLatency = c.M ∧
    (generatedGraph c).dataBits = c.N ∧
    (generatedGraph c).coefficientBits = c.C ∧
    (generatedGraph c).tailBits = c.K - c.C := by
  simp [generatedGraph, hz, Config.R, Config.ramL]

def zeroWord (width : Nat) : Word width := ⟨0, false, 0⟩

structure State (c : Config) where
  data : Casper.FirstTap.BramDelay.State c.R c.ramL (Nat × Word c.N)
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
  ⟨(d.map Prod.snd).getD (zeroWord c.N),
   if c.D = 0 then i.sync else decide (s.countdown = 1),
   ⟨coefficientTail c i.coeff.bits, false, 0⟩,
   p.map (fun event => ⟨event.2, true, c.productBP⟩),
   d.map Prod.fst, p.map Prod.fst, t⟩

def runCircuit (c : Config) (input : Nat → Input c) (t : Nat) : Output c :=
  observe c (execState c input t) t (input t)

theorem data_output_closed (c : Config) (input : Nat → Input c) (t : Nat) :
    (runCircuit c input t).dout =
      if c.D ≤ t then (input (t - c.D)).din else zeroWord c.N := by
  unfold runCircuit
  rw [execState_eq_stateAfter]
  change ((Casper.FirstTap.BramDelay.run c.R c.ramL
    (fun n => (n, (input n).din)) t).map Prod.snd).getD _ = _
  rw [Casper.FirstTap.BramDelay.run_closed, c.R_add_ramL]
  split <;> rfl

theorem data_origin_closed (c : Config) (input : Nat → Input c) (t : Nat) :
    (runCircuit c input t).dataOrigin =
      if c.D ≤ t then some (t - c.D) else none := by
  unfold runCircuit
  rw [execState_eq_stateAfter]
  change (Casper.FirstTap.BramDelay.run c.R c.ramL
    (fun n => (n, (input n).din)) t).map Prod.fst = _
  rw [Casper.FirstTap.BramDelay.run_closed, c.R_add_ramL]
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
  rfl

theorem coefficient_output_closed (c : Config) (input : Nat → Input c) (t : Nat) :
    (runCircuit c input t).coeffOut =
      ⟨BitVec.ofNat (c.K - c.C) ((input t).coeff.bits.toNat >>> c.C), false, 0⟩ ∧
    (runCircuit c input t).coeffOrigin = t := ⟨rfl, rfl⟩

/-- Independent input-history window; at `D = 0` simplifies to `(input t).sync = true`,
and at `D > 0` requires a quiet strictly intervening interval. -/
def SyncSpec (c : Config) (input : Nat → Input c) (t : Nat) : Prop :=
  c.D ≤ t ∧ (input (t - c.D)).sync = true ∧
    ∀ k, t - c.D < k → k < t → (input k).sync = false

theorem sync_contract (c : Config) (input : Nat → Input c) (t : Nat) :
    (runCircuit c input t).syncOut = true ↔ SyncSpec c input t := by
  rw [sync_output_closed, Casper.FirstTap.syncOutput_contract]
  by_cases hz : c.D = 0
  · simp only [Casper.FirstTap.SyncPulse, SyncSpec, hz, ↓reduceIte, Nat.zero_le,
      Nat.sub_zero, true_and]
    constructor
    · intro hs
      exact ⟨hs, fun k h1 h2 => by omega⟩
    · exact And.left
  · simp only [Casper.FirstTap.SyncPulse, SyncSpec, hz, ↓reduceIte]

/-- Exact `ceil(log2(d + 1))` for all `d : Nat`, including `d = 0`. -/
def syncCeilLog2 (d : Nat) : Nat := if d = 0 then 0 else d.log2 + 1

def syncBitWidth (c : Config) : Nat := max 2 (syncCeilLog2 c.D)

theorem sync_ceil_log2 (c : Config) :
    c.D + 1 ≤ 2 ^ syncCeilLog2 c.D ∧
    ∀ k, k < syncCeilLog2 c.D → 2 ^ k < c.D + 1 := by
  by_cases hz : c.D = 0
  · simp [syncCeilLog2, hz]
  · simp only [syncCeilLog2, hz, ↓reduceIte]
    constructor
    · have h : c.D < 2 ^ (c.D.log2 + 1) := Nat.lt_log2_self
      omega
    · intro k hk
      by_cases hn : 2 ^ k < c.D + 1
      · exact hn
      · have hpow : c.D < 2 ^ k := by omega
        have hl := (Nat.log2_lt hz).mpr hpow
        omega

theorem sync_counter_fits (c : Config) : c.D < 2 ^ syncBitWidth c := by
  have h := (sync_ceil_log2 c).1
  have hm : 2 ^ syncCeilLog2 c.D ≤ 2 ^ syncBitWidth c :=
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

theorem ram_ceil_log2 (c : Config) (hd : 0 < c.D) :
    c.D ≤ 2 ^ ((c.D - 1).log2 + 1) ∧
    ∀ k, k < (c.D - 1).log2 + 1 → 2 ^ k < c.D := by
  have hgt := c.delay_gt_latency hd
  constructor
  · have h : c.D - 1 < 2 ^ ((c.D - 1).log2 + 1) := Nat.lt_log2_self
    omega
  · intro k hk
    by_cases hn : 2 ^ k < c.D
    · exact hn
    · have hpow : c.D - 1 < 2 ^ k := by omega
      have hl := (Nat.log2_lt (by omega : c.D - 1 ≠ 0)).mpr hpow
      omega

theorem ram_counter_fits (c : Config) (hd : 0 < c.D) :
    c.D - c.L - 1 < 2 ^ ramBitWidth c ∧ c.D - c.L ≤ 2 ^ ramBitWidth c := by
  have hgt := c.delay_gt_latency hd
  have h := (ram_ceil_log2 c hd).1
  have hm : 2 ^ ((c.D - 1).log2 + 1) ≤ 2 ^ ramBitWidth c :=
    Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_max_right _ _)
  constructor <;> omega

/-- No call to the interpreter, state machine, RAM or multiplier occurs here. -/
def PublicContract (c : Config) (input : Nat → Input c) (t : Nat) (o : Output c) : Prop :=
  o.dout = (if c.D ≤ t then (input (t - c.D)).din else zeroWord c.N) ∧
  (o.syncOut = true ↔ SyncSpec c input t) ∧
  o.coeffOut =
    ⟨BitVec.ofNat (c.K - c.C) ((input t).coeff.bits.toNat >>> c.C), false, 0⟩ ∧
  o.tapsOut = (if c.M ≤ t then
    some ⟨arithmeticSpec c (input (t - c.M)), true, c.productBP⟩ else none) ∧
  o.dataOrigin = (if c.D ≤ t then some (t - c.D) else none) ∧
  o.productOrigin = (if c.M ≤ t then some (t - c.M) else none) ∧
  o.coeffOrigin = t

/-- Complete executable-to-independent-contract theorem for every legal
configuration (both BRAM and 0-delay bypass), without history bounds. -/
theorem complete_contract (c : Config) (input : Nat → Input c) (t : Nat) :
    PublicContract c input t (runCircuit c input t) :=
  ⟨data_output_closed c input t, sync_contract c input t,
   (coefficient_output_closed c input t).1, product_output_closed c input t,
   data_origin_closed c input t, product_origin_closed c input t,
   (coefficient_output_closed c input t).2⟩

/-- Independent specification of every register, logical RAM cell, address and
countdown value. At `c.D = 0`, `c.R = c.ramL = 0` (no BRAM cells). -/
def StateContract (c : Config) (input : Nat → Input c) (t : Nat) (s : State c) : Prop :=
  (∀ i : Fin c.R, s.data.memory i =
    if i.val < t then some (t - 1 - i.val, (input (t - 1 - i.val)).din) else none) ∧
  (∀ i : Fin c.ramL, s.data.outputPipe i =
    if i.val < t then
      some (if c.R ≤ t - 1 - i.val then
        some (t - 1 - i.val - c.R,
          (input (t - 1 - i.val - c.R)).din) else none)
    else none) ∧
  (∀ i : Fin c.M, s.mult i =
    if i.val < t then
      some (t - 1 - i.val, arithmeticSpec c (input (t - 1 - i.val))) else none) ∧
  s.data.pointer = t % c.R ∧
  s.countdown ≤ c.D ∧
  (∀ n, s.countdown = n + 1 ↔ ∃ k, k < t ∧ (input k).sync = true ∧
    (∀ j, k < j → j < t → (input j).sync = false) ∧ c.D + k = t + n)

theorem state_contract (c : Config) (input : Nat → Input c) (t : Nat) :
    StateContract c input t (execState c input t) := by
  rw [execState_eq_stateAfter]
  refine ⟨?_, ?_, ?_, rfl, ?_, ?_⟩
  · intro i
    exact Casper.FirstTap.BramDelay.memory_cells _ _ _ t i
  · intro i
    exact Casper.FirstTap.BramDelay.output_cells _ _ _ t i
  · intro i
    change (CasperLean.LastTapReal.Pipeline.states c.M
      (fun n => (n, datapath c (input n))) t) i = _
    rw [CasperLean.LastTapReal.Pipeline.states_closed]
    simp only [datapath_contract]
  · exact Casper.FirstTap.syncCounter_bound c.D (fun n => (input n).sync) t
  · intro n
    exact Casper.FirstTap.syncCounter_origin c.D (fun k => (input k).sync) t n

/-- Full-state and all-output contract for the actual composite interpreter. -/
theorem complete_model_contract (c : Config) (input : Nat → Input c) (t : Nat) :
    StateContract c input t (execState c input t) ∧
    PublicContract c input t (runCircuit c input t) :=
  ⟨state_contract c input t, complete_contract c input t⟩

theorem ram_pointer_in_range (c : Config) (hd : 0 < c.D) (input : Nat → Input c) (t : Nat) :
    (execState c input t).data.pointer < c.R := by
  rw [execState_eq_stateAfter]
  exact Casper.FirstTap.BramDelay.pointer_in_range _ _
    (by have h := c.R_ge_two hd; omega) _ t

def ringPointer (c : Config) (hd : 0 < c.D) (input : Nat → Input c) (t : Nat) : Fin c.R :=
  ⟨(execState c input t).data.pointer, ram_pointer_in_range c hd input t⟩

def physicalMemory (c : Config) (hd : 0 < c.D) (input : Nat → Input c) (t address : Nat) :
    Option (Nat × Word c.N) :=
  Casper.FirstTap.BramDelay.paddedCell (execState c input t).data.memory
    (ringPointer c hd input t) address

theorem ringPointer_step (c : Config) (hd : 0 < c.D) (input : Nat → Input c) (t : Nat) :
    ringPointer c hd input (t + 1) =
      Casper.FirstTap.BramDelay.advance (ringPointer c hd input t) := by
  apply Fin.ext
  rw [Casper.FirstTap.BramDelay.advance_mod]
  rfl

/-- Source RAM writes exactly one physical address, preserving all other
allocated locations, including addresses outside the count-limited ring. -/
theorem ram_single_write (c : Config) (hd : 0 < c.D) (input : Nat → Input c) (t address : Nat) :
    physicalMemory c hd input (t + 1) address =
      if address = (execState c input t).data.pointer then some (t, (input t).din)
      else physicalMemory c hd input t address := by
  unfold physicalMemory
  rw [ringPointer_step, state_transition]
  exact Casper.FirstTap.BramDelay.padded_write _ _ address _

/-- The primitive read sees the old value before the same-cycle write. -/
theorem ram_read_before_write (c : Config) (hd : 0 < c.D) (input : Nat → Input c) (t : Nat) :
    CasperLean.LastTapReal.Pipeline.read (execState c input t).data.memory
      (t, (input t).din) =
    physicalMemory c hd input t (execState c input t).data.pointer := by
  have h := ram_pointer_in_range c hd input t
  unfold physicalMemory Casper.FirstTap.BramDelay.paddedCell
  simp only [h, ↓reduceDIte]
  exact Casper.FirstTap.BramDelay.read_before_write _ (ringPointer c hd input t) _

theorem ram_unused_addresses (c : Config) (hd : 0 < c.D) (input : Nat → Input c)
    (t address : Nat) (h : c.R ≤ address) :
    physicalMemory c hd input t address = none :=
  Casper.FirstTap.BramDelay.padded_unvisited _ _ address h

theorem ram_all_addresses_initial (c : Config) (hd : 0 < c.D) (input : Nat → Input c) (address : Nat) :
    physicalMemory c hd input 0 address = none :=
  Casper.FirstTap.BramDelay.padded_initial _ address

def run (c : Config) (input : Nat → Input c) (clocks : Nat) : List (Output c) :=
  (List.range clocks).map (runCircuit c input)

theorem run_length (c : Config) (input : Nat → Input c) (clocks : Nat) :
    (run c input clocks).length = clocks := by simp [run]

theorem every_finite_prefix (c : Config) (input : Nat → Input c) (clocks : Nat) :
    ∀ t, t < clocks → PublicContract c input t (runCircuit c input t) := by
  intro t _
  exact complete_contract c input t

end Casper.TapReal

namespace Casper.TapReal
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

/-- Positive delays retrigger on intervening pulses. Only bypass is unconditional. -/
theorem sync (c : Config) (h : c.D = 0) : SyncContract (block c) 0 := by
  refine ⟨rfl, rfl, fun x => funext fun t => ?_⟩
  change (runCircuit c (encode c x) t).syncOut = (encode c x t).sync
  rw [sync_output_closed, h]
  rfl

end Simulink
end Casper.TapReal
