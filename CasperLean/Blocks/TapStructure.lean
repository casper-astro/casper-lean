import CasperLean.Blocks.TapGeometry

/-! Exact parent graph transcription and checked compilation of the represented topology.
All endpoint/port/settings literals are compared to the pinned XML by check_tap_source.py.
The compiler accepts only this topology; it does not claim to parse MATLAB/SLX in Lean. -/
namespace CasperLean.Tap

structure Node where
  name : String
  primitive : String
  inputs : Nat
  outputs : Nat
  deriving DecidableEq, Repr

abbrev Wire := String × Nat × String × Nat

def sourceNodes : List Node :=
  [⟨"din", "Inport", (0), (1)⟩,
   ⟨"sync", "Inport", (0), (1)⟩,
   ⟨"coeff", "Inport", (0), (1)⟩,
   ⟨"taps", "Inport", (0), (1)⟩,
   ⟨"Concat", "xbsIndex_r4/Concat", (2), (1)⟩,
   ⟨"Mult", "xbsIndex_r4/Mult", (2), (1)⟩,
   ⟨"Mult1", "xbsIndex_r4/Mult", (2), (1)⟩,
   ⟨"Reinterpret", "xbsIndex_r4/Reinterpret", (1), (1)⟩,
   ⟨"Slice", "xbsIndex_r4/Slice", (1), (1)⟩,
   ⟨"Slice1", "xbsIndex_r4/Slice", (1), (1)⟩,
   ⟨"c_to_ri", "casper_library_misc/c_to_ri", (1), (2)⟩,
   ⟨"delay_bram", "casper_library_delays/delay_bram", (1), (1)⟩,
   ⟨"ri_to_c", "SubSystem", (2), (1)⟩,
   ⟨"sync_delay", "casper_library_delays/sync_delay", (1), (1)⟩,
   ⟨"dout", "Outport", (1), (0)⟩,
   ⟨"sync_out", "Outport", (1), (0)⟩,
   ⟨"coeff_out", "Outport", (1), (0)⟩,
   ⟨"taps_out", "Outport", (1), (0)⟩]

theorem sourceNodes_exact :
    sourceNodes =
  [⟨"din", "Inport", (0), (1)⟩,
   ⟨"sync", "Inport", (0), (1)⟩,
   ⟨"coeff", "Inport", (0), (1)⟩,
   ⟨"taps", "Inport", (0), (1)⟩,
   ⟨"Concat", "xbsIndex_r4/Concat", (2), (1)⟩,
   ⟨"Mult", "xbsIndex_r4/Mult", (2), (1)⟩,
   ⟨"Mult1", "xbsIndex_r4/Mult", (2), (1)⟩,
   ⟨"Reinterpret", "xbsIndex_r4/Reinterpret", (1), (1)⟩,
   ⟨"Slice", "xbsIndex_r4/Slice", (1), (1)⟩,
   ⟨"Slice1", "xbsIndex_r4/Slice", (1), (1)⟩,
   ⟨"c_to_ri", "casper_library_misc/c_to_ri", (1), (2)⟩,
   ⟨"delay_bram", "casper_library_delays/delay_bram", (1), (1)⟩,
   ⟨"ri_to_c", "SubSystem", (2), (1)⟩,
   ⟨"sync_delay", "casper_library_delays/sync_delay", (1), (1)⟩,
   ⟨"dout", "Outport", (1), (0)⟩,
   ⟨"sync_out", "Outport", (1), (0)⟩,
   ⟨"coeff_out", "Outport", (1), (0)⟩,
   ⟨"taps_out", "Outport", (1), (0)⟩] := rfl

def sourceWires : List Wire :=
  [("Reinterpret", 1, "Mult", 2),
   ("Reinterpret", 1, "Mult1", 2),
   ("Slice", 1, "Reinterpret", 1),
   ("Slice1", 1, "coeff_out", 1),
   ("coeff", 1, "Slice1", 1),
   ("coeff", 1, "Slice", 1),
   ("Concat", 1, "taps_out", 1),
   ("taps", 1, "Concat", 2),
   ("sync_delay", 1, "sync_out", 1),
   ("sync", 1, "sync_delay", 1),
   ("Mult1", 1, "ri_to_c", 1),
   ("Mult", 1, "ri_to_c", 2),
   ("ri_to_c", 1, "Concat", 1),
   ("c_to_ri", 1, "Mult1", 1),
   ("c_to_ri", 2, "Mult", 1),
   ("din", 1, "delay_bram", 1),
   ("din", 1, "c_to_ri", 1),
   ("delay_bram", 1, "dout", 1)]

theorem sourceWires_exact :
    sourceWires =
  [("Reinterpret", 1, "Mult", 2),
   ("Reinterpret", 1, "Mult1", 2),
   ("Slice", 1, "Reinterpret", 1),
   ("Slice1", 1, "coeff_out", 1),
   ("coeff", 1, "Slice1", 1),
   ("coeff", 1, "Slice", 1),
   ("Concat", 1, "taps_out", 1),
   ("taps", 1, "Concat", 2),
   ("sync_delay", 1, "sync_out", 1),
   ("sync", 1, "sync_delay", 1),
   ("Mult1", 1, "ri_to_c", 1),
   ("Mult", 1, "ri_to_c", 2),
   ("ri_to_c", 1, "Concat", 1),
   ("c_to_ri", 1, "Mult1", 1),
   ("c_to_ri", 2, "Mult", 1),
   ("din", 1, "delay_bram", 1),
   ("din", 1, "c_to_ri", 1),
   ("delay_bram", 1, "dout", 1)] := rfl

def sourceSettings : List (String × String × String) :=
  [("Concat", "num_inputs", "2"),
   ("Mult", "precision", "Full"),
   ("Mult", "en", "off"),
   ("Mult", "latency", "mult_latency"),
   ("Mult", "pipeline", "on"),
   ("Mult", "optimum_pipeline", "off"),
   ("Mult1", "precision", "Full"),
   ("Mult1", "en", "off"),
   ("Mult1", "latency", "mult_latency"),
   ("Mult1", "pipeline", "on"),
   ("Mult1", "optimum_pipeline", "off"),
   ("Reinterpret", "force_arith_type", "on"),
   ("Reinterpret", "arith_type", "Signed  (2's comp)"),
   ("Reinterpret", "force_bin_pt", "on"),
   ("Reinterpret", "bin_pt", "coeff_frac_width"),
   ("Slice", "nbits", "coeff_width"),
   ("Slice", "mode", "Lower Bit Location + Width"),
   ("Slice", "bit0", "0"),
   ("Slice", "base0", "LSB of Input"),
   ("Slice1", "mode", "Two Bit Locations"),
   ("Slice1", "bit1", "0"),
   ("Slice1", "base1", "MSB of Input"),
   ("Slice1", "bit0", "coeff_width"),
   ("Slice1", "base0", "LSB of Input"),
   ("c_to_ri", "n_bits", "data_width"),
   ("c_to_ri", "bin_pt", "data_width-1"),
   ("delay_bram", "DelayLen", "delay"),
   ("delay_bram", "bram_latency", "bram_latency"),
   ("delay_bram", "use_dsp48", "off"),
   ("delay_bram", "async", "off"),
   ("sync_delay", "DelayLen", "delay")]

theorem sourceSettings_exact :
    sourceSettings =
  [("Concat", "num_inputs", "2"),
   ("Mult", "precision", "Full"),
   ("Mult", "en", "off"),
   ("Mult", "latency", "mult_latency"),
   ("Mult", "pipeline", "on"),
   ("Mult", "optimum_pipeline", "off"),
   ("Mult1", "precision", "Full"),
   ("Mult1", "en", "off"),
   ("Mult1", "latency", "mult_latency"),
   ("Mult1", "pipeline", "on"),
   ("Mult1", "optimum_pipeline", "off"),
   ("Reinterpret", "force_arith_type", "on"),
   ("Reinterpret", "arith_type", "Signed  (2's comp)"),
   ("Reinterpret", "force_bin_pt", "on"),
   ("Reinterpret", "bin_pt", "coeff_frac_width"),
   ("Slice", "nbits", "coeff_width"),
   ("Slice", "mode", "Lower Bit Location + Width"),
   ("Slice", "bit0", "0"),
   ("Slice", "base0", "LSB of Input"),
   ("Slice1", "mode", "Two Bit Locations"),
   ("Slice1", "bit1", "0"),
   ("Slice1", "base1", "MSB of Input"),
   ("Slice1", "bit0", "coeff_width"),
   ("Slice1", "base0", "LSB of Input"),
   ("c_to_ri", "n_bits", "data_width"),
   ("c_to_ri", "bin_pt", "data_width-1"),
   ("delay_bram", "DelayLen", "delay"),
   ("delay_bram", "bram_latency", "bram_latency"),
   ("delay_bram", "use_dsp48", "off"),
   ("delay_bram", "async", "off"),
   ("sync_delay", "DelayLen", "delay")] := rfl


abbrev Setting := String × String × String

structure Child where
  name : String
  nodes : List Node
  wires : List Wire
  settings : List Setting
  deriving DecidableEq

def parentExtras : List Setting :=
  [("din", "Port", "1"),
   ("sync", "Port", "2"),
   ("coeff", "Port", "3"),
   ("taps", "Port", "4"),
   ("Concat", "dbl_ovrd", "off"),
   ("Concat", "block_type", "concat"),
   ("Mult", "arith_type", "Signed  (2's comp)"),
   ("Mult", "n_bits", "8"),
   ("Mult", "bin_pt", "2"),
   ("Mult", "quantization", "Truncate"),
   ("Mult", "overflow", "Wrap"),
   ("Mult", "use_behavioral_HDL", "off"),
   ("Mult", "opt", "Speed"),
   ("Mult", "use_embedded", "on"),
   ("Mult", "dbl_ovrd", "off"),
   ("Mult", "use_rpm", "on"),
   ("Mult", "block_type", "mult"),
   ("Mult1", "arith_type", "Signed  (2's comp)"),
   ("Mult1", "n_bits", "8"),
   ("Mult1", "bin_pt", "2"),
   ("Mult1", "quantization", "Truncate"),
   ("Mult1", "overflow", "Wrap"),
   ("Mult1", "use_behavioral_HDL", "off"),
   ("Mult1", "opt", "Speed"),
   ("Mult1", "use_embedded", "on"),
   ("Mult1", "dbl_ovrd", "off"),
   ("Mult1", "use_rpm", "on"),
   ("Mult1", "block_type", "mult"),
   ("Reinterpret", "block_type", "reinterpret"),
   ("Slice", "boolean_output", "off"),
   ("Slice", "bit1", "0"),
   ("Slice", "base1", "MSB of Input"),
   ("Slice", "dbl_ovrd", "off"),
   ("Slice", "block_type", "slice"),
   ("Slice1", "nbits", "0"),
   ("Slice1", "boolean_output", "off"),
   ("Slice1", "dbl_ovrd", "off"),
   ("Slice1", "block_type", "slice"),
   ("dout", "Port", "1"),
   ("sync_out", "Port", "2"),
   ("coeff_out", "Port", "3"),
   ("taps_out", "Port", "4")]

theorem parentExtras_exact :
    parentExtras =
  [("din", "Port", "1"),
   ("sync", "Port", "2"),
   ("coeff", "Port", "3"),
   ("taps", "Port", "4"),
   ("Concat", "dbl_ovrd", "off"),
   ("Concat", "block_type", "concat"),
   ("Mult", "arith_type", "Signed  (2's comp)"),
   ("Mult", "n_bits", "8"),
   ("Mult", "bin_pt", "2"),
   ("Mult", "quantization", "Truncate"),
   ("Mult", "overflow", "Wrap"),
   ("Mult", "use_behavioral_HDL", "off"),
   ("Mult", "opt", "Speed"),
   ("Mult", "use_embedded", "on"),
   ("Mult", "dbl_ovrd", "off"),
   ("Mult", "use_rpm", "on"),
   ("Mult", "block_type", "mult"),
   ("Mult1", "arith_type", "Signed  (2's comp)"),
   ("Mult1", "n_bits", "8"),
   ("Mult1", "bin_pt", "2"),
   ("Mult1", "quantization", "Truncate"),
   ("Mult1", "overflow", "Wrap"),
   ("Mult1", "use_behavioral_HDL", "off"),
   ("Mult1", "opt", "Speed"),
   ("Mult1", "use_embedded", "on"),
   ("Mult1", "dbl_ovrd", "off"),
   ("Mult1", "use_rpm", "on"),
   ("Mult1", "block_type", "mult"),
   ("Reinterpret", "block_type", "reinterpret"),
   ("Slice", "boolean_output", "off"),
   ("Slice", "bit1", "0"),
   ("Slice", "base1", "MSB of Input"),
   ("Slice", "dbl_ovrd", "off"),
   ("Slice", "block_type", "slice"),
   ("Slice1", "nbits", "0"),
   ("Slice1", "boolean_output", "off"),
   ("Slice1", "dbl_ovrd", "off"),
   ("Slice1", "block_type", "slice"),
   ("dout", "Port", "1"),
   ("sync_out", "Port", "2"),
   ("coeff_out", "Port", "3"),
   ("taps_out", "Port", "4")] := rfl

def packChild : Child :=
  ⟨"ri_to_c",
   [⟨"re", "Inport", 0, 1⟩,
   ⟨"im", "Inport", 0, 1⟩,
   ⟨"Concat", "xbsIndex_r4/Concat", 2, 1⟩,
   ⟨"Reinterpret", "xbsIndex_r4/Reinterpret", 1, 1⟩,
   ⟨"Reinterpret1", "xbsIndex_r4/Reinterpret", 1, 1⟩,
   ⟨"c", "Outport", 1, 0⟩],
   [("im", 1, "Reinterpret1", 1),
   ("Concat", 1, "c", 1),
   ("re", 1, "Reinterpret", 1),
   ("Reinterpret1", 1, "Concat", 2),
   ("Reinterpret", 1, "Concat", 1)],
   [("re", "Port", "1"),
   ("im", "Port", "2"),
   ("Concat", "num_inputs", "2"),
   ("Concat", "dbl_ovrd", "off"),
   ("Concat", "block_type", "concat"),
   ("Reinterpret", "force_arith_type", "on"),
   ("Reinterpret", "arith_type", "Unsigned"),
   ("Reinterpret", "force_bin_pt", "on"),
   ("Reinterpret", "bin_pt", "0"),
   ("Reinterpret", "block_type", "reinterpret"),
   ("Reinterpret1", "force_arith_type", "on"),
   ("Reinterpret1", "arith_type", "Unsigned"),
   ("Reinterpret1", "force_bin_pt", "on"),
   ("Reinterpret1", "bin_pt", "0"),
   ("Reinterpret1", "block_type", "reinterpret"),
   ("c", "Port", "1")]⟩

theorem packChild_exact :
    packChild =
  ⟨"ri_to_c",
   [⟨"re", "Inport", 0, 1⟩,
   ⟨"im", "Inport", 0, 1⟩,
   ⟨"Concat", "xbsIndex_r4/Concat", 2, 1⟩,
   ⟨"Reinterpret", "xbsIndex_r4/Reinterpret", 1, 1⟩,
   ⟨"Reinterpret1", "xbsIndex_r4/Reinterpret", 1, 1⟩,
   ⟨"c", "Outport", 1, 0⟩],
   [("im", 1, "Reinterpret1", 1),
   ("Concat", 1, "c", 1),
   ("re", 1, "Reinterpret", 1),
   ("Reinterpret1", 1, "Concat", 2),
   ("Reinterpret", 1, "Concat", 1)],
   [("re", "Port", "1"),
   ("im", "Port", "2"),
   ("Concat", "num_inputs", "2"),
   ("Concat", "dbl_ovrd", "off"),
   ("Concat", "block_type", "concat"),
   ("Reinterpret", "force_arith_type", "on"),
   ("Reinterpret", "arith_type", "Unsigned"),
   ("Reinterpret", "force_bin_pt", "on"),
   ("Reinterpret", "bin_pt", "0"),
   ("Reinterpret", "block_type", "reinterpret"),
   ("Reinterpret1", "force_arith_type", "on"),
   ("Reinterpret1", "arith_type", "Unsigned"),
   ("Reinterpret1", "force_bin_pt", "on"),
   ("Reinterpret1", "bin_pt", "0"),
   ("Reinterpret1", "block_type", "reinterpret"),
   ("c", "Port", "1")]⟩ := rfl

def splitChild : Child :=
  ⟨"c_to_ri",
   [⟨"c", "Inport", 0, 1⟩,
   ⟨"force_im", "xbsIndex_r4/Reinterpret", 1, 1⟩,
   ⟨"force_re", "xbsIndex_r4/Reinterpret", 1, 1⟩,
   ⟨"slice_im", "xbsIndex_r4/Slice", 1, 1⟩,
   ⟨"slice_re", "xbsIndex_r4/Slice", 1, 1⟩,
   ⟨"re", "Outport", 1, 0⟩,
   ⟨"im", "Outport", 1, 0⟩],
   [("c", 1, "slice_im", 1),
   ("c", 1, "slice_re", 1),
   ("force_im", 1, "im", 1),
   ("force_re", 1, "re", 1),
   ("slice_im", 1, "force_im", 1),
   ("slice_re", 1, "force_re", 1)],
   [("c", "Port", "1"),
   ("force_im", "force_arith_type", "on"),
   ("force_im", "arith_type", "Signed  (2's comp)"),
   ("force_im", "force_bin_pt", "on"),
   ("force_im", "bin_pt", "bin_pt"),
   ("force_im", "block_type", "reinterpret"),
   ("force_re", "force_arith_type", "on"),
   ("force_re", "arith_type", "Signed  (2's comp)"),
   ("force_re", "force_bin_pt", "on"),
   ("force_re", "bin_pt", "bin_pt"),
   ("force_re", "block_type", "reinterpret"),
   ("slice_im", "nbits", "n_bits"),
   ("slice_im", "boolean_output", "off"),
   ("slice_im", "mode", "Lower Bit Location + Width"),
   ("slice_im", "bit1", "0"),
   ("slice_im", "base1", "MSB of Input"),
   ("slice_im", "bit0", "0"),
   ("slice_im", "base0", "LSB of Input"),
   ("slice_im", "dbl_ovrd", "off"),
   ("slice_im", "block_type", "slice"),
   ("slice_re", "nbits", "n_bits"),
   ("slice_re", "boolean_output", "off"),
   ("slice_re", "mode", "Upper Bit Location + Width"),
   ("slice_re", "bit1", "0"),
   ("slice_re", "base1", "MSB of Input"),
   ("slice_re", "bit0", "0"),
   ("slice_re", "base0", "LSB of Input"),
   ("slice_re", "dbl_ovrd", "off"),
   ("slice_re", "block_type", "slice"),
   ("re", "Port", "1"),
   ("im", "Port", "2")]⟩

theorem splitChild_exact :
    splitChild =
  ⟨"c_to_ri",
   [⟨"c", "Inport", 0, 1⟩,
   ⟨"force_im", "xbsIndex_r4/Reinterpret", 1, 1⟩,
   ⟨"force_re", "xbsIndex_r4/Reinterpret", 1, 1⟩,
   ⟨"slice_im", "xbsIndex_r4/Slice", 1, 1⟩,
   ⟨"slice_re", "xbsIndex_r4/Slice", 1, 1⟩,
   ⟨"re", "Outport", 1, 0⟩,
   ⟨"im", "Outport", 1, 0⟩],
   [("c", 1, "slice_im", 1),
   ("c", 1, "slice_re", 1),
   ("force_im", 1, "im", 1),
   ("force_re", 1, "re", 1),
   ("slice_im", 1, "force_im", 1),
   ("slice_re", 1, "force_re", 1)],
   [("c", "Port", "1"),
   ("force_im", "force_arith_type", "on"),
   ("force_im", "arith_type", "Signed  (2's comp)"),
   ("force_im", "force_bin_pt", "on"),
   ("force_im", "bin_pt", "bin_pt"),
   ("force_im", "block_type", "reinterpret"),
   ("force_re", "force_arith_type", "on"),
   ("force_re", "arith_type", "Signed  (2's comp)"),
   ("force_re", "force_bin_pt", "on"),
   ("force_re", "bin_pt", "bin_pt"),
   ("force_re", "block_type", "reinterpret"),
   ("slice_im", "nbits", "n_bits"),
   ("slice_im", "boolean_output", "off"),
   ("slice_im", "mode", "Lower Bit Location + Width"),
   ("slice_im", "bit1", "0"),
   ("slice_im", "base1", "MSB of Input"),
   ("slice_im", "bit0", "0"),
   ("slice_im", "base0", "LSB of Input"),
   ("slice_im", "dbl_ovrd", "off"),
   ("slice_im", "block_type", "slice"),
   ("slice_re", "nbits", "n_bits"),
   ("slice_re", "boolean_output", "off"),
   ("slice_re", "mode", "Upper Bit Location + Width"),
   ("slice_re", "bit1", "0"),
   ("slice_re", "base1", "MSB of Input"),
   ("slice_re", "bit0", "0"),
   ("slice_re", "base0", "LSB of Input"),
   ("slice_re", "dbl_ovrd", "off"),
   ("slice_re", "block_type", "slice"),
   ("re", "Port", "1"),
   ("im", "Port", "2")]⟩ := rfl

def syncChild : Child :=
  ⟨"sync_delay",
   [⟨"In", "Inport", 0, 1⟩,
   ⟨"Constant", "xbsIndex_r4/Constant", 0, 1⟩,
   ⟨"Constant1", "xbsIndex_r4/Constant", 0, 1⟩,
   ⟨"Constant2", "xbsIndex_r4/Constant", 0, 1⟩,
   ⟨"Constant3", "xbsIndex_r4/Constant", 0, 1⟩,
   ⟨"Counter", "xbsIndex_r4/Counter", 3, 1⟩,
   ⟨"Logical", "xbsIndex_r4/Logical", 2, 1⟩,
   ⟨"Mux", "xbsIndex_r4/Mux", 3, 1⟩,
   ⟨"Relational", "xbsIndex_r4/Relational", 2, 1⟩,
   ⟨"Relational1", "xbsIndex_r4/Relational", 2, 1⟩,
   ⟨"warn period Logical0", "xbsReplacements_r4/Warning", 0, 0⟩,
   ⟨"warn period Relational10", "xbsReplacements_r4/Warning", 0, 0⟩,
   ⟨"Out", "Outport", 1, 0⟩],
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
   ("Mux", 1, "Out", 1)],
   [("In", "Port", "1"),
   ("Constant", "const", "1"),
   ("Constant", "gui_display_data_type", "Fixed-point"),
   ("Constant", "arith_type", "Unsigned"),
   ("Constant", "n_bits", "BitWidth"),
   ("Constant", "bin_pt", "0"),
   ("Constant", "preci_type", "Single"),
   ("Constant", "exp_width", "8"),
   ("Constant", "frac_width", "24"),
   ("Constant", "explicit_period", "on"),
   ("Constant", "period", "1"),
   ("Constant", "dbl_ovrd", "off"),
   ("Constant", "block_type", "constant"),
   ("Constant1", "const", "0"),
   ("Constant1", "gui_display_data_type", "Fixed-point"),
   ("Constant1", "arith_type", "Unsigned"),
   ("Constant1", "n_bits", "BitWidth"),
   ("Constant1", "bin_pt", "0"),
   ("Constant1", "preci_type", "Single"),
   ("Constant1", "exp_width", "8"),
   ("Constant1", "frac_width", "24"),
   ("Constant1", "explicit_period", "on"),
   ("Constant1", "period", "1"),
   ("Constant1", "dbl_ovrd", "off"),
   ("Constant1", "block_type", "constant"),
   ("Constant2", "const", "DelayLen"),
   ("Constant2", "gui_display_data_type", "Fixed-point"),
   ("Constant2", "arith_type", "Unsigned"),
   ("Constant2", "n_bits", "BitWidth"),
   ("Constant2", "bin_pt", "0"),
   ("Constant2", "preci_type", "Single"),
   ("Constant2", "exp_width", "8"),
   ("Constant2", "frac_width", "24"),
   ("Constant2", "explicit_period", "on"),
   ("Constant2", "period", "1"),
   ("Constant2", "dbl_ovrd", "off"),
   ("Constant2", "block_type", "constant"),
   ("Constant3", "const", "UseCounter"),
   ("Constant3", "gui_display_data_type", "Fixed-point"),
   ("Constant3", "arith_type", "Unsigned"),
   ("Constant3", "n_bits", "1"),
   ("Constant3", "bin_pt", "0"),
   ("Constant3", "preci_type", "Single"),
   ("Constant3", "exp_width", "8"),
   ("Constant3", "frac_width", "24"),
   ("Constant3", "explicit_period", "on"),
   ("Constant3", "period", "1"),
   ("Constant3", "dbl_ovrd", "off"),
   ("Constant3", "block_type", "constant"),
   ("Counter", "cnt_type", "Free Running"),
   ("Counter", "cnt_to", "Inf"),
   ("Counter", "operation", "Down"),
   ("Counter", "start_count", "0"),
   ("Counter", "cnt_by_val", "1"),
   ("Counter", "arith_type", "Unsigned"),
   ("Counter", "n_bits", "BitWidth"),
   ("Counter", "bin_pt", "0"),
   ("Counter", "load_pin", "on"),
   ("Counter", "rst", "off"),
   ("Counter", "en", "on"),
   ("Counter", "explicit_period", "on"),
   ("Counter", "period", "1"),
   ("Counter", "use_behavioral_HDL", "off"),
   ("Counter", "implementation", "Fabric"),
   ("Counter", "use_rpm", "on"),
   ("Counter", "dbl_ovrd", "off"),
   ("Counter", "block_type", "counter"),
   ("Logical", "logical_function", "OR"),
   ("Logical", "inputs", "2"),
   ("Logical", "en", "off"),
   ("Logical", "latency", "0"),
   ("Logical", "precision", "Full"),
   ("Logical", "arith_type", "Unsigned"),
   ("Logical", "n_bits", "8"),
   ("Logical", "bin_pt", "2"),
   ("Logical", "align_bp", "on"),
   ("Logical", "dbl_ovrd", "off"),
   ("Logical", "block_type", "logical"),
   ("Mux", "inputs", "2"),
   ("Mux", "en", "off"),
   ("Mux", "latency", "0"),
   ("Mux", "precision", "Full"),
   ("Mux", "arith_type", "Signed  (2's comp)"),
   ("Mux", "n_bits", "8"),
   ("Mux", "bin_pt", "2"),
   ("Mux", "quantization", "Truncate"),
   ("Mux", "overflow", "Wrap"),
   ("Mux", "dbl_ovrd", "off"),
   ("Mux", "block_type", "mux"),
   ("Relational", "mode", "a=b"),
   ("Relational", "op_type", "Bool"),
   ("Relational", "en", "off"),
   ("Relational", "latency", "0"),
   ("Relational", "dbl_ovrd", "off"),
   ("Relational", "block_type", "relational"),
   ("Relational1", "mode", "a!=b"),
   ("Relational1", "op_type", "Bool"),
   ("Relational1", "en", "off"),
   ("Relational1", "latency", "0"),
   ("Relational1", "dbl_ovrd", "off"),
   ("Relational1", "block_type", "relational"),
   ("warn period Logical0", "period", "1"),
   ("warn period Relational10", "period", "1"),
   ("Out", "Port", "1")]⟩

theorem syncChild_exact :
    syncChild =
  ⟨"sync_delay",
   [⟨"In", "Inport", 0, 1⟩,
   ⟨"Constant", "xbsIndex_r4/Constant", 0, 1⟩,
   ⟨"Constant1", "xbsIndex_r4/Constant", 0, 1⟩,
   ⟨"Constant2", "xbsIndex_r4/Constant", 0, 1⟩,
   ⟨"Constant3", "xbsIndex_r4/Constant", 0, 1⟩,
   ⟨"Counter", "xbsIndex_r4/Counter", 3, 1⟩,
   ⟨"Logical", "xbsIndex_r4/Logical", 2, 1⟩,
   ⟨"Mux", "xbsIndex_r4/Mux", 3, 1⟩,
   ⟨"Relational", "xbsIndex_r4/Relational", 2, 1⟩,
   ⟨"Relational1", "xbsIndex_r4/Relational", 2, 1⟩,
   ⟨"warn period Logical0", "xbsReplacements_r4/Warning", 0, 0⟩,
   ⟨"warn period Relational10", "xbsReplacements_r4/Warning", 0, 0⟩,
   ⟨"Out", "Outport", 1, 0⟩],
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
   ("Mux", 1, "Out", 1)],
   [("In", "Port", "1"),
   ("Constant", "const", "1"),
   ("Constant", "gui_display_data_type", "Fixed-point"),
   ("Constant", "arith_type", "Unsigned"),
   ("Constant", "n_bits", "BitWidth"),
   ("Constant", "bin_pt", "0"),
   ("Constant", "preci_type", "Single"),
   ("Constant", "exp_width", "8"),
   ("Constant", "frac_width", "24"),
   ("Constant", "explicit_period", "on"),
   ("Constant", "period", "1"),
   ("Constant", "dbl_ovrd", "off"),
   ("Constant", "block_type", "constant"),
   ("Constant1", "const", "0"),
   ("Constant1", "gui_display_data_type", "Fixed-point"),
   ("Constant1", "arith_type", "Unsigned"),
   ("Constant1", "n_bits", "BitWidth"),
   ("Constant1", "bin_pt", "0"),
   ("Constant1", "preci_type", "Single"),
   ("Constant1", "exp_width", "8"),
   ("Constant1", "frac_width", "24"),
   ("Constant1", "explicit_period", "on"),
   ("Constant1", "period", "1"),
   ("Constant1", "dbl_ovrd", "off"),
   ("Constant1", "block_type", "constant"),
   ("Constant2", "const", "DelayLen"),
   ("Constant2", "gui_display_data_type", "Fixed-point"),
   ("Constant2", "arith_type", "Unsigned"),
   ("Constant2", "n_bits", "BitWidth"),
   ("Constant2", "bin_pt", "0"),
   ("Constant2", "preci_type", "Single"),
   ("Constant2", "exp_width", "8"),
   ("Constant2", "frac_width", "24"),
   ("Constant2", "explicit_period", "on"),
   ("Constant2", "period", "1"),
   ("Constant2", "dbl_ovrd", "off"),
   ("Constant2", "block_type", "constant"),
   ("Constant3", "const", "UseCounter"),
   ("Constant3", "gui_display_data_type", "Fixed-point"),
   ("Constant3", "arith_type", "Unsigned"),
   ("Constant3", "n_bits", "1"),
   ("Constant3", "bin_pt", "0"),
   ("Constant3", "preci_type", "Single"),
   ("Constant3", "exp_width", "8"),
   ("Constant3", "frac_width", "24"),
   ("Constant3", "explicit_period", "on"),
   ("Constant3", "period", "1"),
   ("Constant3", "dbl_ovrd", "off"),
   ("Constant3", "block_type", "constant"),
   ("Counter", "cnt_type", "Free Running"),
   ("Counter", "cnt_to", "Inf"),
   ("Counter", "operation", "Down"),
   ("Counter", "start_count", "0"),
   ("Counter", "cnt_by_val", "1"),
   ("Counter", "arith_type", "Unsigned"),
   ("Counter", "n_bits", "BitWidth"),
   ("Counter", "bin_pt", "0"),
   ("Counter", "load_pin", "on"),
   ("Counter", "rst", "off"),
   ("Counter", "en", "on"),
   ("Counter", "explicit_period", "on"),
   ("Counter", "period", "1"),
   ("Counter", "use_behavioral_HDL", "off"),
   ("Counter", "implementation", "Fabric"),
   ("Counter", "use_rpm", "on"),
   ("Counter", "dbl_ovrd", "off"),
   ("Counter", "block_type", "counter"),
   ("Logical", "logical_function", "OR"),
   ("Logical", "inputs", "2"),
   ("Logical", "en", "off"),
   ("Logical", "latency", "0"),
   ("Logical", "precision", "Full"),
   ("Logical", "arith_type", "Unsigned"),
   ("Logical", "n_bits", "8"),
   ("Logical", "bin_pt", "2"),
   ("Logical", "align_bp", "on"),
   ("Logical", "dbl_ovrd", "off"),
   ("Logical", "block_type", "logical"),
   ("Mux", "inputs", "2"),
   ("Mux", "en", "off"),
   ("Mux", "latency", "0"),
   ("Mux", "precision", "Full"),
   ("Mux", "arith_type", "Signed  (2's comp)"),
   ("Mux", "n_bits", "8"),
   ("Mux", "bin_pt", "2"),
   ("Mux", "quantization", "Truncate"),
   ("Mux", "overflow", "Wrap"),
   ("Mux", "dbl_ovrd", "off"),
   ("Mux", "block_type", "mux"),
   ("Relational", "mode", "a=b"),
   ("Relational", "op_type", "Bool"),
   ("Relational", "en", "off"),
   ("Relational", "latency", "0"),
   ("Relational", "dbl_ovrd", "off"),
   ("Relational", "block_type", "relational"),
   ("Relational1", "mode", "a!=b"),
   ("Relational1", "op_type", "Bool"),
   ("Relational1", "en", "off"),
   ("Relational1", "latency", "0"),
   ("Relational1", "dbl_ovrd", "off"),
   ("Relational1", "block_type", "relational"),
   ("warn period Logical0", "period", "1"),
   ("warn period Relational10", "period", "1"),
   ("Out", "Port", "1")]⟩ := rfl

def bypassChild : Child :=
  ⟨"delay_bram",
   [⟨"din", "built-in/inport", 0, 1⟩, ⟨"dout", "built-in/outport", 1, 0⟩],
   [("din", 1, "dout", 1)],
   [("din", "Port", "1"), ("din", "Position", "[40 113 70 127]"),
    ("dout", "Port", "1"), ("dout", "Position", "[240 113 270 127]")]⟩

theorem bypassChild_exact :
    bypassChild =
  ⟨"delay_bram",
   [⟨"din", "built-in/inport", 0, 1⟩, ⟨"dout", "built-in/outport", 1, 0⟩],
   [("din", 1, "dout", 1)],
   [("din", "Port", "1"), ("din", "Position", "[40 113 70 127]"),
    ("dout", "Port", "1"), ("dout", "Position", "[240 113 270 127]")]⟩ := rfl

def ramChild (d : Nat) : Child :=
  ⟨"delay_bram",
   [⟨"din", "built-in/inport", 0, 1⟩, ⟨"constant", "xbsIndex_r4/Constant", 0, 1⟩,
    ⟨"counter", "xbsIndex_r4/Counter", 0, 1⟩, ⟨"ram", "xbsIndex_r4/Single Port RAM", 3, 1⟩,
    ⟨"dout", "built-in/outport", 1, 0⟩],
   [("counter", 1, "ram", 1), ("din", 1, "ram", 2), ("constant", 1, "ram", 3),
    ("ram", 1, "dout", 1)],
   [("din", "Port", "1"), ("din", "Position", "[40 113 70 127]"),
    ("constant", "gui_display_data_type", "Boolean"), ("constant", "arith_type", "Boolean"),
    ("constant", "n_bits", "1"), ("constant", "bin_pt", "0"), ("constant", "const", "1"),
    ("constant", "explicit_period", "on"), ("constant", "period", "1"),
    ("constant", "Position", "[95 148 130 172]"),
    ("counter", "cnt_type", "Count Limited"), ("counter", "operation", "Up"),
    ("counter", "cnt_to", "double(DelayLen) - double(bram_latency) - 1"),
    ("counter", "start_count", "0"), ("counter", "cnt_by_val", "1"),
    ("counter", "en", "off"), ("counter", "use_behavioral_HDL", "on"),
    ("counter", "n_bits", toString (Geometry.ramWidth d)), ("counter", "bin_pt", "0"),
    ("counter", "use_rpm", "off"), ("counter", "implementation", "Fabric"),
    ("counter", "Position", "[95 64 130 96]"), ("counter", "rst", "off"),
    ("counter", "load_pin", "off"),
    ("ram", "depth", "2^" ++ toString (Geometry.ramWidth d)), ("ram", "initVector", "0"),
    ("ram", "distributed_mem", "Block RAM"), ("ram", "write_mode", "Read Before Write"),
    ("ram", "en", "off"), ("ram", "optimize", "Area"), ("ram", "latency", "double(bram_latency)"),
    ("ram", "Position", "[150 62 215 178]"),
    ("dout", "Port", "1"), ("dout", "Position", "[240 113 270 127]")]⟩

theorem ramChild_exact (d : Nat) :
    ramChild d =
  ⟨"delay_bram",
   [⟨"din", "built-in/inport", 0, 1⟩, ⟨"constant", "xbsIndex_r4/Constant", 0, 1⟩,
    ⟨"counter", "xbsIndex_r4/Counter", 0, 1⟩, ⟨"ram", "xbsIndex_r4/Single Port RAM", 3, 1⟩,
    ⟨"dout", "built-in/outport", 1, 0⟩],
   [("counter", 1, "ram", 1), ("din", 1, "ram", 2), ("constant", 1, "ram", 3),
    ("ram", 1, "dout", 1)],
   [("din", "Port", "1"), ("din", "Position", "[40 113 70 127]"),
    ("constant", "gui_display_data_type", "Boolean"), ("constant", "arith_type", "Boolean"),
    ("constant", "n_bits", "1"), ("constant", "bin_pt", "0"), ("constant", "const", "1"),
    ("constant", "explicit_period", "on"), ("constant", "period", "1"),
    ("constant", "Position", "[95 148 130 172]"),
    ("counter", "cnt_type", "Count Limited"), ("counter", "operation", "Up"),
    ("counter", "cnt_to", "double(DelayLen) - double(bram_latency) - 1"),
    ("counter", "start_count", "0"), ("counter", "cnt_by_val", "1"),
    ("counter", "en", "off"), ("counter", "use_behavioral_HDL", "on"),
    ("counter", "n_bits", toString (Geometry.ramWidth d)), ("counter", "bin_pt", "0"),
    ("counter", "use_rpm", "off"), ("counter", "implementation", "Fabric"),
    ("counter", "Position", "[95 64 130 96]"), ("counter", "rst", "off"),
    ("counter", "load_pin", "off"),
    ("ram", "depth", "2^" ++ toString (Geometry.ramWidth d)), ("ram", "initVector", "0"),
    ("ram", "distributed_mem", "Block RAM"), ("ram", "write_mode", "Read Before Write"),
    ("ram", "en", "off"), ("ram", "optimize", "Area"), ("ram", "latency", "double(bram_latency)"),
    ("ram", "Position", "[150 62 215 178]"),
    ("dout", "Port", "1"), ("dout", "Position", "[240 113 270 127]")]⟩ := rfl

def childInventory (r : RawConfig) : List Child :=
  [splitChild, if r.delay = 0 then bypassChild else ramChild r.delay.toNat, packChild, syncChild]

def onOff (flag : Bool) : String := if flag then "on" else "off"

def maskWrites (r : RawConfig) : List Setting :=
  [("tap", "LinkStatus", "inactive"),
   ("Mult", "use_embedded", onOff r.useEmbedded), ("Mult", "use_behavioral_HDL", onOff r.useHDL),
   ("Mult1", "use_embedded", onOff r.useEmbedded), ("Mult1", "use_behavioral_HDL", onOff r.useHDL)]

def hdlCallback (hdl embedded : Bool) : Bool × List Bool :=
  (if hdl then false else embedded, [true,true,true,true,true,true,true,!hdl])

theorem implementation_callback (r : RawConfig) :
    hdlCallback true r.useEmbedded = (false, [true,true,true,true,true,true,true,false]) ∧
    hdlCallback false r.useEmbedded = (r.useEmbedded, [true,true,true,true,true,true,true,true]) ∧
    maskWrites r = [("tap", "LinkStatus", "inactive"),
      ("Mult", "use_embedded", if r.useEmbedded then "on" else "off"),
      ("Mult", "use_behavioral_HDL", if r.useHDL then "on" else "off"),
      ("Mult1", "use_embedded", if r.useEmbedded then "on" else "off"),
      ("Mult1", "use_behavioral_HDL", if r.useHDL then "on" else "off")] := by
  exact ⟨rfl,rfl,rfl⟩

structure Graph where
  raw : RawConfig
  nodes : List Node
  wires : List Wire
  settings : List Setting
  writes : List Setting
  children : List Child
  deriving DecidableEq

def sourceGraph (r : RawConfig) : Graph :=
  ⟨r, sourceNodes, sourceWires, sourceSettings ++ parentExtras, maskWrites r, childInventory r⟩

def wellRouted (g : Graph) : Bool :=
  g.wires.all fun (src, sp, dst, dp) =>
    g.nodes.any (fun n => n.name == src && 0 < sp && sp ≤ n.outputs) &&
    g.nodes.any (fun n => n.name == dst && 0 < dp && dp ≤ n.inputs)

theorem source_structure (r : RawConfig) :
    (sourceGraph r).nodes.length = 18 ∧ (sourceGraph r).wires.length = 18 ∧
    (sourceGraph r).settings = sourceSettings ++ parentExtras ∧
    (sourceGraph r).writes = maskWrites r ∧ wellRouted (sourceGraph r) = true ∧
    (sourceGraph r).children =
      [splitChild, if r.delay = 0 then bypassChild else ramChild r.delay.toNat, packChild, syncChild] := by
  exact ⟨rfl,rfl,rfl,rfl,by simp [sourceGraph, wellRouted, sourceNodes, sourceWires],rfl⟩

/-- Exact ordered canonical graph. This is stricter than the editor's reuse test. -/
def compileGraph (g : Graph) : Option Config :=
  match resolve g.raw with
  | .ready c =>
      if g.nodes = sourceNodes ∧ g.wires = sourceWires ∧
          g.settings = sourceSettings ++ parentExtras ∧ g.writes = maskWrites g.raw ∧
          g.children = childInventory g.raw ∧ wellRouted g = true then some c else none
  | _ => none

theorem compile_source (c : Config) : compileGraph (sourceGraph c.raw) = some c := by
  have hr : wellRouted (sourceGraph c.raw) = true := (source_structure _).2.2.2.2.1
  unfold compileGraph
  rw [show (sourceGraph c.raw).raw = c.raw from rfl, resolve_ready]
  exact ite_eq_left ⟨rfl,rfl,rfl,rfl,rfl,hr⟩

theorem compiled_inventory (g : Graph) (c : Config) (h : compileGraph g = some c) :
    g.nodes = sourceNodes ∧ g.wires = sourceWires ∧
    g.settings = sourceSettings ++ parentExtras ∧ g.writes = maskWrites g.raw ∧
    g.children = childInventory g.raw ∧ wellRouted g = true := by
  unfold compileGraph at h
  split at h
  · split at h
    · assumption
    · contradiction
  · contradiction

theorem compile_rejects_drift (g : Graph)
    (bad : g.nodes ≠ sourceNodes ∨ g.wires ≠ sourceWires ∨
      g.settings ≠ sourceSettings ++ parentExtras ∨ g.writes ≠ maskWrites g.raw ∨
      g.children ≠ childInventory g.raw ∨ wellRouted g ≠ true) : compileGraph g = none := by
  cases h : compileGraph g with
  | none => rfl
  | some c =>
    obtain ⟨n,w,s,m,i,u⟩ := compiled_inventory g c h
    rcases bad with a|a|a|a|a|a <;> contradiction

theorem compile_rejects_child (g : Graph) (i : Nat) (child expected : Child)
    (actual : g.children[i]? = some child)
    (wanted : (childInventory g.raw)[i]? = some expected)
    (bad : child.name ≠ expected.name ∨ child.nodes ≠ expected.nodes ∨
      child.wires ≠ expected.wires ∨ child.settings ≠ expected.settings) :
    compileGraph g = none := by
  apply compile_rejects_drift
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
  intro he
  rw [he, wanted] at actual
  cases Option.some.inj actual
  simp at bad

theorem compile_zero (r : RawConfig) (hz : r.delay = 0) (hp : r.Primitives) :
    compileGraph (sourceGraph r) = some (bypassConfig r hz hp) :=
  compile_source (bypassConfig r hz hp)

theorem zero_delay_routing (r : RawConfig) (hz : r.delay = 0) :
    drawDecision r.delay r.bramLatency = .bypass ∧
    wellRouted (sourceGraph r) = true ∧
    ⟨"delay_bram", "casper_library_delays/delay_bram", 1, 1⟩ ∈ (sourceGraph r).nodes ∧
    ("din", 1, "delay_bram", 1) ∈ (sourceGraph r).wires ∧
    ("delay_bram", 1, "dout", 1) ∈ (sourceGraph r).wires ∧
    (sourceGraph r).children = [splitChild, bypassChild, packChild, syncChild] ∧
    bypassChild.nodes = [⟨"din", "built-in/inport", 0, 1⟩, ⟨"dout", "built-in/outport", 1, 0⟩] ∧
    bypassChild.wires = [("din", 1, "dout", 1)] := by
  refine ⟨(draw_bypass_iff _ _).mpr hz, (source_structure _).2.2.2.2.1, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · change _ ∈ sourceNodes
    decide
  · change _ ∈ sourceWires
    decide
  · change _ ∈ sourceWires
    decide
  · simp [sourceGraph, childInventory, hz]

theorem compile_source_error (g : Graph) (reason : Diagnostic)
    (h : drawDecision g.raw.delay g.raw.bramLatency = .sourceError reason) :
    compileGraph g = none := by simp [compileGraph, source_error_priority _ _ h]

theorem compile_unresolved (g : Graph) (h : ¬g.raw.Operational) : compileGraph g = none := by
  have hn := mt (ready_iff g.raw).mp h
  cases he : resolve g.raw with
  | ready c => exact (hn ⟨c,he⟩).elim
  | _ => simp [compileGraph, he]

/-- Exact public port order; the remaining internal ports are child interfaces. -/
def inputPorts : List String := ["din", "sync", "coeff", "taps"]
def outputPorts : List String := ["dout", "sync_out", "coeff_out", "taps_out"]

theorem public_interface :
    inputPorts.length = 4 ∧ outputPorts.length = 4 ∧
    inputPorts = ["din", "sync", "coeff", "taps"] ∧
    outputPorts = ["dout", "sync_out", "coeff_out", "taps_out"] := by decide

namespace Mask

/-- Destination state observed by restore_input, including a live foreign driver. -/
inductive Line where
  | absent
  | dangling
  | driven (source : String)
  deriving DecidableEq

inductive Edit where
  | remove (dest : String)
  | connect (src dest : String)
  deriving DecidableEq

def restoreInput (src dest : String) (line : Line) : Line × List Edit :=
  match line with
  | .driven _ => (line,[])
  | .dangling => (.driven src,[.remove dest,.connect src dest])
  | .absent => (.driven src,[.connect src dest])

def restoreTap (a b : Line) : Line × Line × List Edit :=
  let left := restoreInput "din/1" "delay_bram/1" a
  let right := restoreInput "delay_bram/1" "dout/1" b
  (left.1,right.1,left.2 ++ right.2)

theorem restore_contract (src dest live : String) :
    restoreInput src dest .absent = (.driven src,[.connect src dest]) ∧
    restoreInput src dest .dangling = (.driven src,[.remove dest,.connect src dest]) ∧
    restoreInput src dest (.driven live) = (.driven live,[]) ∧
    restoreTap .dangling .absent =
      (.driven "din/1",.driven "delay_bram/1",
       [.remove "delay_bram/1",.connect "din/1" "delay_bram/1",.connect "delay_bram/1" "dout/1"]) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem repair_parent (a b : Line)
    (ha : ∀ src, a = .driven src → src = "din/1")
    (hb : ∀ src, b = .driven src → src = "delay_bram/1") :
    (restoreTap a b).1 = .driven "din/1" ∧ (restoreTap a b).2.1 = .driven "delay_bram/1" := by
  cases a <;> cases b <;> simp_all [restoreTap, restoreInput]

/-- A successful graph inspection reports whether the existing graph matches,
has an available resize, or requires reconstruction. The second rollback
observation follows inspection and possible recovery. -/
inductive Inspection where
  | matches
  | resize
  | rebuild
  deriving DecidableEq

inductive Action where
  | wrongMask
  | reentry
  | invalid (error : Diagnostic)
  | emptyMaskError
  | cached
  | checkGraph
  | pendingError
  | munge
  | resize
  | invalidate
  | deleteLines
  | place (child : Child)
  | restore (edits : List Edit)
  | clean
  | save (args : Args)
  deriving DecidableEq

structure Editor where
  correctMask : Bool
  active : Bool
  emptyError : Bool
  pending : Bool
  inspection : Inspection
  stillPending : Bool
  left : Line
  right : Line
  previous : Saved

def redraw (e : Editor) (d : Int) (key : Args) : List Action :=
  let repairs := Action.restore (restoreTap e.left e.right).2.2
  if d > 0 && e.inspection != .rebuild then
    [.checkGraph,.munge] ++ (if e.inspection == .matches then [] else [.resize]) ++
      [repairs,.save key]
  else if e.stillPending then [.checkGraph,.pendingError]
  else [.checkGraph,.munge,.invalidate,.deleteLines,
    .place (if d = 0 then bypassChild else ramChild d.toNat),repairs,.clean,.save key]

/-- Symbolic execution trace for the tap's ordered, evaluated scalar arguments.
An error in an editor API itself is outside this successful-call semantics. -/
def initializeTap (hash : Hash) (e : Editor) (d b : Int) (dc bc : String) : List Action :=
  if !e.correctMask then [.wrongMask]
  else if e.active then [.reentry]
  else
    let args := callbackArgs (scalar dc d) (scalar bc b)
    let values := readArgs args
    match validateValues values.1 values.2.1 with
    | .sourceError reason => [.invalid reason]
    | _ =>
      let exactTiming := timing d b dc bc
      let key := stateArgs (tapChild "off" "delay_bram" "block" "tap") args exactTiming
      if e.emptyError then [.emptyMaskError]
      else if bramHit hash e.previous key exactTiming && !e.pending then [.cached]
      else redraw e d key

theorem dispatch (hash : Hash) (e : Editor) (d b : Int) (dc bc : String) :
    initializeTap hash e d b dc bc =
      if !e.correctMask then [.wrongMask]
      else if e.active then [.reentry]
      else match validateValues (scalar dc d) (scalar bc b) with
        | .sourceError reason => [.invalid reason]
        | _ =>
          if e.emptyError then [.emptyMaskError]
          else if bramHit hash e.previous (tapKey d b dc bc) (timing d b dc bc) && !e.pending
            then [.cached] else redraw e d (tapKey d b dc bc) := by
  unfold initializeTap
  simp only [callback_lookup]
  rfl

/-- The class and value of the first invalid operand determine the error,
even when the editor has a cache hit or a rollback pending. -/
theorem char_latency_rejected (hash : Hash) (e : Editor)
    (ok : e.correctMask = true) (first : e.active = false) :
    initializeTap hash e 67 65 "double" "char" = [.invalid .nonnegativeLatency] := by
  rw [dispatch,ok,first]
  rfl

theorem char_depth_rejected (hash : Hash) (e : Editor)
    (ok : e.correctMask = true) (first : e.active = false) :
    initializeTap hash e 65 64 "char" "double" = [.invalid .depth] := by
  rw [dispatch,ok,first]
  rfl

theorem diagnostic_before_cache (hash : Hash) (e : Editor)
    (ok : e.correctMask = true) (first : e.active = false)
    (d b : Int) (dc bc : String) (depth : dc ∈ scalarClasses) (latency : bc ∈ scalarClasses)
    (hd : 0 < d) (hd' : d ≤ 9007199254740992)
    (hb : 0 < b) (hb' : b ≤ 9007199254740992) (short : d ≤ b+1) :
    initializeTap hash e d b dc bc = [.invalid (.shortRing
      ("delay_bram_init: delay value (" ++ toString d ++ ") must exceed BRAM latency (" ++
       toString b ++ ") by at least two clocks."))] := by
  rw [dispatch,validate_scalars d b dc bc depth latency,short_ring_diagnostic d b hd hd' hb hb' short,ok,first]
  rfl

theorem zero_redraw (hash : Hash) (e : Editor) (b : Int) (dc bc : String)
    (depth : dc ∈ scalarClasses) (ok : e.correctMask = true) (first : e.active = false) (valid : e.emptyError = false)
    (miss : bramHit hash e.previous (tapKey 0 b dc bc) (num 0) = false ∨ e.pending = true)
    (recovered : e.stillPending = false) :
    initializeTap hash e 0 b dc bc =
      [.checkGraph,.munge,.invalidate,.deleteLines,.place bypassChild,
       .restore (restoreTap e.left e.right).2.2,.clean,.save (tapKey 0 b dc bc)] := by
  rw [dispatch,validate_zero dc depth,ok,first,valid]
  rcases miss with hm | hm <;> simp [redraw,timing,hm,recovered]

theorem positive_redraw (e : Editor) (d : Int) (hd : d > 0) (xs : Args) :
    redraw e d xs =
      match e.inspection with
      | .matches => [.checkGraph,.munge,.restore (restoreTap e.left e.right).2.2,.save xs]
      | .resize => [.checkGraph,.munge,.resize,.restore (restoreTap e.left e.right).2.2,.save xs]
      | .rebuild =>
        if e.stillPending then [.checkGraph,.pendingError]
        else [.checkGraph,.munge,.invalidate,.deleteLines,.place (ramChild d.toNat),
          .restore (restoreTap e.left e.right).2.2,.clean,.save xs] := by
  cases hi : e.inspection <;> simp [redraw,hd,hi,Int.ne_of_gt hd]

/-- Search results are already filtered by block type and name. -/
def directHandles (parent : String) (hits : List (String × Nat)) : List Nat :=
  ((hits.filter fun x => x.1 == parent).map Prod.snd).eraseDups.mergeSort

def childPath (parent name : String) : String := parent ++ "/" ++ String.ofList (name.toList.flatMap fun c => if c.toNat = 47 then [c,c] else [c])

theorem reuse_identity :
    directHandles "a/din" [("a",1),("a/din",7),("a/din",7),("a/x",2)] = [7] ∧
    directHandles "a" [("a",3),("a",1)] = [1,3] ∧
    childPath "a/b" "x/y" = "a/b/x//y" := by
  have one : [7].mergeSort = ([7] : List Nat) := by rw [List.mergeSort_singleton]
  have two : [3,1].mergeSort = ([1,3] : List Nat) := by rw [List.mergeSort_pair]; rfl
  exact ⟨one, two, by decide⟩

theorem fresh_hit (hash : Hash) (d b : Int) (dc bc : String) :
    bramHit hash (saveState hash false (tapKey d b dc bc)) (tapKey d b dc bc)
      (timing d b dc bc) = true := by
  rw [hit_iff]
  refine ⟨⟨num 3,rfl,by decide⟩,rfl,rfl, timing d b dc bc, ?_, ?_⟩
  · rfl
  · unfold timing
    split
    · simp [isequal,isequaln,hasNaN,row,chars]
    · decide

theorem fresh_zero_cached (hash : Hash) (e : Editor) (b : Int) (dc bc : String)
    (depth : dc ∈ scalarClasses) (ok : e.correctMask = true) (first : e.active = false) (valid : e.emptyError = false)
    (clear : e.pending = false)
    (hit : e.previous = saveState hash false (tapKey 0 b dc bc)) :
    initializeTap hash e 0 b dc bc = [.cached] := by
  rw [dispatch,validate_zero dc depth,ok,first,valid,hit,fresh_hit,clear]
  rfl

theorem pending_blocks_zero (hash : Hash) (e : Editor) (b : Int) (dc bc : String)
    (depth : dc ∈ scalarClasses) (ok : e.correctMask = true) (first : e.active = false) (valid : e.emptyError = false)
    (pending : e.pending = true) (stuck : e.stillPending = true) :
    initializeTap hash e 0 b dc bc = [.checkGraph,.pendingError] := by
  rw [dispatch,validate_zero dc depth,ok,first,valid,pending]
  simp [redraw,stuck]

end Mask

end CasperLean.Tap
