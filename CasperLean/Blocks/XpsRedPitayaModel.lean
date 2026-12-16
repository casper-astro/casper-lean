import CasperLean.Blocks.XpsRedPitayaClock
import CasperLean.Blocks.XpsRedPitayaInfrastructure

/-! Resolved source-call semantics for the exact pinned RED_PITAYA platform.
External tools, analog primitives and binary64 rounding are separate boundaries.
All interface literals below preserve source order and explicit call arguments. -/
namespace CasperLean.XpsRedPitaya

def sourceRevision : String := "399af2dbf3766648359443b6389f79f72bb1368b"
def catalogEntry : String := "xps_library/Platforms/RED_PITAYA"
def sourceSID : String := "262:263"
def publicInputPorts : List String := []
def publicOutputPorts : List String := []

inductive Hardware where
  | bits10 | bits14
  deriving DecidableEq

inductive ClockSource where
  | system | adc
  deriving DecidableEq

inductive SynthTool where
  | leonardo | synplify | synplifyPro | xst
  deriving DecidableEq

/-- Special values retain nonfinite inputs and the sign of negative zero. -/
inductive Scalar where
  | finite (value : Rat)
  | negativeZero | positiveInfinity | negativeInfinity | nan
  deriving DecidableEq

structure Config where
  hardware : Hardware
  clockSource : ClockSource
  clockRate : Scalar
  /-- Legacy raw-text parse observation, retained for API compatibility only. -/
  vmcRate : Scalar
  rawRate : String
  samplePeriod : Scalar
  synthesisTool : SynthTool
  fullPath : String
  hdlRoot : String
  deriving DecidableEq

def defaultConfig : Config :=
  ⟨.bits10, .system, .finite 125, .finite 125, "125", .finite 1, .xst,
    "design/RED_PITAYA", "jasper_library/hdl_sources"⟩

def hardwareName : Hardware → String
  | .bits10 => "RED_PITAYA_10"
  | .bits14 => "RED_PITAYA_14"

def yamlName : Hardware → String
  | .bits10 => "red_pitaya_10.yaml"
  | .bits14 => "red_pitaya_14.yaml"

def clockName : ClockSource → String
  | .system => "sys_clk"
  | .adc => "adc_clk"

def synthesisLabel : SynthTool → String
  | .leonardo => "Leonardo Spectrum"
  | .synplify => "Synplify"
  | .synplifyPro => "Synplify Pro"
  | .xst => "XST"

def phases : List String := ["", "90", "180", "270"]
def clockRequirements (s : ClockSource) : List String :=
  phases.map fun phase => clockName s ++ phase
def userClocks : List String := ["user_clk", "user_clk90", "user_clk180", "user_clk270"]
def userAssignments (s : ClockSource) : List (String × String) :=
  userClocks.zip (clockRequirements s)

def userResetAssignments (s : ClockSource) : List (String × String) :=
  [("user_rst", match s with | .system => "sys_rst" | .adc => "adc_rst")]

def platformProvides : List String :=
  ["sys_clk", "sys_clk90", "sys_clk180", "sys_clk270",
   "adc_clk", "adc_clk90", "adc_clk180", "adc_clk270"]
def blockProvides : List String :=
  ["axil_clk", "adc_clk", "adc_clk90", "adc_clk180", "adc_clk270", "dac_clk",
   "sys_clk", "sys_clk90", "sys_clk180", "sys_clk270"]
def blockSources : List String :=
  ["infrastructure/red_pitaya.v", "utils/cdc_synchroniser.vhd", "red_pitaya", "sys_block"]
def keptSignals : List String :=
  ["sys_clk", "user_clk", "user_clk90", "user_clk180", "user_clk270", "sys_clk"]

structure PinGroup where
  name : String
  standard : String
  locations : List String
  deriving DecidableEq

def pins10 : List PinGroup := [
  ⟨"ADC_DATA_IN1", "LVCMOS18", ["W14", "Y14", "W13", "V12", "V13", "T14", "T15", "V15", "T16", "V16"]⟩,
  ⟨"ADC_DATA_IN2", "LVCMOS18", ["R19", "T20", "T19", "U20", "V20", "W20", "W19", "Y19", "W18", "Y18"]⟩,
  ⟨"ADC_CLK_IN_P", "LVCMOS18", ["U18"]⟩,
  ⟨"ADC_CLK_IN_N", "LVCMOS18", ["U19"]⟩,
  ⟨"ADC_CLK_STB_OUT", "LVCMOS18", ["V18"]⟩,
  ⟨"FCLK_P", "LVCMOS18", ["N20"]⟩,
  ⟨"FCLK_N", "LVCMOS18", ["P20"]⟩,
  ⟨"led", "LVCMOS33", ["F16", "F17", "G15", "H15", "K14", "G14", "J15", "J14"]⟩,
  ⟨"gpio", "LVCMOS33", ["G17", "G18", "H16", "H17", "J18", "H18", "K17", "K18", "L14", "L15", "L16", "L17", "K16", "J16", "M14", "M15"]⟩,
  ⟨"DAC_DATA_OUT", "LVCMOS33", ["K19", "J19", "J20", "H20", "G19", "G20", "F19", "F20", "D20", "D19"]⟩,
  ⟨"DAC_IQWRT", "LVCMOS33", ["M17"]⟩,
  ⟨"DAC_IQSEL", "LVCMOS33", ["N16"]⟩,
  ⟨"DAC_IQCLK", "LVCMOS33", ["M18"]⟩,
  ⟨"DAC_IQRESET", "LVCMOS33", ["N15"]⟩,
  ⟨"FIXED_IO_ddr_vrp", "SSTL15_T_DCI", ["H5"]⟩,
  ⟨"FIXED_IO_ddr_vrn", "SSTL15_T_DCI", ["G5"]⟩,
  ⟨"DDR_we_n", "SSTL15", ["M5"]⟩,
  ⟨"DDR_RAS_n", "SSTL15", ["P4"]⟩,
  ⟨"DDR_ODT", "SSTL15", ["N5"]⟩,
  ⟨"DDR_reset_n", "SSTL15", ["B4"]⟩,
  ⟨"DDR_DQS_p", "DIFF_SSTL15_T_DCI", ["C2", "G2", "R2", "W5"]⟩,
  ⟨"DDR_DQS_n", "DIFF_SSTL15_T_DCI", ["B2", "F2", "T2", "W4"]⟩,
  ⟨"DDR_DQ", "SSTL15_T_DCI", ["C3", "B3", "A2", "A4", "D3", "D1", "C1", "E1", "E2", "E3", "G3", "H3", "J3", "H2", "H1", "J1", "P1", "P3", "R3", "R1", "T4", "U4", "U2", "U3", "V1", "Y3", "W1", "Y4", "Y2", "W3", "V2", "V3"]⟩,
  ⟨"DDR_DM", "DIFF_SSTL15_T_DCI", ["A1", "F1", "T1", "Y1"]⟩,
  ⟨"DDR_CS_n", "SSTL15", ["N1"]⟩,
  ⟨"DDR_CKE", "SSTL15", ["N3"]⟩,
  ⟨"DDR_Ck_p", "SSTL15", ["L2"]⟩,
  ⟨"DDR_Ck_n", "SSTL15", ["M2"]⟩,
  ⟨"DDR_CAS_n", "SSTL15", ["P5"]⟩,
  ⟨"DDR_ba", "DIFF_SSTL15", ["L5", "R4", "J5"]⟩,
  ⟨"DDR_Addr", "SSTL15", ["N2", "K2", "M3", "K3", "M4", "L1", "L4", "K4", "K1", "J4", "F5", "G4", "E4", "D4", "F4"]⟩,
  ⟨"FIXED_IO_ps_porb", "LVCMOS33", ["C7"]⟩,
  ⟨"FIXED_IO_ps_srstb", "LVCMOS33", ["B10"]⟩,
  ⟨"FIXED_IO_ps_clk", "LVCMOS33", ["E7"]⟩]

def pins14 : List PinGroup := [
  ⟨"ADC_DATA_IN1", "LVCMOS18", ["Y17", "W16", "Y16", "W15", "W14", "Y14", "W13", "V12", "V13", "T14", "T15", "V15", "T16", "V16"]⟩,
  ⟨"ADC_DATA_IN2", "LVCMOS18", ["R18", "P16", "P18", "N17", "R19", "T20", "T19", "U20", "V20", "W20", "W19", "Y19", "W18", "Y18"]⟩,
  ⟨"ADC_CLK_IN_P", "LVCMOS18", ["U18"]⟩,
  ⟨"ADC_CLK_IN_N", "LVCMOS18", ["U19"]⟩,
  ⟨"ADC_CLK_STB_OUT", "LVCMOS18", ["V18"]⟩,
  ⟨"FCLK_P", "LVCMOS18", ["N20"]⟩,
  ⟨"FCLK_N", "LVCMOS18", ["P20"]⟩,
  ⟨"led", "LVCMOS33", ["F16", "F17", "G15", "H15", "K14", "G14", "J15", "J14", "E6", "D8"]⟩,
  ⟨"gpio", "LVCMOS33", ["G17", "G18", "H16", "H17", "J18", "H18", "K17", "K18", "L14", "L15", "L16", "L17", "K16", "J16", "M14", "M15"]⟩,
  ⟨"DAC_DATA_OUT", "LVCMOS33", ["M19", "M20", "L19", "L20", "K19", "J19", "J20", "H20", "G19", "G20", "F19", "F20", "D20", "D19"]⟩,
  ⟨"DAC_IQWRT", "LVCMOS33", ["M17"]⟩,
  ⟨"DAC_IQSEL", "LVCMOS33", ["N16"]⟩,
  ⟨"DAC_IQCLK", "LVCMOS33", ["M18"]⟩,
  ⟨"DAC_IQRESET", "LVCMOS33", ["N15"]⟩,
  ⟨"FIXED_IO_ddr_vrp", "SSTL15_T_DCI", ["H5"]⟩,
  ⟨"FIXED_IO_ddr_vrn", "SSTL15_T_DCI", ["G5"]⟩,
  ⟨"DDR_we_n", "SSTL15", ["M5"]⟩,
  ⟨"DDR_RAS_n", "SSTL15", ["P4"]⟩,
  ⟨"DDR_ODT", "SSTL15", ["N5"]⟩,
  ⟨"DDR_reset_n", "SSTL15", ["B4"]⟩,
  ⟨"DDR_DQS_p", "DIFF_SSTL15_T_DCI", ["C2", "G2", "R2", "W5"]⟩,
  ⟨"DDR_DQS_n", "DIFF_SSTL15_T_DCI", ["B2", "F2", "T2", "W4"]⟩,
  ⟨"DDR_DQ", "SSTL15_T_DCI", ["C3", "B3", "A2", "A4", "D3", "D1", "C1", "E1", "E2", "E3", "G3", "H3", "J3", "H2", "H1", "J1", "P1", "P3", "R3", "R1", "T4", "U4", "U2", "U3", "V1", "Y3", "W1", "Y4", "Y2", "W3", "V2", "V3"]⟩,
  ⟨"DDR_DM", "DIFF_SSTL15_T_DCI", ["A1", "F1", "T1", "Y1"]⟩,
  ⟨"DDR_CS_n", "SSTL15", ["N1"]⟩,
  ⟨"DDR_CKE", "SSTL15", ["N3"]⟩,
  ⟨"DDR_Ck_p", "SSTL15", ["L2"]⟩,
  ⟨"DDR_Ck_n", "SSTL15", ["M2"]⟩,
  ⟨"DDR_CAS_n", "SSTL15", ["P5"]⟩,
  ⟨"DDR_ba", "DIFF_SSTL15", ["L5", "R4", "J5"]⟩,
  ⟨"DDR_Addr", "SSTL15", ["N2", "K2", "M3", "K3", "M4", "L1", "L4", "K4", "K1", "J4", "F5", "G4", "E4", "D4", "F4"]⟩,
  ⟨"FIXED_IO_ps_porb", "LVCMOS33", ["C7"]⟩,
  ⟨"FIXED_IO_ps_srstb", "LVCMOS33", ["B10"]⟩,
  ⟨"FIXED_IO_ps_clk", "LVCMOS33", ["E7"]⟩]

def pins : Hardware → List PinGroup
  | .bits10 => pins10
  | .bits14 => pins14

structure PortCall where
  instanceName : String
  name : String
  signal : String
  direction : Option String
  width : Nat
  parentPort : Bool
  parentSignal : Bool
  deriving DecidableEq

def platformPortCalls : List PortCall := [
  ⟨"red_pitaya_bd_inst", "axil_clk", "axil_clk", none, 0, false, true⟩,
  ⟨"red_pitaya_bd_inst", "axil_rst", "axil_rst", none, 0, false, true⟩,
  ⟨"red_pitaya_bd_inst", "axil_rst_n", "axil_rst_n", none, 0, false, true⟩,
  ⟨"red_pitaya_bd_inst", "FIXED_IO_ddr_vrp", "FIXED_IO_ddr_vrp", some "inout", 0, true, true⟩,
  ⟨"red_pitaya_bd_inst", "FIXED_IO_ddr_vrn", "FIXED_IO_ddr_vrn", some "inout", 0, true, true⟩,
  ⟨"red_pitaya_bd_inst", "DDR_we_n", "DDR_we_n", some "inout", 0, true, true⟩,
  ⟨"red_pitaya_bd_inst", "DDR_RAS_n", "DDR_RAS_n", some "inout", 1, true, true⟩,
  ⟨"red_pitaya_bd_inst", "DDR_ODT", "DDR_ODT", some "inout", 0, true, true⟩,
  ⟨"red_pitaya_bd_inst", "DDR_reset_n", "DDR_reset_n", some "inout", 0, true, true⟩,
  ⟨"red_pitaya_bd_inst", "DDR_DQS_p", "DDR_DQS_p", some "inout", 4, true, true⟩,
  ⟨"red_pitaya_bd_inst", "DDR_DQS_n", "DDR_DQS_n", some "inout", 4, true, true⟩,
  ⟨"red_pitaya_bd_inst", "DDR_DQ", "DDR_DQ", some "inout", 32, true, true⟩,
  ⟨"red_pitaya_bd_inst", "DDR_DM", "DDR_DM", some "inout", 4, true, true⟩,
  ⟨"red_pitaya_bd_inst", "DDR_CS_n", "DDR_CS_n", some "inout", 0, true, true⟩,
  ⟨"red_pitaya_bd_inst", "DDR_CKE", "DDR_CKE", some "inout", 0, true, true⟩,
  ⟨"red_pitaya_bd_inst", "DDR_Ck_p", "DDR_Ck_p", some "inout", 0, true, true⟩,
  ⟨"red_pitaya_bd_inst", "DDR_Ck_n", "DDR_Ck_n", some "inout", 0, true, true⟩,
  ⟨"red_pitaya_bd_inst", "DDR_CAS_n", "DDR_CAS_n", some "inout", 0, true, true⟩,
  ⟨"red_pitaya_bd_inst", "DDR_ba", "DDR_ba", some "inout", 3, true, true⟩,
  ⟨"red_pitaya_bd_inst", "DDR_Addr", "DDR_Addr", some "inout", 15, true, true⟩,
  ⟨"red_pitaya_bd_inst", "FIXED_IO_ps_porb", "FIXED_IO_ps_porb", some "inout", 0, true, true⟩,
  ⟨"red_pitaya_bd_inst", "FIXED_IO_ps_srstb", "FIXED_IO_ps_srstb", some "inout", 0, true, true⟩,
  ⟨"red_pitaya_bd_inst", "FIXED_IO_ps_clk", "FIXED_IO_ps_clk", some "inout", 0, true, true⟩,
  ⟨"red_pitaya_bd_inst", "M_AXI_araddr", "M_AXI_araddr", none, 32, false, true⟩,
  ⟨"red_pitaya_bd_inst", "M_AXI_arprot", "M_AXI_arprot", none, 3, false, true⟩,
  ⟨"red_pitaya_bd_inst", "M_AXI_arready", "M_AXI_arready", none, 0, false, true⟩,
  ⟨"red_pitaya_bd_inst", "M_AXI_arvalid", "M_AXI_arvalid", none, 0, false, true⟩,
  ⟨"red_pitaya_bd_inst", "M_AXI_awaddr", "M_AXI_awaddr", none, 32, false, true⟩,
  ⟨"red_pitaya_bd_inst", "M_AXI_awprot", "M_AXI_awprot", none, 3, false, true⟩,
  ⟨"red_pitaya_bd_inst", "M_AXI_awready", "M_AXI_awready", none, 0, false, true⟩,
  ⟨"red_pitaya_bd_inst", "M_AXI_awvalid", "M_AXI_awvalid", none, 0, false, true⟩,
  ⟨"red_pitaya_bd_inst", "M_AXI_bready", "M_AXI_bready", none, 0, false, true⟩,
  ⟨"red_pitaya_bd_inst", "M_AXI_bresp", "M_AXI_bresp", none, 2, false, true⟩,
  ⟨"red_pitaya_bd_inst", "M_AXI_bvalid", "M_AXI_bvalid", none, 0, false, true⟩,
  ⟨"red_pitaya_bd_inst", "M_AXI_rdata", "M_AXI_rdata", none, 32, false, true⟩,
  ⟨"red_pitaya_bd_inst", "M_AXI_rready", "M_AXI_rready", none, 0, false, true⟩,
  ⟨"red_pitaya_bd_inst", "M_AXI_rresp", "M_AXI_rresp", none, 2, false, true⟩,
  ⟨"red_pitaya_bd_inst", "M_AXI_rvalid", "M_AXI_rvalid", none, 0, false, true⟩,
  ⟨"red_pitaya_bd_inst", "M_AXI_wdata", "M_AXI_wdata", none, 32, false, true⟩,
  ⟨"red_pitaya_bd_inst", "M_AXI_wready", "M_AXI_wready", none, 0, false, true⟩,
  ⟨"red_pitaya_bd_inst", "M_AXI_wstrb", "M_AXI_wstrb", none, 4, false, true⟩,
  ⟨"red_pitaya_bd_inst", "M_AXI_wvalid", "M_AXI_wvalid", none, 0, false, true⟩,
  ⟨"red_pitaya_infr_inst", "adc_clk_in", "ADC_CLK_IN_P", some "in", 1, true, true⟩,
  ⟨"red_pitaya_infr_inst", "dsp_clk", "sys_clk", some "out", 1, false, false⟩,
  ⟨"red_pitaya_infr_inst", "dsp_clk_p90", "sys_clk90", some "out", 1, false, false⟩,
  ⟨"red_pitaya_infr_inst", "dsp_clk_p180", "sys_clk180", some "out", 1, false, false⟩,
  ⟨"red_pitaya_infr_inst", "dsp_clk_p270", "sys_clk270", some "out", 1, false, false⟩,
  ⟨"red_pitaya_infr_inst", "dsp_rst", "sys_rst", some "out", 1, false, true⟩,
  ⟨"red_pitaya_infr_inst", "adc_clk_125", "adc_clk", some "out", 1, false, true⟩,
  ⟨"red_pitaya_infr_inst", "adc_clk_p90", "adc_clk90", some "out", 1, false, true⟩,
  ⟨"red_pitaya_infr_inst", "adc_clk_p180", "adc_clk180", some "out", 1, false, true⟩,
  ⟨"red_pitaya_infr_inst", "adc_clk_p270", "adc_clk270", some "out", 1, false, true⟩,
  ⟨"red_pitaya_infr_inst", "adc_rst", "adc_rst", some "out", 1, false, true⟩,
  ⟨"red_pitaya_infr_inst", "dac_clk_250", "dac_clk", some "out", 1, false, true⟩,
  ⟨"red_pitaya_infr_inst", "dac_clk_250_p315", "dac_clk_p", some "out", 1, false, true⟩,
  ⟨"red_pitaya_infr_inst", "dac_rst", "dac_rst", some "out", 1, false, true⟩]

def childPortCalls : List PortCall :=
  [⟨"sys_block_counter_inst", "user_clk", "user_clk", none, 0, false, true⟩,
   ⟨"sys_block_counter_inst", "user_rst", "user_rst", none, 0, false, true⟩,
   ⟨"sys_block_counter_inst", "en", "1", none, 0, false, true⟩,
   ⟨"sys_block_counter_inst", "we", "sys_clkcounter_we", some "out", 1, false, true⟩,
   ⟨"sys_block_counter_inst", "count_out", "sys_clkcounter_cdc", some "out", 32, false, true⟩,
   ⟨"sys_block_counter_cdc_inst", "IP_CLK", "axil_clk", none, 0, false, false⟩,
   ⟨"sys_block_counter_cdc_inst", "IP_RESET", "axil_rst", none, 0, false, false⟩,
   ⟨"sys_block_counter_cdc_inst", "IP_BUS_VALID", "1'b1", none, 0, false, false⟩,
   ⟨"sys_block_counter_cdc_inst", "IP_BUS", "sys_clkcounter_cdc", none, 32, false, true⟩,
   ⟨"sys_block_counter_cdc_inst", "OP_BUS", "sys_clkcounter_in", none, 32, false, true⟩]

structure RegisterDescriptor where
  name : String
  offset : Nat
  access : String
  rawDefault : String
  resetValue : Nat
  deriving DecidableEq

/-- Integer arithmetic passed to Register, whose integer branch emits hexadecimal. -/
def revisionWord (major minor : Nat) : Nat := major * 65536 + minor

def revisionResetValue (major minor : Nat) : Nat := revisionWord major minor

def systemRegisters : List RegisterDescriptor :=
  [⟨"board_id", 0, "r", "4", 4⟩,
   ⟨"rev", 4, "r", "10000", revisionResetValue 1 0⟩,
   ⟨"rev_rcs", 12, "r", "1", 1⟩,
   ⟨"scratchpad", 16, "rw", "0", 0⟩,
   ⟨"clkcounter", 20, "r", "0", 0⟩]

structure ChildDescriptor where
  fullPath : String
  tag : String
  attributes : List (String × String)
  copiedConfig : Option Config
  deriving DecidableEq

def children (c : Config) : List ChildDescriptor :=
  [⟨c.fullPath, "xps:red_pitaya",
      [("hw_sys", hardwareName c.hardware), ("clk_src", clockName c.clockSource)], some c⟩,
   ⟨c.fullPath, "xps:sys_block",
      [("board_id", "4"), ("rev_maj", "1"), ("rev_min", "0"),
       ("rev_rcs", "1"), ("scratchpad", "0")], none⟩]

inductive Constraint where
  | pin (port group : String) (portIndices groupIndices : List Nat)
  | clock (port name : String) (period low high : Rat) (portEnabled virtualEnabled : Bool)
  | asynchronous (first second : String)
  deriving DecidableEq

def pinConstraints : List Constraint := [
  .pin "FIXED_IO_ddr_vrp" "FIXED_IO_ddr_vrp" [] [0],
  .pin "FIXED_IO_ddr_vrn" "FIXED_IO_ddr_vrn" [] [0],
  .pin "DDR_we_n" "DDR_we_n" [] [0],
  .pin "DDR_RAS_n" "DDR_RAS_n" [] [0],
  .pin "DDR_ODT" "DDR_ODT" [] [0],
  .pin "DDR_reset_n" "DDR_reset_n" [] [0],
  .pin "DDR_DQS_p" "DDR_DQS_p" (List.range 4) (List.range 4),
  .pin "DDR_DQS_n" "DDR_DQS_n" (List.range 4) (List.range 4),
  .pin "DDR_DQ" "DDR_DQ" (List.range 32) (List.range 32),
  .pin "DDR_DM" "DDR_DM" (List.range 4) (List.range 4),
  .pin "DDR_CS_n" "DDR_CS_n" [] [0],
  .pin "DDR_CKE" "DDR_CKE" [] [0],
  .pin "DDR_Ck_p" "DDR_Ck_p" [] [0],
  .pin "DDR_Ck_n" "DDR_Ck_n" [] [0],
  .pin "DDR_CAS_n" "DDR_CAS_n" [] [0],
  .pin "DDR_ba" "DDR_ba" (List.range 3) (List.range 3),
  .pin "DDR_Addr" "DDR_Addr" (List.range 15) (List.range 15),
  .pin "FIXED_IO_ps_porb" "FIXED_IO_ps_porb" [] [0],
  .pin "FIXED_IO_ps_srstb" "FIXED_IO_ps_srstb" [] [0],
  .pin "FIXED_IO_ps_clk" "FIXED_IO_ps_clk" [] [0],
  .pin "ADC_CLK_IN_P" "ADC_CLK_IN_P" [] [0]]

def dspClockPath : String :=
  "-of_objects [get_pins red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKOUT0]"
def psClockPath : String :=
  "-of_objects [get_pins red_pitaya_bd_inst/processing_system7_0/inst/PS7_i/FCLKCLK[0]]"
def clockConstraints : List Constraint :=
  [.clock "ADC_CLK_IN_P" "ADC_CLK_IN_P" 8 0 4 true false,
   .asynchronous dspClockPath psClockPath,
   .asynchronous psClockPath dspClockPath]

def tclCommands (c : Config) : List String :=
  ["source {" ++ c.hdlRoot ++ "/infrastructure/red_pitaya.tcl}",
   "generate_target all $red_pitaya_bd_file",
   "make_wrapper -files $red_pitaya_bd_file -top -import",
   "update_compile_order -fileset sources_1"]

def instances : List (String × String) :=
  [("red_pitaya_bd", "red_pitaya_bd_inst"),
   ("red_pitaya_infrastructure", "red_pitaya_infr_inst"),
   ("sys_block_counter", "sys_block_counter_inst"),
   ("cdc_synchroniser", "sys_block_counter_cdc_inst")]

def parameters (f : Clock.Factors) : List (String × String × Nat) :=
  [("red_pitaya_infr_inst", "MULTIPLY", f.multiply),
   ("red_pitaya_infr_inst", "DIVIDE", f.divide),
   ("red_pitaya_infr_inst", "DIVCLK", f.predivide),
   ("sys_block_counter_inst", "DATA_WIDTH", 32),
   ("sys_block_counter_cdc_inst", "G_BUS_WIDTH", 32)]

structure InterfaceDescriptor where
  name : String
  architecture : String
  access : String
  bytes : Nat
  typecode : Nat
  registers : List RegisterDescriptor
  deriving DecidableEq

def systemInterface : InterfaceDescriptor :=
  ⟨"sys", "AXI4-Lite", "r", 32, 3, systemRegisters⟩

inductive Command where
  | source (path : String)
  | provide (name : String)
  | requireClock (name : String)
  | instanceCall (value : String × String)
  | parameter (value : String × String × Nat)
  | port (value : PortCall)
  | assign (value : String × String)
  | keep (name : String)
  | child (value : ChildDescriptor)
  | constraint (value : Constraint)
  | tcl (value : String)
  | busInterface (value : InterfaceDescriptor)

structure Plan where
  sources : List String := []
  provides : List String := []
  requires : List String := []
  instances : List (String × String) := []
  parameters : List (String × String × Nat) := []
  ports : List PortCall := []
  assignments : List (String × String) := []
  kept : List String := []
  children : List ChildDescriptor := []
  constraints : List Constraint := []
  tcl : List String := []
  interfaces : List InterfaceDescriptor := []
  deriving DecidableEq

def prependCommand (cmd : Command) (p : Plan) : Plan :=
  match cmd with
  | .source v => { p with sources := v :: p.sources }
  | .provide v => { p with provides := v :: p.provides }
  | .requireClock v => { p with requires := v :: p.requires }
  | .instanceCall v => { p with instances := v :: p.instances }
  | .parameter v => { p with parameters := v :: p.parameters }
  | .port v => { p with ports := v :: p.ports }
  | .assign v => { p with assignments := v :: p.assignments }
  | .keep v => { p with kept := v :: p.kept }
  | .child v => { p with children := v :: p.children }
  | .constraint v => { p with constraints := v :: p.constraints }
  | .tcl v => { p with tcl := v :: p.tcl }
  | .busInterface v => { p with interfaces := v :: p.interfaces }

def interpret : List Command → Plan
  | [] => {}
  | cmd :: rest => prependCommand cmd (interpret rest)

def sourceProgram (c : Config) (f : Clock.Factors) : List Command :=
  blockSources.map Command.source ++
  (platformProvides ++ userClocks ++ blockProvides).map Command.provide ++
  (clockRequirements c.clockSource).map Command.requireClock ++
  instances.map Command.instanceCall ++
  (parameters f).map Command.parameter ++
  (platformPortCalls ++ childPortCalls).map Command.port ++
  (userAssignments c.clockSource ++ userResetAssignments c.clockSource).map Command.assign ++
  keptSignals.map Command.keep ++
  (children c).map Command.child ++
  (pinConstraints ++ clockConstraints).map Command.constraint ++
  (tclCommands c).map Command.tcl ++ [Command.busInterface systemInterface]

def buildPlan (c : Config) (f : Clock.Factors) : Plan := interpret (sourceProgram c f)

def resolvedFactors : Scalar → Clock.Factors
  | .finite value => Clock.factors value
  | .negativeZero => Clock.factors 0
  | .positiveInfinity | .negativeInfinity | .nan => Clock.defaultFactors

def runPlan (c : Config) : Plan := buildPlan c (resolvedFactors c.clockRate)

structure CallbackState where
  rawRate : String
  rateEnabled : Bool
  deriving DecidableEq

def clockCallback (selector : String) (s : CallbackState) : CallbackState :=
  if selector = "adc_clk" then ⟨"125", false⟩ else {s with rateEnabled := true}

inductive MaskAction where
  | rename (name : String)
  | selectHardware (hub part : String)
  deriving DecidableEq

inductive MaskOutcome where
  | library
  | wrongHubCount (count : Nat)
  | configured (hub : String) (actions : List MaskAction)
  deriving DecidableEq

def initializeMask (isLibrary : Bool) (hubs : List String) (hw : Hardware) : MaskOutcome :=
  if isLibrary then .library else
    match hubs with
    | [hub] => .configured hub
        [.rename (hardwareName hw), .selectHardware hub "xc7z010clg400-1"]
    | _ => .wrongHubCount hubs.length

structure CompilerContext where
  model : String
  system : String
  directory : String
  hubs : List String
  platforms : List String
  skipLoad : Int
  update : Int
  exportDirectoryExists : Bool
  /-- Outcome of the host double reciprocal finite check; rounding is external. -/
  reciprocalFinite : Bool := true
  deriving DecidableEq

inductive CompileAction where
  | warningOff (identifier : String)
  | loadModel (model : String)
  | setting (hub system key value : String)
  | period (hub system : String) (value : Scalar)
  | samplePeriod (hub system : String) (value : Scalar)
  | removeDirectory (path : String)
  | updateDiagram (system : String)
  | exportModel (hub : String)
  deriving DecidableEq

def compilerWarnings : List CompileAction :=
  ["Simulink:Engine:UsingDefaultMaxStepSize", "Simulink:Engine:UsingDiscreteSolver",
   "Simulink:Engine:OutputNotConnected", "Simulink:Engine:InputNotConnected"].map
    CompileAction.warningOff

inductive TimingError where
  | invalidRate | nonfinitePeriod | invalidSamplePeriod
  deriving DecidableEq

/-- Real scalar values after MATLAB evaluation / text parsing. -/
def validTimingValue : Scalar → Bool
  | .finite q => decide (0 < q)
  | _ => false

/-- First exact-name workspace match wins; fallback is already parsed text. -/
def lookupTiming (name : String) : List (String × Scalar) → Option Scalar
  | [] => none
  | entry :: rest => if entry.1 = name then some entry.2 else lookupTiming name rest

def maskTimingValue (entries : List (String × Scalar)) (name : String)
    (parsedFallback : Scalar) : Scalar :=
  (lookupTiming name entries).getD parsedFallback

/-- Exact resolved arithmetic, with the actual host finite verdict retained. -/
def vmcPeriod (rate : Scalar) (reciprocalFinite : Bool) : Except TimingError Scalar :=
  match rate with
  | .finite q => if 0 < q then
      if reciprocalFinite then .ok (.finite (1000 / q)) else .error .nonfinitePeriod
    else .error .invalidRate
  | _ => .error .invalidRate

/-- Both gen_block_file and VMC consume the same evaluated platform fields. -/
def exportedTiming (c : Config) : Scalar × Scalar := (c.clockRate, c.samplePeriod)

def compilerPrefix (ctx : CompilerContext) : List CompileAction :=
  compilerWarnings ++ if ctx.skipLoad = 0 then [.loadModel ctx.model] else []

def compilerSettings (ctx : CompilerContext) (hub : String) (c : Config)
    (period : Scalar) : List CompileAction :=
  [.setting hub ctx.system "SelectHardware" "xc7z010clg400-1",
   .setting hub ctx.system "TreatDesignAsLegacyHDL" "1",
   .setting hub ctx.system "SelectSubsystem" "1",
   .setting hub ctx.system "HardwareDescription" "VHDL",
   .period hub ctx.system period,
   .samplePeriod hub ctx.system c.samplePeriod,
   .setting hub ctx.system "ClockPinLocation" "d7hack"]

def compilerFinish (ctx : CompilerContext) (hub : String) : List CompileAction :=
  (if ctx.exportDirectoryExists then [.removeDirectory (ctx.directory ++ "/sysgen")] else []) ++
  [.setting hub ctx.system "ExportDirectory" (ctx.directory ++ "/sysgen"),
   .setting hub ctx.system "IPLibrary" "SysGen",
   .setting hub ctx.system "IPName" ctx.system,
   .setting hub ctx.system "ExportType" "IP Catalog"] ++
  (if ctx.update = 1 then [.updateDiagram ctx.system] else []) ++ [.exportModel hub]

inductive CompileOutcome where
  | wrongHubCount (count : Nat) (actions : List CompileAction)
  | wrongPlatformCount (count : Nat) (actions : List CompileAction)
  | invalidTiming (error : TimingError) (actions : List CompileAction)
  | exported (hub platform : String) (actions : List CompileAction)
  deriving DecidableEq

def compilePlan (ctx : CompilerContext) (c : Config) : CompileOutcome :=
  match ctx.hubs with
  | [hub] => match ctx.platforms with
    | [platform] => match vmcPeriod c.clockRate ctx.reciprocalFinite with
      | .error e => .invalidTiming e (compilerPrefix ctx)
      | .ok period => if validTimingValue c.samplePeriod then
          .exported hub platform
            (compilerPrefix ctx ++ compilerSettings ctx hub c period ++ compilerFinish ctx hub)
        else .invalidTiming .invalidSamplePeriod (compilerPrefix ctx)
    | _ => .wrongPlatformCount ctx.platforms.length (compilerPrefix ctx)
  | _ => .wrongHubCount ctx.hubs.length (compilerPrefix ctx)

def finishExport (code : Int) : Except Int Unit :=
  if code = 0 then .ok () else .error code

def firstMissing (available : List String) : List String → Option String
  | [] => none
  | value :: rest => if value ∈ available then firstMissing available rest else some value

def familyAvailable : List String := platformProvides ++ blockProvides ++ userClocks
def requiredPaths : List String :=
  ["jasper_library/hdl_sources/infrastructure/red_pitaya.v",
   "jasper_library/hdl_sources/utils/cdc_synchroniser.vhd",
   "jasper_library/hdl_sources/red_pitaya",
   "jasper_library/hdl_sources/sys_block",
   "jasper_library/hdl_sources/red_pitaya/red_pitaya.xdc"]
def pinnedPresentPaths : List String :=
  ["jasper_library/hdl_sources/infrastructure/red_pitaya.v",
   "jasper_library/hdl_sources/utils/cdc_synchroniser.vhd",
   "jasper_library/hdl_sources/sys_block"]

inductive PinError where
  | missingName (name : String)
  | outOfRange (name : String) (index : Int)
  deriving DecidableEq

def findPinGroup (name : String) : List PinGroup → Option PinGroup
  | [] => none
  | group :: rest => if group.name = name then some group else findPinGroup name rest

def pythonIndex (size : Nat) (index : Int) : Int :=
  if index < 0 then (size : Int) + index else index

def pinAt (group : PinGroup) (index : Int) : Except PinError String :=
  let k := pythonIndex group.locations.length index
  if 0 ≤ k ∧ k < (group.locations.length : Int) then
    match group.locations[k.toNat]? with
    | some value => .ok value
    | none => .error (.outOfRange group.name index)
  else .error (.outOfRange group.name index)

def collectPins (group : PinGroup) : List Int → Except PinError (List String)
  | [] => .ok []
  | i :: rest => match pinAt group i with
    | .error e => .error e
    | .ok value => match collectPins group rest with
      | .error e => .error e
      | .ok values => .ok (value :: values)

def resolvePins (hw : Hardware) (name : String) (indices : Option (List Int)) :
    Except PinError (List String) :=
  match findPinGroup name (pins hw) with
  | none => .error (.missingName name)
  | some group => collectPins group (indices.getD [0])

def simulateEmpty : Nat → List (List String)
  | 0 => []
  | n + 1 => [] :: simulateEmpty n

structure PlatformSettings where
  lookupFile : String
  name : String
  manufacturer : String
  part : String
  backend : String
  configurationVoltage : Rat
  configurationBank : String
  memoryArchitectures : List String
  memoryBase : Nat
  memoryAlignment : Nat
  version : Nat
  bootImage : String
  initialUserRate : Nat
  userRate : Scalar
  userClock : String
  projectMode : Bool
  axiInterconnectBase : Nat
  wishboneBase : Nat
  wishboneAlignment : Nat
  rfdcBase : Nat
  xilinxMemoryBases : List Nat
  sources : List String
  constraintNames : List String
  pinGroups : List PinGroup
  deriving DecidableEq

def platformSettings (c : Config) : PlatformSettings :=
  ⟨yamlName c.hardware, "red_pitaya", "Xilinx", "xc7z010clg400-1", "vivado",
    mkRat 9 5, "GND", ["AXI4-Lite"], 1073741824, 4, 1, "toolflow", 100,
    c.clockRate, "user_clk", true, 1073741824, 65536, 4, 2692743168, [], [],
    ["red_pitaya.xdc"], pins c.hardware⟩

structure TclContext where
  versionMatches : Bool
  projectOpen : Bool
  currentDesign : String
  jbdName : Option String
  matchingFiles : Nat
  targetDesignOpen : Bool
  filesAfterCreate : Nat
  targetDesignEmpty : Bool
  allRequiredIPsPresent : Bool
  parentExists : Bool
  parentHierarchical : Bool
  deriving DecidableEq

inductive TclDesignError where
  | multipleFiles | missingFile | populatedDesign
  deriving DecidableEq

inductive TclOutcome where
  | wrongVersion
  | designError (error : TclDesignError)
  | missingIPs (designName : String)
  | missingParent (designName : String)
  | nonhierarchicalParent (designName : String)
  | generated (designName : String) (createdProject createdDesign : Bool)
  deriving DecidableEq

def tclDesignName (ctx : TclContext) : String :=
  match ctx.jbdName with
  | some name => if name = "" then "red_pitaya_bd" else name
  | none => "red_pitaya_bd"

def tclCreatesDesign (ctx : TclContext) : Bool :=
  decide (ctx.currentDesign ≠ tclDesignName ctx) &&
    !ctx.targetDesignOpen && decide (ctx.matchingFiles = 0)

def tclResolvedFileCount (ctx : TclContext) : Nat :=
  if tclCreatesDesign ctx then ctx.filesAfterCreate else ctx.matchingFiles

/-- Select only the requested design; never adopt an unrelated current design. -/
def chooseTclDesign (ctx : TclContext) : Except TclDesignError (String × Bool) :=
  if 1 < ctx.matchingFiles then .error .multipleFiles
  else if tclResolvedFileCount ctx ≠ 1 then .error .missingFile
  else if !ctx.targetDesignEmpty then .error .populatedDesign
  else .ok (tclDesignName ctx, tclCreatesDesign ctx)

def runTcl (ctx : TclContext) : TclOutcome :=
  if !ctx.versionMatches then .wrongVersion else
    match chooseTclDesign ctx with
    | .error e => .designError e
    | .ok (name, created) =>
      if !ctx.allRequiredIPsPresent then .missingIPs name
      else if !ctx.parentExists then .missingParent name
      else if !ctx.parentHierarchical then .nonhierarchicalParent name
      else .generated name (!ctx.projectOpen) created

def requiredIPs : List String :=
  ["xilinx.com:ip:processing_system7:5.5", "xilinx.com:ip:proc_sys_reset:5.0",
   "xilinx.com:ip:axi_protocol_converter:2.1"]

def freshTcl : TclContext :=
  ⟨true, true, "", none, 0, false, 1, true, true, true, true⟩

def maskInitializationName : String := "xps_vmc_conf_mask"
def initializationFunctionName : String := "xps_vmc_conf_mask"
def initializationFileStem : String := "xps_vmc_conf_mask"

/-- This diagnostic does not insert a rejection into the source planner. -/
def sourceClosureDiagnostic : Option String := firstMissing pinnedPresentPaths requiredPaths

theorem source_identity : sourceRevision = "399af2dbf3766648359443b6389f79f72bb1368b" ∧
    catalogEntry = "xps_library/Platforms/RED_PITAYA" ∧ sourceSID = "262:263" := by
  decide

-- BEGIN XPS_RED_PITAYA STRUCTURAL MODEL
namespace Structural

/-- Vertices name declared signals, instance terminals, state registers, or
source expression terminals. Bundled interfaces retain their declared terminal;
wrapper members are expanded explicitly below. Analog/IP behavior is separate. -/
abbrev Wire := String × String

def topNode (name : String) : String :=
  if name = "1" ∨ name = "1'b0" ∨ name = "1'b1" then "const/" ++ name
  else "top/" ++ name

def infraNode (name : String) : String :=
  if name = "1" ∨ name = "1'b0" ∨ name = "1'b1" then "const/" ++ name
  else "red_pitaya_infr_inst/" ++ name

def bdNode (name : String) : String := "red_pitaya_bd_inst/" ++ name

/-- Direction comes from the source module/IP interface declaration, because
Python add_port deliberately omits it for several BD and CDC terminals. -/
def bdOutputMembers : List String := [
  "axil_clk",
  "axil_rst",
  "axil_rst_n",
  "M_AXI_araddr",
  "M_AXI_arprot",
  "M_AXI_arvalid",
  "M_AXI_awaddr",
  "M_AXI_awprot",
  "M_AXI_awvalid",
  "M_AXI_bready",
  "M_AXI_rready",
  "M_AXI_wdata",
  "M_AXI_wstrb",
  "M_AXI_wvalid"]

def inoutMembers : List String := [
  "FIXED_IO_ddr_vrp",
  "FIXED_IO_ddr_vrn",
  "DDR_we_n",
  "DDR_RAS_n",
  "DDR_ODT",
  "DDR_reset_n",
  "DDR_DQS_p",
  "DDR_DQS_n",
  "DDR_DQ",
  "DDR_DM",
  "DDR_CS_n",
  "DDR_CKE",
  "DDR_Ck_p",
  "DDR_Ck_n",
  "DDR_CAS_n",
  "DDR_ba",
  "DDR_Addr",
  "FIXED_IO_ps_porb",
  "FIXED_IO_ps_srstb",
  "FIXED_IO_ps_clk"]

def topPortWires (p : PortCall) : List Wire :=
  let terminal := p.instanceName ++ "/" ++ p.name
  let signal := topNode p.signal
  if p.direction = some "inout" then [(terminal, signal), (signal, terminal)]
  else if p.direction = some "out" ∨
      (p.instanceName = "red_pitaya_bd_inst" ∧ p.name ∈ bdOutputMembers) ∨
      (p.instanceName = "sys_block_counter_cdc_inst" ∧ p.name = "OP_BUS")
    then [(terminal, signal)] else [(signal, terminal)]

def primitivePin (p : Infrastructure.Primitive) (port : String) (index : Nat) : String :=
  infraNode (p.name ++ "/" ++ port ++ match p.arrayRange with
    | none => ""
    | some (high, _) => "[" ++ toString (high - index) ++ "]")

def primitiveOutputs : String → List String
  | "IBUF" => ["O"]
  | "MMCM_BASE" => ["CLKFBOUT", "CLKFBOUTB", "CLKOUT0", "CLKOUT0B", "CLKOUT1",
      "CLKOUT1B", "CLKOUT2", "CLKOUT2B", "CLKOUT3", "CLKOUT3B", "CLKOUT4",
      "CLKOUT5", "CLKOUT6", "LOCKED"]
  | "BUFG" => ["O"]
  | "red_pitaya_reset_sync" => ["rst"]
  | _ => []

def primitivePortNames : String → List String
  | "IBUF" => [
      "I",
      "O"]
  | "MMCM_BASE" => [
      "CLKIN1",
      "CLKFBIN",
      "CLKFBOUT",
      "CLKFBOUTB",
      "CLKOUT0",
      "CLKOUT0B",
      "CLKOUT1",
      "CLKOUT1B",
      "CLKOUT2",
      "CLKOUT2B",
      "CLKOUT3",
      "CLKOUT3B",
      "CLKOUT4",
      "CLKOUT5",
      "CLKOUT6",
      "LOCKED",
      "PWRDWN",
      "RST"]
  | "BUFG" => [
      "I",
      "O"]
  | "red_pitaya_reset_sync" => [
      "clk",
      "async_rst",
      "rst"]
  | _ => []

def primitiveWires (p : Infrastructure.Primitive) : List Wire :=
  p.connections.flatMap fun connection => connection.2.zipIdx.map fun (net, index) =>
    if connection.1 ∈ primitiveOutputs p.entity
      then (primitivePin p connection.1 index, infraNode net)
      else (infraNode net, primitivePin p connection.1 index)

def primitiveNodes (p : Infrastructure.Primitive) : List String :=
  (primitivePortNames p.entity).flatMap (fun port =>
    (List.range (match p.arrayRange with | none => 1 | some (hi, lo) => hi - lo + 1)).map
      (primitivePin p port)) ++
  if p.entity = "red_pitaya_reset_sync" then
    [infraNode (p.name ++ "/sync[0]"), infraNode (p.name ++ "/sync[1]")] else []

/-- BUFG and IBUF transfers are ideal-wire dependencies. Reset outputs are
wired to the declared second stage; the temporal guarantee is proved separately. -/
def primitiveTransfers : List Wire := [
  ("red_pitaya_infr_inst/adc_clk_ibuf_inst/I", "red_pitaya_infr_inst/adc_clk_ibuf_inst/O"),
  ("red_pitaya_infr_inst/bufg_sysclk/I[9]", "red_pitaya_infr_inst/bufg_sysclk/O[9]"),
  ("red_pitaya_infr_inst/bufg_sysclk/I[8]", "red_pitaya_infr_inst/bufg_sysclk/O[8]"),
  ("red_pitaya_infr_inst/bufg_sysclk/I[7]", "red_pitaya_infr_inst/bufg_sysclk/O[7]"),
  ("red_pitaya_infr_inst/bufg_sysclk/I[6]", "red_pitaya_infr_inst/bufg_sysclk/O[6]"),
  ("red_pitaya_infr_inst/bufg_sysclk/I[5]", "red_pitaya_infr_inst/bufg_sysclk/O[5]"),
  ("red_pitaya_infr_inst/bufg_sysclk/I[4]", "red_pitaya_infr_inst/bufg_sysclk/O[4]"),
  ("red_pitaya_infr_inst/bufg_sysclk/I[3]", "red_pitaya_infr_inst/bufg_sysclk/O[3]"),
  ("red_pitaya_infr_inst/bufg_sysclk/I[2]", "red_pitaya_infr_inst/bufg_sysclk/O[2]"),
  ("red_pitaya_infr_inst/bufg_sysclk/I[1]", "red_pitaya_infr_inst/bufg_sysclk/O[1]"),
  ("red_pitaya_infr_inst/bufg_sysclk/I[0]", "red_pitaya_infr_inst/bufg_sysclk/O[0]"),
  ("red_pitaya_infr_inst/dsp_reset_sync/sync[1]", "red_pitaya_infr_inst/dsp_reset_sync/rst"),
  ("red_pitaya_infr_inst/adc_reset_sync/sync[1]", "red_pitaya_infr_inst/adc_reset_sync/rst")]

/-- Event/control and registered-data dependencies of the owned reset helper.
These are not same-cycle combinational wires; its two-edge release recurrence
is proved in Digital. Both explicit initial/reset ones and the shifted zero
are retained, together with the register-to-register dependency. -/
def resetStateDependencies : List Wire := [
  ("red_pitaya_infr_inst/dsp_reset_sync/clk", "red_pitaya_infr_inst/dsp_reset_sync/sync[0]"),
  ("red_pitaya_infr_inst/dsp_reset_sync/async_rst", "red_pitaya_infr_inst/dsp_reset_sync/sync[0]"),
  ("const/1'b1", "red_pitaya_infr_inst/dsp_reset_sync/sync[0]"),
  ("red_pitaya_infr_inst/dsp_reset_sync/clk", "red_pitaya_infr_inst/dsp_reset_sync/sync[1]"),
  ("red_pitaya_infr_inst/dsp_reset_sync/async_rst", "red_pitaya_infr_inst/dsp_reset_sync/sync[1]"),
  ("const/1'b1", "red_pitaya_infr_inst/dsp_reset_sync/sync[1]"),
  ("const/1'b0", "red_pitaya_infr_inst/dsp_reset_sync/sync[0]"),
  ("red_pitaya_infr_inst/dsp_reset_sync/sync[0]", "red_pitaya_infr_inst/dsp_reset_sync/sync[1]"),
  ("red_pitaya_infr_inst/adc_reset_sync/clk", "red_pitaya_infr_inst/adc_reset_sync/sync[0]"),
  ("red_pitaya_infr_inst/adc_reset_sync/async_rst", "red_pitaya_infr_inst/adc_reset_sync/sync[0]"),
  ("const/1'b1", "red_pitaya_infr_inst/adc_reset_sync/sync[0]"),
  ("red_pitaya_infr_inst/adc_reset_sync/clk", "red_pitaya_infr_inst/adc_reset_sync/sync[1]"),
  ("red_pitaya_infr_inst/adc_reset_sync/async_rst", "red_pitaya_infr_inst/adc_reset_sync/sync[1]"),
  ("const/1'b1", "red_pitaya_infr_inst/adc_reset_sync/sync[1]"),
  ("const/1'b0", "red_pitaya_infr_inst/adc_reset_sync/sync[0]"),
  ("red_pitaya_infr_inst/adc_reset_sync/sync[0]", "red_pitaya_infr_inst/adc_reset_sync/sync[1]")]

/-- The two Boolean inputs both feed the lock-loss expression's output. -/
def lockExpressionDependencies : List Wire := [
  ("red_pitaya_infr_inst/$clocks_unlocked/A", "red_pitaya_infr_inst/$clocks_unlocked/O"),
  ("red_pitaya_infr_inst/$clocks_unlocked/B", "red_pitaya_infr_inst/$clocks_unlocked/O")]

/-- Exact source assignment expansion; the NAND expression has explicit inputs
and output rather than pretending it is an undriven identifier. -/
def resetAssignmentWires (assignment : String × String) : List Wire :=
  if assignment.2 = "!(adc_mmcm_lock & dsp_mmcm_lock)" then
    [(infraNode "adc_mmcm_lock", infraNode "$clocks_unlocked/A"),
     (infraNode "dsp_mmcm_lock", infraNode "$clocks_unlocked/B"),
     (infraNode "$clocks_unlocked/O", infraNode assignment.1)]
  else [(infraNode assignment.2, infraNode assignment.1)]

/-- These are the four connect_bd_intf_net calls in the Tcl source. -/
def bdInterfaceConnections : List (String × String) := [
  ("M_AXI", "axi_protocol_convert_0/M_AXI"),
  ("DDR", "processing_system7_0/DDR"),
  ("FIXED_IO", "processing_system7_0/FIXED_IO"),
  ("axi_protocol_convert_0/S_AXI", "processing_system7_0/M_AXI_GP0")]

/-- These are the five connect_bd_net calls, with each explicit fanout retained. -/
def bdScalarConnections : List (String × List String) := [
  ("processing_system7_0/FCLK_CLK0", ["axil_clk", "processing_system7_0/M_AXI_GP0_ACLK", "axi_protocol_convert_0/aclk", "rst_ps7_0_50M/slowest_sync_clk"]),
  ("processing_system7_0/FCLK_RESET0_N", ["rst_ps7_0_50M/ext_reset_in"]),
  ("rst_ps7_0_50M/interconnect_aresetn", ["axi_protocol_convert_0/aresetn"]),
  ("rst_ps7_0_50M/peripheral_aresetn", ["axil_rst_n"]),
  ("rst_ps7_0_50M/peripheral_reset", ["axil_rst"])]

/-- The source Python port names belonging to the three declared Tcl interfaces.
This expansion models structural wrapper connectivity, not vendor IP internals. -/
def bdMemberBindings : List (String × String) := [
  ("FIXED_IO_ddr_vrp", "FIXED_IO"),
  ("FIXED_IO_ddr_vrn", "FIXED_IO"),
  ("DDR_we_n", "DDR"),
  ("DDR_RAS_n", "DDR"),
  ("DDR_ODT", "DDR"),
  ("DDR_reset_n", "DDR"),
  ("DDR_DQS_p", "DDR"),
  ("DDR_DQS_n", "DDR"),
  ("DDR_DQ", "DDR"),
  ("DDR_DM", "DDR"),
  ("DDR_CS_n", "DDR"),
  ("DDR_CKE", "DDR"),
  ("DDR_Ck_p", "DDR"),
  ("DDR_Ck_n", "DDR"),
  ("DDR_CAS_n", "DDR"),
  ("DDR_ba", "DDR"),
  ("DDR_Addr", "DDR"),
  ("FIXED_IO_ps_porb", "FIXED_IO"),
  ("FIXED_IO_ps_srstb", "FIXED_IO"),
  ("FIXED_IO_ps_clk", "FIXED_IO"),
  ("M_AXI_araddr", "M_AXI"),
  ("M_AXI_arprot", "M_AXI"),
  ("M_AXI_arready", "M_AXI"),
  ("M_AXI_arvalid", "M_AXI"),
  ("M_AXI_awaddr", "M_AXI"),
  ("M_AXI_awprot", "M_AXI"),
  ("M_AXI_awready", "M_AXI"),
  ("M_AXI_awvalid", "M_AXI"),
  ("M_AXI_bready", "M_AXI"),
  ("M_AXI_bresp", "M_AXI"),
  ("M_AXI_bvalid", "M_AXI"),
  ("M_AXI_rdata", "M_AXI"),
  ("M_AXI_rready", "M_AXI"),
  ("M_AXI_rresp", "M_AXI"),
  ("M_AXI_rvalid", "M_AXI"),
  ("M_AXI_wdata", "M_AXI"),
  ("M_AXI_wready", "M_AXI"),
  ("M_AXI_wstrb", "M_AXI"),
  ("M_AXI_wvalid", "M_AXI")]

def bdWires : List Wire :=
  bdInterfaceConnections.flatMap (fun (left, right) =>
    [(bdNode left, bdNode right), (bdNode right, bdNode left)]) ++
  bdScalarConnections.flatMap (fun (driver, sinks) =>
    sinks.map fun sink => (bdNode driver, bdNode sink)) ++
  bdMemberBindings.flatMap (fun (member, interface) =>
    if member ∈ inoutMembers then
      [(bdNode interface, bdNode member), (bdNode member, bdNode interface)]
    else if member ∈ bdOutputMembers then [(bdNode interface, bdNode member)]
    else [(bdNode member, bdNode interface)])

/-- Named source state and constant drivers in the accepted counter/CDC model.
The unconnected CDC trigger input is not silently supplied a driver. -/
def childLogicWires : List Wire := [
  ("const/1'b1", "sys_block_counter_inst/we"),
  ("sys_block_counter_cdc_inst/sBus", "sys_block_counter_cdc_inst/OP_BUS"),
  ("sys_block_counter_cdc_inst/sSyncTrigger", "sys_block_counter_cdc_inst/OP_TRIGGER")]

def topSignalNames : List String := [
  "axil_clk",
  "axil_rst",
  "axil_rst_n",
  "FIXED_IO_ddr_vrp",
  "FIXED_IO_ddr_vrn",
  "DDR_we_n",
  "DDR_RAS_n",
  "DDR_ODT",
  "DDR_reset_n",
  "DDR_DQS_p",
  "DDR_DQS_n",
  "DDR_DQ",
  "DDR_DM",
  "DDR_CS_n",
  "DDR_CKE",
  "DDR_Ck_p",
  "DDR_Ck_n",
  "DDR_CAS_n",
  "DDR_ba",
  "DDR_Addr",
  "FIXED_IO_ps_porb",
  "FIXED_IO_ps_srstb",
  "FIXED_IO_ps_clk",
  "M_AXI_araddr",
  "M_AXI_arprot",
  "M_AXI_arready",
  "M_AXI_arvalid",
  "M_AXI_awaddr",
  "M_AXI_awprot",
  "M_AXI_awready",
  "M_AXI_awvalid",
  "M_AXI_bready",
  "M_AXI_bresp",
  "M_AXI_bvalid",
  "M_AXI_rdata",
  "M_AXI_rready",
  "M_AXI_rresp",
  "M_AXI_rvalid",
  "M_AXI_wdata",
  "M_AXI_wready",
  "M_AXI_wstrb",
  "M_AXI_wvalid",
  "ADC_CLK_IN_P",
  "sys_clk",
  "sys_clk90",
  "sys_clk180",
  "sys_clk270",
  "sys_rst",
  "adc_clk",
  "adc_clk90",
  "adc_clk180",
  "adc_clk270",
  "adc_rst",
  "dac_clk",
  "dac_clk_p",
  "dac_rst",
  "user_clk",
  "user_rst",
  "sys_clkcounter_we",
  "sys_clkcounter_cdc",
  "sys_clkcounter_in",
  "user_clk90",
  "user_clk180",
  "user_clk270"]

def instancePortNames : String → List String
  | "red_pitaya_bd" => [
      "axil_clk",
      "axil_rst",
      "axil_rst_n",
      "FIXED_IO_ddr_vrp",
      "FIXED_IO_ddr_vrn",
      "DDR_we_n",
      "DDR_RAS_n",
      "DDR_ODT",
      "DDR_reset_n",
      "DDR_DQS_p",
      "DDR_DQS_n",
      "DDR_DQ",
      "DDR_DM",
      "DDR_CS_n",
      "DDR_CKE",
      "DDR_Ck_p",
      "DDR_Ck_n",
      "DDR_CAS_n",
      "DDR_ba",
      "DDR_Addr",
      "FIXED_IO_ps_porb",
      "FIXED_IO_ps_srstb",
      "FIXED_IO_ps_clk",
      "M_AXI_araddr",
      "M_AXI_arprot",
      "M_AXI_arready",
      "M_AXI_arvalid",
      "M_AXI_awaddr",
      "M_AXI_awprot",
      "M_AXI_awready",
      "M_AXI_awvalid",
      "M_AXI_bready",
      "M_AXI_bresp",
      "M_AXI_bvalid",
      "M_AXI_rdata",
      "M_AXI_rready",
      "M_AXI_rresp",
      "M_AXI_rvalid",
      "M_AXI_wdata",
      "M_AXI_wready",
      "M_AXI_wstrb",
      "M_AXI_wvalid"]
  | "red_pitaya_infrastructure" => [
      "adc_clk_in",
      "dsp_clk",
      "dsp_clk_p90",
      "dsp_clk_p180",
      "dsp_clk_p270",
      "dsp_rst",
      "adc_clk_125",
      "adc_clk_p90",
      "adc_clk_p180",
      "adc_clk_p270",
      "adc_rst",
      "dac_clk_250",
      "dac_clk_250_p315",
      "dac_rst"]
  | "sys_block_counter" => [
      "user_clk",
      "en",
      "user_rst",
      "count_out",
      "we"]
  | "cdc_synchroniser" => [
      "IP_CLK",
      "IP_RESET",
      "IP_TRIGGER",
      "IP_BUS_VALID",
      "IP_BUS",
      "OP_TRIGGER",
      "OP_BUS"]
  | _ => []

def bdCells : List (String × String) := [
  ("processing_system7_0", "processing_system7"),
  ("rst_ps7_0_50M", "proc_sys_reset"),
  ("axi_protocol_convert_0", "axi_protocol_converter")]

def bdCellPorts : String → List String
  | "processing_system7" => [
      "DDR",
      "FIXED_IO",
      "M_AXI_GP0",
      "FCLK_CLK0",
      "FCLK_RESET0_N",
      "M_AXI_GP0_ACLK"]
  | "proc_sys_reset" => [
      "slowest_sync_clk",
      "ext_reset_in",
      "interconnect_aresetn",
      "peripheral_aresetn",
      "peripheral_reset"]
  | "axi_protocol_converter" => [
      "S_AXI",
      "M_AXI",
      "aclk",
      "aresetn"]
  | _ => []

def bdInternalNodes : List String :=
  [bdNode "DDR", bdNode "FIXED_IO", bdNode "M_AXI"] ++
  bdCells.flatMap fun (name, kind) => (bdCellPorts kind).map fun port => bdNode (name ++ "/" ++ port)

def infrastructureNodes (f : Clock.Factors) : List String :=
  (Infrastructure.explicitWires ++ Infrastructure.implicitNets ++
    ["$clocks_unlocked/A", "$clocks_unlocked/B", "$clocks_unlocked/O"]).map infraNode ++
  (Infrastructure.primitives f).flatMap primitiveNodes

def instanceNodes (f : Clock.Factors) (inst : String × String) : List String :=
  (instancePortNames inst.1).map (fun port => inst.2 ++ "/" ++ port) ++
  if inst.1 = "red_pitaya_bd" then bdInternalNodes
  else if inst.1 = "red_pitaya_infrastructure" then infrastructureNodes f
  else if inst.1 = "cdc_synchroniser" then
    [inst.2 ++ "/sBus", inst.2 ++ "/sBusValid", inst.2 ++ "/sSyncTrigger"] else []

/-- The vertex list comes from declarations and instantiated components, never
from the endpoint set of the generated wires. -/
def generatedNodes (c : Config) (f : Clock.Factors) : List String :=
  [topNode "1", topNode "1'b0", topNode "1'b1"] ++
  topSignalNames.map topNode ++ (buildPlan c f).instances.flatMap (instanceNodes f)

/-- Generation consumes the actual plan and infrastructure descriptors. All
statements certifying this graph are in Contract, so malformed but well-typed
node/wire edits still compile Model and are rejected at the contract boundary. -/
def generatedWires (c : Config) (f : Clock.Factors) : List Wire :=
  (buildPlan c f).ports.flatMap topPortWires ++
  (buildPlan c f).assignments.map (fun assignment => (topNode assignment.2, topNode assignment.1)) ++
  (Infrastructure.primitives f).flatMap primitiveWires ++ primitiveTransfers ++
  resetStateDependencies ++ lockExpressionDependencies ++
  Infrastructure.resetAssignments.flatMap resetAssignmentWires ++ bdWires ++ childLogicWires

end Structural
-- END XPS_RED_PITAYA STRUCTURAL MODEL

end CasperLean.XpsRedPitaya
