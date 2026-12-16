import Std
import CasperLean.Blocks.XpsSnap
import CasperLean.Blocks.XpsSnapReset
import CasperLean.Core.Ports

/-!
Independent observable contracts for the resolved SNAP configuration model.
The specification predicates below never call the planners, resource checker,
or executable initializer. Static source tables are distinguished from execution.
-/

namespace Casper.Blocks.XpsSnap

universe u

/-- The four required names are specified directly, independently of the
implementation's suffix-map construction. -/
def requiredClockSpec : ClockSource → List String
  | .sys => ["sys_clk", "sys_clk90", "sys_clk180", "sys_clk270"]
  | .adc0 => ["adc0_clk", "adc0_clk90", "adc0_clk180", "adc0_clk270"]

def aliasSpec : ClockSource → List (String × String)
  | .sys => [("user_clk", "sys_clk"), ("user_clk90", "sys_clk90"),
      ("user_clk180", "sys_clk180"), ("user_clk270", "sys_clk270")]
  | .adc0 => [("user_clk", "adc0_clk"), ("user_clk90", "adc0_clk90"),
      ("user_clk180", "adc0_clk180"), ("user_clk270", "adc0_clk270")]

def childTagSpec (microblaze : Bool) : List String :=
  if microblaze then ["xps:sys_block", "xps:microblaze"]
  else ["xps:sys_block", "xps:spi_wb_bridge", "xps:xadc"]

/-- The four vendor instances of `snap_infrastructure.v`, written out as literal
descriptors independently of the model's constants: entity and instance names,
every MMCM parameter (multiplier, dividers, phases, period), and every port
connection including `LOCKED`, `PWRDWN` and `RST`. Vendor behavior is not
specified; only this source-selected instance identity is. -/
def primitiveSpec : List PrimitiveDescriptor :=
  [{ entity := "IBUFGDS", instanceName := "ibufgds_sys_clk",
     parameters := [("IOSTANDARD", "LVDS_25"), ("DIFF_TERM", "TRUE")],
     connections := [("I", "sys_clk_buf_p"), ("IB", "sys_clk_buf_n"), ("O", "sys_clk_ds")] },
   { entity := "MMCM_BASE", instanceName := "MMCM_BASE_inst",
     parameters :=
       [("BANDWIDTH", "OPTIMIZED"), ("CLKFBOUT_MULT_F", "6"),
        ("CLKFBOUT_PHASE", "0.0"), ("CLKIN1_PERIOD", "5.0"),
        ("CLKOUT0_DIVIDE_F", "1.0"),
        ("CLKOUT0_DUTY_CYCLE", "0.5"), ("CLKOUT1_DUTY_CYCLE", "0.5"),
        ("CLKOUT2_DUTY_CYCLE", "0.5"), ("CLKOUT3_DUTY_CYCLE", "0.5"),
        ("CLKOUT4_DUTY_CYCLE", "0.5"), ("CLKOUT5_DUTY_CYCLE", "0.5"),
        ("CLKOUT6_DUTY_CYCLE", "0.5"),
        ("CLKOUT0_PHASE", "0.0"), ("CLKOUT1_PHASE", "0.0"),
        ("CLKOUT2_PHASE", "270"), ("CLKOUT3_PHASE", "0.0"),
        ("CLKOUT4_PHASE", "0.0"), ("CLKOUT5_PHASE", "0.0"),
        ("CLKOUT6_PHASE", "0.0"),
        ("CLKOUT1_DIVIDE", "12"), ("CLKOUT2_DIVIDE", "12"),
        ("CLKOUT3_DIVIDE", "6"), ("CLKOUT4_DIVIDE", "1"),
        ("CLKOUT5_DIVIDE", "1"), ("CLKOUT6_DIVIDE", "1"),
        ("CLKOUT4_CASCADE", "FALSE"), ("CLOCK_HOLD", "FALSE"),
        ("DIVCLK_DIVIDE", "1"), ("REF_JITTER1", "0.0"), ("STARTUP_WAIT", "FALSE")],
     connections :=
       [("CLKIN1", "sys_clk_ds"), ("CLKFBIN", "clk_fb"),
        ("CLKFBOUT", "clk_fb"), ("CLKFBOUTB", ""),
        ("CLKOUT0", ""), ("CLKOUT0B", ""), ("CLKOUT1", "sys_clk0_dcm"),
        ("CLKOUT1B", "sys_clk180_dcm"), ("CLKOUT2", "sys_clk270_dcm"),
        ("CLKOUT2B", ""), ("CLKOUT3", "clk_200_dcm"), ("CLKOUT3B", ""),
        ("CLKOUT4", ""), ("CLKOUT5", ""), ("CLKOUT6", ""),
        ("LOCKED", "pll_lock"), ("PWRDWN", "1'b0"), ("RST", "1'b0")] },
   { entity := "BUFG", instanceName := "bufg_sysclk[3:0]", parameters := [],
     connections :=
       [("I", String.singleton '{' ++
          "sys_clk0_dcm, sys_clk180_dcm, sys_clk270_dcm, clk_200_dcm" ++ String.singleton '}'),
        ("O", String.singleton '{' ++
          "sys_clk0, sys_clk180, sys_clk270, clk_200" ++ String.singleton '}')] },
   { entity := "IDELAYCTRL", instanceName := "idelayctrl_inst", parameters := [],
     connections := [("REFCLK", "clk_200"), ("RST", "sys_rst"), ("RDY", "idelay_rdy")] }]

/-! ## Universal generated-graph obligations

This connection specification is separate from the emitted graph. Consequently
removing any modeled connection (including a pin not on a selected output route)
breaks the exact wiring theorem. Driver routes below are also independent of the
emitted wire list and terminate at the independently declared output inventory.
-/

/-- Fixed obligation inventory; deleting outputs in Model cannot make a
universal driver theorem vacuous. -/
def requiredBackendOutputs (microblaze : Bool) : List GraphEndpoint :=
  [
    ⟨"sys_clk", "value"⟩,
    ⟨"sys_clk90", "value"⟩,
    ⟨"sys_clk180", "value"⟩,
    ⟨"sys_clk270", "value"⟩,
    ⟨"clk_200", "value"⟩,
    ⟨"sys_rst", "value"⟩,
    ⟨"idelay_rdy", "value"⟩,
    ⟨"user_clk", "value"⟩,
    ⟨"user_clk90", "value"⟩,
    ⟨"user_clk180", "value"⟩,
    ⟨"user_clk270", "value"⟩,
    ⟨"wb_clk_i", "value"⟩,
    ⟨"wb_rst_i", "value"⟩,
    ⟨"wbm_cyc_o", "value"⟩,
    ⟨"wbm_stb_o", "value"⟩,
    ⟨"wbm_we_o", "value"⟩,
    ⟨"wbm_sel_o", "value"⟩,
    ⟨"wbm_adr_o", "value"⟩,
    ⟨"wbm_dat_o", "value"⟩] ++
    (if microblaze then [
    ⟨"UART_txd", "value"⟩,
    ⟨"wbm_rst_o", "value"⟩,
    ⟨"spi_rtl_io0", "value"⟩,
    ⟨"spi_rtl_io1", "value"⟩,
    ⟨"spi_rtl_io2", "value"⟩,
    ⟨"spi_rtl_io3", "value"⟩,
    ⟨"spi_rtl_ss", "value"⟩]
     else [
    ⟨"miso", "value"⟩])

theorem backend_output_obligations_exact (microblaze : Bool) :
    declaredBackendOutputs microblaze = requiredBackendOutputs microblaze := by
  cases microblaze <;> rfl

theorem backend_output_obligations_nonempty (microblaze : Bool) :
    declaredBackendOutputs microblaze ≠ [] := by
  cases microblaze <;> decide

/-- Ordered inventory of the source interfaces, including opaque cells with no
explicit graph pins. These literals do not depend on the planner or its graph. -/
def requiredNodes (source : ClockSource) (microblaze : Bool) : List GraphNode :=
  let signals := fun (names : List String) => names.map fun n => GraphNode.mk n ["value"] .signal
  let inputs := fun (names : List String) => names.map fun n => GraphNode.mk n ["value"] .boundaryInput
  let io := fun (n : String) =>
    [GraphNode.mk (n ++ "_inst") ["I", "O", "IO", "T"] .cell, ⟨n, ["value"], .boundaryInOut⟩] ++
      signals [n ++ "_i", n ++ "_o", n ++ "_t"]
  let common : List GraphNode :=
    inputs ["sys_clk_n", "sys_clk_p"] ++
    signals ["infra.sys_clk_buf_n", "infra.sys_clk_buf_p"] ++
    [⟨"ibufgds_sys_clk", ["I", "IB", "O"], .cell⟩,
     ⟨"sys_clk_ds", ["value"], .signal⟩,
     ⟨"MMCM_BASE_inst", ["CLKIN1", "CLKFBIN", "CLKFBOUT", "CLKOUT1", "CLKOUT1B",
       "CLKOUT2", "CLKOUT3", "LOCKED", "PWRDWN", "RST", "CLKFBOUTB", "CLKOUT0",
       "CLKOUT0B", "CLKOUT2B", "CLKOUT3B", "CLKOUT4", "CLKOUT5", "CLKOUT6"], .cell⟩] ++
    signals ["clk_fb", "fb_clk"] ++ [⟨"1'b0", ["value"], .constant⟩] ++
    signals ["sys_clk0_dcm", "sys_clk180_dcm", "sys_clk270_dcm", "clk_200_dcm", "pll_lock"] ++
    (["bufg_sysclk[0]", "bufg_sysclk[1]", "bufg_sysclk[2]", "bufg_sysclk[3]"].map
      fun n => GraphNode.mk n ["I", "O"] .cell) ++
    signals ["infra.sys_clk0", "infra.sys_clk180", "infra.sys_clk270", "infra.clk_200"] ++
    [⟨"reset_process", ["clock", "lock", "old_reg", "old_counter", "reg", "reg_z", "counter"], .cell⟩] ++
    signals ["sys_rst_reg", "sys_rst_reg_z", "sys_rst_counter"] ++
    [⟨"reset_output_and", ["reg_z", "lock", "out"], .cell⟩,
     ⟨"infra.sys_rst", ["value"], .signal⟩,
     ⟨"idelayctrl_inst", ["REFCLK", "RST", "RDY"], .cell⟩] ++
    signals ["infra.idelay_rdy", "sys_clk", "sys_clk90", "sys_clk180", "sys_clk270",
      "clk_200", "sys_rst", "idelay_rdy"] ++
    [⟨"sys_clk90_inverter", ["in", "out"], .cell⟩] ++
    signals ["user_clk", "user_clk90", "user_clk180", "user_clk270"] ++
    [⟨"sys_block_inst", ["user_clk"], .cell⟩] ++
    signals ["wb_clk_i", "wb_rst_i", "wbm_cyc_o", "wbm_stb_o", "wbm_we_o", "wbm_sel_o",
      "wbm_adr_o", "wbm_dat_o"] ++ inputs ["wbm_dat_i", "wbm_ack_i"]
  let clocks := match source with
    | .sys => []
    | .adc0 => inputs ["adc0_clk", "adc0_clk90", "adc0_clk180", "adc0_clk270"]
  let controller : List GraphNode := if microblaze then
      [⟨"snap_bd_inst", ["Clk", "Reset", "dcm_locked", "UART_rxd", "UART_txd", "CYC_O", "STB_O",
        "WE_O", "SEL_O", "ADR_O", "DAT_O", "DAT_I", "ACK_I", "RST_O", "ext_intr",
        "spi_rtl_io0_i", "spi_rtl_io0_o", "spi_rtl_io0_t", "spi_rtl_io1_i", "spi_rtl_io1_o",
        "spi_rtl_io1_t", "spi_rtl_io2_i", "spi_rtl_io2_o", "spi_rtl_io2_t", "spi_rtl_io3_i",
        "spi_rtl_io3_o", "spi_rtl_io3_t", "spi_rtl_ss_i", "spi_rtl_ss_o", "spi_rtl_ss_t"], .cell⟩,
       ⟨"1'b1", ["value"], .constant⟩,
       ⟨"UART_rxd", ["value"], .boundaryInput⟩,
       ⟨"UART_txd", ["value"], .boundaryOutput⟩,
       ⟨"wbm_rst_o", ["value"], .signal⟩,
       ⟨"mb_intr_v", ["value"], .boundaryInput⟩,
       ⟨"mb_intr_reduction", ["in", "out"], .cell⟩,
       ⟨"mb_intr", ["value"], .signal⟩] ++
      io "spi_rtl_io0" ++ io "spi_rtl_io1" ++ io "spi_rtl_io2" ++ io "spi_rtl_io3" ++ io "spi_rtl_ss"
    else
      [⟨"spi_wb_bridge_inst", ["wb_clk_i", "wb_rst_i", "wbm_cyc_o", "wbm_stb_o", "wbm_we_o",
        "wbm_sel_o", "wbm_adr_o", "wbm_dat_o", "wbm_dat_i", "wbm_ack_i", "wbm_err_i",
        "cs_n", "sclk", "mosi", "miso", "new_cmd_stb"], .cell⟩] ++
      inputs ["wbm_err_i", "cs_n", "sclk", "mosi"] ++
      [⟨"miso", ["value"], .boundaryOutput⟩, ⟨"xadc_inst", [], .cell⟩]
  common ++ clocks ++ controller

theorem generated_nodes_exact (source : ClockSource) (microblaze : Bool) :
    generatedNodes source microblaze = requiredNodes source microblaze := by
  cases source <;> cases microblaze <;> rfl

def requiredInfrastructureConnections : List GraphWire :=
  [
    ⟨⟨"sys_clk_n", "value"⟩, ⟨"infra.sys_clk_buf_n", "value"⟩⟩,
    ⟨⟨"sys_clk_p", "value"⟩, ⟨"infra.sys_clk_buf_p", "value"⟩⟩,
    ⟨⟨"infra.sys_clk_buf_p", "value"⟩, ⟨"ibufgds_sys_clk", "I"⟩⟩,
    ⟨⟨"infra.sys_clk_buf_n", "value"⟩, ⟨"ibufgds_sys_clk", "IB"⟩⟩,
    ⟨⟨"ibufgds_sys_clk", "O"⟩, ⟨"sys_clk_ds", "value"⟩⟩,
    ⟨⟨"sys_clk_ds", "value"⟩, ⟨"MMCM_BASE_inst", "CLKIN1"⟩⟩,
    ⟨⟨"MMCM_BASE_inst", "CLKFBOUT"⟩, ⟨"clk_fb", "value"⟩⟩,
    ⟨⟨"clk_fb", "value"⟩, ⟨"MMCM_BASE_inst", "CLKFBIN"⟩⟩,
    ⟨⟨"1'b0", "value"⟩, ⟨"MMCM_BASE_inst", "PWRDWN"⟩⟩,
    ⟨⟨"1'b0", "value"⟩, ⟨"MMCM_BASE_inst", "RST"⟩⟩,
    ⟨⟨"MMCM_BASE_inst", "LOCKED"⟩, ⟨"pll_lock", "value"⟩⟩,
    ⟨⟨"MMCM_BASE_inst", "CLKOUT1"⟩, ⟨"sys_clk0_dcm", "value"⟩⟩,
    ⟨⟨"sys_clk0_dcm", "value"⟩, ⟨"bufg_sysclk[3]", "I"⟩⟩,
    ⟨⟨"bufg_sysclk[3]", "O"⟩, ⟨"infra.sys_clk0", "value"⟩⟩,
    ⟨⟨"infra.sys_clk0", "value"⟩, ⟨"sys_clk", "value"⟩⟩,
    ⟨⟨"MMCM_BASE_inst", "CLKOUT1B"⟩, ⟨"sys_clk180_dcm", "value"⟩⟩,
    ⟨⟨"sys_clk180_dcm", "value"⟩, ⟨"bufg_sysclk[2]", "I"⟩⟩,
    ⟨⟨"bufg_sysclk[2]", "O"⟩, ⟨"infra.sys_clk180", "value"⟩⟩,
    ⟨⟨"infra.sys_clk180", "value"⟩, ⟨"sys_clk180", "value"⟩⟩,
    ⟨⟨"MMCM_BASE_inst", "CLKOUT2"⟩, ⟨"sys_clk270_dcm", "value"⟩⟩,
    ⟨⟨"sys_clk270_dcm", "value"⟩, ⟨"bufg_sysclk[1]", "I"⟩⟩,
    ⟨⟨"bufg_sysclk[1]", "O"⟩, ⟨"infra.sys_clk270", "value"⟩⟩,
    ⟨⟨"infra.sys_clk270", "value"⟩, ⟨"sys_clk270", "value"⟩⟩,
    ⟨⟨"MMCM_BASE_inst", "CLKOUT3"⟩, ⟨"clk_200_dcm", "value"⟩⟩,
    ⟨⟨"clk_200_dcm", "value"⟩, ⟨"bufg_sysclk[0]", "I"⟩⟩,
    ⟨⟨"bufg_sysclk[0]", "O"⟩, ⟨"infra.clk_200", "value"⟩⟩,
    ⟨⟨"infra.clk_200", "value"⟩, ⟨"clk_200", "value"⟩⟩,
    ⟨⟨"infra.sys_clk0", "value"⟩, ⟨"reset_process", "clock"⟩⟩,
    ⟨⟨"pll_lock", "value"⟩, ⟨"reset_process", "lock"⟩⟩,
    ⟨⟨"reset_process", "reg"⟩, ⟨"sys_rst_reg", "value"⟩⟩,
    ⟨⟨"sys_rst_reg", "value"⟩, ⟨"reset_process", "old_reg"⟩⟩,
    ⟨⟨"reset_process", "counter"⟩, ⟨"sys_rst_counter", "value"⟩⟩,
    ⟨⟨"sys_rst_counter", "value"⟩, ⟨"reset_process", "old_counter"⟩⟩,
    ⟨⟨"reset_process", "reg_z"⟩, ⟨"sys_rst_reg_z", "value"⟩⟩,
    ⟨⟨"sys_rst_reg_z", "value"⟩, ⟨"reset_output_and", "reg_z"⟩⟩,
    ⟨⟨"pll_lock", "value"⟩, ⟨"reset_output_and", "lock"⟩⟩,
    ⟨⟨"reset_output_and", "out"⟩, ⟨"infra.sys_rst", "value"⟩⟩,
    ⟨⟨"infra.sys_rst", "value"⟩, ⟨"sys_rst", "value"⟩⟩,
    ⟨⟨"infra.clk_200", "value"⟩, ⟨"idelayctrl_inst", "REFCLK"⟩⟩,
    ⟨⟨"infra.sys_rst", "value"⟩, ⟨"idelayctrl_inst", "RST"⟩⟩,
    ⟨⟨"idelayctrl_inst", "RDY"⟩, ⟨"infra.idelay_rdy", "value"⟩⟩,
    ⟨⟨"infra.idelay_rdy", "value"⟩, ⟨"idelay_rdy", "value"⟩⟩,
    ⟨⟨"sys_clk270", "value"⟩, ⟨"sys_clk90_inverter", "in"⟩⟩,
    ⟨⟨"sys_clk90_inverter", "out"⟩, ⟨"sys_clk90", "value"⟩⟩,
    ⟨⟨"sys_clk", "value"⟩, ⟨"wb_clk_i", "value"⟩⟩,
    ⟨⟨"sys_rst", "value"⟩, ⟨"wb_rst_i", "value"⟩⟩,
    ⟨⟨"user_clk", "value"⟩, ⟨"sys_block_inst", "user_clk"⟩⟩]

def requiredAliasConnections (source : ClockSource) : List GraphWire :=
  match source with
  | .sys => [
    ⟨⟨"sys_clk", "value"⟩, ⟨"user_clk", "value"⟩⟩,
    ⟨⟨"sys_clk90", "value"⟩, ⟨"user_clk90", "value"⟩⟩,
    ⟨⟨"sys_clk180", "value"⟩, ⟨"user_clk180", "value"⟩⟩,
    ⟨⟨"sys_clk270", "value"⟩, ⟨"user_clk270", "value"⟩⟩]
  | .adc0 => [
    ⟨⟨"adc0_clk", "value"⟩, ⟨"user_clk", "value"⟩⟩,
    ⟨⟨"adc0_clk90", "value"⟩, ⟨"user_clk90", "value"⟩⟩,
    ⟨⟨"adc0_clk180", "value"⟩, ⟨"user_clk180", "value"⟩⟩,
    ⟨⟨"adc0_clk270", "value"⟩, ⟨"user_clk270", "value"⟩⟩]

def requiredSpiConnections : List GraphWire :=
  [
    ⟨⟨"wb_clk_i", "value"⟩, ⟨"spi_wb_bridge_inst", "wb_clk_i"⟩⟩,
    ⟨⟨"wb_rst_i", "value"⟩, ⟨"spi_wb_bridge_inst", "wb_rst_i"⟩⟩,
    ⟨⟨"spi_wb_bridge_inst", "wbm_cyc_o"⟩, ⟨"wbm_cyc_o", "value"⟩⟩,
    ⟨⟨"spi_wb_bridge_inst", "wbm_stb_o"⟩, ⟨"wbm_stb_o", "value"⟩⟩,
    ⟨⟨"spi_wb_bridge_inst", "wbm_we_o"⟩, ⟨"wbm_we_o", "value"⟩⟩,
    ⟨⟨"spi_wb_bridge_inst", "wbm_sel_o"⟩, ⟨"wbm_sel_o", "value"⟩⟩,
    ⟨⟨"spi_wb_bridge_inst", "wbm_adr_o"⟩, ⟨"wbm_adr_o", "value"⟩⟩,
    ⟨⟨"spi_wb_bridge_inst", "wbm_dat_o"⟩, ⟨"wbm_dat_o", "value"⟩⟩,
    ⟨⟨"wbm_dat_i", "value"⟩, ⟨"spi_wb_bridge_inst", "wbm_dat_i"⟩⟩,
    ⟨⟨"wbm_ack_i", "value"⟩, ⟨"spi_wb_bridge_inst", "wbm_ack_i"⟩⟩,
    ⟨⟨"wbm_err_i", "value"⟩, ⟨"spi_wb_bridge_inst", "wbm_err_i"⟩⟩,
    ⟨⟨"cs_n", "value"⟩, ⟨"spi_wb_bridge_inst", "cs_n"⟩⟩,
    ⟨⟨"sclk", "value"⟩, ⟨"spi_wb_bridge_inst", "sclk"⟩⟩,
    ⟨⟨"mosi", "value"⟩, ⟨"spi_wb_bridge_inst", "mosi"⟩⟩,
    ⟨⟨"spi_wb_bridge_inst", "miso"⟩, ⟨"miso", "value"⟩⟩]

def requiredMicroblazeConnections : List GraphWire :=
  [
    ⟨⟨"wb_clk_i", "value"⟩, ⟨"snap_bd_inst", "Clk"⟩⟩,
    ⟨⟨"wb_rst_i", "value"⟩, ⟨"snap_bd_inst", "Reset"⟩⟩,
    ⟨⟨"1'b1", "value"⟩, ⟨"snap_bd_inst", "dcm_locked"⟩⟩,
    ⟨⟨"UART_rxd", "value"⟩, ⟨"snap_bd_inst", "UART_rxd"⟩⟩,
    ⟨⟨"snap_bd_inst", "UART_txd"⟩, ⟨"UART_txd", "value"⟩⟩,
    ⟨⟨"snap_bd_inst", "CYC_O"⟩, ⟨"wbm_cyc_o", "value"⟩⟩,
    ⟨⟨"snap_bd_inst", "STB_O"⟩, ⟨"wbm_stb_o", "value"⟩⟩,
    ⟨⟨"snap_bd_inst", "WE_O"⟩, ⟨"wbm_we_o", "value"⟩⟩,
    ⟨⟨"snap_bd_inst", "SEL_O"⟩, ⟨"wbm_sel_o", "value"⟩⟩,
    ⟨⟨"snap_bd_inst", "ADR_O"⟩, ⟨"wbm_adr_o", "value"⟩⟩,
    ⟨⟨"snap_bd_inst", "DAT_O"⟩, ⟨"wbm_dat_o", "value"⟩⟩,
    ⟨⟨"wbm_dat_i", "value"⟩, ⟨"snap_bd_inst", "DAT_I"⟩⟩,
    ⟨⟨"wbm_ack_i", "value"⟩, ⟨"snap_bd_inst", "ACK_I"⟩⟩,
    ⟨⟨"snap_bd_inst", "RST_O"⟩, ⟨"wbm_rst_o", "value"⟩⟩,
    ⟨⟨"mb_intr_v", "value"⟩, ⟨"mb_intr_reduction", "in"⟩⟩,
    ⟨⟨"mb_intr_reduction", "out"⟩, ⟨"mb_intr", "value"⟩⟩,
    ⟨⟨"mb_intr", "value"⟩, ⟨"snap_bd_inst", "ext_intr"⟩⟩,
    ⟨⟨"snap_bd_inst", "spi_rtl_io0_o"⟩, ⟨"spi_rtl_io0_o", "value"⟩⟩,
    ⟨⟨"spi_rtl_io0_o", "value"⟩, ⟨"spi_rtl_io0_inst", "I"⟩⟩,
    ⟨⟨"snap_bd_inst", "spi_rtl_io0_t"⟩, ⟨"spi_rtl_io0_t", "value"⟩⟩,
    ⟨⟨"spi_rtl_io0_t", "value"⟩, ⟨"spi_rtl_io0_inst", "T"⟩⟩,
    ⟨⟨"spi_rtl_io0_inst", "O"⟩, ⟨"spi_rtl_io0_i", "value"⟩⟩,
    ⟨⟨"spi_rtl_io0_i", "value"⟩, ⟨"snap_bd_inst", "spi_rtl_io0_i"⟩⟩,
    ⟨⟨"spi_rtl_io0", "value"⟩, ⟨"spi_rtl_io0_inst", "IO"⟩⟩,
    ⟨⟨"spi_rtl_io0_inst", "IO"⟩, ⟨"spi_rtl_io0", "value"⟩⟩,
    ⟨⟨"snap_bd_inst", "spi_rtl_io1_o"⟩, ⟨"spi_rtl_io1_o", "value"⟩⟩,
    ⟨⟨"spi_rtl_io1_o", "value"⟩, ⟨"spi_rtl_io1_inst", "I"⟩⟩,
    ⟨⟨"snap_bd_inst", "spi_rtl_io1_t"⟩, ⟨"spi_rtl_io1_t", "value"⟩⟩,
    ⟨⟨"spi_rtl_io1_t", "value"⟩, ⟨"spi_rtl_io1_inst", "T"⟩⟩,
    ⟨⟨"spi_rtl_io1_inst", "O"⟩, ⟨"spi_rtl_io1_i", "value"⟩⟩,
    ⟨⟨"spi_rtl_io1_i", "value"⟩, ⟨"snap_bd_inst", "spi_rtl_io1_i"⟩⟩,
    ⟨⟨"spi_rtl_io1", "value"⟩, ⟨"spi_rtl_io1_inst", "IO"⟩⟩,
    ⟨⟨"spi_rtl_io1_inst", "IO"⟩, ⟨"spi_rtl_io1", "value"⟩⟩,
    ⟨⟨"snap_bd_inst", "spi_rtl_io2_o"⟩, ⟨"spi_rtl_io2_o", "value"⟩⟩,
    ⟨⟨"spi_rtl_io2_o", "value"⟩, ⟨"spi_rtl_io2_inst", "I"⟩⟩,
    ⟨⟨"snap_bd_inst", "spi_rtl_io2_t"⟩, ⟨"spi_rtl_io2_t", "value"⟩⟩,
    ⟨⟨"spi_rtl_io2_t", "value"⟩, ⟨"spi_rtl_io2_inst", "T"⟩⟩,
    ⟨⟨"spi_rtl_io2_inst", "O"⟩, ⟨"spi_rtl_io2_i", "value"⟩⟩,
    ⟨⟨"spi_rtl_io2_i", "value"⟩, ⟨"snap_bd_inst", "spi_rtl_io2_i"⟩⟩,
    ⟨⟨"spi_rtl_io2", "value"⟩, ⟨"spi_rtl_io2_inst", "IO"⟩⟩,
    ⟨⟨"spi_rtl_io2_inst", "IO"⟩, ⟨"spi_rtl_io2", "value"⟩⟩,
    ⟨⟨"snap_bd_inst", "spi_rtl_io3_o"⟩, ⟨"spi_rtl_io3_o", "value"⟩⟩,
    ⟨⟨"spi_rtl_io3_o", "value"⟩, ⟨"spi_rtl_io3_inst", "I"⟩⟩,
    ⟨⟨"snap_bd_inst", "spi_rtl_io3_t"⟩, ⟨"spi_rtl_io3_t", "value"⟩⟩,
    ⟨⟨"spi_rtl_io3_t", "value"⟩, ⟨"spi_rtl_io3_inst", "T"⟩⟩,
    ⟨⟨"spi_rtl_io3_inst", "O"⟩, ⟨"spi_rtl_io3_i", "value"⟩⟩,
    ⟨⟨"spi_rtl_io3_i", "value"⟩, ⟨"snap_bd_inst", "spi_rtl_io3_i"⟩⟩,
    ⟨⟨"spi_rtl_io3", "value"⟩, ⟨"spi_rtl_io3_inst", "IO"⟩⟩,
    ⟨⟨"spi_rtl_io3_inst", "IO"⟩, ⟨"spi_rtl_io3", "value"⟩⟩,
    ⟨⟨"snap_bd_inst", "spi_rtl_ss_o"⟩, ⟨"spi_rtl_ss_o", "value"⟩⟩,
    ⟨⟨"spi_rtl_ss_o", "value"⟩, ⟨"spi_rtl_ss_inst", "I"⟩⟩,
    ⟨⟨"snap_bd_inst", "spi_rtl_ss_t"⟩, ⟨"spi_rtl_ss_t", "value"⟩⟩,
    ⟨⟨"spi_rtl_ss_t", "value"⟩, ⟨"spi_rtl_ss_inst", "T"⟩⟩,
    ⟨⟨"spi_rtl_ss_inst", "O"⟩, ⟨"spi_rtl_ss_i", "value"⟩⟩,
    ⟨⟨"spi_rtl_ss_i", "value"⟩, ⟨"snap_bd_inst", "spi_rtl_ss_i"⟩⟩,
    ⟨⟨"spi_rtl_ss", "value"⟩, ⟨"spi_rtl_ss_inst", "IO"⟩⟩,
    ⟨⟨"spi_rtl_ss_inst", "IO"⟩, ⟨"spi_rtl_ss", "value"⟩⟩]

def requiredConnections (source : ClockSource) (microblaze : Bool) : List GraphWire :=
  requiredInfrastructureConnections ++ requiredAliasConnections source ++
    (if microblaze then requiredMicroblazeConnections else requiredSpiConnections)

/-- Every emitted connection and every required connection agree, including
feedback, reset, IDELAY, enable/tri-state and controller sideband edges. -/
theorem generated_connections_exact (source : ClockSource) (microblaze : Bool) :
    generatedWires source microblaze = requiredConnections source microblaze := by
  cases source <;> cases microblaze <;> rfl

def requiredInfrastructureDriverRoutes : List GraphDriverRoute :=
  [
    ⟨⟨"MMCM_BASE_inst", "CLKOUT1"⟩, ⟨"sys_clk", "value"⟩, [
    ⟨⟨"MMCM_BASE_inst", "CLKOUT1"⟩, ⟨"sys_clk0_dcm", "value"⟩⟩,
    ⟨⟨"sys_clk0_dcm", "value"⟩, ⟨"bufg_sysclk[3]", "I"⟩⟩,
    ⟨⟨"bufg_sysclk[3]", "O"⟩, ⟨"infra.sys_clk0", "value"⟩⟩,
    ⟨⟨"infra.sys_clk0", "value"⟩, ⟨"sys_clk", "value"⟩⟩]⟩,
    ⟨⟨"MMCM_BASE_inst", "CLKOUT2"⟩, ⟨"sys_clk90", "value"⟩, [
    ⟨⟨"MMCM_BASE_inst", "CLKOUT2"⟩, ⟨"sys_clk270_dcm", "value"⟩⟩,
    ⟨⟨"sys_clk270_dcm", "value"⟩, ⟨"bufg_sysclk[1]", "I"⟩⟩,
    ⟨⟨"bufg_sysclk[1]", "O"⟩, ⟨"infra.sys_clk270", "value"⟩⟩,
    ⟨⟨"infra.sys_clk270", "value"⟩, ⟨"sys_clk270", "value"⟩⟩,
    ⟨⟨"sys_clk270", "value"⟩, ⟨"sys_clk90_inverter", "in"⟩⟩,
    ⟨⟨"sys_clk90_inverter", "out"⟩, ⟨"sys_clk90", "value"⟩⟩]⟩,
    ⟨⟨"MMCM_BASE_inst", "CLKOUT1B"⟩, ⟨"sys_clk180", "value"⟩, [
    ⟨⟨"MMCM_BASE_inst", "CLKOUT1B"⟩, ⟨"sys_clk180_dcm", "value"⟩⟩,
    ⟨⟨"sys_clk180_dcm", "value"⟩, ⟨"bufg_sysclk[2]", "I"⟩⟩,
    ⟨⟨"bufg_sysclk[2]", "O"⟩, ⟨"infra.sys_clk180", "value"⟩⟩,
    ⟨⟨"infra.sys_clk180", "value"⟩, ⟨"sys_clk180", "value"⟩⟩]⟩,
    ⟨⟨"MMCM_BASE_inst", "CLKOUT2"⟩, ⟨"sys_clk270", "value"⟩, [
    ⟨⟨"MMCM_BASE_inst", "CLKOUT2"⟩, ⟨"sys_clk270_dcm", "value"⟩⟩,
    ⟨⟨"sys_clk270_dcm", "value"⟩, ⟨"bufg_sysclk[1]", "I"⟩⟩,
    ⟨⟨"bufg_sysclk[1]", "O"⟩, ⟨"infra.sys_clk270", "value"⟩⟩,
    ⟨⟨"infra.sys_clk270", "value"⟩, ⟨"sys_clk270", "value"⟩⟩]⟩,
    ⟨⟨"MMCM_BASE_inst", "CLKOUT3"⟩, ⟨"clk_200", "value"⟩, [
    ⟨⟨"MMCM_BASE_inst", "CLKOUT3"⟩, ⟨"clk_200_dcm", "value"⟩⟩,
    ⟨⟨"clk_200_dcm", "value"⟩, ⟨"bufg_sysclk[0]", "I"⟩⟩,
    ⟨⟨"bufg_sysclk[0]", "O"⟩, ⟨"infra.clk_200", "value"⟩⟩,
    ⟨⟨"infra.clk_200", "value"⟩, ⟨"clk_200", "value"⟩⟩]⟩,
    ⟨⟨"reset_process", "reg_z"⟩, ⟨"sys_rst", "value"⟩, [
    ⟨⟨"reset_process", "reg_z"⟩, ⟨"sys_rst_reg_z", "value"⟩⟩,
    ⟨⟨"sys_rst_reg_z", "value"⟩, ⟨"reset_output_and", "reg_z"⟩⟩,
    ⟨⟨"reset_output_and", "out"⟩, ⟨"infra.sys_rst", "value"⟩⟩,
    ⟨⟨"infra.sys_rst", "value"⟩, ⟨"sys_rst", "value"⟩⟩]⟩,
    ⟨⟨"idelayctrl_inst", "RDY"⟩, ⟨"idelay_rdy", "value"⟩, [
    ⟨⟨"idelayctrl_inst", "RDY"⟩, ⟨"infra.idelay_rdy", "value"⟩⟩,
    ⟨⟨"infra.idelay_rdy", "value"⟩, ⟨"idelay_rdy", "value"⟩⟩]⟩,
    ⟨⟨"MMCM_BASE_inst", "CLKOUT1"⟩, ⟨"wb_clk_i", "value"⟩, [
    ⟨⟨"MMCM_BASE_inst", "CLKOUT1"⟩, ⟨"sys_clk0_dcm", "value"⟩⟩,
    ⟨⟨"sys_clk0_dcm", "value"⟩, ⟨"bufg_sysclk[3]", "I"⟩⟩,
    ⟨⟨"bufg_sysclk[3]", "O"⟩, ⟨"infra.sys_clk0", "value"⟩⟩,
    ⟨⟨"infra.sys_clk0", "value"⟩, ⟨"sys_clk", "value"⟩⟩,
    ⟨⟨"sys_clk", "value"⟩, ⟨"wb_clk_i", "value"⟩⟩]⟩,
    ⟨⟨"reset_process", "reg_z"⟩, ⟨"wb_rst_i", "value"⟩, [
    ⟨⟨"reset_process", "reg_z"⟩, ⟨"sys_rst_reg_z", "value"⟩⟩,
    ⟨⟨"sys_rst_reg_z", "value"⟩, ⟨"reset_output_and", "reg_z"⟩⟩,
    ⟨⟨"reset_output_and", "out"⟩, ⟨"infra.sys_rst", "value"⟩⟩,
    ⟨⟨"infra.sys_rst", "value"⟩, ⟨"sys_rst", "value"⟩⟩,
    ⟨⟨"sys_rst", "value"⟩, ⟨"wb_rst_i", "value"⟩⟩]⟩]

def requiredAliasDriverRoutes (source : ClockSource) : List GraphDriverRoute :=
  match source with
  | .sys => [
    ⟨⟨"MMCM_BASE_inst", "CLKOUT1"⟩, ⟨"user_clk", "value"⟩, [
    ⟨⟨"MMCM_BASE_inst", "CLKOUT1"⟩, ⟨"sys_clk0_dcm", "value"⟩⟩,
    ⟨⟨"sys_clk0_dcm", "value"⟩, ⟨"bufg_sysclk[3]", "I"⟩⟩,
    ⟨⟨"bufg_sysclk[3]", "O"⟩, ⟨"infra.sys_clk0", "value"⟩⟩,
    ⟨⟨"infra.sys_clk0", "value"⟩, ⟨"sys_clk", "value"⟩⟩,
    ⟨⟨"sys_clk", "value"⟩, ⟨"user_clk", "value"⟩⟩]⟩,
    ⟨⟨"MMCM_BASE_inst", "CLKOUT2"⟩, ⟨"user_clk90", "value"⟩, [
    ⟨⟨"MMCM_BASE_inst", "CLKOUT2"⟩, ⟨"sys_clk270_dcm", "value"⟩⟩,
    ⟨⟨"sys_clk270_dcm", "value"⟩, ⟨"bufg_sysclk[1]", "I"⟩⟩,
    ⟨⟨"bufg_sysclk[1]", "O"⟩, ⟨"infra.sys_clk270", "value"⟩⟩,
    ⟨⟨"infra.sys_clk270", "value"⟩, ⟨"sys_clk270", "value"⟩⟩,
    ⟨⟨"sys_clk270", "value"⟩, ⟨"sys_clk90_inverter", "in"⟩⟩,
    ⟨⟨"sys_clk90_inverter", "out"⟩, ⟨"sys_clk90", "value"⟩⟩,
    ⟨⟨"sys_clk90", "value"⟩, ⟨"user_clk90", "value"⟩⟩]⟩,
    ⟨⟨"MMCM_BASE_inst", "CLKOUT1B"⟩, ⟨"user_clk180", "value"⟩, [
    ⟨⟨"MMCM_BASE_inst", "CLKOUT1B"⟩, ⟨"sys_clk180_dcm", "value"⟩⟩,
    ⟨⟨"sys_clk180_dcm", "value"⟩, ⟨"bufg_sysclk[2]", "I"⟩⟩,
    ⟨⟨"bufg_sysclk[2]", "O"⟩, ⟨"infra.sys_clk180", "value"⟩⟩,
    ⟨⟨"infra.sys_clk180", "value"⟩, ⟨"sys_clk180", "value"⟩⟩,
    ⟨⟨"sys_clk180", "value"⟩, ⟨"user_clk180", "value"⟩⟩]⟩,
    ⟨⟨"MMCM_BASE_inst", "CLKOUT2"⟩, ⟨"user_clk270", "value"⟩, [
    ⟨⟨"MMCM_BASE_inst", "CLKOUT2"⟩, ⟨"sys_clk270_dcm", "value"⟩⟩,
    ⟨⟨"sys_clk270_dcm", "value"⟩, ⟨"bufg_sysclk[1]", "I"⟩⟩,
    ⟨⟨"bufg_sysclk[1]", "O"⟩, ⟨"infra.sys_clk270", "value"⟩⟩,
    ⟨⟨"infra.sys_clk270", "value"⟩, ⟨"sys_clk270", "value"⟩⟩,
    ⟨⟨"sys_clk270", "value"⟩, ⟨"user_clk270", "value"⟩⟩]⟩]
  | .adc0 => [
    ⟨⟨"adc0_clk", "value"⟩, ⟨"user_clk", "value"⟩, [
    ⟨⟨"adc0_clk", "value"⟩, ⟨"user_clk", "value"⟩⟩]⟩,
    ⟨⟨"adc0_clk90", "value"⟩, ⟨"user_clk90", "value"⟩, [
    ⟨⟨"adc0_clk90", "value"⟩, ⟨"user_clk90", "value"⟩⟩]⟩,
    ⟨⟨"adc0_clk180", "value"⟩, ⟨"user_clk180", "value"⟩, [
    ⟨⟨"adc0_clk180", "value"⟩, ⟨"user_clk180", "value"⟩⟩]⟩,
    ⟨⟨"adc0_clk270", "value"⟩, ⟨"user_clk270", "value"⟩, [
    ⟨⟨"adc0_clk270", "value"⟩, ⟨"user_clk270", "value"⟩⟩]⟩]

def requiredSpiDriverRoutes : List GraphDriverRoute :=
  [
    ⟨⟨"spi_wb_bridge_inst", "wbm_cyc_o"⟩, ⟨"wbm_cyc_o", "value"⟩, [
    ⟨⟨"spi_wb_bridge_inst", "wbm_cyc_o"⟩, ⟨"wbm_cyc_o", "value"⟩⟩]⟩,
    ⟨⟨"spi_wb_bridge_inst", "wbm_stb_o"⟩, ⟨"wbm_stb_o", "value"⟩, [
    ⟨⟨"spi_wb_bridge_inst", "wbm_stb_o"⟩, ⟨"wbm_stb_o", "value"⟩⟩]⟩,
    ⟨⟨"spi_wb_bridge_inst", "wbm_we_o"⟩, ⟨"wbm_we_o", "value"⟩, [
    ⟨⟨"spi_wb_bridge_inst", "wbm_we_o"⟩, ⟨"wbm_we_o", "value"⟩⟩]⟩,
    ⟨⟨"spi_wb_bridge_inst", "wbm_sel_o"⟩, ⟨"wbm_sel_o", "value"⟩, [
    ⟨⟨"spi_wb_bridge_inst", "wbm_sel_o"⟩, ⟨"wbm_sel_o", "value"⟩⟩]⟩,
    ⟨⟨"spi_wb_bridge_inst", "wbm_adr_o"⟩, ⟨"wbm_adr_o", "value"⟩, [
    ⟨⟨"spi_wb_bridge_inst", "wbm_adr_o"⟩, ⟨"wbm_adr_o", "value"⟩⟩]⟩,
    ⟨⟨"spi_wb_bridge_inst", "wbm_dat_o"⟩, ⟨"wbm_dat_o", "value"⟩, [
    ⟨⟨"spi_wb_bridge_inst", "wbm_dat_o"⟩, ⟨"wbm_dat_o", "value"⟩⟩]⟩,
    ⟨⟨"spi_wb_bridge_inst", "miso"⟩, ⟨"miso", "value"⟩, [
    ⟨⟨"spi_wb_bridge_inst", "miso"⟩, ⟨"miso", "value"⟩⟩]⟩]

def requiredMicroblazeDriverRoutes : List GraphDriverRoute :=
  [
    ⟨⟨"snap_bd_inst", "CYC_O"⟩, ⟨"wbm_cyc_o", "value"⟩, [
    ⟨⟨"snap_bd_inst", "CYC_O"⟩, ⟨"wbm_cyc_o", "value"⟩⟩]⟩,
    ⟨⟨"snap_bd_inst", "STB_O"⟩, ⟨"wbm_stb_o", "value"⟩, [
    ⟨⟨"snap_bd_inst", "STB_O"⟩, ⟨"wbm_stb_o", "value"⟩⟩]⟩,
    ⟨⟨"snap_bd_inst", "WE_O"⟩, ⟨"wbm_we_o", "value"⟩, [
    ⟨⟨"snap_bd_inst", "WE_O"⟩, ⟨"wbm_we_o", "value"⟩⟩]⟩,
    ⟨⟨"snap_bd_inst", "SEL_O"⟩, ⟨"wbm_sel_o", "value"⟩, [
    ⟨⟨"snap_bd_inst", "SEL_O"⟩, ⟨"wbm_sel_o", "value"⟩⟩]⟩,
    ⟨⟨"snap_bd_inst", "ADR_O"⟩, ⟨"wbm_adr_o", "value"⟩, [
    ⟨⟨"snap_bd_inst", "ADR_O"⟩, ⟨"wbm_adr_o", "value"⟩⟩]⟩,
    ⟨⟨"snap_bd_inst", "DAT_O"⟩, ⟨"wbm_dat_o", "value"⟩, [
    ⟨⟨"snap_bd_inst", "DAT_O"⟩, ⟨"wbm_dat_o", "value"⟩⟩]⟩,
    ⟨⟨"snap_bd_inst", "UART_txd"⟩, ⟨"UART_txd", "value"⟩, [
    ⟨⟨"snap_bd_inst", "UART_txd"⟩, ⟨"UART_txd", "value"⟩⟩]⟩,
    ⟨⟨"snap_bd_inst", "RST_O"⟩, ⟨"wbm_rst_o", "value"⟩, [
    ⟨⟨"snap_bd_inst", "RST_O"⟩, ⟨"wbm_rst_o", "value"⟩⟩]⟩,
    ⟨⟨"snap_bd_inst", "spi_rtl_io0_o"⟩, ⟨"spi_rtl_io0", "value"⟩, [
    ⟨⟨"snap_bd_inst", "spi_rtl_io0_o"⟩, ⟨"spi_rtl_io0_o", "value"⟩⟩,
    ⟨⟨"spi_rtl_io0_o", "value"⟩, ⟨"spi_rtl_io0_inst", "I"⟩⟩,
    ⟨⟨"spi_rtl_io0_inst", "IO"⟩, ⟨"spi_rtl_io0", "value"⟩⟩]⟩,
    ⟨⟨"snap_bd_inst", "spi_rtl_io1_o"⟩, ⟨"spi_rtl_io1", "value"⟩, [
    ⟨⟨"snap_bd_inst", "spi_rtl_io1_o"⟩, ⟨"spi_rtl_io1_o", "value"⟩⟩,
    ⟨⟨"spi_rtl_io1_o", "value"⟩, ⟨"spi_rtl_io1_inst", "I"⟩⟩,
    ⟨⟨"spi_rtl_io1_inst", "IO"⟩, ⟨"spi_rtl_io1", "value"⟩⟩]⟩,
    ⟨⟨"snap_bd_inst", "spi_rtl_io2_o"⟩, ⟨"spi_rtl_io2", "value"⟩, [
    ⟨⟨"snap_bd_inst", "spi_rtl_io2_o"⟩, ⟨"spi_rtl_io2_o", "value"⟩⟩,
    ⟨⟨"spi_rtl_io2_o", "value"⟩, ⟨"spi_rtl_io2_inst", "I"⟩⟩,
    ⟨⟨"spi_rtl_io2_inst", "IO"⟩, ⟨"spi_rtl_io2", "value"⟩⟩]⟩,
    ⟨⟨"snap_bd_inst", "spi_rtl_io3_o"⟩, ⟨"spi_rtl_io3", "value"⟩, [
    ⟨⟨"snap_bd_inst", "spi_rtl_io3_o"⟩, ⟨"spi_rtl_io3_o", "value"⟩⟩,
    ⟨⟨"spi_rtl_io3_o", "value"⟩, ⟨"spi_rtl_io3_inst", "I"⟩⟩,
    ⟨⟨"spi_rtl_io3_inst", "IO"⟩, ⟨"spi_rtl_io3", "value"⟩⟩]⟩,
    ⟨⟨"snap_bd_inst", "spi_rtl_ss_o"⟩, ⟨"spi_rtl_ss", "value"⟩, [
    ⟨⟨"snap_bd_inst", "spi_rtl_ss_o"⟩, ⟨"spi_rtl_ss_o", "value"⟩⟩,
    ⟨⟨"spi_rtl_ss_o", "value"⟩, ⟨"spi_rtl_ss_inst", "I"⟩⟩,
    ⟨⟨"spi_rtl_ss_inst", "IO"⟩, ⟨"spi_rtl_ss", "value"⟩⟩]⟩]

def requiredDriverRoutes (source : ClockSource) (microblaze : Bool) : List GraphDriverRoute :=
  requiredInfrastructureDriverRoutes ++ requiredAliasDriverRoutes source ++
    (if microblaze then requiredMicroblazeDriverRoutes else requiredSpiDriverRoutes)

def generatedEndpointCheck (source : ClockSource) (microblaze : Bool) : Bool :=
  (generatedWires source microblaze).all (fun wire =>
    graphEndpointExists (generatedNodes source microblaze) wire.source &&
    graphEndpointExists (generatedNodes source microblaze) wire.target)

theorem generated_endpoint_check (source : ClockSource) (microblaze : Bool) :
    generatedEndpointCheck source microblaze = true := by
  cases source <;> cases microblaze <;> decide +kernel

/-- Every generated wire endpoint resolves to a declared node and named pin,
for both selected clocks and both controller branches. -/
theorem generated_wire_endpoints_exist (source : ClockSource) (microblaze : Bool)
    (wire : GraphWire) (hw : wire ∈ generatedWires source microblaze) :
    (∃ node ∈ generatedNodes source microblaze,
      node.name = wire.source.node ∧ wire.source.port ∈ node.ports) ∧
    (∃ node ∈ generatedNodes source microblaze,
      node.name = wire.target.node ∧ wire.target.port ∈ node.ports) := by
  have h := (List.all_eq_true.mp (generated_endpoint_check source microblaze)) wire hw
  simpa only [Bool.and_eq_true, graphEndpointExists, List.any_eq_true,
    beq_iff_eq, List.contains_iff_mem, and_assoc] using h

def generatedDriverCheck (source : ClockSource) (microblaze : Bool) : Bool :=
  (declaredBackendOutputs microblaze).all (fun output =>
    (requiredDriverRoutes source microblaze).any (fun route =>
      route.output == output &&
      graphRouteCheck (buildGeneratedGraph source microblaze)
        (concreteDriverEndpoints source microblaze) route))

theorem generated_driver_check (source : ClockSource) (microblaze : Bool) :
    generatedDriverCheck source microblaze = true := by
  cases source <;> cases microblaze <;> decide +kernel

/-- Every declared backend output has a concrete, nonempty, connected route
whose every wire occurs in the emitted graph. The driver and output endpoints
are distinct and each resolves to a declared node/pin. -/
theorem generated_outputs_have_drivers (source : ClockSource) (microblaze : Bool)
    (output : GraphEndpoint) (ho : output ∈ declaredBackendOutputs microblaze) :
    ∃ route ∈ requiredDriverRoutes source microblaze, route.output = output ∧
      graphRouteCheck (buildGeneratedGraph source microblaze)
        (concreteDriverEndpoints source microblaze) route = true := by
  have h := (List.all_eq_true.mp (generated_driver_check source microblaze)) output ho
  simpa only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, and_assoc] using h

/-- The checker predicate includes a nonempty path and an actual concrete
primitive or environment driver, so empty driver lists cannot satisfy it. -/
theorem graph_route_nonvacuous (graph : GeneratedGraph) (drivers : List GraphEndpoint)
    (route : GraphDriverRoute) (h : graphRouteCheck graph drivers route = true) :
    route.driver ∈ drivers ∧ route.driver ≠ route.output ∧ route.path ≠ [] ∧
      ∀ wire ∈ route.path, wire ∈ graph.wires := by
  have h' := h
  simp only [graphRouteCheck, Bool.and_eq_true,
    List.contains_iff_mem, List.all_eq_true] at h'
  rcases h' with ⟨⟨⟨⟨⟨⟨hd, _⟩, _⟩, hne⟩, hp⟩, _⟩, hw⟩
  refine ⟨hd, by simpa using hne, ?_, hw⟩
  intro empty
  simp [empty] at hp

/-- The path starts at its concrete driver and ends at its output, with every
successive edge meeting at the same declared cell or signal node. -/
theorem graph_route_connected (graph : GeneratedGraph) (drivers : List GraphEndpoint)
    (route : GraphDriverRoute) (h : graphRouteCheck graph drivers route = true) :
    graphPathJoins route.path = true ∧ graphPathEnd route.path = some route.output ∧
      ∃ first rest, route.path = first :: rest ∧ first.source = route.driver := by
  have h' := h
  simp only [graphRouteCheck, Bool.and_eq_true] at h'
  have hp := h'.1.1.2
  have hj := h'.1.2
  cases he : route.path with
  | nil => simp [he] at hp
  | cons first rest =>
      simp only [he, Bool.and_eq_true, beq_iff_eq] at hp
      exact ⟨by simpa only [he] using hj, hp.2, first, rest, rfl, hp.1⟩

/-- Fully expanded output-driver guarantee, independent of empty SLX ports. -/
theorem generated_outputs_have_concrete_paths (source : ClockSource) (microblaze : Bool)
    (output : GraphEndpoint) (ho : output ∈ declaredBackendOutputs microblaze) :
    ∃ route ∈ requiredDriverRoutes source microblaze,
      route.output = output ∧ route.driver ∈ concreteDriverEndpoints source microblaze ∧
      route.driver ≠ output ∧ route.path ≠ [] ∧
      graphPathJoins route.path = true ∧ graphPathEnd route.path = some output ∧
      (∃ first rest, route.path = first :: rest ∧ first.source = route.driver) ∧
      ∀ wire ∈ route.path, wire ∈ generatedWires source microblaze := by
  obtain ⟨route, hr, ho', checked⟩ :=
    generated_outputs_have_drivers source microblaze output ho
  obtain ⟨hd, hne, hn, hw⟩ := graph_route_nonvacuous
    (buildGeneratedGraph source microblaze) (concreteDriverEndpoints source microblaze)
    route checked
  obtain ⟨hj, he, hs⟩ := graph_route_connected
    (buildGeneratedGraph source microblaze) (concreteDriverEndpoints source microblaze)
    route checked
  exact ⟨route, hr, ho', hd, ho' ▸ hne, hn, hj, ho' ▸ he, hs, hw⟩


/-- Obligations on the graph actually carried by the emitted plan. Required
nodes, connections and outputs have independent specifications; neither the
planner nor the generated graph constructor occurs in this predicate. -/
def GraphStructuralSpec (source : ClockSource) (microblaze : Bool)
    (graph : GeneratedGraph) : Prop :=
  graph.nodes = requiredNodes source microblaze ∧
  graph.wires = requiredConnections source microblaze ∧
  (∀ wire ∈ graph.wires,
    (∃ node ∈ graph.nodes, node.name = wire.source.node ∧ wire.source.port ∈ node.ports) ∧
    (∃ node ∈ graph.nodes, node.name = wire.target.node ∧ wire.target.port ∈ node.ports)) ∧
  (∀ output ∈ requiredBackendOutputs microblaze,
    ∃ route ∈ requiredDriverRoutes source microblaze, route.output = output ∧
      graphRouteCheck graph (concreteDriverEndpoints source microblaze) route = true)

theorem generated_graph_contract (source : ClockSource) (microblaze : Bool) :
    GraphStructuralSpec source microblaze (buildGeneratedGraph source microblaze) := by
  refine ⟨generated_nodes_exact source microblaze, generated_connections_exact source microblaze, ?_, ?_⟩
  · exact generated_wire_endpoints_exist source microblaze
  · intro output ho
    apply generated_outputs_have_drivers source microblaze output
    rwa [backend_output_obligations_exact]

def InitSpec (library : Bool) (hubs : List String) (outcome : InitOutcome) : Prop :=
  if library then outcome = .bypassed
  else
    (∃ hub, hubs = [hub] ∧ outcome =
      .configured [.renameBlock "SNAP", .setHardware hub "xc7k160tffg676-2"]) ∨
    ((∀ hub, hubs ≠ [hub]) ∧ outcome = .hubError)

/-- Full public metadata/topology specification. No correctness of generated
external IP is assumed: children are exact ordered construction requests. -/
def PlanSpec (c : Config Float) (p : FamilyPlan Float) : Prop :=
  p.metadata = c ∧
  GraphStructuralSpec c.clockSource c.useMicroblaze p.graph ∧
  p.finalPlatformClockRate = (if c.clockSource = .sys then 100 else c.clockRate) ∧
  p.xsg.userClockRate = c.clockRate ∧
  p.xsg.requirements = requiredClockSpec c.clockSource ∧
  p.xsg.provisions = ["user_clk", "user_clk90", "user_clk180", "user_clk270"] ∧
  p.xsg.childTag = "xps:snap" ∧ p.xsg.childConfig = c ∧
  p.xsg.keptSignalCalls =
    ["sys_clk", "user_clk", "user_clk90", "user_clk180", "user_clk270", "sys_clk"] ∧
  p.xsg.aliases = aliasSpec c.clockSource ∧
  p.snap.sourceGroups = ["infrastructure", "wbs_arbiter"] ∧
  p.snap.userMemAddress = 32768 ∧ p.snap.secondaryImageByteOffset = 8388608 ∧ p.snap.golden = false ∧
  p.snap.infrastructureEntity = "snap_infrastructure" ∧
  p.snap.infrastructureInstance = "snap_infrastructure_inst" ∧
  p.snap.infrastructureBindings.map (fun b => (b.port, b.signal)) =
    [("sys_clk_buf_n", "sys_clk_n"), ("sys_clk_buf_p", "sys_clk_p"),
     ("sys_clk0", "sys_clk"), ("sys_clk180", "sys_clk180"),
     ("sys_clk270", "sys_clk270"), ("clk_200", "clk_200"),
     ("sys_rst", "sys_rst"), ("idelay_rdy", "idelay_rdy")] ∧
  p.snap.infrastructureBindings.map (fun b => b.topInput) =
    [true, true, false, false, false, false, false, false] ∧
  p.snap.infrastructureBindings.map (fun b => (b.rawPort, b.rawSignal)) =
    [("sys_clk_buf_n", "sys_clk_n"), ("sys_clk_buf_p", "sys_clk_p"),
     ("sys_clk0     ", "sys_clk   "), ("sys_clk180   ", "sys_clk180"),
     ("sys_clk270   ", "sys_clk270"), ("clk_200      ", "clk_200   "),
     ("sys_rst      ", "sys_rst   "), ("idelay_rdy   ", "idelay_rdy")] ∧
  p.snap.primitives = primitiveSpec ∧
  p.snap.quarterClockAlias = ("sys_clk90", "~sys_clk270") ∧
  p.snap.clockConstants = ⟨5, 6, 1, 12, 6, 0, 270⟩ ∧
  p.snap.children.map (fun child => child.tag) = childTagSpec c.useMicroblaze ∧
  p.snap.children.head? = some
    { tag := "xps:sys_block", parameters := [("board_id", "12"), ("rev_maj", "12"),
      ("rev_min", "0"), ("rev_rcs", "32"), ("scratchpad", "0")] } ∧
  (∀ child ∈ p.snap.children.drop 1, child.parameters = []) ∧
  p.snap.constraints =
    [.pin "sys_clk_n" "sys_clk_n", .pin "sys_clk_p" "sys_clk_p", .clock "sys_clk_p" 5,
     .raw "set_property CONFIG_VOLTAGE 2.5 [current_design]",
     .raw "set_property CFGBVS VCCO [current_design]",
     .raw "set_property BITSTREAM.CONFIG.CONFIGRATE 33 [current_design]",
     .raw "set_property BITSTREAM.CONFIG.SPI_BUSWIDTH 4 [current_design]",
     .raw "set_property BITSTREAM.CONFIG.SPI_32BIT_ADDR Yes [current_design]",
     .raw "set_property BITSTREAM.CONFIG.TIMER_CFG 2000000 [current_design]",
     .raw "set_property BITSTREAM.CONFIG.CONFIGFALLBACK ENABLE [current_design]"] ∧
  p.snap.promgenOutputs = ["mcs", "prm"] ∧
  p.snap.promgen =
    ["write_cfgmem  -format mcs -size 32 -interface SPIx4 -loadbit \"up 0x0 ./myproj.runs/impl_1/top.bit \" -checksum -file \"./myproj.runs/impl_1/top.mcs\" -force",
     "write_cfgmem  -format mcs -size 32 -interface SPIx4 -loadbit \"up 0x00800000 ./myproj.runs/impl_1/top.bit \" -checksum -file \"./myproj.runs/impl_1/top_0x800000.mcs\" -force",
     "write_cfgmem  -format bin -size 32 -interface SPIx4 -loadbit \"up 0x0 ./myproj.runs/impl_1/top.bit \" -checksum -file \"./myproj.runs/impl_1/top.bin\" -force"]

/-- The earliest missing symbolic resource is identified by its list position,
not by evaluating possibly equal clock payloads. -/
def FirstMissingSpec (available required : List String) (missing : String) : Prop :=
  ∃ before after, required = before ++ missing :: after ∧
    missing ∉ available ∧ ∀ name ∈ before, name ∈ available

def PositiveFinite (value : Float) : Prop := value.isFinite = true ∧ 0 < value

def expectedClockRate (source : ClockSource) (rate : Float) : Float :=
  match source with | .sys => 100 | .adc0 => rate

def expectedTiming (c : Config Float) : TimingParameters :=
  { clockRate := expectedClockRate c.clockSource c.clockRate
    clockPeriod := 1000 / expectedClockRate c.clockSource c.clockRate
    samplePeriod := c.samplePeriod }

/-- Independently written legality: checked finite positive inputs, SNAP's
absolute system-rate tolerance, and a finite reciprocal period. No integrality
restriction is imposed on either edited timing value. -/
def LegalConfig (c : Config Float) : Prop :=
  PositiveFinite c.clockRate ∧
  (c.clockSource = .sys → (c.clockRate - 100).abs ≤ 0.000000001) ∧
  (1000 / expectedClockRate c.clockSource c.clockRate).isFinite = true ∧
  PositiveFinite c.samplePeriod

/-- The complete, ordered validation partition; it does not call the executable
resolvers. In particular, a zero/negative/NaN/infinite rate cannot reach VMC. -/
def TimingSpec (c : Config Float) (result : Except TimingError TimingParameters) : Prop :=
  result =
    if c.clockRate.isFinite then
      if 0 < c.clockRate then
        if c.clockSource = .sys ∧ ¬ (c.clockRate - 100).abs ≤ 0.000000001 then
          .error .systemRateMismatch
        else
          if (1000 / expectedClockRate c.clockSource c.clockRate).isFinite then
            if c.samplePeriod.isFinite then
              if 0 < c.samplePeriod then .ok (expectedTiming c) else .error .nonpositive
            else .error .nonfinite
          else .error .nonfiniteClockPeriod
      else .error .nonpositive
    else .error .nonfinite

/-- Child clock requirements are part of the accepted family, not ignored
metadata. Every listed `requires` field participates in the DRC check. -/
def RunSpec (c : Config Float) (external : List String)
    (result : Except FamilyError (FamilyPlan Float)) : Prop :=
  match result with
  | .ok p => PlanSpec c p ∧ LegalConfig c ∧
      ∀ object ∈ clockConsumerObjects c.clockSource c.useMicroblaze,
        ∀ name ∈ object.requires, name ∈ familyProvisions c.useMicroblaze external
  | .error (.timing error) => TimingSpec c (.error error)
  | .error (.missingResource missing) => LegalConfig c ∧
      FirstMissingSpec (familyProvisions c.useMicroblaze external)
        ((clockConsumerObjects c.clockSource c.useMicroblaze).flatMap DrcObject.requires) missing

theorem configurations_exhaustive {Value : Type u} (c : Config Value) :
    (c.clockSource = .sys ∨ c.clockSource = .adc0) ∧
    (c.useMicroblaze = false ∨ c.useMicroblaze = true) ∧
    (c.synthesisTool = .leonardoSpectrum ∨ c.synthesisTool = .synplify ∨
     c.synthesisTool = .synplifyPro ∨ c.synthesisTool = .xst) := by
  rcases c with ⟨clock, rate, sample, micro, synth, raw⟩
  cases clock <;> cases micro <;> cases synth <;> simp

theorem initialize_contract (library : Bool) (hubs : List String) :
    InitSpec library hubs (initializeMask library hubs) := by
  cases library with
  | true => rfl
  | false =>
    cases hubs with
    | nil => simp [InitSpec, initializeMask]
    | cons hub rest =>
      cases rest with
      | nil => simp [InitSpec, initializeMask, platformName, fpgaPart]
      | cons other tail => simp [InitSpec, initializeMask]

theorem requirements_contract (source : ClockSource) :
    clockRequirements source = requiredClockSpec source := by
  cases source <;> rfl

theorem alias_table_contract (source : ClockSource) :
    userClockAliases source = aliasSpec source := by
  cases source <;> rfl

/-- The model's primitive table matches the independently written literal spec. -/
theorem primitives_contract : infrastructurePrimitives = primitiveSpec := rfl

theorem plan_contract (c : Config Float) :
    PlanSpec c (buildPlan c) := by
  rcases c with ⟨clock, rate, sample, micro, synth, raw⟩
  cases clock <;> cases micro <;>
    simp [PlanSpec, buildPlan, buildXsgPlan, buildSnapPlan, clockRequirements,
      phaseSuffixes, clockSourceName, requiredClockSpec, userClockNames,
      xsgKeptSignalCalls, userClockAliases, aliasSpec, userMemoryAddress, secondaryImageOffset,
      effectiveClockRate,
      infrastructurePorts, quarterClockAssignment, infrastructureClocks,
      snapChildren, systemBlock, controllerChildren, childTagSpec,
      constraints, baseConstraints, promgenCommands, promgenOutputExtensions, primitives_contract,
      generated_graph_contract]

theorem firstMissing_none_iff (available required : List String) :
    firstMissing available required = none ↔ ∀ name ∈ required, name ∈ available := by
  induction required with
  | nil => simp [firstMissing]
  | cons name rest ih =>
    by_cases h : name ∈ available
    · simp [firstMissing, h, ih]
    · simp [firstMissing, h]

theorem firstMissing_some_contract (available required : List String) (missing : String)
    (h : firstMissing available required = some missing) :
    FirstMissingSpec available required missing := by
  induction required with
  | nil => simp [firstMissing] at h
  | cons name rest ih =>
    by_cases hn : name ∈ available
    · have hr : firstMissing available rest = some missing := by
        simpa [firstMissing, List.contains_iff_mem, hn] using h
      rcases ih hr with ⟨before, after, heq, hmiss, hp⟩
      refine ⟨name :: before, after, ?_, hmiss, ?_⟩
      · simp [heq]
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hn
        · exact hp x hx
    · have heq : name = missing := by
        simpa [firstMissing, List.contains_iff_mem, hn] using h
      subst missing
      exact ⟨[], rest, rfl, hn, by simp⟩

theorem positive_finite_success_iff (value result : Float) :
    requirePositiveFinite value = .ok result ↔ PositiveFinite value ∧ value = result := by
  by_cases hf : value.isFinite = true <;> by_cases hp : 0 < value <;>
    simp [requirePositiveFinite, PositiveFinite, hf, hp]

theorem effective_rate_matches_spec (source : ClockSource) (rate : Float) :
    effectiveClockRate source rate = expectedClockRate source rate := by
  cases source <;> rfl

theorem timing_contract (c : Config Float) : TimingSpec c (resolveTiming c) := by
  rcases c with ⟨source, rate, sample, micro, synth, raw⟩
  cases source <;>
    by_cases hf : rate.isFinite = true <;> by_cases hp : 0 < rate <;>
    by_cases ht : (rate - 100).abs ≤ 0.000000001 <;>
    by_cases hsf : sample.isFinite = true <;> by_cases hsp : 0 < sample <;>
    simp [TimingSpec, resolveTiming, resolveClockRate, requirePositiveFinite,
      systemRateWithinTolerance, expectedClockRate, expectedTiming, hf, hp, ht, hsf, hsp,
      bind, Except.bind]

theorem timing_success_iff (c : Config Float) (timing : TimingParameters) :
    resolveTiming c = .ok timing ↔ LegalConfig c ∧ expectedTiming c = timing := by
  have finite100 : ((1000 : Float) / 100).isFinite = true := by decide
  have hs := timing_contract c
  unfold TimingSpec at hs
  rw [hs]
  rcases c with ⟨source, rate, sample, micro, synth, raw⟩
  cases source <;>
    by_cases hf : rate.isFinite = true <;> by_cases hp : 0 < rate <;>
    by_cases ht : (rate - 100).abs ≤ 0.000000001 <;>
    by_cases hq : (1000 / rate).isFinite = true <;>
    by_cases hsf : sample.isFinite = true <;> by_cases hsp : 0 < sample <;>
    simp [LegalConfig, PositiveFinite, expectedClockRate, hf, hp, ht, hq, hsf, hsp, finite100]

theorem legal_timing_accepted (c : Config Float) (legal : LegalConfig c) :
    resolveTiming c = .ok (expectedTiming c) :=
  (timing_success_iff c _).mpr ⟨legal, rfl⟩

theorem drc_reads_declared_requirements (available : List String) (objects : List DrcObject) :
    checkDrcObjects available objects = none ↔
      ∀ object ∈ objects, ∀ name ∈ object.requires, name ∈ available := by
  rw [checkDrcObjects, firstMissing_none_iff]
  simp only [List.mem_flatMap]
  constructor
  · intro h object ho name hn
    exact h name ⟨object, ho, hn⟩
  · intro h name hn
    obtain ⟨object, ho, hn⟩ := hn
    exact h object ho name hn

/-- Both controller branches now register their system-clock requirement in
`requires`; the discrete XADC branch additionally registers the Wishbone clock.
This equivalence quantifies over arbitrary provision sets, so omissions cannot
be hidden by the successful platform's usual resources. -/
theorem peripheral_drc_clock_contract (available : List String)
    (source : ClockSource) (microblaze : Bool) :
    checkDrcObjects available (clockConsumerObjects source microblaze) = none ↔
      (∀ name ∈ requiredClockSpec source, name ∈ available) ∧
      "sys_clk" ∈ available ∧ (microblaze = false → "wb_clk" ∈ available) := by
  rw [drc_reads_declared_requirements]
  cases microblaze <;>
    simp [clockConsumerObjects, requirements_contract]

/-- Every successful build has passed timing and every generated peripheral's
clock requirement. Every failure is attributed to its source validation stage. -/
theorem complete_contract (c : Config Float) (external : List String) :
    RunSpec c external (runFamily c external) := by
  unfold runFamily
  cases ht : resolveTiming c with
  | error error =>
    simpa [RunSpec, ht] using timing_contract c
  | ok timing =>
    have legal := ((timing_success_iff c timing).mp ht).1
    cases hr : checkFamilyResources c.clockSource c.useMicroblaze external with
    | none =>
      exact ⟨plan_contract c, legal, (drc_reads_declared_requirements _ _).mp hr⟩
    | some missing =>
      exact ⟨legal, firstMissing_some_contract _ _ missing hr⟩

/-- The graph guarantees apply to the actual family-plan field, including
plans returned by the guarded executable runner. -/
theorem plan_graph_contract (c : Config Float) :
    GraphStructuralSpec c.clockSource c.useMicroblaze (buildPlan c).graph :=
  generated_graph_contract c.clockSource c.useMicroblaze

theorem plan_nodes_exact (c : Config Float) :
    (buildPlan c).graph.nodes = requiredNodes c.clockSource c.useMicroblaze :=
  (plan_graph_contract c).1

theorem plan_spi_has_xadc (c : Config Float) (spi : c.useMicroblaze = false) :
    (⟨"xadc_inst", [], .cell⟩ : GraphNode) ∈ (buildPlan c).graph.nodes := by
  rw [plan_nodes_exact, spi]
  cases c.clockSource <;> decide

theorem successful_run_graph_contract (c : Config Float) (external : List String)
    (plan : FamilyPlan Float) (success : runFamily c external = .ok plan) :
    GraphStructuralSpec c.clockSource c.useMicroblaze plan.graph := by
  have hr := complete_contract c external
  rw [success] at hr
  exact hr.1.2.1

theorem plan_wire_endpoints_exist (c : Config Float) (wire : GraphWire)
    (emitted : wire ∈ (buildPlan c).graph.wires) :
    (∃ node ∈ (buildPlan c).graph.nodes,
      node.name = wire.source.node ∧ wire.source.port ∈ node.ports) ∧
    (∃ node ∈ (buildPlan c).graph.nodes,
      node.name = wire.target.node ∧ wire.target.port ∈ node.ports) :=
  (plan_graph_contract c).2.2.1 wire emitted

theorem plan_outputs_have_concrete_paths (c : Config Float) (output : GraphEndpoint)
    (listed : output ∈ requiredBackendOutputs c.useMicroblaze) :
    ∃ route ∈ requiredDriverRoutes c.clockSource c.useMicroblaze,
      route.output = output ∧ route.driver ∈ concreteDriverEndpoints c.clockSource c.useMicroblaze ∧
      route.driver ≠ output ∧ route.path ≠ [] ∧
      graphPathJoins route.path = true ∧ graphPathEnd route.path = some output ∧
      (∃ first rest, route.path = first :: rest ∧ first.source = route.driver) ∧
      ∀ wire ∈ route.path, wire ∈ (buildPlan c).graph.wires := by
  obtain ⟨route, hr, ho, checked⟩ := (plan_graph_contract c).2.2.2 output listed
  obtain ⟨hd, hne, hn, hw⟩ := graph_route_nonvacuous (buildPlan c).graph
    (concreteDriverEndpoints c.clockSource c.useMicroblaze) route checked
  obtain ⟨hj, he, hs⟩ := graph_route_connected (buildPlan c).graph
    (concreteDriverEndpoints c.clockSource c.useMicroblaze) route checked
  exact ⟨route, hr, ho, hd, ho ▸ hne, hn, hj, ho ▸ he, hs, hw⟩

theorem sys_clock_needs_no_external_provider (external : List String) :
    checkClockResources .sys external = none := by
  apply (firstMissing_none_iff _ _).mpr
  intro name hn
  simp [clockRequirements, phaseSuffixes, clockSourceName] at hn
  rcases hn with rfl | rfl | rfl | rfl <;> simp [platformProvisions]

theorem adc_clock_exact_service (external : List String) :
    checkClockResources .adc0 external = none ↔
      "adc0_clk" ∈ external ∧ "adc0_clk90" ∈ external ∧
      "adc0_clk180" ∈ external ∧ "adc0_clk270" ∈ external := by
  rw [checkClockResources, firstMissing_none_iff]
  simp [clockRequirements, phaseSuffixes, clockSourceName, platformProvisions]

theorem resources_self_witness (source : ClockSource) :
    checkClockResources source (requiredClockSpec source) = none := by
  apply (firstMissing_none_iff _ _).mpr
  intro name hn
  exact List.mem_append_right _ (by simpa [requirements_contract] using hn)

theorem family_resources_self_witness (source : ClockSource) (microblaze : Bool) :
    checkFamilyResources source microblaze (requiredClockSpec source) = none := by
  apply (drc_reads_declared_requirements _ _).mpr
  cases source <;> cases microblaze <;>
    simp [clockConsumerObjects, clockRequirements, phaseSuffixes, clockSourceName,
      familyProvisions, platformProvisions, userClockNames, controllerProvisions,
      requiredClockSpec]

theorem productive_configurations (c : Config Float) (legal : LegalConfig c) :
    runFamily c (requiredClockSpec c.clockSource) = .ok (buildPlan c) := by
  simp [runFamily, legal_timing_accepted c legal, family_resources_self_witness]

theorem default_configuration_legal : LegalConfig defaultConfig := by
  unfold LegalConfig PositiveFinite defaultConfig expectedClockRate
  decide

theorem default_configuration_productive :
    runFamily defaultConfig [] = .ok (buildPlan defaultConfig) := by
  have resources : checkFamilyResources .sys false [] = none := by decide
  rw [runFamily, legal_timing_accepted defaultConfig default_configuration_legal]
  simp [defaultConfig, resources]

theorem copied_metadata (c : Config Float) :
    (buildPlan c).metadata = c ∧ (buildPlan c).xsg.childConfig = c ∧
    (buildPlan c).xsg.userClockRate = c.clockRate := by
  exact ⟨rfl, rfl, rfl⟩

theorem children_partition (microblaze : Bool) :
    (buildSnapPlan microblaze).children.map (fun child => child.tag) = childTagSpec microblaze ∧
    (buildSnapPlan microblaze).children.length = (if microblaze then 2 else 3) := by
  cases microblaze <;> exact ⟨rfl, rfl⟩

theorem children_have_distinct_identities (microblaze : Bool) :
    ((buildSnapPlan microblaze).children.map (fun child => child.tag)).Nodup := by
  cases microblaze <;> decide

theorem clock_names_have_distinct_identities (source : ClockSource) :
    (clockRequirements source).Nodup ∧
    ((userClockAliases source).map Prod.fst).Nodup ∧
    ((userClockAliases source).map Prod.snd) = clockRequirements source := by
  cases source <;> decide

def CompilerActionsSpec (timing : TimingParameters) (hub system directory : String) (remove update : Bool)
    (actions : List CompileAction) : Prop :=
  actions =
    [.setHub hub system "SelectHardware" (.text "xc7k160tffg676-2"),
     .setHub hub system "TreatDesignAsLegacyHDL" (.number 1),
     .setHub hub system "SelectSubsystem" (.number 1),
     .setHub hub system "HardwareDescription" (.text "VHDL"),
     .setHub hub system "FPGAClockPeriod" (.formatted17 timing.clockPeriod),
     .setHub hub system "SimulinkSystemPeriod" (.formatted17 timing.samplePeriod),
     .setHub hub system "ClockPinLocation" (.text "d7hack")] ++
    (if remove then [.removeDirectory (directory ++ "/sysgen")] else []) ++
    [.setHub hub system "ExportDirectory" (.text (directory ++ "/sysgen")),
     .setHub hub system "IPLibrary" (.text "SysGen"),
     .setHub hub system "IPName" (.text system),
     .setHub hub system "ExportType" (.text "IP Catalog")] ++
    (if update then [.updateDiagram system] else []) ++ [.exportIP hub]

def CompilerSpec (c : Config Float) (ctx : CompilerContext)
    (result : CompilePlan) : Prop :=
  result.initialActions =
    [.suppressWarning "Simulink:Engine:UsingDefaultMaxStepSize",
     .suppressWarning "Simulink:Engine:UsingDiscreteSolver",
     .suppressWarning "Simulink:Engine:OutputNotConnected",
     .suppressWarning "Simulink:Engine:InputNotConnected"] ++
      (if ctx.skipLoad then [] else [.loadModel ctx.modelPath]) ∧
  match result.outcome with
  | .hubError => ∀ hub, ctx.hubs ≠ [hub]
  | .platformError => (∃ hub, ctx.hubs = [hub]) ∧ ∀ platform, ctx.platforms ≠ [platform]
  | .timingError error => (∃ hub, ctx.hubs = [hub]) ∧
      (∃ platform, ctx.platforms = [platform]) ∧ TimingSpec c (.error error)
  | .planned platform actions => ∃ hub timing, ctx.hubs = [hub] ∧ ctx.platforms = [platform] ∧
      TimingSpec c (.ok timing) ∧
      CompilerActionsSpec timing hub ctx.currentSystem ctx.compileDir
        ctx.exportDirectoryExists ctx.updateDiagram actions

theorem compiler_actions_contract (timing : TimingParameters) (ctx : CompilerContext) (hub : String) :
    CompilerActionsSpec timing hub ctx.currentSystem ctx.compileDir
      ctx.exportDirectoryExists ctx.updateDiagram (vmcActions timing ctx hub) := by
  rfl

theorem compiler_contract (c : Config Float) (ctx : CompilerContext) :
    CompilerSpec c ctx (compilePlan c ctx) := by
  refine ⟨rfl, ?_⟩
  rcases ctx with ⟨hubs, platforms, system, directory, model, skip, update, remove⟩
  cases hubs with
  | nil => simp [compilePlan, compileOutcome]
  | cons hub rest =>
    cases rest with
    | cons other tail => simp [compilePlan, compileOutcome]
    | nil =>
      cases platforms with
      | nil => simp [compilePlan, compileOutcome]
      | cons platform tail =>
        cases tail with
        | nil =>
          cases ht : resolveTiming c with
          | error error =>
            simp only [compilePlan, compileOutcome, ht]
            refine ⟨⟨hub, rfl⟩, ⟨platform, rfl⟩, ?_⟩
            simpa [ht] using timing_contract c
          | ok timing =>
            simp only [compilePlan, compileOutcome, ht]
            refine ⟨hub, timing, by trivial, by trivial, ?_, compiler_actions_contract _ _ _⟩
            simpa [ht] using timing_contract c
        | cons other rest => simp [compilePlan, compileOutcome]

theorem compilation_ignores_raw_metadata (c : Config Float) (raw : String)
    (ctx : CompilerContext) :
    compilePlan { c with rawClockRate := raw } ctx = compilePlan c ctx := rfl

theorem export_result_partition (code : Int) :
    (finishExport code = .succeeded ↔ code = 0) ∧
    (code ≠ 0 → finishExport code = .vendorError code) := by
  by_cases h : code = 0 <;> simp [finishExport, h]

theorem library_bypasses_missing_hub : initializeMask true [] = .bypassed := rfl

theorem no_hub_rejected : initializeMask false [] = .hubError := rfl

theorem multiple_hubs_rejected (a b : String) (rest : List String) :
    initializeMask false (a :: b :: rest) = .hubError := rfl

theorem singleton_hub_identity (hub : String) :
    initializeMask false [hub] =
      .configured [.renameBlock "SNAP", .setHardware hub "xc7k160tffg676-2"] := rfl

theorem adc_without_provider_rejected :
    checkClockResources .adc0 [] = some "adc0_clk" := by decide

theorem adc_missing_last_phase :
    checkClockResources .adc0 ["adc0_clk", "adc0_clk90", "adc0_clk180"] =
      some "adc0_clk270" := by decide

theorem controller_choices_distinguishable :
    (buildSnapPlan true).children ≠ (buildSnapPlan false).children := by decide

/-- The remaining SLX menu still selects a legacy label; the source targets
Vivado independently of that label. This is the deferred Phase-2 witness. -/
theorem synthesis_label_counterexample (ctx : CompilerContext) :
    compilePlan { defaultConfig with synthesisTool := .synplifyPro } ctx =
      compilePlan defaultConfig ctx ∧ backendTarget = "vivado" ∧
      synthesisToolName defaultConfig.synthesisTool = "XST" := by
  exact ⟨rfl, rfl, rfl⟩

/-- Distinguish the byte-addressed image slot from the encoded boot register.
The TCL command uses the byte address, not its eight-bit-shifted encoding. -/
theorem flash_byte_address_contract (microblaze : Bool) :
    (buildSnapPlan microblaze).secondaryImageByteOffset = 0x00800000 ∧
    (buildSnapPlan microblaze).userMemAddress * 256 =
      (buildSnapPlan microblaze).secondaryImageByteOffset ∧
    (buildSnapPlan microblaze).secondaryImageByteOffset ≠ (buildSnapPlan microblaze).userMemAddress ∧
    (buildSnapPlan microblaze).promgenOutputs = ["mcs", "prm"] ∧
    (buildSnapPlan microblaze).promgen[1]? = some
      "write_cfgmem  -format mcs -size 32 -interface SPIx4 -loadbit \"up 0x00800000 ./myproj.runs/impl_1/top.bit \" -checksum -file \"./myproj.runs/impl_1/top_0x800000.mcs\" -force" := by
  refine ⟨rfl, ?_, ?_, rfl, rfl⟩
  · change (8388608 >>> 8) * 256 = (8388608 : Nat)
    decide
  · change (8388608 : Nat) ≠ (8388608 >>> 8)
    decide

theorem legal_compiler_plan (c : Config Float) (legal : LegalConfig c)
    (ctx : CompilerContext) (hub platform : String)
    (hh : ctx.hubs = [hub]) (hp : ctx.platforms = [platform]) :
    (compilePlan c ctx).outcome = .planned platform (vmcActions (expectedTiming c) ctx hub) := by
  simp [compilePlan, compileOutcome, hh, hp, legal_timing_accepted c legal]

/-- All legal sample-period edits reach VMC as the evaluated binary64 value. -/
theorem sample_period_preserved (c : Config Float)
    (timing : TimingParameters) (resolved : resolveTiming c = .ok timing)
    (hub system : String) :
    (vmcHardwareSettings timing hub system)[5]? =
      some (.setHub hub system "SimulinkSystemPeriod" (.formatted17 c.samplePeriod)) := by
  have heq := ((timing_success_iff c timing).mp resolved).2
  subst timing
  rfl

/-- The raw clock expression has no role after the mask workspace has evaluated
it: VMC receives the reciprocal of the validated/canonicalized clock value. -/
theorem clock_period_uses_resolved_value (c : Config Float) (timing : TimingParameters)
    (resolved : resolveTiming c = .ok timing) (hub system : String) :
    (vmcHardwareSettings timing hub system)[4]? =
      some (.setHub hub system "FPGAClockPeriod"
        (.formatted17 (1000 / expectedClockRate c.clockSource c.clockRate))) := by
  have heq := ((timing_success_iff c timing).mp resolved).2
  subst timing
  rfl

/-- Accepted system rates are normalized, so the emitted rate/period agrees
with the unchanged MMCM parameters for every configuration in the tolerance. -/
theorem accepted_system_clock_agrees_with_mmcm (c : Config Float)
    (legal : LegalConfig c) (source : c.clockSource = .sys) :
    resolveTiming c = .ok (expectedTiming c) ∧
    (buildPlan c).finalPlatformClockRate = 100 ∧
    (expectedTiming c).clockRate = 100 ∧ (expectedTiming c).clockPeriod = 10 ∧
    (1000 / infrastructureClocks.inputPeriodNs) * infrastructureClocks.multiplier /
      infrastructureClocks.inputDivider / infrastructureClocks.systemDivider = 100 := by
  refine ⟨legal_timing_accepted c legal, ?_⟩
  simp [buildPlan, effectiveClockRate, expectedTiming, expectedClockRate, source]
  decide

theorem system_clock_mismatch_rejected (c : Config Float)
    (positive : PositiveFinite c.clockRate) (source : c.clockSource = .sys)
    (outside : ¬ (c.clockRate - 100).abs ≤ 0.000000001) (external : List String) :
    resolveTiming c = .error .systemRateMismatch ∧
    runFamily c external = .error (.timing .systemRateMismatch) := by
  have hr : resolveTiming c = .error .systemRateMismatch := by
    simp [resolveTiming, resolveClockRate, requirePositiveFinite, source,
      systemRateWithinTolerance, positive.1, positive.2, outside, bind, Except.bind]
  exact ⟨hr, by simp [runFamily, hr]⟩

theorem adc_clock_rate_preserved (c : Config Float) (source : c.clockSource = .adc0) :
    (buildPlan c).finalPlatformClockRate = c.clockRate ∧
    (expectedTiming c).clockRate = c.clockRate := by
  simp [buildPlan, effectiveClockRate, expectedTiming, expectedClockRate, source]

/-- First-match lookup mirrors find(strcmp(...),1), including duplicate names. -/
theorem mask_workspace_first_match (before after : List (String × TimingValue))
    (name : String) (value : TimingValue)
    (earlier : ∀ entry ∈ before, entry.1 ≠ name) :
    lookupMaskValue (before ++ (name, value) :: after) name = some value := by
  induction before with
  | nil => simp [lookupMaskValue]
  | cons head tail ih =>
    have hn : head.1 ≠ name := earlier head (by simp)
    have ht : ∀ entry ∈ tail, entry.1 ≠ name := by
      intro entry he
      exact earlier entry (by simp [he])
    rcases head with ⟨key, payload⟩
    simp [lookupMaskValue, hn, ih ht]

theorem mask_workspace_value_overrides_raw (str2double : String → Float)
    (workspace : List (String × TimingValue)) (name : String) (raw : TimingValue)
    (value : Float) (found : lookupMaskValue workspace name = some (.numeric value))
    (valid : PositiveFinite value) :
    platformTimingValue str2double workspace name raw = .ok value := by
  simp [platformTimingValue, selectedTimingValue, found, timingNumber,
    requirePositiveFinite, valid.1, valid.2, bind, Except.bind]

theorem missing_workspace_value_uses_fallback (str2double : String → Float)
    (workspace : List (String × TimingValue)) (name : String) (raw : TimingValue)
    (missing : lookupMaskValue workspace name = none) :
    platformTimingValue str2double workspace name raw =
      (timingNumber str2double raw).bind requirePositiveFinite := by
  simp [platformTimingValue, selectedTimingValue, missing, bind]

/-- No successful helper result is an invalid numeric value, even when the raw
fallback is textual. String parsing itself stays an explicit external operation. -/
theorem platform_timing_success_is_positive_finite (str2double : String → Float)
    (workspace : List (String × TimingValue)) (name : String) (raw : TimingValue)
    (value : Float) (success : platformTimingValue str2double workspace name raw = .ok value) :
    PositiveFinite value := by
  unfold platformTimingValue at success
  cases h : timingNumber str2double (selectedTimingValue workspace name raw) with
  | error error => simp [h, bind, Except.bind] at success
  | ok numeric =>
    have hs : requirePositiveFinite numeric = .ok value := by
      simpa [h, bind, Except.bind] using success
    obtain ⟨valid, same⟩ := (positive_finite_success_iff numeric value).mp hs
    simpa [← same] using valid

/-- Missing-field compatibility never overrides a present sample-period edit. -/
theorem sample_period_default_only_if_missing (sample : Float) :
    selectedSamplePeriod (some sample) = sample ∧ selectedSamplePeriod none = 1 := by
  exact ⟨rfl, rfl⟩

theorem numeric_timing_export_contract (c : Config Float) :
    blockTimingExports c =
      [("clk_rate", .formatted17 c.clockRate),
       ("sample_period", .formatted17 c.samplePeriod)] := rfl

theorem mask_initializer_entrypoints_resolve (name : String)
    (caller : name ∈ maskCallbackSymbols) (inLibrary : Bool) (hubs : List String) :
    name = maskInitializerSymbol ∧ maskInitializerSymbol = maskInitializerFileStem ∧
    dispatchMaskInitializer name inLibrary hubs = some (initializeMask inLibrary hubs) ∧
    InitSpec inLibrary hubs (initializeMask inLibrary hubs) := by
  have hn : name = "xps_vmc_conf_mask" := by
    simpa [maskCallbackSymbols, maskCallbackSites] using caller
  subst name
  exact ⟨rfl, rfl, rfl, initialize_contract inLibrary hubs⟩

/-- Each phase observation uses the specified source name at the same model
instant. No waveform, physical frequency, or phase-spacing hypothesis occurs. -/
theorem clock_observation_contract (source : ClockSource)
    (values : Nat → String → Bool) (time : Nat) :
    observeUserClock source (values time) "user_clk" =
      some (values time (if source = .sys then "sys_clk" else "adc0_clk")) ∧
    observeUserClock source (values time) "user_clk90" =
      some (values time (if source = .sys then "sys_clk90" else "adc0_clk90")) ∧
    observeUserClock source (values time) "user_clk180" =
      some (values time (if source = .sys then "sys_clk180" else "adc0_clk180")) ∧
    observeUserClock source (values time) "user_clk270" =
      some (values time (if source = .sys then "sys_clk270" else "adc0_clk270")) := by
  cases source <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem empty_simulation_contract (ticks : Nat) :
    simulateEmpty ticks = List.replicate ticks [] := by
  induction ticks with
  | zero => rfl
  | succ n ih => simp [simulateEmpty, ih, List.replicate_succ]

theorem empty_simulation_length (ticks : Nat) :
    (simulateEmpty ticks).length = ticks := by
  simp [empty_simulation_contract]

theorem empty_simulation_consistent (a b : Nat) :
    simulateEmpty (a + b) = simulateEmpty a ++ simulateEmpty b := by
  induction a with
  | zero => simp [simulateEmpty]
  | succ n ih => simp [Nat.succ_add, simulateEmpty, ih]

theorem infrastructure_primitives_preserved (microblaze : Bool) :
    (buildSnapPlan microblaze).primitives = infrastructurePrimitives := rfl

theorem infrastructure_raw_ports (microblaze : Bool) :
    (buildSnapPlan microblaze).infrastructureBindings.map (fun b => (b.rawPort, b.rawSignal)) =
      [("sys_clk_buf_n", "sys_clk_n"), ("sys_clk_buf_p", "sys_clk_p"),
       ("sys_clk0     ", "sys_clk   "), ("sys_clk180   ", "sys_clk180"),
       ("sys_clk270   ", "sys_clk270"), ("clk_200      ", "clk_200   "),
       ("sys_rst      ", "sys_rst   "), ("idelay_rdy   ", "idelay_rdy")] := rfl

end Casper.Blocks.XpsSnap


namespace Casper.Blocks.XpsSnap
namespace Simulink

def platform : Casper.Simulink.PlatformBlock where
  family := "xps_snap"
  kind := "platform"
  notes := "Resolve timing and check SNAP clock and peripheral resources."

theorem contract (c : Config Float) (external : List String) :
    RunSpec c external (runFamily c external) :=
  complete_contract c external

end Simulink
end Casper.Blocks.XpsSnap
