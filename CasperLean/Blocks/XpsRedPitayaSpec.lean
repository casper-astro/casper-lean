import CasperLean.Mathlib
import CasperLean.Blocks.XpsRedPitayaModel

/-! Independent predicates for the emitted source-call plan and resolved front end.
Immutable source tables are shared as data. No predicate invokes the plan
interpreter, source program, initializer, compiler, clock callback or pin resolver. -/
namespace CasperLean.XpsRedPitaya

def ConfigurationCases (c : Config) : Prop :=
  (c.hardware = .bits10 ∨ c.hardware = .bits14) ∧
  (c.clockSource = .system ∨ c.clockSource = .adc) ∧
  (c.synthesisTool = .leonardo ∨ c.synthesisTool = .synplify ∨
    c.synthesisTool = .synplifyPro ∨ c.synthesisTool = .xst)

structure PlanSpec (c : Config) (f : Clock.Factors) (p : Plan) : Prop where
  sources : p.sources =
    ["infrastructure/red_pitaya.v", "utils/cdc_synchroniser.vhd", "red_pitaya", "sys_block"]
  provides : p.provides = platformProvides ++ userClocks ++ blockProvides
  requires : p.requires =
    [clockName c.clockSource, clockName c.clockSource ++ "90",
     clockName c.clockSource ++ "180", clockName c.clockSource ++ "270"]
  instances : p.instances =
    [("red_pitaya_bd", "red_pitaya_bd_inst"),
     ("red_pitaya_infrastructure", "red_pitaya_infr_inst"),
     ("sys_block_counter", "sys_block_counter_inst"),
     ("cdc_synchroniser", "sys_block_counter_cdc_inst")]
  parameters : p.parameters =
    [("red_pitaya_infr_inst", "MULTIPLY", f.multiply),
     ("red_pitaya_infr_inst", "DIVIDE", f.divide),
     ("red_pitaya_infr_inst", "DIVCLK", f.predivide),
     ("sys_block_counter_inst", "DATA_WIDTH", 32),
     ("sys_block_counter_cdc_inst", "G_BUS_WIDTH", 32)]
  ports : p.ports = platformPortCalls ++ childPortCalls
  assignments : p.assignments =
    [("user_clk", clockName c.clockSource),
     ("user_clk90", clockName c.clockSource ++ "90"),
     ("user_clk180", clockName c.clockSource ++ "180"),
     ("user_clk270", clockName c.clockSource ++ "270"),
     ("user_rst", match c.clockSource with | .system => "sys_rst" | .adc => "adc_rst")]
  kept : p.kept =
    ["sys_clk", "user_clk", "user_clk90", "user_clk180", "user_clk270", "sys_clk"]
  children : p.children =
    [⟨c.fullPath, "xps:red_pitaya",
      [("hw_sys", hardwareName c.hardware), ("clk_src", clockName c.clockSource)], some c⟩,
     ⟨c.fullPath, "xps:sys_block",
      [("board_id", "4"), ("rev_maj", "1"), ("rev_min", "0"),
       ("rev_rcs", "1"), ("scratchpad", "0")], none⟩]
  constraints : p.constraints = pinConstraints ++
    [.clock "ADC_CLK_IN_P" "ADC_CLK_IN_P" 8 0 4 true false,
     .asynchronous dspClockPath psClockPath,
     .asynchronous psClockPath dspClockPath]
  tcl : p.tcl =
    ["source {" ++ c.hdlRoot ++ "/infrastructure/red_pitaya.tcl}",
     "generate_target all $red_pitaya_bd_file",
     "make_wrapper -files $red_pitaya_bd_file -top -import",
     "update_compile_order -fileset sources_1"]
  interfaces : p.interfaces =
    [⟨"sys", "AXI4-Lite", "r", 32, 3,
      [⟨"board_id", 0, "r", "4", 4⟩, ⟨"rev", 4, "r", "10000", 65536⟩,
       ⟨"rev_rcs", 12, "r", "1", 1⟩, ⟨"scratchpad", 16, "rw", "0", 0⟩,
       ⟨"clkcounter", 20, "r", "0", 0⟩]⟩]

def CallbackSpec (selector : String) (before after : CallbackState) : Prop :=
  (selector = "adc_clk" → after.rawRate = "125" ∧ after.rateEnabled = false) ∧
  (selector ≠ "adc_clk" → after.rawRate = before.rawRate ∧ after.rateEnabled = true)

def InitSpec (library : Bool) (hubs : List String) (hw : Hardware) (out : MaskOutcome) : Prop :=
  (library = true ∧ out = .library) ∨
  (library = false ∧ hubs.length ≠ 1 ∧ out = .wrongHubCount hubs.length) ∨
  (library = false ∧ ∃ hub, hubs = [hub] ∧
    out = .configured hub [.rename (hardwareName hw), .selectHardware hub "xc7z010clg400-1"])

def ValidTimingValue (value : Scalar) : Prop :=
  ∃ q, value = .finite q ∧ 0 < q

def PeriodSpec (rate : Scalar) (reciprocalFinite : Bool)
    (out : Except TimingError Scalar) : Prop :=
  match rate with
  | .finite q =>
      (0 < q ∧ reciprocalFinite = true ∧ out = .ok (.finite (1000 / q))) ∨
      (0 < q ∧ reciprocalFinite = false ∧ out = .error .nonfinitePeriod) ∨
      (¬ 0 < q ∧ out = .error .invalidRate)
  | _ => out = .error .invalidRate

def expectedPrefix (ctx : CompilerContext) : List CompileAction :=
  [.warningOff "Simulink:Engine:UsingDefaultMaxStepSize",
   .warningOff "Simulink:Engine:UsingDiscreteSolver",
   .warningOff "Simulink:Engine:OutputNotConnected",
   .warningOff "Simulink:Engine:InputNotConnected"] ++
  (if ctx.skipLoad = 0 then [.loadModel ctx.model] else [])

def CompilerActionsSpec (ctx : CompilerContext) (hub : String) (c : Config)
    (actions : List CompileAction) : Prop :=
  ∃ period, PeriodSpec c.clockRate ctx.reciprocalFinite (.ok period) ∧
    ValidTimingValue c.samplePeriod ∧ actions =
    expectedPrefix ctx ++
    [.setting hub ctx.system "SelectHardware" "xc7z010clg400-1",
     .setting hub ctx.system "TreatDesignAsLegacyHDL" "1",
     .setting hub ctx.system "SelectSubsystem" "1",
     .setting hub ctx.system "HardwareDescription" "VHDL",
     .period hub ctx.system period,
     .samplePeriod hub ctx.system c.samplePeriod,
     .setting hub ctx.system "ClockPinLocation" "d7hack"] ++
    (if ctx.exportDirectoryExists then [.removeDirectory (ctx.directory ++ "/sysgen")] else []) ++
    [.setting hub ctx.system "ExportDirectory" (ctx.directory ++ "/sysgen"),
     .setting hub ctx.system "IPLibrary" "SysGen",
     .setting hub ctx.system "IPName" ctx.system,
     .setting hub ctx.system "ExportType" "IP Catalog"] ++
    (if ctx.update = 1 then [.updateDiagram ctx.system] else []) ++ [.exportModel hub]

def InvalidTimingSpec (ctx : CompilerContext) (c : Config) (error : TimingError) : Prop :=
  PeriodSpec c.clockRate ctx.reciprocalFinite (.error error) ∨
  (error = .invalidSamplePeriod ∧ ¬ ValidTimingValue c.samplePeriod ∧
    ∃ period, PeriodSpec c.clockRate ctx.reciprocalFinite (.ok period))

def CompilerSpec (ctx : CompilerContext) (c : Config) (out : CompileOutcome) : Prop :=
  (ctx.hubs.length ≠ 1 ∧ out = .wrongHubCount ctx.hubs.length (expectedPrefix ctx)) ∨
  (∃ hub, ctx.hubs = [hub] ∧ ctx.platforms.length ≠ 1 ∧
    out = .wrongPlatformCount ctx.platforms.length (expectedPrefix ctx)) ∨
  (∃ hub platform error, ctx.hubs = [hub] ∧ ctx.platforms = [platform] ∧
    InvalidTimingSpec ctx c error ∧ out = .invalidTiming error (expectedPrefix ctx)) ∨
  (∃ hub platform actions, ctx.hubs = [hub] ∧ ctx.platforms = [platform] ∧
    out = .exported hub platform actions ∧ CompilerActionsSpec ctx hub c actions)

def FirstMissingSpec (available required : List String) (out : Option String) : Prop :=
  (out = none ∧ ∀ value, value ∈ required → value ∈ available) ∨
  (∃ before missing after, required = before ++ missing :: after ∧
    out = some missing ∧ missing ∉ available ∧
    ∀ value, value ∈ before → value ∈ available)

def PinAtSpec (group : PinGroup) (index : Int) (out : Except PinError String) : Prop :=
  let k := if index < 0 then (group.locations.length : Int) + index else index
  (∃ value, 0 ≤ k ∧ k < (group.locations.length : Int) ∧
     group.locations[k.toNat]? = some value ∧ out = .ok value) ∨
  (out = .error (.outOfRange group.name index) ∧
    (¬ (0 ≤ k ∧ k < (group.locations.length : Int)) ∨ group.locations[k.toNat]? = none))

def EmptyTraceSpec (cycles : Nat) (trace : List (List String)) : Prop :=
  trace.length = cycles ∧ ∀ cycle, cycle ∈ trace → cycle = []

def TclDesignSpec (ctx : TclContext)
    (out : Except TclDesignError (String × Bool)) : Prop :=
  (1 < ctx.matchingFiles ∧ out = .error .multipleFiles) ∨
  (¬ 1 < ctx.matchingFiles ∧ tclResolvedFileCount ctx ≠ 1 ∧ out = .error .missingFile) ∨
  (¬ 1 < ctx.matchingFiles ∧ tclResolvedFileCount ctx = 1 ∧
    ctx.targetDesignEmpty = false ∧ out = .error .populatedDesign) ∨
  (¬ 1 < ctx.matchingFiles ∧ tclResolvedFileCount ctx = 1 ∧
    ctx.targetDesignEmpty = true ∧ out = .ok (tclDesignName ctx, tclCreatesDesign ctx))

structure PlatformSettingsSpec (c : Config) (p : PlatformSettings) : Prop where
  lookupFile : p.lookupFile = yamlName c.hardware
  identity : p.name = "red_pitaya" ∧ p.manufacturer = "Xilinx" ∧ p.part = "xc7z010clg400-1"
  backend : p.backend = "vivado" ∧ p.configurationVoltage = mkRat 9 5 ∧ p.configurationBank = "GND"
  memory : p.memoryArchitectures = ["AXI4-Lite"] ∧ p.memoryBase = 1073741824 ∧
    p.memoryAlignment = 4 ∧ p.axiInterconnectBase = 1073741824
  defaults : p.version = 1 ∧ p.bootImage = "toolflow" ∧ p.initialUserRate = 100 ∧
    p.userClock = "user_clk" ∧ p.projectMode = true ∧ p.wishboneBase = 65536 ∧
    p.wishboneAlignment = 4 ∧ p.rfdcBase = 2692743168 ∧ p.xilinxMemoryBases = []
  userRate : p.userRate = c.clockRate
  inputs : p.sources = [] ∧ p.constraintNames = ["red_pitaya.xdc"]
  pins : p.pinGroups = pins c.hardware

def TclSpec (ctx : TclContext) (out : TclOutcome) : Prop :=
  (ctx.versionMatches = false ∧ out = .wrongVersion) ∨
  (ctx.versionMatches = true ∧
    ((∃ error, TclDesignSpec ctx (.error error) ∧ out = .designError error) ∨
     (∃ name created, TclDesignSpec ctx (.ok (name, created)) ∧
       ((ctx.allRequiredIPsPresent = false ∧ out = .missingIPs name) ∨
        (ctx.allRequiredIPsPresent = true ∧ ctx.parentExists = false ∧ out = .missingParent name) ∨
        (ctx.allRequiredIPsPresent = true ∧ ctx.parentExists = true ∧
          ctx.parentHierarchical = false ∧ out = .nonhierarchicalParent name) ∨
        (ctx.allRequiredIPsPresent = true ∧ ctx.parentExists = true ∧
          ctx.parentHierarchical = true ∧
          out = .generated name (!ctx.projectOpen) created)))))

def PinCollectionSpec (group : PinGroup) (indices : List Int)
    (out : Except PinError (List String)) : Prop :=
  match out with
  | .ok values => List.Forall₂ (fun index value => PinAtSpec group index (.ok value)) indices values
  | .error error => ∃ before index after,
      indices = before ++ index :: after ∧
      (∃ values, List.Forall₂ (fun i v => PinAtSpec group i (.ok v)) before values) ∧
      PinAtSpec group index (.error error)

def ResolvePinsSpec (hw : Hardware) (name : String) (indices : Option (List Int))
    (out : Except PinError (List String)) : Prop :=
  (∀ group, group ∈ pins hw → group.name ≠ name) ∧ out = .error (.missingName name) ∨
  (∃ before group after, pins hw = before ++ group :: after ∧ group.name = name ∧
    (∀ earlier, earlier ∈ before → earlier.name ≠ name) ∧
    PinCollectionSpec group (indices.getD [0]) out)

theorem configuration_cases (c : Config) : ConfigurationCases c := by
  rcases c with ⟨hw, clk, rate, vrate, raw, period, synth, path, root⟩
  cases hw <;> cases clk <;> cases synth <;> simp [ConfigurationCases]

-- BEGIN XPS_RED_PITAYA STRUCTURAL SPEC
namespace Structural

/-- Independent expansion of the declared source topology. No entry is
obtained by collecting endpoints from generatedWires. -/
def declaredNodesSpec : List String := [
  "const/1",
  "const/1'b0",
  "const/1'b1",
  "top/axil_clk",
  "top/axil_rst",
  "top/axil_rst_n",
  "top/FIXED_IO_ddr_vrp",
  "top/FIXED_IO_ddr_vrn",
  "top/DDR_we_n",
  "top/DDR_RAS_n",
  "top/DDR_ODT",
  "top/DDR_reset_n",
  "top/DDR_DQS_p",
  "top/DDR_DQS_n",
  "top/DDR_DQ",
  "top/DDR_DM",
  "top/DDR_CS_n",
  "top/DDR_CKE",
  "top/DDR_Ck_p",
  "top/DDR_Ck_n",
  "top/DDR_CAS_n",
  "top/DDR_ba",
  "top/DDR_Addr",
  "top/FIXED_IO_ps_porb",
  "top/FIXED_IO_ps_srstb",
  "top/FIXED_IO_ps_clk",
  "top/M_AXI_araddr",
  "top/M_AXI_arprot",
  "top/M_AXI_arready",
  "top/M_AXI_arvalid",
  "top/M_AXI_awaddr",
  "top/M_AXI_awprot",
  "top/M_AXI_awready",
  "top/M_AXI_awvalid",
  "top/M_AXI_bready",
  "top/M_AXI_bresp",
  "top/M_AXI_bvalid",
  "top/M_AXI_rdata",
  "top/M_AXI_rready",
  "top/M_AXI_rresp",
  "top/M_AXI_rvalid",
  "top/M_AXI_wdata",
  "top/M_AXI_wready",
  "top/M_AXI_wstrb",
  "top/M_AXI_wvalid",
  "top/ADC_CLK_IN_P",
  "top/sys_clk",
  "top/sys_clk90",
  "top/sys_clk180",
  "top/sys_clk270",
  "top/sys_rst",
  "top/adc_clk",
  "top/adc_clk90",
  "top/adc_clk180",
  "top/adc_clk270",
  "top/adc_rst",
  "top/dac_clk",
  "top/dac_clk_p",
  "top/dac_rst",
  "top/user_clk",
  "top/user_rst",
  "top/sys_clkcounter_we",
  "top/sys_clkcounter_cdc",
  "top/sys_clkcounter_in",
  "top/user_clk90",
  "top/user_clk180",
  "top/user_clk270",
  "red_pitaya_bd_inst/axil_clk",
  "red_pitaya_bd_inst/axil_rst",
  "red_pitaya_bd_inst/axil_rst_n",
  "red_pitaya_bd_inst/FIXED_IO_ddr_vrp",
  "red_pitaya_bd_inst/FIXED_IO_ddr_vrn",
  "red_pitaya_bd_inst/DDR_we_n",
  "red_pitaya_bd_inst/DDR_RAS_n",
  "red_pitaya_bd_inst/DDR_ODT",
  "red_pitaya_bd_inst/DDR_reset_n",
  "red_pitaya_bd_inst/DDR_DQS_p",
  "red_pitaya_bd_inst/DDR_DQS_n",
  "red_pitaya_bd_inst/DDR_DQ",
  "red_pitaya_bd_inst/DDR_DM",
  "red_pitaya_bd_inst/DDR_CS_n",
  "red_pitaya_bd_inst/DDR_CKE",
  "red_pitaya_bd_inst/DDR_Ck_p",
  "red_pitaya_bd_inst/DDR_Ck_n",
  "red_pitaya_bd_inst/DDR_CAS_n",
  "red_pitaya_bd_inst/DDR_ba",
  "red_pitaya_bd_inst/DDR_Addr",
  "red_pitaya_bd_inst/FIXED_IO_ps_porb",
  "red_pitaya_bd_inst/FIXED_IO_ps_srstb",
  "red_pitaya_bd_inst/FIXED_IO_ps_clk",
  "red_pitaya_bd_inst/M_AXI_araddr",
  "red_pitaya_bd_inst/M_AXI_arprot",
  "red_pitaya_bd_inst/M_AXI_arready",
  "red_pitaya_bd_inst/M_AXI_arvalid",
  "red_pitaya_bd_inst/M_AXI_awaddr",
  "red_pitaya_bd_inst/M_AXI_awprot",
  "red_pitaya_bd_inst/M_AXI_awready",
  "red_pitaya_bd_inst/M_AXI_awvalid",
  "red_pitaya_bd_inst/M_AXI_bready",
  "red_pitaya_bd_inst/M_AXI_bresp",
  "red_pitaya_bd_inst/M_AXI_bvalid",
  "red_pitaya_bd_inst/M_AXI_rdata",
  "red_pitaya_bd_inst/M_AXI_rready",
  "red_pitaya_bd_inst/M_AXI_rresp",
  "red_pitaya_bd_inst/M_AXI_rvalid",
  "red_pitaya_bd_inst/M_AXI_wdata",
  "red_pitaya_bd_inst/M_AXI_wready",
  "red_pitaya_bd_inst/M_AXI_wstrb",
  "red_pitaya_bd_inst/M_AXI_wvalid",
  "red_pitaya_bd_inst/DDR",
  "red_pitaya_bd_inst/FIXED_IO",
  "red_pitaya_bd_inst/M_AXI",
  "red_pitaya_bd_inst/processing_system7_0/DDR",
  "red_pitaya_bd_inst/processing_system7_0/FIXED_IO",
  "red_pitaya_bd_inst/processing_system7_0/M_AXI_GP0",
  "red_pitaya_bd_inst/processing_system7_0/FCLK_CLK0",
  "red_pitaya_bd_inst/processing_system7_0/FCLK_RESET0_N",
  "red_pitaya_bd_inst/processing_system7_0/M_AXI_GP0_ACLK",
  "red_pitaya_bd_inst/rst_ps7_0_50M/slowest_sync_clk",
  "red_pitaya_bd_inst/rst_ps7_0_50M/ext_reset_in",
  "red_pitaya_bd_inst/rst_ps7_0_50M/interconnect_aresetn",
  "red_pitaya_bd_inst/rst_ps7_0_50M/peripheral_aresetn",
  "red_pitaya_bd_inst/rst_ps7_0_50M/peripheral_reset",
  "red_pitaya_bd_inst/axi_protocol_convert_0/S_AXI",
  "red_pitaya_bd_inst/axi_protocol_convert_0/M_AXI",
  "red_pitaya_bd_inst/axi_protocol_convert_0/aclk",
  "red_pitaya_bd_inst/axi_protocol_convert_0/aresetn",
  "red_pitaya_infr_inst/adc_clk_in",
  "red_pitaya_infr_inst/dsp_clk",
  "red_pitaya_infr_inst/dsp_clk_p90",
  "red_pitaya_infr_inst/dsp_clk_p180",
  "red_pitaya_infr_inst/dsp_clk_p270",
  "red_pitaya_infr_inst/dsp_rst",
  "red_pitaya_infr_inst/adc_clk_125",
  "red_pitaya_infr_inst/adc_clk_p90",
  "red_pitaya_infr_inst/adc_clk_p180",
  "red_pitaya_infr_inst/adc_clk_p270",
  "red_pitaya_infr_inst/adc_rst",
  "red_pitaya_infr_inst/dac_clk_250",
  "red_pitaya_infr_inst/dac_clk_250_p315",
  "red_pitaya_infr_inst/dac_rst",
  "red_pitaya_infr_inst/adc_clk_ibuf",
  "red_pitaya_infr_inst/adc_clk_mmcm_fb",
  "red_pitaya_infr_inst/dsp_clk_mmcm_fb",
  "red_pitaya_infr_inst/adc_clk_mmcm",
  "red_pitaya_infr_inst/adc_clk_mmcm_p90",
  "red_pitaya_infr_inst/adc_clk_mmcm_p180",
  "red_pitaya_infr_inst/adc_clk_mmcm_p270",
  "red_pitaya_infr_inst/dsp_clk_mmcm",
  "red_pitaya_infr_inst/dsp_clk_mmcm_p90",
  "red_pitaya_infr_inst/dsp_clk_mmcm_p180",
  "red_pitaya_infr_inst/dsp_clk_mmcm_p270",
  "red_pitaya_infr_inst/dac_clk_mmcm",
  "red_pitaya_infr_inst/dac_clk_mmcm_250_p315",
  "red_pitaya_infr_inst/dsp_mmcm_lock",
  "red_pitaya_infr_inst/adc_mmcm_lock",
  "red_pitaya_infr_inst/clocks_unlocked",
  "red_pitaya_infr_inst/adc_clk_125_mmcm",
  "red_pitaya_infr_inst/dac_clk_250_mmcm",
  "red_pitaya_infr_inst/dac_clk_250_mmcm_p315",
  "red_pitaya_infr_inst/$clocks_unlocked/A",
  "red_pitaya_infr_inst/$clocks_unlocked/B",
  "red_pitaya_infr_inst/$clocks_unlocked/O",
  "red_pitaya_infr_inst/adc_clk_ibuf_inst/I",
  "red_pitaya_infr_inst/adc_clk_ibuf_inst/O",
  "red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKIN1",
  "red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKFBIN",
  "red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKFBOUT",
  "red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKFBOUTB",
  "red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKOUT0",
  "red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKOUT0B",
  "red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKOUT1",
  "red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKOUT1B",
  "red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKOUT2",
  "red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKOUT2B",
  "red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKOUT3",
  "red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKOUT3B",
  "red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKOUT4",
  "red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKOUT5",
  "red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKOUT6",
  "red_pitaya_infr_inst/dsp_clk_mmcm_inst/LOCKED",
  "red_pitaya_infr_inst/dsp_clk_mmcm_inst/PWRDWN",
  "red_pitaya_infr_inst/dsp_clk_mmcm_inst/RST",
  "red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKIN1",
  "red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKFBIN",
  "red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKFBOUT",
  "red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKFBOUTB",
  "red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT0",
  "red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT0B",
  "red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT1",
  "red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT1B",
  "red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT2",
  "red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT2B",
  "red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT3",
  "red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT3B",
  "red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT4",
  "red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT5",
  "red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT6",
  "red_pitaya_infr_inst/adc_clk_mmcm_inst/LOCKED",
  "red_pitaya_infr_inst/adc_clk_mmcm_inst/PWRDWN",
  "red_pitaya_infr_inst/adc_clk_mmcm_inst/RST",
  "red_pitaya_infr_inst/bufg_sysclk/I[9]",
  "red_pitaya_infr_inst/bufg_sysclk/I[8]",
  "red_pitaya_infr_inst/bufg_sysclk/I[7]",
  "red_pitaya_infr_inst/bufg_sysclk/I[6]",
  "red_pitaya_infr_inst/bufg_sysclk/I[5]",
  "red_pitaya_infr_inst/bufg_sysclk/I[4]",
  "red_pitaya_infr_inst/bufg_sysclk/I[3]",
  "red_pitaya_infr_inst/bufg_sysclk/I[2]",
  "red_pitaya_infr_inst/bufg_sysclk/I[1]",
  "red_pitaya_infr_inst/bufg_sysclk/I[0]",
  "red_pitaya_infr_inst/bufg_sysclk/O[9]",
  "red_pitaya_infr_inst/bufg_sysclk/O[8]",
  "red_pitaya_infr_inst/bufg_sysclk/O[7]",
  "red_pitaya_infr_inst/bufg_sysclk/O[6]",
  "red_pitaya_infr_inst/bufg_sysclk/O[5]",
  "red_pitaya_infr_inst/bufg_sysclk/O[4]",
  "red_pitaya_infr_inst/bufg_sysclk/O[3]",
  "red_pitaya_infr_inst/bufg_sysclk/O[2]",
  "red_pitaya_infr_inst/bufg_sysclk/O[1]",
  "red_pitaya_infr_inst/bufg_sysclk/O[0]",
  "red_pitaya_infr_inst/dsp_reset_sync/clk",
  "red_pitaya_infr_inst/dsp_reset_sync/async_rst",
  "red_pitaya_infr_inst/dsp_reset_sync/rst",
  "red_pitaya_infr_inst/dsp_reset_sync/sync[0]",
  "red_pitaya_infr_inst/dsp_reset_sync/sync[1]",
  "red_pitaya_infr_inst/adc_reset_sync/clk",
  "red_pitaya_infr_inst/adc_reset_sync/async_rst",
  "red_pitaya_infr_inst/adc_reset_sync/rst",
  "red_pitaya_infr_inst/adc_reset_sync/sync[0]",
  "red_pitaya_infr_inst/adc_reset_sync/sync[1]",
  "sys_block_counter_inst/user_clk",
  "sys_block_counter_inst/en",
  "sys_block_counter_inst/user_rst",
  "sys_block_counter_inst/count_out",
  "sys_block_counter_inst/we",
  "sys_block_counter_cdc_inst/IP_CLK",
  "sys_block_counter_cdc_inst/IP_RESET",
  "sys_block_counter_cdc_inst/IP_TRIGGER",
  "sys_block_counter_cdc_inst/IP_BUS_VALID",
  "sys_block_counter_cdc_inst/IP_BUS",
  "sys_block_counter_cdc_inst/OP_TRIGGER",
  "sys_block_counter_cdc_inst/OP_BUS",
  "sys_block_counter_cdc_inst/sBus",
  "sys_block_counter_cdc_inst/sBusValid",
  "sys_block_counter_cdc_inst/sSyncTrigger"]

/-- Independent required connections from Python calls, Verilog module wiring,
Tcl BD nets, wrapper members, and the stated ideal buffer/state-output model. -/
def requiredFixedWires : List Wire := [
  ("red_pitaya_bd_inst/axil_clk", "top/axil_clk"),
  ("red_pitaya_bd_inst/axil_rst", "top/axil_rst"),
  ("red_pitaya_bd_inst/axil_rst_n", "top/axil_rst_n"),
  ("red_pitaya_bd_inst/FIXED_IO_ddr_vrp", "top/FIXED_IO_ddr_vrp"),
  ("top/FIXED_IO_ddr_vrp", "red_pitaya_bd_inst/FIXED_IO_ddr_vrp"),
  ("red_pitaya_bd_inst/FIXED_IO_ddr_vrn", "top/FIXED_IO_ddr_vrn"),
  ("top/FIXED_IO_ddr_vrn", "red_pitaya_bd_inst/FIXED_IO_ddr_vrn"),
  ("red_pitaya_bd_inst/DDR_we_n", "top/DDR_we_n"),
  ("top/DDR_we_n", "red_pitaya_bd_inst/DDR_we_n"),
  ("red_pitaya_bd_inst/DDR_RAS_n", "top/DDR_RAS_n"),
  ("top/DDR_RAS_n", "red_pitaya_bd_inst/DDR_RAS_n"),
  ("red_pitaya_bd_inst/DDR_ODT", "top/DDR_ODT"),
  ("top/DDR_ODT", "red_pitaya_bd_inst/DDR_ODT"),
  ("red_pitaya_bd_inst/DDR_reset_n", "top/DDR_reset_n"),
  ("top/DDR_reset_n", "red_pitaya_bd_inst/DDR_reset_n"),
  ("red_pitaya_bd_inst/DDR_DQS_p", "top/DDR_DQS_p"),
  ("top/DDR_DQS_p", "red_pitaya_bd_inst/DDR_DQS_p"),
  ("red_pitaya_bd_inst/DDR_DQS_n", "top/DDR_DQS_n"),
  ("top/DDR_DQS_n", "red_pitaya_bd_inst/DDR_DQS_n"),
  ("red_pitaya_bd_inst/DDR_DQ", "top/DDR_DQ"),
  ("top/DDR_DQ", "red_pitaya_bd_inst/DDR_DQ"),
  ("red_pitaya_bd_inst/DDR_DM", "top/DDR_DM"),
  ("top/DDR_DM", "red_pitaya_bd_inst/DDR_DM"),
  ("red_pitaya_bd_inst/DDR_CS_n", "top/DDR_CS_n"),
  ("top/DDR_CS_n", "red_pitaya_bd_inst/DDR_CS_n"),
  ("red_pitaya_bd_inst/DDR_CKE", "top/DDR_CKE"),
  ("top/DDR_CKE", "red_pitaya_bd_inst/DDR_CKE"),
  ("red_pitaya_bd_inst/DDR_Ck_p", "top/DDR_Ck_p"),
  ("top/DDR_Ck_p", "red_pitaya_bd_inst/DDR_Ck_p"),
  ("red_pitaya_bd_inst/DDR_Ck_n", "top/DDR_Ck_n"),
  ("top/DDR_Ck_n", "red_pitaya_bd_inst/DDR_Ck_n"),
  ("red_pitaya_bd_inst/DDR_CAS_n", "top/DDR_CAS_n"),
  ("top/DDR_CAS_n", "red_pitaya_bd_inst/DDR_CAS_n"),
  ("red_pitaya_bd_inst/DDR_ba", "top/DDR_ba"),
  ("top/DDR_ba", "red_pitaya_bd_inst/DDR_ba"),
  ("red_pitaya_bd_inst/DDR_Addr", "top/DDR_Addr"),
  ("top/DDR_Addr", "red_pitaya_bd_inst/DDR_Addr"),
  ("red_pitaya_bd_inst/FIXED_IO_ps_porb", "top/FIXED_IO_ps_porb"),
  ("top/FIXED_IO_ps_porb", "red_pitaya_bd_inst/FIXED_IO_ps_porb"),
  ("red_pitaya_bd_inst/FIXED_IO_ps_srstb", "top/FIXED_IO_ps_srstb"),
  ("top/FIXED_IO_ps_srstb", "red_pitaya_bd_inst/FIXED_IO_ps_srstb"),
  ("red_pitaya_bd_inst/FIXED_IO_ps_clk", "top/FIXED_IO_ps_clk"),
  ("top/FIXED_IO_ps_clk", "red_pitaya_bd_inst/FIXED_IO_ps_clk"),
  ("red_pitaya_bd_inst/M_AXI_araddr", "top/M_AXI_araddr"),
  ("red_pitaya_bd_inst/M_AXI_arprot", "top/M_AXI_arprot"),
  ("top/M_AXI_arready", "red_pitaya_bd_inst/M_AXI_arready"),
  ("red_pitaya_bd_inst/M_AXI_arvalid", "top/M_AXI_arvalid"),
  ("red_pitaya_bd_inst/M_AXI_awaddr", "top/M_AXI_awaddr"),
  ("red_pitaya_bd_inst/M_AXI_awprot", "top/M_AXI_awprot"),
  ("top/M_AXI_awready", "red_pitaya_bd_inst/M_AXI_awready"),
  ("red_pitaya_bd_inst/M_AXI_awvalid", "top/M_AXI_awvalid"),
  ("red_pitaya_bd_inst/M_AXI_bready", "top/M_AXI_bready"),
  ("top/M_AXI_bresp", "red_pitaya_bd_inst/M_AXI_bresp"),
  ("top/M_AXI_bvalid", "red_pitaya_bd_inst/M_AXI_bvalid"),
  ("top/M_AXI_rdata", "red_pitaya_bd_inst/M_AXI_rdata"),
  ("red_pitaya_bd_inst/M_AXI_rready", "top/M_AXI_rready"),
  ("top/M_AXI_rresp", "red_pitaya_bd_inst/M_AXI_rresp"),
  ("top/M_AXI_rvalid", "red_pitaya_bd_inst/M_AXI_rvalid"),
  ("red_pitaya_bd_inst/M_AXI_wdata", "top/M_AXI_wdata"),
  ("top/M_AXI_wready", "red_pitaya_bd_inst/M_AXI_wready"),
  ("red_pitaya_bd_inst/M_AXI_wstrb", "top/M_AXI_wstrb"),
  ("red_pitaya_bd_inst/M_AXI_wvalid", "top/M_AXI_wvalid"),
  ("top/ADC_CLK_IN_P", "red_pitaya_infr_inst/adc_clk_in"),
  ("red_pitaya_infr_inst/dsp_clk", "top/sys_clk"),
  ("red_pitaya_infr_inst/dsp_clk_p90", "top/sys_clk90"),
  ("red_pitaya_infr_inst/dsp_clk_p180", "top/sys_clk180"),
  ("red_pitaya_infr_inst/dsp_clk_p270", "top/sys_clk270"),
  ("red_pitaya_infr_inst/dsp_rst", "top/sys_rst"),
  ("red_pitaya_infr_inst/adc_clk_125", "top/adc_clk"),
  ("red_pitaya_infr_inst/adc_clk_p90", "top/adc_clk90"),
  ("red_pitaya_infr_inst/adc_clk_p180", "top/adc_clk180"),
  ("red_pitaya_infr_inst/adc_clk_p270", "top/adc_clk270"),
  ("red_pitaya_infr_inst/adc_rst", "top/adc_rst"),
  ("red_pitaya_infr_inst/dac_clk_250", "top/dac_clk"),
  ("red_pitaya_infr_inst/dac_clk_250_p315", "top/dac_clk_p"),
  ("red_pitaya_infr_inst/dac_rst", "top/dac_rst"),
  ("top/user_clk", "sys_block_counter_inst/user_clk"),
  ("top/user_rst", "sys_block_counter_inst/user_rst"),
  ("const/1", "sys_block_counter_inst/en"),
  ("sys_block_counter_inst/we", "top/sys_clkcounter_we"),
  ("sys_block_counter_inst/count_out", "top/sys_clkcounter_cdc"),
  ("top/axil_clk", "sys_block_counter_cdc_inst/IP_CLK"),
  ("top/axil_rst", "sys_block_counter_cdc_inst/IP_RESET"),
  ("const/1'b1", "sys_block_counter_cdc_inst/IP_BUS_VALID"),
  ("top/sys_clkcounter_cdc", "sys_block_counter_cdc_inst/IP_BUS"),
  ("sys_block_counter_cdc_inst/OP_BUS", "top/sys_clkcounter_in")]

def requiredInfrastructureWires : List Wire := [
  ("red_pitaya_infr_inst/adc_clk_in", "red_pitaya_infr_inst/adc_clk_ibuf_inst/I"),
  ("red_pitaya_infr_inst/adc_clk_ibuf_inst/O", "red_pitaya_infr_inst/adc_clk_ibuf"),
  ("red_pitaya_infr_inst/adc_clk_ibuf", "red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKIN1"),
  ("red_pitaya_infr_inst/dsp_clk_mmcm_fb", "red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKFBIN"),
  ("red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKFBOUT", "red_pitaya_infr_inst/dsp_clk_mmcm_fb"),
  ("red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKOUT0", "red_pitaya_infr_inst/dsp_clk_mmcm"),
  ("red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKOUT1", "red_pitaya_infr_inst/dsp_clk_mmcm_p90"),
  ("red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKOUT2", "red_pitaya_infr_inst/dsp_clk_mmcm_p180"),
  ("red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKOUT3", "red_pitaya_infr_inst/dsp_clk_mmcm_p270"),
  ("red_pitaya_infr_inst/dsp_clk_mmcm_inst/LOCKED", "red_pitaya_infr_inst/dsp_mmcm_lock"),
  ("const/1'b0", "red_pitaya_infr_inst/dsp_clk_mmcm_inst/PWRDWN"),
  ("const/1'b0", "red_pitaya_infr_inst/dsp_clk_mmcm_inst/RST"),
  ("red_pitaya_infr_inst/adc_clk_ibuf", "red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKIN1"),
  ("red_pitaya_infr_inst/adc_clk_mmcm_fb", "red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKFBIN"),
  ("red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKFBOUT", "red_pitaya_infr_inst/adc_clk_mmcm_fb"),
  ("red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT1", "red_pitaya_infr_inst/adc_clk_125_mmcm"),
  ("red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT2", "red_pitaya_infr_inst/dac_clk_250_mmcm"),
  ("red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT3", "red_pitaya_infr_inst/dac_clk_250_mmcm_p315"),
  ("red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT4", "red_pitaya_infr_inst/adc_clk_mmcm_p90"),
  ("red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT5", "red_pitaya_infr_inst/adc_clk_mmcm_p180"),
  ("red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT6", "red_pitaya_infr_inst/adc_clk_mmcm_p270"),
  ("red_pitaya_infr_inst/adc_clk_mmcm_inst/LOCKED", "red_pitaya_infr_inst/adc_mmcm_lock"),
  ("const/1'b0", "red_pitaya_infr_inst/adc_clk_mmcm_inst/PWRDWN"),
  ("const/1'b0", "red_pitaya_infr_inst/adc_clk_mmcm_inst/RST"),
  ("red_pitaya_infr_inst/dsp_clk_mmcm", "red_pitaya_infr_inst/bufg_sysclk/I[9]"),
  ("red_pitaya_infr_inst/dsp_clk_mmcm_p90", "red_pitaya_infr_inst/bufg_sysclk/I[8]"),
  ("red_pitaya_infr_inst/dsp_clk_mmcm_p180", "red_pitaya_infr_inst/bufg_sysclk/I[7]"),
  ("red_pitaya_infr_inst/dsp_clk_mmcm_p270", "red_pitaya_infr_inst/bufg_sysclk/I[6]"),
  ("red_pitaya_infr_inst/adc_clk_125_mmcm", "red_pitaya_infr_inst/bufg_sysclk/I[5]"),
  ("red_pitaya_infr_inst/dac_clk_250_mmcm", "red_pitaya_infr_inst/bufg_sysclk/I[4]"),
  ("red_pitaya_infr_inst/dac_clk_250_mmcm_p315", "red_pitaya_infr_inst/bufg_sysclk/I[3]"),
  ("red_pitaya_infr_inst/adc_clk_mmcm_p90", "red_pitaya_infr_inst/bufg_sysclk/I[2]"),
  ("red_pitaya_infr_inst/adc_clk_mmcm_p180", "red_pitaya_infr_inst/bufg_sysclk/I[1]"),
  ("red_pitaya_infr_inst/adc_clk_mmcm_p270", "red_pitaya_infr_inst/bufg_sysclk/I[0]"),
  ("red_pitaya_infr_inst/bufg_sysclk/O[9]", "red_pitaya_infr_inst/dsp_clk"),
  ("red_pitaya_infr_inst/bufg_sysclk/O[8]", "red_pitaya_infr_inst/dsp_clk_p90"),
  ("red_pitaya_infr_inst/bufg_sysclk/O[7]", "red_pitaya_infr_inst/dsp_clk_p180"),
  ("red_pitaya_infr_inst/bufg_sysclk/O[6]", "red_pitaya_infr_inst/dsp_clk_p270"),
  ("red_pitaya_infr_inst/bufg_sysclk/O[5]", "red_pitaya_infr_inst/adc_clk_125"),
  ("red_pitaya_infr_inst/bufg_sysclk/O[4]", "red_pitaya_infr_inst/dac_clk_250"),
  ("red_pitaya_infr_inst/bufg_sysclk/O[3]", "red_pitaya_infr_inst/dac_clk_250_p315"),
  ("red_pitaya_infr_inst/bufg_sysclk/O[2]", "red_pitaya_infr_inst/adc_clk_p90"),
  ("red_pitaya_infr_inst/bufg_sysclk/O[1]", "red_pitaya_infr_inst/adc_clk_p180"),
  ("red_pitaya_infr_inst/bufg_sysclk/O[0]", "red_pitaya_infr_inst/adc_clk_p270"),
  ("red_pitaya_infr_inst/dsp_clk", "red_pitaya_infr_inst/dsp_reset_sync/clk"),
  ("red_pitaya_infr_inst/clocks_unlocked", "red_pitaya_infr_inst/dsp_reset_sync/async_rst"),
  ("red_pitaya_infr_inst/dsp_reset_sync/rst", "red_pitaya_infr_inst/dsp_rst"),
  ("red_pitaya_infr_inst/adc_clk_125", "red_pitaya_infr_inst/adc_reset_sync/clk"),
  ("red_pitaya_infr_inst/clocks_unlocked", "red_pitaya_infr_inst/adc_reset_sync/async_rst"),
  ("red_pitaya_infr_inst/adc_reset_sync/rst", "red_pitaya_infr_inst/adc_rst"),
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
  ("red_pitaya_infr_inst/adc_reset_sync/sync[1]", "red_pitaya_infr_inst/adc_reset_sync/rst"),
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
  ("red_pitaya_infr_inst/adc_reset_sync/sync[0]", "red_pitaya_infr_inst/adc_reset_sync/sync[1]"),
  ("red_pitaya_infr_inst/$clocks_unlocked/A", "red_pitaya_infr_inst/$clocks_unlocked/O"),
  ("red_pitaya_infr_inst/$clocks_unlocked/B", "red_pitaya_infr_inst/$clocks_unlocked/O"),
  ("red_pitaya_infr_inst/adc_mmcm_lock", "red_pitaya_infr_inst/$clocks_unlocked/A"),
  ("red_pitaya_infr_inst/dsp_mmcm_lock", "red_pitaya_infr_inst/$clocks_unlocked/B"),
  ("red_pitaya_infr_inst/$clocks_unlocked/O", "red_pitaya_infr_inst/clocks_unlocked"),
  ("red_pitaya_infr_inst/adc_rst", "red_pitaya_infr_inst/dac_rst")]

def requiredBdAndChildWires : List Wire := [
  ("red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/axi_protocol_convert_0/M_AXI"),
  ("red_pitaya_bd_inst/axi_protocol_convert_0/M_AXI", "red_pitaya_bd_inst/M_AXI"),
  ("red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/processing_system7_0/DDR"),
  ("red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR"),
  ("red_pitaya_bd_inst/FIXED_IO", "red_pitaya_bd_inst/processing_system7_0/FIXED_IO"),
  ("red_pitaya_bd_inst/processing_system7_0/FIXED_IO", "red_pitaya_bd_inst/FIXED_IO"),
  ("red_pitaya_bd_inst/axi_protocol_convert_0/S_AXI", "red_pitaya_bd_inst/processing_system7_0/M_AXI_GP0"),
  ("red_pitaya_bd_inst/processing_system7_0/M_AXI_GP0", "red_pitaya_bd_inst/axi_protocol_convert_0/S_AXI"),
  ("red_pitaya_bd_inst/processing_system7_0/FCLK_CLK0", "red_pitaya_bd_inst/axil_clk"),
  ("red_pitaya_bd_inst/processing_system7_0/FCLK_CLK0", "red_pitaya_bd_inst/processing_system7_0/M_AXI_GP0_ACLK"),
  ("red_pitaya_bd_inst/processing_system7_0/FCLK_CLK0", "red_pitaya_bd_inst/axi_protocol_convert_0/aclk"),
  ("red_pitaya_bd_inst/processing_system7_0/FCLK_CLK0", "red_pitaya_bd_inst/rst_ps7_0_50M/slowest_sync_clk"),
  ("red_pitaya_bd_inst/processing_system7_0/FCLK_RESET0_N", "red_pitaya_bd_inst/rst_ps7_0_50M/ext_reset_in"),
  ("red_pitaya_bd_inst/rst_ps7_0_50M/interconnect_aresetn", "red_pitaya_bd_inst/axi_protocol_convert_0/aresetn"),
  ("red_pitaya_bd_inst/rst_ps7_0_50M/peripheral_aresetn", "red_pitaya_bd_inst/axil_rst_n"),
  ("red_pitaya_bd_inst/rst_ps7_0_50M/peripheral_reset", "red_pitaya_bd_inst/axil_rst"),
  ("red_pitaya_bd_inst/FIXED_IO", "red_pitaya_bd_inst/FIXED_IO_ddr_vrp"),
  ("red_pitaya_bd_inst/FIXED_IO_ddr_vrp", "red_pitaya_bd_inst/FIXED_IO"),
  ("red_pitaya_bd_inst/FIXED_IO", "red_pitaya_bd_inst/FIXED_IO_ddr_vrn"),
  ("red_pitaya_bd_inst/FIXED_IO_ddr_vrn", "red_pitaya_bd_inst/FIXED_IO"),
  ("red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_we_n"),
  ("red_pitaya_bd_inst/DDR_we_n", "red_pitaya_bd_inst/DDR"),
  ("red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_RAS_n"),
  ("red_pitaya_bd_inst/DDR_RAS_n", "red_pitaya_bd_inst/DDR"),
  ("red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_ODT"),
  ("red_pitaya_bd_inst/DDR_ODT", "red_pitaya_bd_inst/DDR"),
  ("red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_reset_n"),
  ("red_pitaya_bd_inst/DDR_reset_n", "red_pitaya_bd_inst/DDR"),
  ("red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_DQS_p"),
  ("red_pitaya_bd_inst/DDR_DQS_p", "red_pitaya_bd_inst/DDR"),
  ("red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_DQS_n"),
  ("red_pitaya_bd_inst/DDR_DQS_n", "red_pitaya_bd_inst/DDR"),
  ("red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_DQ"),
  ("red_pitaya_bd_inst/DDR_DQ", "red_pitaya_bd_inst/DDR"),
  ("red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_DM"),
  ("red_pitaya_bd_inst/DDR_DM", "red_pitaya_bd_inst/DDR"),
  ("red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_CS_n"),
  ("red_pitaya_bd_inst/DDR_CS_n", "red_pitaya_bd_inst/DDR"),
  ("red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_CKE"),
  ("red_pitaya_bd_inst/DDR_CKE", "red_pitaya_bd_inst/DDR"),
  ("red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_Ck_p"),
  ("red_pitaya_bd_inst/DDR_Ck_p", "red_pitaya_bd_inst/DDR"),
  ("red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_Ck_n"),
  ("red_pitaya_bd_inst/DDR_Ck_n", "red_pitaya_bd_inst/DDR"),
  ("red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_CAS_n"),
  ("red_pitaya_bd_inst/DDR_CAS_n", "red_pitaya_bd_inst/DDR"),
  ("red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_ba"),
  ("red_pitaya_bd_inst/DDR_ba", "red_pitaya_bd_inst/DDR"),
  ("red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_Addr"),
  ("red_pitaya_bd_inst/DDR_Addr", "red_pitaya_bd_inst/DDR"),
  ("red_pitaya_bd_inst/FIXED_IO", "red_pitaya_bd_inst/FIXED_IO_ps_porb"),
  ("red_pitaya_bd_inst/FIXED_IO_ps_porb", "red_pitaya_bd_inst/FIXED_IO"),
  ("red_pitaya_bd_inst/FIXED_IO", "red_pitaya_bd_inst/FIXED_IO_ps_srstb"),
  ("red_pitaya_bd_inst/FIXED_IO_ps_srstb", "red_pitaya_bd_inst/FIXED_IO"),
  ("red_pitaya_bd_inst/FIXED_IO", "red_pitaya_bd_inst/FIXED_IO_ps_clk"),
  ("red_pitaya_bd_inst/FIXED_IO_ps_clk", "red_pitaya_bd_inst/FIXED_IO"),
  ("red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_araddr"),
  ("red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_arprot"),
  ("red_pitaya_bd_inst/M_AXI_arready", "red_pitaya_bd_inst/M_AXI"),
  ("red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_arvalid"),
  ("red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_awaddr"),
  ("red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_awprot"),
  ("red_pitaya_bd_inst/M_AXI_awready", "red_pitaya_bd_inst/M_AXI"),
  ("red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_awvalid"),
  ("red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_bready"),
  ("red_pitaya_bd_inst/M_AXI_bresp", "red_pitaya_bd_inst/M_AXI"),
  ("red_pitaya_bd_inst/M_AXI_bvalid", "red_pitaya_bd_inst/M_AXI"),
  ("red_pitaya_bd_inst/M_AXI_rdata", "red_pitaya_bd_inst/M_AXI"),
  ("red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_rready"),
  ("red_pitaya_bd_inst/M_AXI_rresp", "red_pitaya_bd_inst/M_AXI"),
  ("red_pitaya_bd_inst/M_AXI_rvalid", "red_pitaya_bd_inst/M_AXI"),
  ("red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_wdata"),
  ("red_pitaya_bd_inst/M_AXI_wready", "red_pitaya_bd_inst/M_AXI"),
  ("red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_wstrb"),
  ("red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_wvalid"),
  ("const/1'b1", "sys_block_counter_inst/we"),
  ("sys_block_counter_cdc_inst/sBus", "sys_block_counter_cdc_inst/OP_BUS"),
  ("sys_block_counter_cdc_inst/sSyncTrigger", "sys_block_counter_cdc_inst/OP_TRIGGER")]

def requiredWiresSpec (s : ClockSource) : List Wire :=
  requiredFixedWires ++ (match s with
    | .system => [
        ("top/sys_clk", "top/user_clk"),
        ("top/sys_clk90", "top/user_clk90"),
        ("top/sys_clk180", "top/user_clk180"),
        ("top/sys_clk270", "top/user_clk270"),
        ("top/sys_rst", "top/user_rst")]
    | .adc => [
        ("top/adc_clk", "top/user_clk"),
        ("top/adc_clk90", "top/user_clk90"),
        ("top/adc_clk180", "top/user_clk180"),
        ("top/adc_clk270", "top/user_clk270"),
        ("top/adc_rst", "top/user_rst")]
  ) ++ requiredInfrastructureWires ++ requiredBdAndChildWires

/-- These are generated platform outputs and enabled sidebands, independent of
the empty Simulink subsystem port list. AXI response inputs are not outputs. -/
def requiredOutputNodes : List String := [
  "top/sys_clk",
  "top/sys_clk90",
  "top/sys_clk180",
  "top/sys_clk270",
  "top/adc_clk",
  "top/dac_clk",
  "top/dac_clk_p",
  "top/adc_clk90",
  "top/adc_clk180",
  "top/adc_clk270",
  "top/sys_rst",
  "top/adc_rst",
  "top/dac_rst",
  "top/axil_clk",
  "top/axil_rst",
  "top/axil_rst_n",
  "top/M_AXI_araddr",
  "top/M_AXI_arprot",
  "top/M_AXI_arvalid",
  "top/M_AXI_awaddr",
  "top/M_AXI_awprot",
  "top/M_AXI_awvalid",
  "top/M_AXI_bready",
  "top/M_AXI_rready",
  "top/M_AXI_wdata",
  "top/M_AXI_wstrb",
  "top/M_AXI_wvalid",
  "top/sys_clkcounter_we",
  "top/sys_clkcounter_cdc",
  "top/sys_clkcounter_in",
  "top/user_clk",
  "top/user_clk90",
  "top/user_clk180",
  "top/user_clk270",
  "top/user_rst"]

/-- DDR/FIXED_IO are checked as bidirectional interface connections. This does
not claim that their external input pins actively drive an electrical signal. -/
def requiredInoutNodes : List String := [
  "top/FIXED_IO_ddr_vrp",
  "top/FIXED_IO_ddr_vrn",
  "top/DDR_we_n",
  "top/DDR_RAS_n",
  "top/DDR_ODT",
  "top/DDR_reset_n",
  "top/DDR_DQS_p",
  "top/DDR_DQS_n",
  "top/DDR_DQ",
  "top/DDR_DM",
  "top/DDR_CS_n",
  "top/DDR_CKE",
  "top/DDR_Ck_p",
  "top/DDR_Ck_n",
  "top/DDR_CAS_n",
  "top/DDR_ba",
  "top/DDR_Addr",
  "top/FIXED_IO_ps_porb",
  "top/FIXED_IO_ps_srstb",
  "top/FIXED_IO_ps_clk"]

def concreteDriverOrigins : List String := [
  "red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKOUT0",
  "red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKOUT1",
  "red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKOUT2",
  "red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKOUT3",
  "red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT1",
  "red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT2",
  "red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT3",
  "red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT4",
  "red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT5",
  "red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT6",
  "red_pitaya_infr_inst/dsp_reset_sync/sync[1]",
  "red_pitaya_infr_inst/adc_reset_sync/sync[1]",
  "red_pitaya_bd_inst/processing_system7_0/FCLK_CLK0",
  "red_pitaya_bd_inst/rst_ps7_0_50M/peripheral_reset",
  "red_pitaya_bd_inst/rst_ps7_0_50M/peripheral_aresetn",
  "red_pitaya_bd_inst/axi_protocol_convert_0/M_AXI",
  "const/1'b1",
  "sys_block_counter_inst/count_out",
  "sys_block_counter_cdc_inst/sBus",
  "red_pitaya_bd_inst/processing_system7_0/FIXED_IO",
  "red_pitaya_bd_inst/processing_system7_0/DDR"]

def fixedDriverRoutes : List (List String) := [
  ["red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKOUT0", "red_pitaya_infr_inst/dsp_clk_mmcm", "red_pitaya_infr_inst/bufg_sysclk/I[9]", "red_pitaya_infr_inst/bufg_sysclk/O[9]", "red_pitaya_infr_inst/dsp_clk", "top/sys_clk"],
  ["red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKOUT1", "red_pitaya_infr_inst/dsp_clk_mmcm_p90", "red_pitaya_infr_inst/bufg_sysclk/I[8]", "red_pitaya_infr_inst/bufg_sysclk/O[8]", "red_pitaya_infr_inst/dsp_clk_p90", "top/sys_clk90"],
  ["red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKOUT2", "red_pitaya_infr_inst/dsp_clk_mmcm_p180", "red_pitaya_infr_inst/bufg_sysclk/I[7]", "red_pitaya_infr_inst/bufg_sysclk/O[7]", "red_pitaya_infr_inst/dsp_clk_p180", "top/sys_clk180"],
  ["red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKOUT3", "red_pitaya_infr_inst/dsp_clk_mmcm_p270", "red_pitaya_infr_inst/bufg_sysclk/I[6]", "red_pitaya_infr_inst/bufg_sysclk/O[6]", "red_pitaya_infr_inst/dsp_clk_p270", "top/sys_clk270"],
  ["red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT1", "red_pitaya_infr_inst/adc_clk_125_mmcm", "red_pitaya_infr_inst/bufg_sysclk/I[5]", "red_pitaya_infr_inst/bufg_sysclk/O[5]", "red_pitaya_infr_inst/adc_clk_125", "top/adc_clk"],
  ["red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT2", "red_pitaya_infr_inst/dac_clk_250_mmcm", "red_pitaya_infr_inst/bufg_sysclk/I[4]", "red_pitaya_infr_inst/bufg_sysclk/O[4]", "red_pitaya_infr_inst/dac_clk_250", "top/dac_clk"],
  ["red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT3", "red_pitaya_infr_inst/dac_clk_250_mmcm_p315", "red_pitaya_infr_inst/bufg_sysclk/I[3]", "red_pitaya_infr_inst/bufg_sysclk/O[3]", "red_pitaya_infr_inst/dac_clk_250_p315", "top/dac_clk_p"],
  ["red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT4", "red_pitaya_infr_inst/adc_clk_mmcm_p90", "red_pitaya_infr_inst/bufg_sysclk/I[2]", "red_pitaya_infr_inst/bufg_sysclk/O[2]", "red_pitaya_infr_inst/adc_clk_p90", "top/adc_clk90"],
  ["red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT5", "red_pitaya_infr_inst/adc_clk_mmcm_p180", "red_pitaya_infr_inst/bufg_sysclk/I[1]", "red_pitaya_infr_inst/bufg_sysclk/O[1]", "red_pitaya_infr_inst/adc_clk_p180", "top/adc_clk180"],
  ["red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT6", "red_pitaya_infr_inst/adc_clk_mmcm_p270", "red_pitaya_infr_inst/bufg_sysclk/I[0]", "red_pitaya_infr_inst/bufg_sysclk/O[0]", "red_pitaya_infr_inst/adc_clk_p270", "top/adc_clk270"],
  ["red_pitaya_infr_inst/dsp_reset_sync/sync[1]", "red_pitaya_infr_inst/dsp_reset_sync/rst", "red_pitaya_infr_inst/dsp_rst", "top/sys_rst"],
  ["red_pitaya_infr_inst/adc_reset_sync/sync[1]", "red_pitaya_infr_inst/adc_reset_sync/rst", "red_pitaya_infr_inst/adc_rst", "top/adc_rst"],
  ["red_pitaya_infr_inst/adc_reset_sync/sync[1]", "red_pitaya_infr_inst/adc_reset_sync/rst", "red_pitaya_infr_inst/adc_rst", "red_pitaya_infr_inst/dac_rst", "top/dac_rst"],
  ["red_pitaya_bd_inst/processing_system7_0/FCLK_CLK0", "red_pitaya_bd_inst/axil_clk", "top/axil_clk"],
  ["red_pitaya_bd_inst/rst_ps7_0_50M/peripheral_reset", "red_pitaya_bd_inst/axil_rst", "top/axil_rst"],
  ["red_pitaya_bd_inst/rst_ps7_0_50M/peripheral_aresetn", "red_pitaya_bd_inst/axil_rst_n", "top/axil_rst_n"],
  ["red_pitaya_bd_inst/axi_protocol_convert_0/M_AXI", "red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_araddr", "top/M_AXI_araddr"],
  ["red_pitaya_bd_inst/axi_protocol_convert_0/M_AXI", "red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_arprot", "top/M_AXI_arprot"],
  ["red_pitaya_bd_inst/axi_protocol_convert_0/M_AXI", "red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_arvalid", "top/M_AXI_arvalid"],
  ["red_pitaya_bd_inst/axi_protocol_convert_0/M_AXI", "red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_awaddr", "top/M_AXI_awaddr"],
  ["red_pitaya_bd_inst/axi_protocol_convert_0/M_AXI", "red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_awprot", "top/M_AXI_awprot"],
  ["red_pitaya_bd_inst/axi_protocol_convert_0/M_AXI", "red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_awvalid", "top/M_AXI_awvalid"],
  ["red_pitaya_bd_inst/axi_protocol_convert_0/M_AXI", "red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_bready", "top/M_AXI_bready"],
  ["red_pitaya_bd_inst/axi_protocol_convert_0/M_AXI", "red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_rready", "top/M_AXI_rready"],
  ["red_pitaya_bd_inst/axi_protocol_convert_0/M_AXI", "red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_wdata", "top/M_AXI_wdata"],
  ["red_pitaya_bd_inst/axi_protocol_convert_0/M_AXI", "red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_wstrb", "top/M_AXI_wstrb"],
  ["red_pitaya_bd_inst/axi_protocol_convert_0/M_AXI", "red_pitaya_bd_inst/M_AXI", "red_pitaya_bd_inst/M_AXI_wvalid", "top/M_AXI_wvalid"],
  ["const/1'b1", "sys_block_counter_inst/we", "top/sys_clkcounter_we"],
  ["sys_block_counter_inst/count_out", "top/sys_clkcounter_cdc"],
  ["sys_block_counter_cdc_inst/sBus", "sys_block_counter_cdc_inst/OP_BUS", "top/sys_clkcounter_in"]]

def userDriverRoutes : ClockSource → List (List String)
  | .system => [
      ["red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKOUT0", "red_pitaya_infr_inst/dsp_clk_mmcm", "red_pitaya_infr_inst/bufg_sysclk/I[9]", "red_pitaya_infr_inst/bufg_sysclk/O[9]", "red_pitaya_infr_inst/dsp_clk", "top/sys_clk", "top/user_clk"],
      ["red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKOUT1", "red_pitaya_infr_inst/dsp_clk_mmcm_p90", "red_pitaya_infr_inst/bufg_sysclk/I[8]", "red_pitaya_infr_inst/bufg_sysclk/O[8]", "red_pitaya_infr_inst/dsp_clk_p90", "top/sys_clk90", "top/user_clk90"],
      ["red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKOUT2", "red_pitaya_infr_inst/dsp_clk_mmcm_p180", "red_pitaya_infr_inst/bufg_sysclk/I[7]", "red_pitaya_infr_inst/bufg_sysclk/O[7]", "red_pitaya_infr_inst/dsp_clk_p180", "top/sys_clk180", "top/user_clk180"],
      ["red_pitaya_infr_inst/dsp_clk_mmcm_inst/CLKOUT3", "red_pitaya_infr_inst/dsp_clk_mmcm_p270", "red_pitaya_infr_inst/bufg_sysclk/I[6]", "red_pitaya_infr_inst/bufg_sysclk/O[6]", "red_pitaya_infr_inst/dsp_clk_p270", "top/sys_clk270", "top/user_clk270"],
      ["red_pitaya_infr_inst/dsp_reset_sync/sync[1]", "red_pitaya_infr_inst/dsp_reset_sync/rst", "red_pitaya_infr_inst/dsp_rst", "top/sys_rst", "top/user_rst"]]
  | .adc => [
      ["red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT1", "red_pitaya_infr_inst/adc_clk_125_mmcm", "red_pitaya_infr_inst/bufg_sysclk/I[5]", "red_pitaya_infr_inst/bufg_sysclk/O[5]", "red_pitaya_infr_inst/adc_clk_125", "top/adc_clk", "top/user_clk"],
      ["red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT4", "red_pitaya_infr_inst/adc_clk_mmcm_p90", "red_pitaya_infr_inst/bufg_sysclk/I[2]", "red_pitaya_infr_inst/bufg_sysclk/O[2]", "red_pitaya_infr_inst/adc_clk_p90", "top/adc_clk90", "top/user_clk90"],
      ["red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT5", "red_pitaya_infr_inst/adc_clk_mmcm_p180", "red_pitaya_infr_inst/bufg_sysclk/I[1]", "red_pitaya_infr_inst/bufg_sysclk/O[1]", "red_pitaya_infr_inst/adc_clk_p180", "top/adc_clk180", "top/user_clk180"],
      ["red_pitaya_infr_inst/adc_clk_mmcm_inst/CLKOUT6", "red_pitaya_infr_inst/adc_clk_mmcm_p270", "red_pitaya_infr_inst/bufg_sysclk/I[0]", "red_pitaya_infr_inst/bufg_sysclk/O[0]", "red_pitaya_infr_inst/adc_clk_p270", "top/adc_clk270", "top/user_clk270"],
      ["red_pitaya_infr_inst/adc_reset_sync/sync[1]", "red_pitaya_infr_inst/adc_reset_sync/rst", "red_pitaya_infr_inst/adc_rst", "top/adc_rst", "top/user_rst"]]

def outputDriverRoutes (s : ClockSource) : List (List String) :=
  fixedDriverRoutes ++ userDriverRoutes s

def inoutRoutes : List (List String) := [
  ["red_pitaya_bd_inst/processing_system7_0/FIXED_IO", "red_pitaya_bd_inst/FIXED_IO", "red_pitaya_bd_inst/FIXED_IO_ddr_vrp", "top/FIXED_IO_ddr_vrp"],
  ["red_pitaya_bd_inst/processing_system7_0/FIXED_IO", "red_pitaya_bd_inst/FIXED_IO", "red_pitaya_bd_inst/FIXED_IO_ddr_vrn", "top/FIXED_IO_ddr_vrn"],
  ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_we_n", "top/DDR_we_n"],
  ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_RAS_n", "top/DDR_RAS_n"],
  ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_ODT", "top/DDR_ODT"],
  ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_reset_n", "top/DDR_reset_n"],
  ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_DQS_p", "top/DDR_DQS_p"],
  ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_DQS_n", "top/DDR_DQS_n"],
  ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_DQ", "top/DDR_DQ"],
  ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_DM", "top/DDR_DM"],
  ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_CS_n", "top/DDR_CS_n"],
  ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_CKE", "top/DDR_CKE"],
  ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_Ck_p", "top/DDR_Ck_p"],
  ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_Ck_n", "top/DDR_Ck_n"],
  ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_CAS_n", "top/DDR_CAS_n"],
  ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_ba", "top/DDR_ba"],
  ["red_pitaya_bd_inst/processing_system7_0/DDR", "red_pitaya_bd_inst/DDR", "red_pitaya_bd_inst/DDR_Addr", "top/DDR_Addr"],
  ["red_pitaya_bd_inst/processing_system7_0/FIXED_IO", "red_pitaya_bd_inst/FIXED_IO", "red_pitaya_bd_inst/FIXED_IO_ps_porb", "top/FIXED_IO_ps_porb"],
  ["red_pitaya_bd_inst/processing_system7_0/FIXED_IO", "red_pitaya_bd_inst/FIXED_IO", "red_pitaya_bd_inst/FIXED_IO_ps_srstb", "top/FIXED_IO_ps_srstb"],
  ["red_pitaya_bd_inst/processing_system7_0/FIXED_IO", "red_pitaya_bd_inst/FIXED_IO", "red_pitaya_bd_inst/FIXED_IO_ps_clk", "top/FIXED_IO_ps_clk"]]

def routeEdges : List String → List Wire
  | first :: second :: rest => (first, second) :: routeEdges (second :: rest)
  | _ => []

def RoutePresent (wires : List Wire) (route : List String) : Prop :=
  2 ≤ route.length ∧ ∀ wire ∈ routeEdges route, wire ∈ wires

def OutputDriven (nodes : List String) (wires : List Wire)
    (routes : List (List String)) (output : String) : Prop :=
  output ∈ nodes ∧ ∃ route ∈ routes,
    route.head! ∈ concreteDriverOrigins ∧ route.head! ∈ nodes ∧
    route.getLast! = output ∧ route.head! ≠ output ∧ RoutePresent wires route

def AllEndpointsPresent (nodes : List String) (wires : List Wire) : Prop :=
  ∀ wire ∈ wires, wire.1 ∈ nodes ∧ wire.2 ∈ nodes

def AllOutputsDriven (c : Config) (nodes : List String) (wires : List Wire) : Prop :=
  ∀ output ∈ requiredOutputNodes, OutputDriven nodes wires (outputDriverRoutes c.clockSource) output

def InoutConnected (nodes : List String) (wires : List Wire) (output : String) : Prop :=
  output ∈ nodes ∧ ∃ route ∈ inoutRoutes,
    route.head! ∈ concreteDriverOrigins ∧ route.head! ∈ nodes ∧
    route.getLast! = output ∧ RoutePresent wires route ∧ RoutePresent wires route.reverse

structure StructuralSpec (c : Config) (nodes : List String) (wires : List Wire) : Prop where
  nodes_present : nodes ≠ []
  wires_present : wires ≠ []
  outputs_present : requiredOutputNodes ≠ []
  endpoints : AllEndpointsPresent nodes wires
  required_connections : ∀ wire ∈ requiredWiresSpec c.clockSource, wire ∈ wires
  drivers : AllOutputsDriven c nodes wires
  inouts : ∀ output ∈ requiredInoutNodes, InoutConnected nodes wires output

end Structural
-- END XPS_RED_PITAYA STRUCTURAL SPEC

end CasperLean.XpsRedPitaya
