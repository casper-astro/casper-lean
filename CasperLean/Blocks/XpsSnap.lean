import Init

/-!
Executable configuration semantics for the exact public platform block
`xps_library/Platforms/SNAP`, SID `262:265` at the pinned m2025a source.

The public Simulink subsystem has no ports or child circuit.  This module
represents its mask effects and the source-generated VMC/Jasper configuration
plan.  It does not interpret MATLAB expressions, execute vendor APIs, or assert
correctness of generated CPU, ADC, bus, PLL, or synthesis implementations.
-/

namespace Casper.Blocks.XpsSnap

universe u

def sourceRevision : String := "399af2dbf3766648359443b6389f79f72bb1368b"
def catalogEntry : String := "xps_library/Platforms/SNAP"
def sourceSID : String := "262:265"
def hardwareDescriptor : String := "SNAP:xc7k160tffg676-2"
def platformName : String := "SNAP"
def backendPlatformName : String := "snap"
def fpgaPart : String := "xc7k160tffg676-2"
def backendTarget : String := "vivado"
def publicInputPorts : List String := []
def publicOutputPorts : List String := []
def publicChildBlocks : List String := []
def publicWires : List (String × String) := []

inductive ClockSource where
  | sys
  | adc0
  deriving DecidableEq

inductive SynthTool where
  | leonardoSpectrum
  | synplify
  | synplifyPro
  | xst
  deriving DecidableEq

def clockSourceName : ClockSource → String
  | .sys => "sys_clk"
  | .adc0 => "adc0_clk"

def synthesisToolName : SynthTool → String
  | .leonardoSpectrum => "Leonardo Spectrum"
  | .synplify => "Synplify"
  | .synplifyPro => "Synplify Pro"
  | .xst => "XST"

/-- Mask metadata before the timing checks. The generic record also represents
uninterpreted child-copy data. Executing the family/compiler specializes it to
resolved IEEE-754 binary64 values; `rawClockRate` is provenance only after the
mask workspace has supplied its evaluated value. -/
structure Config (Value : Type u) where
  clockSource : ClockSource
  clockRate : Value
  samplePeriod : Value
  useMicroblaze : Bool
  synthesisTool : SynthTool
  rawClockRate : String
  deriving DecidableEq

def defaultConfig : Config Float :=
  { clockSource := .sys, clockRate := 100, samplePeriod := 1
    useMicroblaze := false, synthesisTool := .xst, rawClockRate := "100" }

def phaseSuffixes : List String := ["", "90", "180", "270"]

def clockRequirements (source : ClockSource) : List String :=
  phaseSuffixes.map (fun suffix => clockSourceName source ++ suffix)

def userClockNames : List String :=
  ["user_clk", "user_clk90", "user_clk180", "user_clk270"]

def userClockAliases (source : ClockSource) : List (String × String) :=
  phaseSuffixes.map (fun suffix =>
    ("user_clk" ++ suffix, clockSourceName source ++ suffix))

/-- Execute the generated alias list by its first matching destination.
Source names remain observable even when two signals have equal values. -/
def resolveAlias : List (String × String) → String → Option String
  | [], _ => none
  | (destination, source) :: rest, requested =>
      if destination = requested then some source else resolveAlias rest requested

/-- One digital observation of a user clock alias. This does not manufacture
clock edges or assert a frequency/phase relation among environmental signals. -/
def observeUserClock (source : ClockSource) (signalValues : String → Bool)
    (user : String) : Option Bool :=
  (resolveAlias (userClockAliases source) user).map signalValues

/-- Arbitrarily many observations of the empty public Simulink interface.
No reset register, vendor primitive, or generated backend port is hidden in
this simulation: those belong to separate explicitly represented semantics. -/
def simulateEmpty : Nat → List (List Bool)
  | 0 => []
  | n + 1 => [] :: simulateEmpty n

/-- The source calls add_signal on sys_clk twice; this ordered action list
retains both calls. Deduplication inside the external builder is not assumed. -/
def xsgKeptSignalCalls : List String :=
  ["sys_clk", "user_clk", "user_clk90", "user_clk180", "user_clk270", "sys_clk"]

def platformProvisions : List String :=
  ["sfp0", "sfp1", "zdok0", "sys_clk", "sys_clk90", "sys_clk180", "sys_clk270",
   "HAD1511_0", "HAD1511_1", "HAD1511_2", "lmx2581"]

inductive MaskAction where
  | renameBlock (name : String)
  | setHardware (hub : String) (part : String)
  deriving DecidableEq

inductive InitOutcome where
  | bypassed
  | hubError
  | configured (actions : List MaskAction)
  deriving DecidableEq

def initializeMask (inLibrary : Bool) (hubs : List String) : InitOutcome :=
  if inLibrary then .bypassed
  else match hubs with
    | [hub] => .configured [.renameBlock platformName, .setHardware hub fpgaPart]
    | _ => .hubError

/-- The function/file name now agrees with every mask callback. -/
def maskInitializerSymbol : String := "xps_vmc_conf_mask"
def maskInitializerFileStem : String := "xps_vmc_conf_mask"
/-- Callback symbols in the shared platform-system XML, in source order.
Only the SNAP configuration effects are interpreted by this family. -/
def maskCallbackSites : List (String × String) :=
  [("RED_PITAYA:262:263", "xps_vmc_conf_mask"),
   ("RFSoC:262:264", "xps_vmc_conf_mask"),
   ("SNAP:262:265", "xps_vmc_conf_mask")]

def maskCallbackSymbols : List String := maskCallbackSites.map Prod.snd

def dispatchMaskInitializer (name : String) (inLibrary : Bool) (hubs : List String) :
    Option InitOutcome :=
  if name = maskInitializerFileStem then some (initializeMask inLibrary hubs) else none

inductive TimingError where
  | nonnumeric | nonscalar | nonreal | nonfinite | nonpositive
  | systemRateMismatch | nonfiniteClockPeriod
  deriving DecidableEq

/-- An observation of a MATLAB mask-workspace value. Arrays, nonreal values,
and unsupported types are rejected before binary64 arithmetic. `str2double`
is an explicit environment operation, never an invented expression evaluator. -/
inductive TimingValue where
  | numeric (value : Float)
  | logical (value : Bool)
  | text (value : String)
  | nonscalar | nonreal | nonnumeric
  deriving DecidableEq

def lookupMaskValue : List (String × TimingValue) → String → Option TimingValue
  | [], _ => none
  | (name, value) :: rest, key =>
      if name = key then some value else lookupMaskValue rest key

def selectedTimingValue (workspace : List (String × TimingValue))
    (name : String) (raw : TimingValue) : TimingValue :=
  (lookupMaskValue workspace name).getD raw

def timingNumber (str2double : String → Float) : TimingValue → Except TimingError Float
  | .numeric value => .ok value
  | .logical value => .ok (if value then 1 else 0)
  | .text value => .ok (str2double value)
  | .nonscalar => .error .nonscalar
  | .nonreal => .error .nonreal
  | .nonnumeric => .error .nonnumeric

def requirePositiveFinite (value : Float) : Except TimingError Float :=
  if value.isFinite then
    if 0 < value then .ok value else .error .nonpositive
  else .error .nonfinite

def platformTimingValue (str2double : String → Float)
    (workspace : List (String × TimingValue)) (name : String) (raw : TimingValue) :
    Except TimingError Float := do
  let value ← timingNumber str2double (selectedTimingValue workspace name raw)
  requirePositiveFinite value

/-- Source's zero-relative, 1e-9 MHz absolute tolerance. Values have passed the
finite-positive check before this predicate is used. Float arithmetic is the
kernel-reducible binary64 model from Lean core. -/
def systemRateWithinTolerance (rate : Float) : Bool :=
  decide ((rate - 100).abs ≤ 0.000000001)

def effectiveClockRate (source : ClockSource) (rate : Float) : Float :=
  if source = .sys then 100 else rate

def resolveClockRate (source : ClockSource) (rate : Float) : Except TimingError Float := do
  let rate ← requirePositiveFinite rate
  if source = .sys then
    if systemRateWithinTolerance rate then .ok 100 else .error .systemRateMismatch
  else .ok rate

structure TimingParameters where
  clockRate : Float
  clockPeriod : Float
  samplePeriod : Float
  deriving DecidableEq

/-- Source order: validate rate; enforce/canonicalize SNAP's fixed sys clock;
compute and validate finite period; validate the present sample-period field. -/
def resolveTiming (c : Config Float) : Except TimingError TimingParameters := do
  let rate ← resolveClockRate c.clockSource c.clockRate
  let period := 1000 / rate
  if period.isFinite then
    let sample ← requirePositiveFinite c.samplePeriod
    .ok { clockRate := rate, clockPeriod := period, samplePeriod := sample }
  else .error .nonfiniteClockPeriod

/-- Missing sample_period is the only source branch that supplies one. SNAP's
catalog mask has this field, so its compiler uses `some c.samplePeriod`. -/
def selectedSamplePeriod (present : Option Float) : Float := present.getD 1

/-- Symbolic vendor-facing formatting: `formatted17` records sprintf('%.17g',v).
The binary64 value is computed here; equivalence of the external formatter is
not an additional theorem about MATLAB or libc. -/
inductive SettingValue where
  | text (value : String)
  | number (value : Int)
  | formatted17 (value : Float)
  deriving DecidableEq

/-- Numeric timing fields bypass YAML string sanitization in gen_block_file.
The input values are those already selected and validated by platform_timing_value. -/
def blockTimingExports (c : Config Float) : List (String × SettingValue) :=
  [("clk_rate", .formatted17 c.clockRate), ("sample_period", .formatted17 c.samplePeriod)]

inductive CompileAction where
  | suppressWarning (identifier : String)
  | loadModel (model : String)
  | setHub (hub : String) (system : String) (key : String) (value : SettingValue)
  | removeDirectory (path : String)
  | updateDiagram (system : String)
  | exportIP (hub : String)
  deriving DecidableEq

structure CompilerContext where
  hubs : List String
  platforms : List String
  currentSystem : String
  compileDir : String
  modelPath : String
  skipLoad : Bool
  updateDiagram : Bool
  exportDirectoryExists : Bool
  deriving DecidableEq

def warningIdentifiers : List String :=
  ["Simulink:Engine:UsingDefaultMaxStepSize", "Simulink:Engine:UsingDiscreteSolver",
   "Simulink:Engine:OutputNotConnected", "Simulink:Engine:InputNotConnected"]

def compilePrefix (ctx : CompilerContext) : List CompileAction :=
  warningIdentifiers.map CompileAction.suppressWarning ++
    if ctx.skipLoad then [] else [.loadModel ctx.modelPath]

def vmcHardwareSettings (timing : TimingParameters) (hub system : String) : List CompileAction :=
  [.setHub hub system "SelectHardware" (.text fpgaPart),
   .setHub hub system "TreatDesignAsLegacyHDL" (.number 1),
   .setHub hub system "SelectSubsystem" (.number 1),
   .setHub hub system "HardwareDescription" (.text "VHDL"),
   .setHub hub system "FPGAClockPeriod" (.formatted17 timing.clockPeriod),
   .setHub hub system "SimulinkSystemPeriod" (.formatted17 timing.samplePeriod),
   .setHub hub system "ClockPinLocation" (.text "d7hack")]

def exportDirectory (ctx : CompilerContext) : String := ctx.compileDir ++ "/sysgen"

def vmcExportSettings (ctx : CompilerContext) (hub : String) : List CompileAction :=
  [.setHub hub ctx.currentSystem "ExportDirectory" (.text (exportDirectory ctx)),
   .setHub hub ctx.currentSystem "IPLibrary" (.text "SysGen"),
   .setHub hub ctx.currentSystem "IPName" (.text ctx.currentSystem),
   .setHub hub ctx.currentSystem "ExportType" (.text "IP Catalog")]

def vmcActions (timing : TimingParameters) (ctx : CompilerContext)
    (hub : String) : List CompileAction :=
  vmcHardwareSettings timing hub ctx.currentSystem ++
  (if ctx.exportDirectoryExists then [.removeDirectory (exportDirectory ctx)] else []) ++
  vmcExportSettings ctx hub ++
  (if ctx.updateDiagram then [.updateDiagram ctx.currentSystem] else []) ++
  [.exportIP hub]

inductive CompileOutcome where
  | hubError
  | platformError
  | timingError (error : TimingError)
  | planned (platform : String) (actions : List CompileAction)
  deriving DecidableEq

structure CompilePlan where
  initialActions : List CompileAction
  outcome : CompileOutcome
  deriving DecidableEq

def compileOutcome (c : Config Float) (ctx : CompilerContext) : CompileOutcome :=
  match ctx.hubs with
  | [hub] => match ctx.platforms with
    | [platform] => match resolveTiming c with
      | .ok timing => .planned platform (vmcActions timing ctx hub)
      | .error error => .timingError error
    | _ => .platformError
  | _ => .hubError

def compilePlan (c : Config Float) (ctx : CompilerContext) : CompilePlan :=
  { initialActions := compilePrefix ctx, outcome := compileOutcome c ctx }

inductive ExportOutcome where
  | succeeded
  | vendorError (code : Int)
  deriving DecidableEq

def finishExport (code : Int) : ExportOutcome :=
  if code = 0 then .succeeded else .vendorError code

structure ChildDescriptor where
  tag : String
  parameters : List (String × String)
  deriving DecidableEq

def systemBlock : ChildDescriptor :=
  { tag := "xps:sys_block"
    parameters := [("board_id", "12"), ("rev_maj", "12"), ("rev_min", "0"),
      ("rev_rcs", "32"), ("scratchpad", "0")] }

def controllerChildren (useMicroblaze : Bool) : List ChildDescriptor :=
  if useMicroblaze then [{ tag := "xps:microblaze", parameters := [] }]
  else [{ tag := "xps:spi_wb_bridge", parameters := [] },
        { tag := "xps:xadc", parameters := [] }]

def snapChildren (useMicroblaze : Bool) : List ChildDescriptor :=
  systemBlock :: controllerChildren useMicroblaze

structure XsgPlan (Value : Type u) where
  /-- Initial configure_platform_clock value, before the SNAP child normalizes sys_clk. -/
  userClockRate : Value
  requirements : List String
  provisions : List String
  childTag : String
  childConfig : Config Value
  keptSignalCalls : List String
  aliases : List (String × String)
  deriving DecidableEq

def buildXsgPlan {Value : Type u} (c : Config Value) : XsgPlan Value :=
  { userClockRate := c.clockRate
    requirements := clockRequirements c.clockSource
    provisions := userClockNames
    childTag := "xps:snap"
    childConfig := c
    keptSignalCalls := xsgKeptSignalCalls
    aliases := userClockAliases c.clockSource }

/-- Both the exact Python API spelling and the HDL signal spelling are retained.
Whitespace normalization in the external Verilog builder is not a theorem here. -/
structure PortBinding where
  rawPort : String
  port : String
  rawSignal : String
  signal : String
  topInput : Bool
  deriving DecidableEq

def infrastructurePorts : List PortBinding :=
  [{ rawPort := "sys_clk_buf_n", port := "sys_clk_buf_n", rawSignal := "sys_clk_n",
     signal := "sys_clk_n", topInput := true },
   { rawPort := "sys_clk_buf_p", port := "sys_clk_buf_p", rawSignal := "sys_clk_p",
     signal := "sys_clk_p", topInput := true },
   { rawPort := "sys_clk0     ", port := "sys_clk0", rawSignal := "sys_clk   ",
     signal := "sys_clk", topInput := false },
   { rawPort := "sys_clk180   ", port := "sys_clk180", rawSignal := "sys_clk180",
     signal := "sys_clk180", topInput := false },
   { rawPort := "sys_clk270   ", port := "sys_clk270", rawSignal := "sys_clk270",
     signal := "sys_clk270", topInput := false },
   { rawPort := "clk_200      ", port := "clk_200", rawSignal := "clk_200   ",
     signal := "clk_200", topInput := false },
   { rawPort := "sys_rst      ", port := "sys_rst", rawSignal := "sys_rst   ",
     signal := "sys_rst", topInput := false },
   { rawPort := "idelay_rdy   ", port := "idelay_rdy", rawSignal := "idelay_rdy",
     signal := "idelay_rdy", topInput := false }]

def quarterClockAssignment : String × String := ("sys_clk90", "~sys_clk270")

structure ClockConstants where
  inputPeriodNs : Nat
  multiplier : Nat
  inputDivider : Nat
  systemDivider : Nat
  delayClockDivider : Nat
  systemPhaseDegrees : Nat
  thirdPhaseDegrees : Nat
  deriving DecidableEq

def infrastructureClocks : ClockConstants :=
  { inputPeriodNs := 5, multiplier := 6, inputDivider := 1, systemDivider := 12
    delayClockDivider := 6, systemPhaseDegrees := 0, thirdPhaseDegrees := 270 }

structure PrimitiveDescriptor where
  entity : String
  instanceName : String
  parameters : List (String × String)
  connections : List (String × String)
  deriving DecidableEq

def inputBufferDescriptor : PrimitiveDescriptor :=
  { entity := "IBUFGDS", instanceName := "ibufgds_sys_clk"
    parameters := [("IOSTANDARD", "LVDS_25"), ("DIFF_TERM", "TRUE")]
    connections := [("I", "sys_clk_buf_p"), ("IB", "sys_clk_buf_n"),
      ("O", "sys_clk_ds")] }

def mmcmParameters : List (String × String) :=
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
   ("DIVCLK_DIVIDE", "1"), ("REF_JITTER1", "0.0"), ("STARTUP_WAIT", "FALSE")]

def mmcmConnections : List (String × String) :=
  [("CLKIN1", "sys_clk_ds"), ("CLKFBIN", "clk_fb"),
   ("CLKFBOUT", "clk_fb"), ("CLKFBOUTB", ""),
   ("CLKOUT0", ""), ("CLKOUT0B", ""), ("CLKOUT1", "sys_clk0_dcm"),
   ("CLKOUT1B", "sys_clk180_dcm"), ("CLKOUT2", "sys_clk270_dcm"),
   ("CLKOUT2B", ""), ("CLKOUT3", "clk_200_dcm"), ("CLKOUT3B", ""),
   ("CLKOUT4", ""), ("CLKOUT5", ""), ("CLKOUT6", ""),
   ("LOCKED", "pll_lock"), ("PWRDWN", "1'b0"), ("RST", "1'b0")]

def mmcmDescriptor : PrimitiveDescriptor :=
  { entity := "MMCM_BASE", instanceName := "MMCM_BASE_inst"
    parameters := mmcmParameters, connections := mmcmConnections }

def globalBufferDescriptor : PrimitiveDescriptor :=
  { entity := "BUFG", instanceName := "bufg_sysclk[3:0]", parameters := []
    connections := [
      ("I", String.singleton '{' ++
        "sys_clk0_dcm, sys_clk180_dcm, sys_clk270_dcm, clk_200_dcm" ++ String.singleton '}'),
      ("O", String.singleton '{' ++
        "sys_clk0, sys_clk180, sys_clk270, clk_200" ++ String.singleton '}')] }

def delayControllerDescriptor : PrimitiveDescriptor :=
  { entity := "IDELAYCTRL", instanceName := "idelayctrl_inst", parameters := []
    connections := [("REFCLK", "clk_200"), ("RST", "sys_rst"), ("RDY", "idelay_rdy")] }

/-- Exact source-selected vendor instances, as data only. The reset-register
transition is modeled separately; vendor primitive behavior is not assumed. -/
def infrastructurePrimitives : List PrimitiveDescriptor :=
  [inputBufferDescriptor, mmcmDescriptor, globalBufferDescriptor, delayControllerDescriptor]

inductive Constraint where
  | pin (port : String) (resource : String)
  | clock (port : String) (periodNs : Nat)
  | raw (command : String)
  deriving DecidableEq

def baseConstraints : List Constraint :=
  [.pin "sys_clk_n" "sys_clk_n", .pin "sys_clk_p" "sys_clk_p",
   .clock "sys_clk_p" 5,
   .raw "set_property CONFIG_VOLTAGE 2.5 [current_design]",
   .raw "set_property CFGBVS VCCO [current_design]",
   .raw "set_property BITSTREAM.CONFIG.CONFIGRATE 33 [current_design]",
   .raw "set_property BITSTREAM.CONFIG.SPI_BUSWIDTH 4 [current_design]",
   .raw "set_property BITSTREAM.CONFIG.SPI_32BIT_ADDR Yes [current_design]",
   .raw "set_property BITSTREAM.CONFIG.TIMER_CFG 2000000 [current_design]"]

def constraints (golden : Bool) : List Constraint :=
  baseConstraints ++ if golden then [] else
    [.raw "set_property BITSTREAM.CONFIG.CONFIGFALLBACK ENABLE [current_design]"]

def secondaryImageOffset : Nat := 0x00800000

def userMemoryAddress : Nat := secondaryImageOffset >>> 8

def promgenOutputExtensions : List String := ["mcs", "prm"]

def promgenCommands : List String :=
  ["write_cfgmem  -format mcs -size 32 -interface SPIx4 -loadbit \"up 0x0 ./myproj.runs/impl_1/top.bit \" -checksum -file \"./myproj.runs/impl_1/top.mcs\" -force",
   "write_cfgmem  -format mcs -size 32 -interface SPIx4 -loadbit \"up 0x00800000 ./myproj.runs/impl_1/top.bit \" -checksum -file \"./myproj.runs/impl_1/top_0x800000.mcs\" -force",
   "write_cfgmem  -format bin -size 32 -interface SPIx4 -loadbit \"up 0x0 ./myproj.runs/impl_1/top.bit \" -checksum -file \"./myproj.runs/impl_1/top.bin\" -force"]

structure SnapPlan where
  sourceGroups : List String
  userMemAddress : Nat
  secondaryImageByteOffset : Nat
  golden : Bool
  infrastructureEntity : String
  infrastructureInstance : String
  infrastructureBindings : List PortBinding
  quarterClockAlias : String × String
  clockConstants : ClockConstants
  primitives : List PrimitiveDescriptor
  children : List ChildDescriptor
  constraints : List Constraint
  promgen : List String
  promgenOutputs : List String
  deriving DecidableEq

def buildSnapPlan (useMicroblaze : Bool) : SnapPlan :=
  { sourceGroups := ["infrastructure", "wbs_arbiter"]
    userMemAddress := userMemoryAddress
    secondaryImageByteOffset := secondaryImageOffset
    golden := false
    infrastructureEntity := "snap_infrastructure"
    infrastructureInstance := "snap_infrastructure_inst"
    infrastructureBindings := infrastructurePorts
    quarterClockAlias := quarterClockAssignment
    clockConstants := infrastructureClocks
    primitives := infrastructurePrimitives
    children := snapChildren useMicroblaze
    constraints := constraints false
    promgen := promgenCommands
    promgenOutputs := promgenOutputExtensions }

/-! ## Generated connection graph

This is the source-level connection graph of the SNAP infrastructure, XSG aliases,
and selected controller. Cells are opaque primitive/child instances; an edge is
an explicit pin binding or continuous alias. The reset always block is a single
state-transition cell with its old-state feedback pins, whose transition is
specified in `XpsSnapReset`. Unconnected MMCM/new_cmd_stb pins and the unused fb_clk wire are retained in
the node inventory and create no edge.
The Wishbone fabric and ADC implementation remain external: response/ADC-clock
nets are declared boundary inputs, not manufactured providers. `add_wb_interface`
attachments for sys_block and xadc are opaque child interfaces; the graph does
not expand the external Verilog builder or delegated bus implementation.

A directed path may pass through a cell from an input pin to its output pin.
It certifies connected structural dependencies, not vendor behavior or electrical
assertion of a tri-state pin. MicroBlaze SPI paths include both data and enable
connections; no SPI SCK output is invented (the source call is commented out).
-/

inductive GraphNodeKind where
  | signal | cell | constant | boundaryInput | boundaryOutput | boundaryInOut
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

structure GraphNode where
  name : String
  ports : List String
  kind : GraphNodeKind
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

structure GraphEndpoint where
  node : String
  port : String
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

structure GraphWire where
  source : GraphEndpoint
  target : GraphEndpoint
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

structure GeneratedGraph where
  nodes : List GraphNode
  wires : List GraphWire
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

def infrastructureGraphNodes : List GraphNode :=
  [
    ⟨"sys_clk_n", ["value"], .boundaryInput⟩,
    ⟨"sys_clk_p", ["value"], .boundaryInput⟩,
    ⟨"infra.sys_clk_buf_n", ["value"], .signal⟩,
    ⟨"infra.sys_clk_buf_p", ["value"], .signal⟩,
    ⟨"ibufgds_sys_clk", ["I", "IB", "O"], .cell⟩,
    ⟨"sys_clk_ds", ["value"], .signal⟩,
    ⟨"MMCM_BASE_inst", ["CLKIN1", "CLKFBIN", "CLKFBOUT", "CLKOUT1", "CLKOUT1B", "CLKOUT2", "CLKOUT3", "LOCKED", "PWRDWN", "RST", "CLKFBOUTB", "CLKOUT0", "CLKOUT0B", "CLKOUT2B", "CLKOUT3B", "CLKOUT4", "CLKOUT5", "CLKOUT6"], .cell⟩,
    ⟨"clk_fb", ["value"], .signal⟩,
    ⟨"fb_clk", ["value"], .signal⟩,
    ⟨"1'b0", ["value"], .constant⟩,
    ⟨"sys_clk0_dcm", ["value"], .signal⟩,
    ⟨"sys_clk180_dcm", ["value"], .signal⟩,
    ⟨"sys_clk270_dcm", ["value"], .signal⟩,
    ⟨"clk_200_dcm", ["value"], .signal⟩,
    ⟨"pll_lock", ["value"], .signal⟩,
    ⟨"bufg_sysclk[0]", ["I", "O"], .cell⟩,
    ⟨"bufg_sysclk[1]", ["I", "O"], .cell⟩,
    ⟨"bufg_sysclk[2]", ["I", "O"], .cell⟩,
    ⟨"bufg_sysclk[3]", ["I", "O"], .cell⟩,
    ⟨"infra.sys_clk0", ["value"], .signal⟩,
    ⟨"infra.sys_clk180", ["value"], .signal⟩,
    ⟨"infra.sys_clk270", ["value"], .signal⟩,
    ⟨"infra.clk_200", ["value"], .signal⟩,
    ⟨"reset_process", ["clock", "lock", "old_reg", "old_counter", "reg", "reg_z", "counter"], .cell⟩,
    ⟨"sys_rst_reg", ["value"], .signal⟩,
    ⟨"sys_rst_reg_z", ["value"], .signal⟩,
    ⟨"sys_rst_counter", ["value"], .signal⟩,
    ⟨"reset_output_and", ["reg_z", "lock", "out"], .cell⟩,
    ⟨"infra.sys_rst", ["value"], .signal⟩,
    ⟨"idelayctrl_inst", ["REFCLK", "RST", "RDY"], .cell⟩,
    ⟨"infra.idelay_rdy", ["value"], .signal⟩,
    ⟨"sys_clk", ["value"], .signal⟩,
    ⟨"sys_clk90", ["value"], .signal⟩,
    ⟨"sys_clk180", ["value"], .signal⟩,
    ⟨"sys_clk270", ["value"], .signal⟩,
    ⟨"clk_200", ["value"], .signal⟩,
    ⟨"sys_rst", ["value"], .signal⟩,
    ⟨"idelay_rdy", ["value"], .signal⟩,
    ⟨"sys_clk90_inverter", ["in", "out"], .cell⟩,
    ⟨"user_clk", ["value"], .signal⟩,
    ⟨"user_clk90", ["value"], .signal⟩,
    ⟨"user_clk180", ["value"], .signal⟩,
    ⟨"user_clk270", ["value"], .signal⟩,
    ⟨"sys_block_inst", ["user_clk"], .cell⟩,
    ⟨"wb_clk_i", ["value"], .signal⟩,
    ⟨"wb_rst_i", ["value"], .signal⟩,
    ⟨"wbm_cyc_o", ["value"], .signal⟩,
    ⟨"wbm_stb_o", ["value"], .signal⟩,
    ⟨"wbm_we_o", ["value"], .signal⟩,
    ⟨"wbm_sel_o", ["value"], .signal⟩,
    ⟨"wbm_adr_o", ["value"], .signal⟩,
    ⟨"wbm_dat_o", ["value"], .signal⟩,
    ⟨"wbm_dat_i", ["value"], .boundaryInput⟩,
    ⟨"wbm_ack_i", ["value"], .boundaryInput⟩]

def adcGraphNodes : List GraphNode :=
  [
    ⟨"adc0_clk", ["value"], .boundaryInput⟩,
    ⟨"adc0_clk90", ["value"], .boundaryInput⟩,
    ⟨"adc0_clk180", ["value"], .boundaryInput⟩,
    ⟨"adc0_clk270", ["value"], .boundaryInput⟩]

def spiGraphNodes : List GraphNode :=
  [
    ⟨"spi_wb_bridge_inst", ["wb_clk_i", "wb_rst_i", "wbm_cyc_o", "wbm_stb_o", "wbm_we_o", "wbm_sel_o", "wbm_adr_o", "wbm_dat_o", "wbm_dat_i", "wbm_ack_i", "wbm_err_i", "cs_n", "sclk", "mosi", "miso", "new_cmd_stb"], .cell⟩,
    ⟨"wbm_err_i", ["value"], .boundaryInput⟩,
    ⟨"cs_n", ["value"], .boundaryInput⟩,
    ⟨"sclk", ["value"], .boundaryInput⟩,
    ⟨"mosi", ["value"], .boundaryInput⟩,
    ⟨"miso", ["value"], .boundaryOutput⟩,
    ⟨"xadc_inst", [], .cell⟩]

def microblazeGraphNodes : List GraphNode :=
  [
    ⟨"snap_bd_inst", ["Clk", "Reset", "dcm_locked", "UART_rxd", "UART_txd", "CYC_O", "STB_O", "WE_O", "SEL_O", "ADR_O", "DAT_O", "DAT_I", "ACK_I", "RST_O", "ext_intr", "spi_rtl_io0_i", "spi_rtl_io0_o", "spi_rtl_io0_t", "spi_rtl_io1_i", "spi_rtl_io1_o", "spi_rtl_io1_t", "spi_rtl_io2_i", "spi_rtl_io2_o", "spi_rtl_io2_t", "spi_rtl_io3_i", "spi_rtl_io3_o", "spi_rtl_io3_t", "spi_rtl_ss_i", "spi_rtl_ss_o", "spi_rtl_ss_t"], .cell⟩,
    ⟨"1'b1", ["value"], .constant⟩,
    ⟨"UART_rxd", ["value"], .boundaryInput⟩,
    ⟨"UART_txd", ["value"], .boundaryOutput⟩,
    ⟨"wbm_rst_o", ["value"], .signal⟩,
    ⟨"mb_intr_v", ["value"], .boundaryInput⟩,
    ⟨"mb_intr_reduction", ["in", "out"], .cell⟩,
    ⟨"mb_intr", ["value"], .signal⟩,
    ⟨"spi_rtl_io0_inst", ["I", "O", "IO", "T"], .cell⟩,
    ⟨"spi_rtl_io0", ["value"], .boundaryInOut⟩,
    ⟨"spi_rtl_io0_i", ["value"], .signal⟩,
    ⟨"spi_rtl_io0_o", ["value"], .signal⟩,
    ⟨"spi_rtl_io0_t", ["value"], .signal⟩,
    ⟨"spi_rtl_io1_inst", ["I", "O", "IO", "T"], .cell⟩,
    ⟨"spi_rtl_io1", ["value"], .boundaryInOut⟩,
    ⟨"spi_rtl_io1_i", ["value"], .signal⟩,
    ⟨"spi_rtl_io1_o", ["value"], .signal⟩,
    ⟨"spi_rtl_io1_t", ["value"], .signal⟩,
    ⟨"spi_rtl_io2_inst", ["I", "O", "IO", "T"], .cell⟩,
    ⟨"spi_rtl_io2", ["value"], .boundaryInOut⟩,
    ⟨"spi_rtl_io2_i", ["value"], .signal⟩,
    ⟨"spi_rtl_io2_o", ["value"], .signal⟩,
    ⟨"spi_rtl_io2_t", ["value"], .signal⟩,
    ⟨"spi_rtl_io3_inst", ["I", "O", "IO", "T"], .cell⟩,
    ⟨"spi_rtl_io3", ["value"], .boundaryInOut⟩,
    ⟨"spi_rtl_io3_i", ["value"], .signal⟩,
    ⟨"spi_rtl_io3_o", ["value"], .signal⟩,
    ⟨"spi_rtl_io3_t", ["value"], .signal⟩,
    ⟨"spi_rtl_ss_inst", ["I", "O", "IO", "T"], .cell⟩,
    ⟨"spi_rtl_ss", ["value"], .boundaryInOut⟩,
    ⟨"spi_rtl_ss_i", ["value"], .signal⟩,
    ⟨"spi_rtl_ss_o", ["value"], .signal⟩,
    ⟨"spi_rtl_ss_t", ["value"], .signal⟩]

/-- Node inventory is declared independently of the wire list. -/
def generatedNodes (source : ClockSource) (microblaze : Bool) : List GraphNode :=
  infrastructureGraphNodes ++
    (match source with | .sys => [] | .adc0 => adcGraphNodes) ++
    (if microblaze then microblazeGraphNodes else spiGraphNodes)

def infrastructureGraphWires : List GraphWire :=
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

def userAliasGraphWires (source : ClockSource) : List GraphWire :=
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

def spiGraphWires : List GraphWire :=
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

def microblazeGraphWires : List GraphWire :=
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

/-- Explicit emitted connection graph; no endpoints are inferred from edges. -/
def generatedWires (source : ClockSource) (microblaze : Bool) : List GraphWire :=
  infrastructureGraphWires ++ userAliasGraphWires source ++
    (if microblaze then microblazeGraphWires else spiGraphWires)

def buildGeneratedGraph (source : ClockSource) (microblaze : Bool) : GeneratedGraph :=
  { nodes := generatedNodes source microblaze
    wires := generatedWires source microblaze }

/-- The output obligation inventory is independent of generated wires/drivers.
It includes every infrastructure output, user alias, shared bus clock/reset,
controller bus output, and enabled external output/inout signal. The empty SLX
interface is not used to discharge these backend obligations. -/
def declaredBackendOutputs (microblaze : Bool) : List GraphEndpoint :=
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

/-- Concrete primitive/child output pins, plus the declared environmental ADC
clock input pins. Environmental ADC pins are required by the family resource
check; this list does not assert generation of the ADC core itself. -/
def concreteDriverEndpoints (source : ClockSource) (microblaze : Bool) : List GraphEndpoint :=
  [
    ⟨"MMCM_BASE_inst", "CLKOUT1"⟩,
    ⟨"MMCM_BASE_inst", "CLKOUT1B"⟩,
    ⟨"MMCM_BASE_inst", "CLKOUT2"⟩,
    ⟨"MMCM_BASE_inst", "CLKOUT3"⟩,
    ⟨"reset_process", "reg_z"⟩,
    ⟨"idelayctrl_inst", "RDY"⟩] ++
    (match source with | .sys => [] | .adc0 => [
    ⟨"adc0_clk", "value"⟩,
    ⟨"adc0_clk90", "value"⟩,
    ⟨"adc0_clk180", "value"⟩,
    ⟨"adc0_clk270", "value"⟩]) ++
    (if microblaze then [
    ⟨"snap_bd_inst", "CYC_O"⟩,
    ⟨"snap_bd_inst", "STB_O"⟩,
    ⟨"snap_bd_inst", "WE_O"⟩,
    ⟨"snap_bd_inst", "SEL_O"⟩,
    ⟨"snap_bd_inst", "ADR_O"⟩,
    ⟨"snap_bd_inst", "DAT_O"⟩,
    ⟨"snap_bd_inst", "UART_txd"⟩,
    ⟨"snap_bd_inst", "RST_O"⟩,
    ⟨"snap_bd_inst", "spi_rtl_io0_o"⟩,
    ⟨"snap_bd_inst", "spi_rtl_io1_o"⟩,
    ⟨"snap_bd_inst", "spi_rtl_io2_o"⟩,
    ⟨"snap_bd_inst", "spi_rtl_io3_o"⟩,
    ⟨"snap_bd_inst", "spi_rtl_ss_o"⟩]
     else [
    ⟨"spi_wb_bridge_inst", "wbm_cyc_o"⟩,
    ⟨"spi_wb_bridge_inst", "wbm_stb_o"⟩,
    ⟨"spi_wb_bridge_inst", "wbm_we_o"⟩,
    ⟨"spi_wb_bridge_inst", "wbm_sel_o"⟩,
    ⟨"spi_wb_bridge_inst", "wbm_adr_o"⟩,
    ⟨"spi_wb_bridge_inst", "wbm_dat_o"⟩,
    ⟨"spi_wb_bridge_inst", "miso"⟩])

def graphEndpointExists (nodes : List GraphNode) (e : GraphEndpoint) : Bool :=
  nodes.any (fun node => node.name == e.node && node.ports.contains e.port)

/-- A nonempty route lists actual graph edges. Adjacent edges may meet at distinct
pins of the same opaque cell; signal nodes have a single `value` pin. -/
structure GraphDriverRoute where
  driver : GraphEndpoint
  output : GraphEndpoint
  path : List GraphWire
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

def graphPathJoins : List GraphWire → Bool
  | [] => true
  | [_] => true
  | first :: second :: rest =>
      first.target.node == second.source.node && graphPathJoins (second :: rest)

def graphPathEnd : List GraphWire → Option GraphEndpoint
  | [] => none
  | [w] => some w.target
  | _ :: next :: rest => graphPathEnd (next :: rest)

def graphRouteCheck (g : GeneratedGraph) (drivers : List GraphEndpoint)
    (route : GraphDriverRoute) : Bool :=
  drivers.contains route.driver &&
    graphEndpointExists g.nodes route.driver &&
    graphEndpointExists g.nodes route.output &&
    !(route.driver == route.output) &&
    (match route.path with
     | [] => false
     | first :: rest => first.source == route.driver &&
         graphPathEnd (first :: rest) == some route.output) &&
    graphPathJoins route.path && route.path.all (fun w => g.wires.contains w)



structure FamilyPlan (Value : Type u) where
  metadata : Config Value
  xsg : XsgPlan Value
  snap : SnapPlan
  finalPlatformClockRate : Value
  graph : GeneratedGraph
  deriving DecidableEq

def buildPlan (c : Config Float) : FamilyPlan Float :=
  { metadata := c, xsg := buildXsgPlan c, snap := buildSnapPlan c.useMicroblaze
    finalPlatformClockRate := effectiveClockRate c.clockSource c.clockRate
    graph := buildGeneratedGraph c.clockSource c.useMicroblaze }

/-- Global DRC's requirement-list order is preserved. This specializes the
resource check to SNAP's clock requirements, with other peripheral checks
and external object construction left outside the model. -/
def firstMissing (available : List String) : List String → Option String
  | [] => none
  | requirement :: rest =>
      if available.contains requirement then firstMissing available rest
      else some requirement

def checkClockResources (source : ClockSource) (external : List String) : Option String :=
  firstMissing (platformProvisions ++ external) (clockRequirements source)

/-- These are the actual `requires` fields consumed by toolflow._drc. The
system metadata block adds no requirement of its own. -/
structure DrcObject where
  name : String
  requires : List String
  deriving DecidableEq

def clockConsumerObjects (source : ClockSource) (microblaze : Bool) : List DrcObject :=
  [{ name := "xsg", requires := clockRequirements source },
   { name := "sys_block", requires := [] }] ++
  (if microblaze then [{ name := "microblaze", requires := ["sys_clk"] }]
   else [{ name := "spi_wb_bridge", requires := ["sys_clk"] },
         { name := "xadc", requires := ["wb_clk"] }])

def controllerProvisions (microblaze : Bool) : List String :=
  if microblaze then ["wb_clk"] else ["wb_master", "wb_clk"]

def checkDrcObjects (available : List String) (objects : List DrcObject) : Option String :=
  firstMissing available (objects.flatMap DrcObject.requires)

def familyProvisions (microblaze : Bool) (external : List String) : List String :=
  platformProvisions ++ userClockNames ++ controllerProvisions microblaze ++ external

def checkFamilyResources (source : ClockSource) (microblaze : Bool)
    (external : List String) : Option String :=
  checkDrcObjects (familyProvisions microblaze external) (clockConsumerObjects source microblaze)

inductive FamilyError where
  | timing (error : TimingError)
  | missingResource (name : String)
  deriving DecidableEq

/-- Complete resolved frontend-to-backend execution: VMC timing validity is
checked before hardware planning. This is not the standalone Python class's
acceptance policy when called without the frontend. -/
def runFamily (c : Config Float) (external : List String) :
    Except FamilyError (FamilyPlan Float) :=
  match resolveTiming c with
  | .error error => .error (.timing error)
  | .ok _ => match checkFamilyResources c.clockSource c.useMicroblaze external with
    | none => .ok (buildPlan c)
    | some missing => .error (.missingResource missing)

theorem public_interface_empty :
    publicInputPorts = [] ∧ publicOutputPorts = [] ∧
    publicChildBlocks = [] ∧ publicWires = [] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end Casper.Blocks.XpsSnap

