import CasperLean.Blocks.XpsRedPitayaClock

/-!
Literal infrastructure descriptors and their resolved nominal arithmetic.
No interpretation of analog MMCM, IBUF or BUFG hardware is assumed. The wire
observation interpreter below is the explicitly stated ideal-wire Lean model.
-/
namespace CasperLean.XpsRedPitaya.Infrastructure

inductive ParamExpr where
  | literal (text : String)
  | multiply | divide | predivide
  deriving DecidableEq

inductive ParamValue where
  | sourceLiteral (text : String)
  | resolvedNat (value : Nat)
  deriving DecidableEq

def resolveParameter (f : Clock.Factors) : ParamExpr → ParamValue
  | .literal s => .sourceLiteral s
  | .multiply => .resolvedNat f.multiply
  | .divide => .resolvedNat f.divide
  | .predivide => .resolvedNat f.predivide

structure Primitive where
  entity : String
  name : String
  arrayRange : Option (Nat × Nat)
  parameters : List (String × ParamValue)
  connections : List (String × List String)
  deriving DecidableEq

def modulePorts : List (String × String) :=
  [("adc_clk_in", "input"), ("dsp_clk", "output"), ("dsp_clk_p90", "output"),
   ("dsp_clk_p180", "output"), ("dsp_clk_p270", "output"), ("dsp_rst", "output"),
   ("adc_clk_125", "output"), ("adc_clk_p90", "output"), ("adc_clk_p180", "output"),
   ("adc_clk_p270", "output"), ("adc_rst", "output"), ("dac_clk_250", "output"),
   ("dac_rst", "output"), ("dac_clk_250_p315", "output")]

def moduleParameterDefaults : List (String × Nat) :=
  [("MULTIPLY", 1), ("DIVIDE", 1), ("DIVCLK", 1)]

def explicitWires : List String := ["adc_clk_ibuf", "adc_clk_mmcm_fb", "dsp_clk_mmcm_fb", "adc_clk_mmcm", "adc_clk_mmcm_p90", "adc_clk_mmcm_p180", "adc_clk_mmcm_p270", "dsp_clk_mmcm", "dsp_clk_mmcm_p90", "dsp_clk_mmcm_p180", "dsp_clk_mmcm_p270", "dac_clk_mmcm", "dac_clk_mmcm_250_p315", "dsp_mmcm_lock", "adc_mmcm_lock", "clocks_unlocked"]

/-- Referenced names absent from the source wire declarations; no repairs applied. -/
def implicitNets : List String :=
  ["adc_clk_125_mmcm", "dac_clk_250_mmcm", "dac_clk_250_mmcm_p315"]

def resetAssignments : List (String × String) :=
  [("clocks_unlocked", "!(adc_mmcm_lock & dsp_mmcm_lock)"),
   ("dac_rst", "adc_rst")]

def dspParameterTemplate : List (String × ParamExpr) := [
  ("BANDWIDTH", .literal "\"OPTIMIZED\""),
  ("CLKFBOUT_MULT_F", .multiply),
  ("CLKFBOUT_PHASE", .literal "0.0"),
  ("CLKIN1_PERIOD", .literal "8.0"),
  ("CLKOUT0_DIVIDE_F", .divide),
  ("CLKOUT0_DUTY_CYCLE", .literal "0.5"),
  ("CLKOUT1_DUTY_CYCLE", .literal "0.5"),
  ("CLKOUT2_DUTY_CYCLE", .literal "0.5"),
  ("CLKOUT3_DUTY_CYCLE", .literal "0.5"),
  ("CLKOUT4_DUTY_CYCLE", .literal "0.5"),
  ("CLKOUT5_DUTY_CYCLE", .literal "0.5"),
  ("CLKOUT6_DUTY_CYCLE", .literal "0.5"),
  ("CLKOUT0_PHASE", .literal "0.0"),
  ("CLKOUT1_PHASE", .literal "90.0"),
  ("CLKOUT2_PHASE", .literal "180.0"),
  ("CLKOUT3_PHASE", .literal "270.0"),
  ("CLKOUT4_PHASE", .literal "0.0"),
  ("CLKOUT5_PHASE", .literal "0.0"),
  ("CLKOUT6_PHASE", .literal "0.0"),
  ("CLKOUT1_DIVIDE", .divide),
  ("CLKOUT2_DIVIDE", .divide),
  ("CLKOUT3_DIVIDE", .divide),
  ("CLKOUT4_DIVIDE", .literal "1"),
  ("CLKOUT5_DIVIDE", .literal "1"),
  ("CLKOUT6_DIVIDE", .literal "1"),
  ("CLKOUT4_CASCADE", .literal "\"FALSE\""),
  ("CLOCK_HOLD", .literal "\"FALSE\""),
  ("DIVCLK_DIVIDE", .predivide),
  ("REF_JITTER1", .literal "0.0"),
  ("STARTUP_WAIT", .literal "\"FALSE\"")]

def adcParameterTemplate : List (String × ParamExpr) := [
  ("BANDWIDTH", .literal "\"OPTIMIZED\""),
  ("CLKFBOUT_MULT_F", .literal "8"),
  ("CLKFBOUT_PHASE", .literal "0.0"),
  ("CLKIN1_PERIOD", .literal "8.0"),
  ("CLKOUT0_DIVIDE_F", .literal "1"),
  ("CLKOUT0_DUTY_CYCLE", .literal "0.5"),
  ("CLKOUT1_DUTY_CYCLE", .literal "0.5"),
  ("CLKOUT2_DUTY_CYCLE", .literal "0.5"),
  ("CLKOUT3_DUTY_CYCLE", .literal "0.5"),
  ("CLKOUT4_DUTY_CYCLE", .literal "0.5"),
  ("CLKOUT5_DUTY_CYCLE", .literal "0.5"),
  ("CLKOUT6_DUTY_CYCLE", .literal "0.5"),
  ("CLKOUT0_PHASE", .literal "0.0"),
  ("CLKOUT1_PHASE", .literal "0.0"),
  ("CLKOUT2_PHASE", .literal "0.0"),
  ("CLKOUT3_PHASE", .literal "-45.0"),
  ("CLKOUT4_PHASE", .literal "90.0"),
  ("CLKOUT5_PHASE", .literal "180.0"),
  ("CLKOUT6_PHASE", .literal "270.0"),
  ("CLKOUT1_DIVIDE", .literal "8"),
  ("CLKOUT2_DIVIDE", .literal "4"),
  ("CLKOUT3_DIVIDE", .literal "4"),
  ("CLKOUT4_DIVIDE", .literal "8"),
  ("CLKOUT5_DIVIDE", .literal "8"),
  ("CLKOUT6_DIVIDE", .literal "8"),
  ("CLKOUT4_CASCADE", .literal "\"FALSE\""),
  ("CLOCK_HOLD", .literal "\"FALSE\""),
  ("DIVCLK_DIVIDE", .literal "1"),
  ("REF_JITTER1", .literal "0.0"),
  ("STARTUP_WAIT", .literal "\"FALSE\"")]

def dspParameters (f : Clock.Factors) : List (String × ParamValue) :=
  dspParameterTemplate.map fun p => (p.1, resolveParameter f p.2)

def adcParameters : List (String × ParamValue) :=
  adcParameterTemplate.map fun p => (p.1, resolveParameter Clock.defaultFactors p.2)

/-- Independently expanded resolved source table, without using the resolver. -/
def dspParameterSpec (f : Clock.Factors) : List (String × ParamValue) := [
  ("BANDWIDTH", .sourceLiteral "\"OPTIMIZED\""),
  ("CLKFBOUT_MULT_F", .resolvedNat f.multiply),
  ("CLKFBOUT_PHASE", .sourceLiteral "0.0"),
  ("CLKIN1_PERIOD", .sourceLiteral "8.0"),
  ("CLKOUT0_DIVIDE_F", .resolvedNat f.divide),
  ("CLKOUT0_DUTY_CYCLE", .sourceLiteral "0.5"),
  ("CLKOUT1_DUTY_CYCLE", .sourceLiteral "0.5"),
  ("CLKOUT2_DUTY_CYCLE", .sourceLiteral "0.5"),
  ("CLKOUT3_DUTY_CYCLE", .sourceLiteral "0.5"),
  ("CLKOUT4_DUTY_CYCLE", .sourceLiteral "0.5"),
  ("CLKOUT5_DUTY_CYCLE", .sourceLiteral "0.5"),
  ("CLKOUT6_DUTY_CYCLE", .sourceLiteral "0.5"),
  ("CLKOUT0_PHASE", .sourceLiteral "0.0"),
  ("CLKOUT1_PHASE", .sourceLiteral "90.0"),
  ("CLKOUT2_PHASE", .sourceLiteral "180.0"),
  ("CLKOUT3_PHASE", .sourceLiteral "270.0"),
  ("CLKOUT4_PHASE", .sourceLiteral "0.0"),
  ("CLKOUT5_PHASE", .sourceLiteral "0.0"),
  ("CLKOUT6_PHASE", .sourceLiteral "0.0"),
  ("CLKOUT1_DIVIDE", .resolvedNat f.divide),
  ("CLKOUT2_DIVIDE", .resolvedNat f.divide),
  ("CLKOUT3_DIVIDE", .resolvedNat f.divide),
  ("CLKOUT4_DIVIDE", .sourceLiteral "1"),
  ("CLKOUT5_DIVIDE", .sourceLiteral "1"),
  ("CLKOUT6_DIVIDE", .sourceLiteral "1"),
  ("CLKOUT4_CASCADE", .sourceLiteral "\"FALSE\""),
  ("CLOCK_HOLD", .sourceLiteral "\"FALSE\""),
  ("DIVCLK_DIVIDE", .resolvedNat f.predivide),
  ("REF_JITTER1", .sourceLiteral "0.0"),
  ("STARTUP_WAIT", .sourceLiteral "\"FALSE\"")]

def adcParameterSpec : List (String × ParamValue) := [
  ("BANDWIDTH", .sourceLiteral "\"OPTIMIZED\""),
  ("CLKFBOUT_MULT_F", .sourceLiteral "8"),
  ("CLKFBOUT_PHASE", .sourceLiteral "0.0"),
  ("CLKIN1_PERIOD", .sourceLiteral "8.0"),
  ("CLKOUT0_DIVIDE_F", .sourceLiteral "1"),
  ("CLKOUT0_DUTY_CYCLE", .sourceLiteral "0.5"),
  ("CLKOUT1_DUTY_CYCLE", .sourceLiteral "0.5"),
  ("CLKOUT2_DUTY_CYCLE", .sourceLiteral "0.5"),
  ("CLKOUT3_DUTY_CYCLE", .sourceLiteral "0.5"),
  ("CLKOUT4_DUTY_CYCLE", .sourceLiteral "0.5"),
  ("CLKOUT5_DUTY_CYCLE", .sourceLiteral "0.5"),
  ("CLKOUT6_DUTY_CYCLE", .sourceLiteral "0.5"),
  ("CLKOUT0_PHASE", .sourceLiteral "0.0"),
  ("CLKOUT1_PHASE", .sourceLiteral "0.0"),
  ("CLKOUT2_PHASE", .sourceLiteral "0.0"),
  ("CLKOUT3_PHASE", .sourceLiteral "-45.0"),
  ("CLKOUT4_PHASE", .sourceLiteral "90.0"),
  ("CLKOUT5_PHASE", .sourceLiteral "180.0"),
  ("CLKOUT6_PHASE", .sourceLiteral "270.0"),
  ("CLKOUT1_DIVIDE", .sourceLiteral "8"),
  ("CLKOUT2_DIVIDE", .sourceLiteral "4"),
  ("CLKOUT3_DIVIDE", .sourceLiteral "4"),
  ("CLKOUT4_DIVIDE", .sourceLiteral "8"),
  ("CLKOUT5_DIVIDE", .sourceLiteral "8"),
  ("CLKOUT6_DIVIDE", .sourceLiteral "8"),
  ("CLKOUT4_CASCADE", .sourceLiteral "\"FALSE\""),
  ("CLOCK_HOLD", .sourceLiteral "\"FALSE\""),
  ("DIVCLK_DIVIDE", .sourceLiteral "1"),
  ("REF_JITTER1", .sourceLiteral "0.0"),
  ("STARTUP_WAIT", .sourceLiteral "\"FALSE\"")]

def oneConnection (name : String) : List String := if name = "" then [] else [name]

def mmcmConnections (feedback lock : String) (outs : List String) :
    List (String × List String) :=
  [("CLKIN1", ["adc_clk_ibuf"]), ("CLKFBIN", [feedback]), ("CLKFBOUT", [feedback]),
   ("CLKFBOUTB", []), ("CLKOUT0", oneConnection (outs[0]?.getD "")),
   ("CLKOUT0B", []), ("CLKOUT1", oneConnection (outs[1]?.getD "")),
   ("CLKOUT1B", []), ("CLKOUT2", oneConnection (outs[2]?.getD "")),
   ("CLKOUT2B", []), ("CLKOUT3", oneConnection (outs[3]?.getD "")),
   ("CLKOUT3B", []), ("CLKOUT4", oneConnection (outs[4]?.getD "")),
   ("CLKOUT5", oneConnection (outs[5]?.getD "")),
   ("CLKOUT6", oneConnection (outs[6]?.getD "")),
   ("LOCKED", [lock]), ("PWRDWN", ["1'b0"]), ("RST", ["1'b0"])]

def dspOutputNets : List String :=
  ["dsp_clk_mmcm", "dsp_clk_mmcm_p90", "dsp_clk_mmcm_p180", "dsp_clk_mmcm_p270", "", "", ""]
def adcOutputNets : List String :=
  ["", "adc_clk_125_mmcm", "dac_clk_250_mmcm", "dac_clk_250_mmcm_p315",
   "adc_clk_mmcm_p90", "adc_clk_mmcm_p180", "adc_clk_mmcm_p270"]

def dspConnectionSpec : List (String × List String) := [
  ("CLKIN1", ["adc_clk_ibuf"]),
  ("CLKFBIN", ["dsp_clk_mmcm_fb"]),
  ("CLKFBOUT", ["dsp_clk_mmcm_fb"]),
  ("CLKFBOUTB", []),
  ("CLKOUT0", ["dsp_clk_mmcm"]),
  ("CLKOUT0B", []),
  ("CLKOUT1", ["dsp_clk_mmcm_p90"]),
  ("CLKOUT1B", []),
  ("CLKOUT2", ["dsp_clk_mmcm_p180"]),
  ("CLKOUT2B", []),
  ("CLKOUT3", ["dsp_clk_mmcm_p270"]),
  ("CLKOUT3B", []),
  ("CLKOUT4", []),
  ("CLKOUT5", []),
  ("CLKOUT6", []),
  ("LOCKED", ["dsp_mmcm_lock"]),
  ("PWRDWN", ["1'b0"]),
  ("RST", ["1'b0"])]

def adcConnectionSpec : List (String × List String) := [
  ("CLKIN1", ["adc_clk_ibuf"]),
  ("CLKFBIN", ["adc_clk_mmcm_fb"]),
  ("CLKFBOUT", ["adc_clk_mmcm_fb"]),
  ("CLKFBOUTB", []),
  ("CLKOUT0", []),
  ("CLKOUT0B", []),
  ("CLKOUT1", ["adc_clk_125_mmcm"]),
  ("CLKOUT1B", []),
  ("CLKOUT2", ["dac_clk_250_mmcm"]),
  ("CLKOUT2B", []),
  ("CLKOUT3", ["dac_clk_250_mmcm_p315"]),
  ("CLKOUT3B", []),
  ("CLKOUT4", ["adc_clk_mmcm_p90"]),
  ("CLKOUT5", ["adc_clk_mmcm_p180"]),
  ("CLKOUT6", ["adc_clk_mmcm_p270"]),
  ("LOCKED", ["adc_mmcm_lock"]),
  ("PWRDWN", ["1'b0"]),
  ("RST", ["1'b0"])]

def bufferInputs : List String :=
  ["dsp_clk_mmcm", "dsp_clk_mmcm_p90", "dsp_clk_mmcm_p180", "dsp_clk_mmcm_p270",
   "adc_clk_125_mmcm", "dac_clk_250_mmcm", "dac_clk_250_mmcm_p315",
   "adc_clk_mmcm_p90", "adc_clk_mmcm_p180", "adc_clk_mmcm_p270"]

def bufferOutputs : List String :=
  ["dsp_clk", "dsp_clk_p90", "dsp_clk_p180", "dsp_clk_p270", "adc_clk_125",
   "dac_clk_250", "dac_clk_250_p315", "adc_clk_p90", "adc_clk_p180", "adc_clk_p270"]

def ibuf : Primitive :=
  ⟨"IBUF", "adc_clk_ibuf_inst", none, [],
    [("I", ["adc_clk_in"]), ("O", ["adc_clk_ibuf"])]⟩

def dspMmcm (f : Clock.Factors) : Primitive :=
  ⟨"MMCM_BASE", "dsp_clk_mmcm_inst", none, dspParameters f,
    mmcmConnections "dsp_clk_mmcm_fb" "dsp_mmcm_lock" dspOutputNets⟩

def adcMmcm : Primitive :=
  ⟨"MMCM_BASE", "adc_clk_mmcm_inst", none, adcParameters,
    mmcmConnections "adc_clk_mmcm_fb" "adc_mmcm_lock" adcOutputNets⟩

def bufg : Primitive :=
  ⟨"BUFG", "bufg_sysclk", some (9, 0), [], [("I", bufferInputs), ("O", bufferOutputs)]⟩

def dspResetSync : Primitive :=
  ⟨"red_pitaya_reset_sync", "dsp_reset_sync", none, [],
    [("clk", ["dsp_clk"]), ("async_rst", ["clocks_unlocked"]), ("rst", ["dsp_rst"])]⟩

def adcResetSync : Primitive :=
  ⟨"red_pitaya_reset_sync", "adc_reset_sync", none, [],
    [("clk", ["adc_clk_125"]), ("async_rst", ["clocks_unlocked"]), ("rst", ["adc_rst"])]⟩

def primitives (f : Clock.Factors) : List Primitive :=
  [ibuf, dspMmcm f, adcMmcm, bufg, dspResetSync, adcResetSync]

/-- Full ordered descriptor contract. Empty connection lists mean explicit
unconnected ports, not omitted primitive ports. Vector lists use Verilog's
left-to-right concatenation order (array lanes 9 down to 0). -/
def PrimitiveSpec (f : Clock.Factors) (ps : List Primitive) : Prop :=
  ps = [
    ⟨"IBUF", "adc_clk_ibuf_inst", none, [],
      [("I", ["adc_clk_in"]), ("O", ["adc_clk_ibuf"])]⟩,
    ⟨"MMCM_BASE", "dsp_clk_mmcm_inst", none, dspParameterSpec f, dspConnectionSpec⟩,
    ⟨"MMCM_BASE", "adc_clk_mmcm_inst", none, adcParameterSpec, adcConnectionSpec⟩,
    ⟨"BUFG", "bufg_sysclk", some (9, 0), [],
      [("I", ["dsp_clk_mmcm", "dsp_clk_mmcm_p90", "dsp_clk_mmcm_p180", "dsp_clk_mmcm_p270",
         "adc_clk_125_mmcm", "dac_clk_250_mmcm", "dac_clk_250_mmcm_p315",
         "adc_clk_mmcm_p90", "adc_clk_mmcm_p180", "adc_clk_mmcm_p270"]),
       ("O", ["dsp_clk", "dsp_clk_p90", "dsp_clk_p180", "dsp_clk_p270", "adc_clk_125",
         "dac_clk_250", "dac_clk_250_p315", "adc_clk_p90", "adc_clk_p180", "adc_clk_p270"]) ]⟩,
    ⟨"red_pitaya_reset_sync", "dsp_reset_sync", none, [],
      [("clk", ["dsp_clk"]), ("async_rst", ["clocks_unlocked"]), ("rst", ["dsp_rst"])]⟩,
    ⟨"red_pitaya_reset_sync", "adc_reset_sync", none, [],
      [("clk", ["adc_clk_125"]), ("async_rst", ["clocks_unlocked"]), ("rst", ["adc_rst"])]⟩]

theorem parameter_resolution (f : Clock.Factors) :
    dspParameters f = dspParameterSpec f ∧ adcParameters = adcParameterSpec := by
  constructor <;> rfl

theorem primitive_contract (f : Clock.Factors) : PrimitiveSpec f (primitives f) := by
  rfl

theorem descriptor_completeness (f : Clock.Factors) :
    (primitives f).length = 6 ∧ (dspMmcm f).parameters.length = 30 ∧
    adcMmcm.parameters.length = 30 ∧ (dspMmcm f).connections.length = 18 ∧
    adcMmcm.connections.length = 18 ∧ bufferInputs.length = 10 ∧
    bufferOutputs.length = 10 ∧ modulePorts.length = 14 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def bufferRoutes : List (String × String) := bufferOutputs.zip bufferInputs

def bufferRouteSpec : List (String × String) :=
  [("dsp_clk", "dsp_clk_mmcm"), ("dsp_clk_p90", "dsp_clk_mmcm_p90"),
   ("dsp_clk_p180", "dsp_clk_mmcm_p180"), ("dsp_clk_p270", "dsp_clk_mmcm_p270"),
   ("adc_clk_125", "adc_clk_125_mmcm"), ("dac_clk_250", "dac_clk_250_mmcm"),
   ("dac_clk_250_p315", "dac_clk_250_mmcm_p315"), ("adc_clk_p90", "adc_clk_mmcm_p90"),
   ("adc_clk_p180", "adc_clk_mmcm_p180"), ("adc_clk_p270", "adc_clk_mmcm_p270")]

theorem buffer_route_contract : bufferRoutes = bufferRouteSpec ∧
    (bufferRoutes.map Prod.fst).Nodup ∧ (bufferRoutes.map Prod.snd).Nodup := by
  decide

inductive ClockOutput where
  | dsp | dsp90 | dsp180 | dsp270
  | adc | adc90 | adc180 | adc270
  | dac | dac315
  deriving DecidableEq

def outputName : ClockOutput → String
  | .dsp => "dsp_clk" | .dsp90 => "dsp_clk_p90"
  | .dsp180 => "dsp_clk_p180" | .dsp270 => "dsp_clk_p270"
  | .adc => "adc_clk_125" | .adc90 => "adc_clk_p90"
  | .adc180 => "adc_clk_p180" | .adc270 => "adc_clk_p270"
  | .dac => "dac_clk_250" | .dac315 => "dac_clk_250_p315"

def sourceNameSpec : ClockOutput → String
  | .dsp => "dsp_clk_mmcm" | .dsp90 => "dsp_clk_mmcm_p90"
  | .dsp180 => "dsp_clk_mmcm_p180" | .dsp270 => "dsp_clk_mmcm_p270"
  | .adc => "adc_clk_125_mmcm" | .adc90 => "adc_clk_mmcm_p90"
  | .adc180 => "adc_clk_mmcm_p180" | .adc270 => "adc_clk_mmcm_p270"
  | .dac => "dac_clk_250_mmcm" | .dac315 => "dac_clk_250_mmcm_p315"

def lookupRoute (name : String) : List (String × String) → Option String
  | [] => none
  | p :: rest => if p.1 = name then some p.2 else lookupRoute name rest

def observeBuffered {Value : Type u} (signals : String → Value) (out : ClockOutput) :
    Option Value := (lookupRoute (outputName out) bufferRoutes).map signals

theorem buffered_output_identity {Value : Type u} (signals : String → Value)
    (out : ClockOutput) :
    observeBuffered signals out = some (signals (sourceNameSpec out)) := by
  cases out <;> rfl

theorem all_clock_outputs_are_declared (out : ClockOutput) :
    (outputName out, "output") ∈ modulePorts := by
  cases out <;> decide

structure NominalConfig where
  multiply : Nat
  predivide : Nat
  outputDividers : List Nat
  outputPhases : List Int
  deriving DecidableEq

def dspConfig (f : Clock.Factors) : NominalConfig :=
  ⟨f.multiply, f.predivide, [f.divide, f.divide, f.divide, f.divide, 1, 1, 1], [0, 90, 180, 270, 0, 0, 0]⟩

def adcConfig : NominalConfig := ⟨8, 1, [1, 8, 4, 4, 8, 8, 8], [0, 0, 0, -45, 90, 180, 270]⟩

def numericValue : ParamValue → Option Rat
  | .resolvedNat n => some (n : Rat)
  | .sourceLiteral "0.0" => some 0
  | .sourceLiteral "8.0" => some 8
  | .sourceLiteral "0.5" => some (mkRat 1 2)
  | .sourceLiteral "90.0" => some 90
  | .sourceLiteral "180.0" => some 180
  | .sourceLiteral "270.0" => some 270
  | .sourceLiteral "-45.0" => some (-45)
  | .sourceLiteral "1" => some 1
  | .sourceLiteral "4" => some 4
  | .sourceLiteral "8" => some 8
  | .sourceLiteral "12" => some 12
  | .sourceLiteral _ => none

def lookupParameter (name : String) : List (String × ParamValue) → Option ParamValue
  | [] => none
  | p :: rest => if p.1 = name then some p.2 else lookupParameter name rest

def readNumeric (params : List (String × ParamValue)) (name : String) : Option Rat :=
  (lookupParameter name params).bind numericValue

def dividerNames : List String :=
  ["CLKOUT0_DIVIDE_F", "CLKOUT1_DIVIDE", "CLKOUT2_DIVIDE", "CLKOUT3_DIVIDE",
   "CLKOUT4_DIVIDE", "CLKOUT5_DIVIDE", "CLKOUT6_DIVIDE"]
def phaseNames : List String :=
  ["CLKOUT0_PHASE", "CLKOUT1_PHASE", "CLKOUT2_PHASE", "CLKOUT3_PHASE",
   "CLKOUT4_PHASE", "CLKOUT5_PHASE", "CLKOUT6_PHASE"]
def dutyNames : List String :=
  ["CLKOUT0_DUTY_CYCLE", "CLKOUT1_DUTY_CYCLE", "CLKOUT2_DUTY_CYCLE", "CLKOUT3_DUTY_CYCLE",
   "CLKOUT4_DUTY_CYCLE", "CLKOUT5_DUTY_CYCLE", "CLKOUT6_DUTY_CYCLE"]

def NumericConfigSpec (params : List (String × ParamValue)) (cfg : NominalConfig) : Prop :=
  readNumeric params "CLKFBOUT_MULT_F" = some (cfg.multiply : Rat) ∧
  readNumeric params "DIVCLK_DIVIDE" = some (cfg.predivide : Rat) ∧
  readNumeric params "CLKIN1_PERIOD" = some 8 ∧
  dividerNames.map (readNumeric params) = cfg.outputDividers.map (fun n : Nat => some (n : Rat)) ∧
  phaseNames.map (readNumeric params) = cfg.outputPhases.map (fun n : Int => some (n : Rat)) ∧
  dutyNames.map (readNumeric params) = List.replicate 7 (some (mkRat 1 2))

theorem numeric_configs_match_source (f : Clock.Factors) :
    NumericConfigSpec (dspParameters f) (dspConfig f) ∧
    NumericConfigSpec adcParameters adcConfig := by
  constructor <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def outputRoute : ClockOutput → Bool × Nat
  | .dsp => (true, 0) | .dsp90 => (true, 1)
  | .dsp180 => (true, 2) | .dsp270 => (true, 3)
  | .adc => (false, 1) | .adc90 => (false, 4)
  | .adc180 => (false, 5) | .adc270 => (false, 6)
  | .dac => (false, 2) | .dac315 => (false, 3)

def lookupConnection (name : String) : List (String × List String) → Option (List String)
  | [] => none
  | p :: rest => if p.1 = name then some p.2 else lookupConnection name rest

def mmcmOutputConnection (f : Clock.Factors) (out : ClockOutput) : Option (List String) :=
  let route := outputRoute out
  let primitive := if route.1 then dspMmcm f else adcMmcm
  lookupConnection ("CLKOUT" ++ toString route.2) primitive.connections

theorem mmcm_outputs_feed_buffers (f : Clock.Factors) (out : ClockOutput) :
    mmcmOutputConnection f out = some [sourceNameSpec out] := by
  cases out <;> rfl

def nominalFrequency (f : Clock.Factors) (out : ClockOutput) : Rat :=
  let route := outputRoute out
  let cfg := if route.1 then dspConfig f else adcConfig
  mkRat (125 * cfg.multiply) ((cfg.outputDividers[route.2]?.getD 0) * cfg.predivide)

def nominalPhase (f : Clock.Factors) (out : ClockOutput) : Int :=
  let route := outputRoute out
  let cfg := if route.1 then dspConfig f else adcConfig
  cfg.outputPhases[route.2]?.getD 0

/-- Nominal ratios and literal configured phases, not measured clocks. -/
def NominalSpec (f : Clock.Factors) : ClockOutput → Rat × Int
  | .dsp => (Clock.frequency f, 0)
  | .dsp90 => (Clock.quadratureFrequency f, 90)
  | .dsp180 => (Clock.quadratureFrequency f, 180)
  | .dsp270 => (Clock.quadratureFrequency f, 270)
  | .adc => (125, 0) | .adc90 => (125, 90)
  | .adc180 => (125, 180) | .adc270 => (125, 270)
  | .dac => (250, 0) | .dac315 => (250, -45)

theorem nominal_contract (f : Clock.Factors) (out : ClockOutput) :
    nominalFrequency f out = (NominalSpec f out).1 ∧
    nominalPhase f out = (NominalSpec f out).2 := by
  cases out <;> constructor <;>
    (first | rfl | (simp [nominalFrequency, NominalSpec, outputRoute, adcConfig]; decide +kernel))

theorem selected_factors_positive (target : Rat) :
    0 < (Clock.factors target).multiply ∧
    0 < (Clock.factors target).divide ∧
    0 < (Clock.factors target).predivide := by
  rcases Clock.selected_legal_or_default target with h | h
  · have hr := Clock.legal_ranges (Clock.factors target) h
    omega
  · simp [h, Clock.defaultFactors]

theorem fixed_adc_dac_outputs (f : Clock.Factors) :
    nominalFrequency f .adc = 125 ∧ nominalFrequency f .adc90 = 125 ∧
    nominalFrequency f .adc180 = 125 ∧ nominalFrequency f .adc270 = 125 ∧
    nominalFrequency f .dac = 250 ∧ nominalFrequency f .dac315 = 250 ∧
    nominalPhase f .dac315 = -45 ∧ (-45 : Int) % 360 = 315 := by
  -- The ADC-side outputs never consult `f`; reduce to the closed default instance.
  have h1 : nominalFrequency f .adc = nominalFrequency Clock.defaultFactors .adc := rfl
  have h2 : nominalFrequency f .adc90 = nominalFrequency Clock.defaultFactors .adc90 := rfl
  have h3 : nominalFrequency f .adc180 = nominalFrequency Clock.defaultFactors .adc180 := rfl
  have h4 : nominalFrequency f .adc270 = nominalFrequency Clock.defaultFactors .adc270 := rfl
  have h5 : nominalFrequency f .dac = nominalFrequency Clock.defaultFactors .dac := rfl
  have h6 : nominalFrequency f .dac315 = nominalFrequency Clock.defaultFactors .dac315 := rfl
  have h7 : nominalPhase f .dac315 = nominalPhase Clock.defaultFactors .dac315 := rfl
  rw [h1, h2, h3, h4, h5, h6, h7]
  decide +kernel

theorem reset_outputs_have_driver (f : Clock.Factors) :
    dspResetSync ∈ primitives f ∧ adcResetSync ∈ primitives f ∧
    ("rst", ["dsp_rst"]) ∈ dspResetSync.connections ∧
    ("rst", ["adc_rst"]) ∈ adcResetSync.connections ∧
    ("dac_rst", "adc_rst") ∈ resetAssignments := by
  simp [primitives, dspResetSync, adcResetSync, resetAssignments]

theorem dsp_phases_share_frequency (f : Clock.Factors) :
    nominalFrequency f .dsp90 = nominalFrequency f .dsp ∧
    nominalFrequency f .dsp180 = nominalFrequency f .dsp ∧
    nominalFrequency f .dsp270 = nominalFrequency f .dsp := by
  exact ⟨rfl, rfl, rfl⟩

theorem dsp_phase_dividers_follow_configuration (f : Clock.Factors) :
    readNumeric (dspParameters f) "CLKOUT0_DIVIDE_F" = some (f.divide : Rat) ∧
    readNumeric (dspParameters f) "CLKOUT1_DIVIDE" = some (f.divide : Rat) ∧
    readNumeric (dspParameters f) "CLKOUT2_DIVIDE" = some (f.divide : Rat) ∧
    readNumeric (dspParameters f) "CLKOUT3_DIVIDE" = some (f.divide : Rat) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end CasperLean.XpsRedPitaya.Infrastructure
