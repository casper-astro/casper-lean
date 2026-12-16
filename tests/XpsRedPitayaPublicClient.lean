import CasperLean.Candidates
import CasperLean.Blocks.XpsRedPitayaContract
import CasperLean.Blocks.XpsRedPitayaInfrastructure

namespace XpsRedPitayaPublicClient
open CasperLean.XpsRedPitaya

example (c : Config) (library : Bool) (hubs : List String)
    (ctx : CompilerContext) (selector : String) (callback : CallbackState) (cycles : Nat) :
    ConfigurationCases c ∧ PlanSpec c (resolvedFactors c.clockRate) (runPlan c) ∧
    InitSpec library hubs c.hardware (initializeMask library hubs c.hardware) ∧
    CompilerSpec ctx c (compilePlan ctx c) ∧
    CallbackSpec selector callback (clockCallback selector callback) ∧
    EmptyTraceSpec cycles (simulateEmpty cycles) ∧
    firstMissing familyAvailable (clockRequirements c.clockSource) = none :=
  complete_contract c library hubs ctx selector callback cycles

example (c : Config) (f : Clock.Factors) :
    Structural.generatedNodes c f = Structural.declaredNodesSpec ∧
    Structural.generatedWires c f = Structural.requiredWiresSpec c.clockSource :=
  Structural.generated_topology_is_source_complete c f

example (c : Config) (f : Clock.Factors) :
    Structural.AllEndpointsPresent (Structural.generatedNodes c f) (Structural.generatedWires c f) :=
  Structural.generated_wire_endpoints_exist c f

example (c : Config) (f : Clock.Factors) :
    Structural.AllOutputsDriven c (Structural.generatedNodes c f) (Structural.generatedWires c f) :=
  Structural.generated_public_outputs_have_drivers c f

example (c : Config) (f : Clock.Factors) :
    Structural.StructuralSpec c (Structural.generatedNodes c f) (Structural.generatedWires c f) :=
  Structural.structural_netlist_complete c f

example (c : Config) (f : Clock.Factors) (port : String)
    (h : port ∈ Structural.requiredInoutNodes) :
    Structural.InoutConnected (Structural.generatedNodes c f) (Structural.generatedWires c f) port :=
  Structural.generated_inout_endpoints_connected c f port h

example (old : Digital.InfrastructureState) (i : Digital.InfrastructureInput)
    (h : i.locks.adcLock = false ∨ i.locks.dspLock = false) :
    (Digital.infrastructureOutputs old i).adcReset = true ∧
    (Digital.infrastructureOutputs old i).dacReset = true ∧
    (Digital.infrastructureOutputs old i).dspReset = some true :=
  Digital.loss_of_either_lock_asserts_reset old i h

example (old : Digital.ResetState) :
    Digital.resetStep (Digital.resetStep old false true) false true = ⟨false, false⟩ :=
  Digital.reset_releases_after_two_edges old

example (f : Clock.Factors) : Clock.quadratureFrequency f = Clock.frequency f :=
  Clock.quadrature_frequency_eq f

example (f : Clock.Factors) :
    Infrastructure.PrimitiveSpec f (Infrastructure.primitives f) :=
  Infrastructure.primitive_contract f

example (major minor : Nat) (hmajor : major < 65536) (hminor : minor < 65536) :
    revisionResetValue major minor = major * 65536 + minor ∧
    revisionResetValue major minor < 4294967296 ∧
    revisionResetValue major minor / 65536 = major ∧
    revisionResetValue major minor % 65536 = minor :=
  system_revision_numeric_contract major minor hmajor hminor

example (ctx : CompilerContext) (c : Config) (hub platform : String)
    (actions : List CompileAction) (h : compilePlan ctx c = .exported hub platform actions) :
    ValidTimingValue c.samplePeriod ∧ .samplePeriod hub ctx.system c.samplePeriod ∈ actions :=
  successful_sample_period_preserved ctx c hub platform actions h

example (rate : Rat) (h : 0 < rate) (raw : Scalar) (rest : List (String × Scalar)) :
    vmcPeriod (maskTimingValue (("clk_rate", .finite rate) :: rest) "clk_rate" raw) true =
      .ok (.finite (1000 / rate)) :=
  clock_expression_uses_evaluated_value rate h raw rest

example : maskInitializationName = initializationFunctionName ∧
    initializationFunctionName = initializationFileStem ∧ initializationFileStem = "xps_vmc_conf_mask" :=
  initialization_name_contract

example (ctx : TclContext) (name : String) (created : Bool)
    (h : chooseTclDesign ctx = .ok (name, created)) :
    name = tclDesignName ctx ∧ created = tclCreatesDesign ctx ∧
    tclResolvedFileCount ctx = 1 ∧ ctx.targetDesignEmpty = true :=
  selected_tcl_design_matches_target ctx name created h

example (source : ClockSource) (name : String) (h : name ∈ clockRequirements source) :
    name ∈ blockProvides := block_provides_all_clock_phases source name h

example : sourceClosureDiagnostic = some "jasper_library/hdl_sources/red_pitaya" :=
  missing_source_diagnostic

example (c : Config) (tool : SynthTool) :
    (platformSettings {c with synthesisTool := tool}).backend = "vivado" :=
  synthesis_label_not_backend c tool

example (hw : Hardware) (name : String) (indices : Option (List Int)) :
    ResolvePinsSpec hw name indices (resolvePins hw name indices) :=
  resolve_pins_contract hw name indices

end XpsRedPitayaPublicClient
