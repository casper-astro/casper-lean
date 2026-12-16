import CasperLean.Candidates
import CasperLean.Blocks.XpsSnapContract

/-!
The public client uses the repository aggregate and the SNAP contract.
The family capture builds an isolated inventory, so compiling the public
client against the aggregate is a separate acceptance check.
-/

namespace Casper.Blocks.XpsSnap.PublicClient

open Casper.Blocks.XpsSnap

example (c : Config Float) (external : List String) :
    RunSpec c external (runFamily c external) := complete_contract c external

example (c : Config Float) (legal : LegalConfig c) :
    runFamily c (requiredClockSpec c.clockSource) = .ok (buildPlan c) :=
  productive_configurations c legal

example (c : Config Float) (ctx : CompilerContext) :
    CompilerSpec c ctx (compilePlan c ctx) := compiler_contract c ctx

example (available : List String) (source : ClockSource) (microblaze : Bool) :
    checkDrcObjects available (clockConsumerObjects source microblaze) = none ↔
      (∀ name ∈ requiredClockSpec source, name ∈ available) ∧
      "sys_clk" ∈ available ∧ (microblaze = false → "wb_clk" ∈ available) :=
  peripheral_drc_clock_contract available source microblaze

example (str2double : String → Float) (workspace : List (String × TimingValue))
    (name : String) (raw : TimingValue) (value : Float)
    (found : lookupMaskValue workspace name = some (.numeric value))
    (valid : PositiveFinite value) :
    platformTimingValue str2double workspace name raw = .ok value :=
  mask_workspace_value_overrides_raw str2double workspace name raw value found valid

example (str2double : String → Float) (workspace : List (String × TimingValue))
    (name : String) (raw : TimingValue) (value : Float)
    (success : platformTimingValue str2double workspace name raw = .ok value) :
    PositiveFinite value :=
  platform_timing_success_is_positive_finite str2double workspace name raw value success

example (c : Config Float) (timing : TimingParameters)
    (resolved : resolveTiming c = .ok timing) (hub system : String) :
    (vmcHardwareSettings timing hub system)[5]? =
      some (.setHub hub system "SimulinkSystemPeriod" (.formatted17 c.samplePeriod)) :=
  sample_period_preserved c timing resolved hub system

example (c : Config Float) (timing : TimingParameters)
    (resolved : resolveTiming c = .ok timing) (hub system : String) :
    (vmcHardwareSettings timing hub system)[4]? =
      some (.setHub hub system "FPGAClockPeriod"
        (.formatted17 (1000 / expectedClockRate c.clockSource c.clockRate))) :=
  clock_period_uses_resolved_value c timing resolved hub system

example (c : Config Float) (legal : LegalConfig c) (source : c.clockSource = .sys) :
    resolveTiming c = .ok (expectedTiming c) ∧
    (buildPlan c).finalPlatformClockRate = 100 ∧
    (expectedTiming c).clockRate = 100 ∧ (expectedTiming c).clockPeriod = 10 ∧
    (1000 / infrastructureClocks.inputPeriodNs) * infrastructureClocks.multiplier /
      infrastructureClocks.inputDivider / infrastructureClocks.systemDivider = 100 :=
  accepted_system_clock_agrees_with_mmcm c legal source

example (name : String) (caller : name ∈ maskCallbackSymbols)
    (inLibrary : Bool) (hubs : List String) :
    name = maskInitializerSymbol ∧ maskInitializerSymbol = maskInitializerFileStem ∧
    dispatchMaskInitializer name inLibrary hubs = some (initializeMask inLibrary hubs) ∧
    InitSpec inLibrary hubs (initializeMask inLibrary hubs) :=
  mask_initializer_entrypoints_resolve name caller inLibrary hubs

example (microblaze : Bool) :
    (buildSnapPlan microblaze).secondaryImageByteOffset = 0x00800000 ∧
    (buildSnapPlan microblaze).userMemAddress * 256 =
      (buildSnapPlan microblaze).secondaryImageByteOffset ∧
    (buildSnapPlan microblaze).secondaryImageByteOffset ≠ (buildSnapPlan microblaze).userMemAddress ∧
    (buildSnapPlan microblaze).promgenOutputs = ["mcs", "prm"] ∧
    (buildSnapPlan microblaze).promgen[1]? = some
      "write_cfgmem  -format mcs -size 32 -interface SPIx4 -loadbit \"up 0x00800000 ./myproj.runs/impl_1/top.bit \" -checksum -file \"./myproj.runs/impl_1/top_0x800000.mcs\" -force" :=
  flash_byte_address_contract microblaze

example (source : ClockSource) (microblaze : Bool) :
    generatedNodes source microblaze = requiredNodes source microblaze :=
  generated_nodes_exact source microblaze

example (c : Config Float) :
    (buildPlan c).graph.nodes = requiredNodes c.clockSource c.useMicroblaze :=
  plan_nodes_exact c

example (c : Config Float) (spi : c.useMicroblaze = false) :
    (⟨"xadc_inst", [], .cell⟩ : GraphNode) ∈ (buildPlan c).graph.nodes :=
  plan_spi_has_xadc c spi

example (c : Config Float) :
    GraphStructuralSpec c.clockSource c.useMicroblaze (buildPlan c).graph :=
  plan_graph_contract c

example (c : Config Float) (external : List String) (plan : FamilyPlan Float)
    (success : runFamily c external = .ok plan) :
    GraphStructuralSpec c.clockSource c.useMicroblaze plan.graph :=
  successful_run_graph_contract c external plan success

example (c : Config Float) (wire : GraphWire) (emitted : wire ∈ (buildPlan c).graph.wires) :
    (∃ node ∈ (buildPlan c).graph.nodes,
      node.name = wire.source.node ∧ wire.source.port ∈ node.ports) ∧
    (∃ node ∈ (buildPlan c).graph.nodes,
      node.name = wire.target.node ∧ wire.target.port ∈ node.ports) :=
  plan_wire_endpoints_exist c wire emitted

example (c : Config Float) (output : GraphEndpoint)
    (listed : output ∈ requiredBackendOutputs c.useMicroblaze) :
    ∃ route ∈ requiredDriverRoutes c.clockSource c.useMicroblaze,
      route.output = output ∧ route.driver ∈ concreteDriverEndpoints c.clockSource c.useMicroblaze ∧
      route.driver ≠ output ∧ route.path ≠ [] ∧
      graphPathJoins route.path = true ∧ graphPathEnd route.path = some output ∧
      (∃ first rest, route.path = first :: rest ∧ first.source = route.driver) ∧
      ∀ wire ∈ route.path, wire ∈ (buildPlan c).graph.wires :=
  plan_outputs_have_concrete_paths c output listed

example (ctx : CompilerContext) :
    compilePlan { defaultConfig with synthesisTool := .synplifyPro } ctx =
      compilePlan defaultConfig ctx ∧ backendTarget = "vivado" ∧
      synthesisToolName defaultConfig.synthesisTool = "XST" :=
  synthesis_label_counterexample ctx

example (initial : Reset.State) (locks : Nat → Bool) (h : Reset.Valid initial) :
    Reset.TraceContract initial locks (Reset.stateAt initial locks)
      (Reset.edgeOutput initial locks) := Reset.trace_contract initial locks h

example : Reset.observe (Reset.stateAt Reset.cleared Reset.alwaysLocked 65536) true = true :=
  Reset.reset_still_high_at_65536

end Casper.Blocks.XpsSnap.PublicClient
