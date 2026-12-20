import CasperLean.Candidates

namespace Casper.Blocks.Rfdc.PublicClient

-- Total coverage requires neither generation success nor unique names/ports.
example (request : Request) : MaskContract request (runMask request) :=
  mask_contract request

example {α : Type} (request : Request) (input : Nat → Nat → α)
    (controls : Nat → Nat → List Bool) :
    MaskContract request (runMask request) ∧
      ∀ plan, runMask request = .generated plan → ∀ clock,
        PlanSimulationContract input clock plan (simulatePlan input controls clock plan) :=
  mask_simulation_contract request input controls

example (count : Nat) (part : Part) (result : Except Fault Platform) :
    resolveArchitecture count part = result ↔ ArchitectureContract count part result :=
  architecture_resolution count part result

-- Actual plan semantics can be instantiated with concrete finite-word histories.
example (plan : Plan) (input : Nat → Nat → BitVec 128)
    (controls : Nat → Nat → List Bool) (clock : Nat) :
    PlanSimulationContract input clock plan (simulatePlan input controls clock plan) :=
  plan_simulation_contract input controls clock plan

example (plan : Plan) (input : Nat → Nat → TypedWord)
    (compatible : InputCompatible plan input) (port : NumberedPort)
    (member : port ∈ plan.adc) (clock : Nat) :
    let observed := evalData input clock (dataPath port.stream.direction port.number)
    Int.ofNat observed.value.width = port.stream.width ∧
      0 < observed.value.width ∧
      observed.value.bits.toNat = (input port.number clock).bits.toNat :=
  typed_plan_word_contract plan input compatible port member clock

example (samples : Nat) (positive : 0 < samples) :
    ∃ input : Nat → Nat → TypedWord,
      InputCompatible (oneAdcExpected (Int.ofNat samples)) input :=
  compatible_productive_witness samples positive

-- Productive requests and typed compatibility have concrete witnesses.
example : runResolved platform28 (oneAdc 8) = .generated (oneAdcExpected 8) :=
  productive_adc_dual 8

example : runResolved platform48 (oneDac 8) = .generated (oneDacExpected 8) :=
  productive_dac_dual 8

example : WellFormedPlan (oneAdcExpected 8) :=
  productive_adc_is_well_formed 8

example : runResolved platform49 suppressedQuad = .generated ⟨[], [], []⟩ :=
  successful_empty_configuration

example : runResolved platform49 { oneAdc 8 with adcMts := fun t => t == 0, realtime := true } =
    .generated ⟨[⟨1, ⟨.adc, 0, 0, 0, 128⟩⟩], [⟨0, 2, 7, 4⟩], []⟩ :=
  gen3_mts_witness

-- Repaired numbering puts RTS after both ADC and DAC data ports.
example : runResolved platform28 mixedRealtime =
    .generated ⟨[⟨1, ⟨.adc, 0, 0, 0, 128⟩⟩], [⟨0, 3, 4, 2⟩],
      [⟨2, ⟨.dac, 0, 0, 0, 128⟩⟩]⟩ :=
  mixed_realtime_request_witness

example : WellFormedPlan
    ⟨[⟨1, ⟨.adc, 0, 0, 0, 128⟩⟩], [⟨0, 3, 4, 2⟩],
      [⟨2, ⟨.dac, 0, 0, 0, 128⟩⟩]⟩ :=
  mixed_realtime_is_well_formed

-- Distinct request occurrences can still share a physical source name.
example : ¬ ([⟨Direction.adc, 0, 0, 0, 128⟩, ⟨Direction.adc, 0, 0, 1, 128⟩,
    ⟨Direction.adc, 0, 1, 1, 128⟩].map streamName).Nodup :=
  alias_dual_names_are_not_unique

example : runResolved platform28 (oneAdc (-1)) = .generated (oneAdcExpected (-1)) :=
  negative_width_is_requested

example (width : Int) (nonpositive : width ≤ 0) :
    ¬ ∃ w : Nat, 0 < w ∧ Int.ofNat w = width :=
  invalid_width_has_no_typed_domain width nonpositive

example : runResolved platform28 unchangedBadMts = .failed .adcMtsBase :=
  unchanged_rejects_invalid_mts_witness

example : runResolved platform28 { unchangedBadMts with force := true } =
    .failed .adcMtsBase :=
  force_and_mts_priority_witness

-- The repaired frontend covers every resolved request, including failures.
example (request : FixedRequest) : FixedMaskContract request (runFixedMask request) :=
  fixed_mask_contract request

example {α : Type} (request : FixedRequest) (input : Nat → Nat → α)
    (controls : Nat → Nat → List Bool) :
    FixedMaskContract request (runFixedMask request) ∧
      ∀ plan, runFixedMask request = .generated plan → ∀ clock,
        PlanSimulationContract input clock plan (simulatePlan input controls clock plan) :=
  fixed_mask_simulation_contract request input controls

-- Generated graph structure uses the platform actually resolved by the mask.
example (path : String) (request : FixedRequest) :
    FixedMaskContract request (runFixedMask request) ∧
      ∀ plan, runFixedMask request = .generated plan →
        ∃ p, ArchitectureContract request.core.sysgenCount request.core.part (.ok p) ∧
          PlanContract p request.core.config plan ∧
          CompleteGraphContract (cleanGatewayStem path) p request.core.config plan
            (generatedGraph (cleanGatewayStem path) p request.core.config plan) :=
  complete_mask_graph_contract path request

-- Existing bus_create and bus_expand helpers make independent cache decisions.
example (parentForce : Bool) (createCache expandCache : HelperCache)
    (createFresh expandFresh : GeneratedGraph) :
    RtsHelperCacheContract createCache expandCache createFresh expandFresh
      (realizeRtsHelpers parentForce createCache expandCache createFresh expandFresh) :=
  rts_helper_cache_contract parentForce createCache expandCache createFresh expandFresh

example (createCache expandCache : HelperCache) (createFresh expandFresh : GeneratedGraph) :
    realizeRtsHelpers true createCache expandCache createFresh expandFresh =
      realizeRtsHelpers false createCache expandCache createFresh expandFresh :=
  rts_parent_force_does_not_force_helpers createCache expandCache createFresh expandFresh

example : comparedStateKeys = savedStateKeys :=
  compared_and_saved_keys_equal

example (hashHit : Bool) (savedCount : Nat) (saved : String → Option StateValue)
    (arguments : List (String × StateValue)) :
    sameDrawingState hashHit savedCount saved arguments = true ↔
      hashHit = true ∧ savedCount = arguments.length ∧
        ∀ argument ∈ arguments, saved argument.1 = some argument.2 :=
  exact_cache_contract hashHit savedCount saved arguments

example {α : Type} (previous current : α) (safe : Bool)
    (drawing : Except Fault Plan) :
    CacheLifecycleContract previous current safe drawing
      (drawingTransaction previous current safe drawing) :=
  cache_lifecycle_contract previous current safe drawing

-- DAC clock metadata comes from its own tile, after any ADC prefix.
example (adcs dacs : List TileClockMetadata) (tile : Nat) :
    dacTileMetadata adcs dacs tile = dacs[tile]? :=
  dac_tile_metadata_uses_dac adcs dacs tile

example (tile : Nat) (metadata : TileClockMetadata) :
    DacClockContract tile metadata (dacClockPorts tile metadata) :=
  dac_clock_ports_contract tile metadata

example (path suffix : String) :
    jasperGatewayName path suffix = matlabGatewayName path suffix ∧
      CleanStem path.toList (cleanNameChars path.toList) :=
  gateway_name_agreement path suffix

example : jasperGatewayName "top__level/rf___dc" "m00_axis_tdata" =
    "top_level_rf_dc_m00_axis_tdata" :=
  repeated_underscores_gateway_witness

-- Integral phase validation and dual physical-slice propagation are explicit.
example (enabled fine : Bool) (phase : PhaseInput) :
    PhaseContract enabled fine phase (configurePhase enabled fine phase) :=
  nco_phase_validation_contract enabled fine phase

example (direction : Direction) (tile slice : Nat) (degrees : Int)
    (lo : -180 ≤ degrees) (hi : degrees ≤ 180) :
    ncoPhaseParameters direction .dual tile slice true true (.whole degrees) =
      .ok [phaseParameter direction tile (2 * slice) degrees,
        phaseParameter direction tile (2 * slice + 1) degrees] :=
  nco_phase_ip_contract direction .dual tile slice degrees lo hi

example (direction : Direction) (arch : Architecture) (tile slice : Nat) :
    ncoPhaseParameters direction arch tile slice true true .invalid = .error .invalid :=
  nco_phase_invalid_rejected direction arch tile slice

example (mode : MixerMode) (analog : DataMode) (rates : RoundedDacRates)
    (requested : Option Nat) (width : Nat)
    (selected : (dacMenu mode analog rates requested).selected = some width) :
    0 < width ∧ width ≤ 16 ∧ width % dacComponents mode analog = 0 ∧
      ∃ rate, rates width = some rate ∧ 0 < rate ∧ rate ≤ 512000 ∧
        (dacMenu mode analog rates requested).labelKHz = some rate ∧
        (dacMenu mode analog rates requested).enabled = true :=
  dac_menu_label_contract mode analog rates requested width selected

example (mode : MixerMode) (analog : DataMode) (rates : RoundedDacRates)
    (requested : Option Nat) (empty : legalDacWidths mode analog rates = []) :
    (dacMenu mode analog rates requested).selected = none ∧
      (dacMenu mode analog rates requested).labelKHz = none ∧
      (dacMenu mode analog rates requested).enabled = false :=
  dac_menu_empty_disables mode analog rates requested empty

-- The separate tile230 dual-DAC1 callback defect remains deferred at this pin.
example : dacAnalogCallbackClockTile .dual 230 1 = 229 :=
  deferred_tile230_dac1_callback

-- Non-master MTS without master Tile 224 / Tile 228 is rejected, and master invariant holds.
example : runResolved platform28 nonMasterAdcWithoutMaster = .failed .adcMtsBase :=
  nonmaster_adc_mts_without_master_rejected

example : runResolved platform28 nonMasterDacWithoutMaster = .failed .dacMtsBase :=
  nonmaster_dac_mts_without_master_rejected

example (p : Platform) (c : Config) (plan : Plan) (h : runResolved p c = .generated plan)
    (t : Nat) (ht : t < 4) (hen : c.tileEnabled t = true) (hmts : c.adcMts t = true) :
    c.tileEnabled 0 = true ∧ c.adcMts 0 = true :=
  (resolved_mts_master_invariant p c (Or.inl ⟨plan, h⟩)).1 t ht hen hmts

end Casper.Blocks.Rfdc.PublicClient
