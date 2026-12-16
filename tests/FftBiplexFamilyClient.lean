import CasperLean.Candidates

namespace FftBiplexPublicClient

open Casper.Blocks.FftBiplexFamily

example (c : Config) (environment : Environment c) (input : Nat → Input) (T : Nat) :
    FamilyContract c environment input (execute c environment input T) T :=
  family_contract c environment input T

example (c : Config) (environment : Environment c) (input : Nat → Input)
    (T t : Nat) (ht : t ≤ T) :
    observe (execute c environment input T) (2 * busCount c.source + 1) t =
      coreOverflow (Casper.Blocks.BiplexCoreFamily.execute c.core environment
        (coreInput c.source input)) t := overflow_direct c environment input T t ht

example : dataName manyPorts 1 10 false ≠ dataName manyPorts 11 0 false := distinct_source_names.1

example (c : Config) (env : Environment c) (input : Nat → Input) (root T : Nat)
    (h : RootService c.source input root T) :
    let trace := Casper.Blocks.BiplexCoreFamily.execute c.core env (coreInput c.source input)
    let marker := coreMarker c env root
    (∀ t, marker ≤ t → t ≤ T → coreSync trace t = Casper.Blocks.syncImpulse marker t) ∧
    Casper.BiplexCplxUnscrambler.Service (unscramblerParameters c.source) (coreEnable trace) marker T :=
  root_service c env input root T h

example (storage : Bool) :
    observe (execute (fixedFrameConfig storage) usefulEnvironment usefulInput (if storage then 26 else 24))
      1 (if storage then 26 else 24) = some ⟨{ w := 10 }, 128⟩ ∧
    0 < fixedFirstBits % 1024 := by
  simpa only [(fixed_frame_clock storage).2] using
    fixed_public_frame_nonzero storage _ (Nat.le_refl _)

example (storage : Bool) :
    observe (execute (alignedConfig storage) alignedEnvironment alignedInput (if storage then 43 else 41))
      1 (if storage then 43 else 41) = some ⟨{ w := 14 }, 5120⟩ := by
  simpa only [(aligned_frame_clock storage).2] using
    aligned_public_frame_nonzero storage _ (Nat.le_refl _)

example (ctx : InitContext) (p : Parameters) : InitializerCase ctx p (runInitializer ctx p) :=
  initializer_configurations_exhaustive ctx p

example (p : Parameters) : (effectiveParameters {} p).fftSize = 2 := (omitted_probe_defaults p).1

example (c : Config) (built : resolve customGrowthParameters = .ready c) :
    ¬ WidthCompatible c := (custom_growth_width_mismatch c built).2.2

example (c : Config) (built : resolve customGrowthParameters = .ready c)
    (env : Environment c) (input : Nat → Input) (T t : Nat) (ht : t ≤ T) :
    observe (execute c env input T) 1 t = none ∧ observe (execute c env input T) 2 t = none :=
  custom_growth_ports_absent c built env input T t ht

example := @fixed_public_frames
example := @aligned_public_frames
example := @serviced_public_frame
example := @serviced_public_event
example := @distinct_port_event_identity
example := @complete_fixed
example := @complete_nodes
example := @complete_data
example := @stage_ram_exact
example := @selector_cache
example := @invalid_multiplier_rejected
example := @exact_public_offsets
example := @packing_tagged_bus_create_bridge
example := @public_lane_presence
example := @inherited_splitter_outcomes
example := @ready_splitter_model
example := @splitter_sink_contract

end FftBiplexPublicClient
