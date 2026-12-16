import CasperLean.Candidates

namespace Casper.AutoTap.Client

example (c : Config) (h : Legal c) (w : Nat) (initial : Startup c w)
    (input : Nat → Input c w) : FamilyContract c w initial input :=
  family_contract c h w initial input

example (c : Config) (h : Legal c) {w : Nat} (initial : Startup c w)
    (input : Nat → Input c w) (t : Nat) :
    execute c initial input t = specification c initial input t :=
  public_output_contract c h initial input t

example (c : Config) (h : Legal c) {w : Nat} (initial : Startup c w)
    (input : Nat → Input c w) (t : Nat) :
    wiredExecute c initial input t = specification c initial input t :=
  wired_public_contract c h initial input t

example (c : Config) {w : Nat} (initial : Startup c w)
    (input : Nat → Input c w) (t : Nat) :
    observe c (run c initial input t) (input t) t = execute c initial input t :=
  execution_observes_state c initial input t

example (c : Config) (h : Legal c) {w : Nat} (initial : Startup c w)
    (input : Nat → Input c w) (n : Nat) :
    (execute c initial input (n + loopDelay c)).aEndOut = (input n).aLoop :=
  loop_delivery c h initial input n

example (c : Config) (h : Legal c) {α : Type} (input : Nat → α) (n t : Nat) :
    taggedLoop c input t = some (n, input n) ↔ t = n + loopDelay c :=
  loop_event_identity c h input n t

example {slots : Nat} (positive : 0 < slots) (initial : Nat) (input : Nat → Nat)
    (t k : Nat) (within : k < slots) :
    Delay.ringMemory slots initial input t ((t + k) % slots) =
      if t + k < slots then initial else input (t + k - slots) :=
  Delay.ringMemory_cycle positive initial input t k within

example (c : Config) (h : Legal c) (bram : c.useBram = true) (t : Nat) :
    (BitVec.ofNat (ramAddressWidth c) (Delay.pointer (ringSlots c) t)).toNat =
      Delay.pointer (ringSlots c) t :=
  ram_address_roundtrip c h bram t

example (c : Config) {w : Nat} (initial : Startup c w)
    (input : Nat → Input c w) (t : Nat) (positive : 0 < syncDelay c) :
    (execute c initial input t).syncOut = true ↔
      ∃ k, k < t ∧ (input k).syncIn = true ∧ t = k + syncDelay c ∧
        ∀ j, k < j → j < t → (input j).syncIn = false :=
  sync_event_contract c initial input t positive

example (delay : Nat) (positive : 0 < delay) (input : Nat → Bool) (t : Nat)
    (old : Sync.run delay input t = 1) (pulse : input t = true) :
    Sync.execute delay input t = true ∧ Sync.run delay input (t + 1) = delay :=
  Sync.simultaneous_emit_reload delay positive input t old pulse

example (delay : Nat) (long : 1 < delay) (t : Nat) :
    Sync.execute delay (fun _ => true) t = false :=
  Sync.repeated_pulses_starve delay long t

example {w : Nat} (initial : Startup zeroSyncConfig w)
    (input : Nat → Input zeroSyncConfig w) (t : Nat) :
    (execute zeroSyncConfig initial input t).syncOut = (input t).syncIn :=
  zero_sync_bypass initial input t

example (c : Config) (h : Legal c) {w : Nat} (initial : Startup c w)
    (input : Nat → Input c w) (start : Nat) (pulse : (input start).syncIn = true)
    (quiet : ∀ k, (input (start + 1 + k)).syncIn = false) (frame : Nat) :
    (execute c initial input
      (start + DualPolCmac.latency (childConfig c) + c.accLen * (frame + 1) + 3)).validOut = true ∧
    ∀ lane, decodeOutput c (execute c initial input
      (start + DualPolCmac.latency (childConfig c) + c.accLen * (frame + 1) + 3)) lane =
      inputWindow c input lane (start + 1 + c.accLen * frame) c.accLen :=
  after_sync_decoded_contract c h initial input start pulse quiet frame

example (c : Config) (h : Legal c) {w : Nat} (initial : Startup c w)
    (input : Nat → Input c w) (deadline : Nat) :
    ∃ t, deadline < t ∧ t ≤ deadline + c.accLen ∧
      DualPolCmac.resetStream (childConfig c) (childTrace c input) t = true ∧
      (execute c initial input (t + 2)).validOut = true :=
  local_event_progress c h initial input deadline

example (c : Config) (h : Legal c) (start f g : Nat)
    (i j : Fin c.accLen) (a b : DualPolCmac.Lane) :
    (a, DualPolCmac.frameInputClock (childConfig c) start f i) =
      (b, DualPolCmac.frameInputClock (childConfig c) start g j) ↔
      a = b ∧ f = g ∧ i = j :=
  child_frame_identity c h start f g i j a b

example (c : Config) (h : Legal c) {w : Nat} (initial : Startup c w)
    (a b : Nat → Input c w) (t : Nat) (same : ∀ k, k ≤ t → a k = b k) :
    execute c initial a t = execute c initial b t :=
  execute_prefix c h initial a b t same

example (r : RawConfig) (c : Config) (resolved : resolve r = .resolved c)
    (bounds : BramBounds c) : Legal c :=
  resolved_config_legal r c resolved bounds

example (c : Config) (h : Legal c) : resolve (rawOfConfig c) = .resolved c :=
  legal_config_resolves c h

example (n width m d : Nat) (code : Int) (latency : 0 < m + d) :
    Legal (slrWitness n width m d code) :=
  slr_witness_legal n width m d code latency

example (b width m d : Nat) (code : Int) (latency : 0 < m + d)
    (bound : b + 3 ≤ 2^53) :
    Legal (bramWitness b width m d code) :=
  bram_witness_legal b width m d code latency bound

example :
    let r := { maskDefault with ants := 268435456, accLen := 134217729 }
    let c := configOfRaw r
    resolve r = .resolved c ∧ loopLength c = 2^54 ∧ ¬ Legal c ∧
      Source.bramDisposition (loopLength c) c.bramLatency = "reject" := by decide

#check configurations_exhaustive
#check source_configuration_bridge
#check source_input_refines
#check source_execution_refines
#check Source.structural_contract
#check Source.accepted_child_template_bridge
#check arbitrary_sync_decoded_contract
#check productive_witness
#check Sync.source_step_refines
#check Sync.counter_word_roundtrip
#check no_general_sync_alignment
#check boundary_witnesses
#check Source.bram_zero_before_error
#check zero_sync_domain_witness


/- Fixed-source positive contracts and G1 structural exports. -/
example (c : Config) (h : Legal c) : StructuralContract c := structural_completeness c h

example (r : RawConfig) (c : Config) (resolved : resolve r = .resolved c)
    (bounds : BramBounds c)
    (w : Nat) (initial : Startup c w) (input : Nat → Input c w) :
    FamilyContract c w initial input ∧ StructuralContract c :=
  resolved_family_contract r c resolved bounds w initial input

example (c : Config) (h : Legal c) (edge : Source.Wire)
    (present : edge ∈ Source.generatedWires c.useBram) :
    Source.endpointExists (Source.generatedNodes c.useBram) edge.src false = true ∧
    Source.endpointExists (Source.generatedNodes c.useBram) edge.dst true = true :=
  (structural_completeness c h).endpoints edge present

example (c : Config) (h : Legal c) (p : String × String × Nat)
    (hp : p ∈ Source.publicOutputs) :
    Source.concreteRoute (Source.generatedWires c.useBram) (Source.publicPathStart p.1) p.1
      (Source.publicPath c.useBram p.1) = true :=
  ((structural_completeness c h).public_outputs p hp).2.2.2.2

example (c : Config) (h : Legal c) :
    0 < c.ants ∧ 2 ≤ c.accLen ∧ 0 < loopLength c ∧ 0 < loopDelay c ∧
    (c.useBram = true → 1 ≤ c.bramLatency ∧ 1 < ringSlots c) := legal_loop_nonempty c h

example (c : Config) (h : Legal c) :
    DualPolCmac.latencyGuard c.addLatency c.mulLatency = true ∧
    0 ≤ (c.addLatency : Int) + c.mulLatency - 1 ∧
    (c.addLatency : Int) + c.mulLatency - 1 = (DualPolCmac.latency (childConfig c) - 1 : Nat) :=
  cmac_sync_delay_nonnegative c h

example (ctx : Mask.Context) (a b : String → Option Mask.Value)
    (overrides : Mask.Field → Option Mask.Argument) (n : Int) :
    Mask.configure ctx a overrides n = Mask.configure ctx b overrides n :=
  Mask.all_parameters_local_workspace_independent ctx a b overrides n

example (ctx : Mask.Context) (locals : String → Option Mask.Value)
    (c : Config) (h : Legal c) :
    Mask.configure ctx locals (Mask.literalOverrides (rawOfConfig c)) c.nSimultan =
      .ok (.resolved c) := Mask.legal_configuration_reachable ctx locals c h

#check Source.generated_structural_contract
#check Lifecycle.guard_precedes_parent_cache
#check Lifecycle.parent_cache_requires_all_routes
#check Lifecycle.parent_child_caches_independent
#check Lifecycle.bram_recovery_is_rechecked
#check Lifecycle.slr_cache_precedes_zero_check
#check Lifecycle.parent_slr_caches_independent
#check arithmetic_guard_rejects
#check zero_arithmetic_rejected
#check legal_sync_positive
#check Mask.enclosing_scope_expression
#check Mask.saved_root_expression
#check Mask.override_uses_block_scope
#check Mask.missing_root_value_uses_block_scope
#check Mask.unresolved_expression_rejected
#check Mask.logical_normalization
#check Source.generated_endpoints_exist
#check Source.generated_all_inputs_driven
#check Source.generated_public_outputs_driven
#check Source.generated_public_paths
#check Source.every_public_output_connected
#check Source.loop_data_route
#check structural_completeness
#check resolved_structural_completeness
#check resolved_family_contract

end Casper.AutoTap.Client
