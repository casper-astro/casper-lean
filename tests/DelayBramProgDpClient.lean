import CasperLean.Candidates

/- A downstream application imports only the pending-family public entry point. -/
namespace CasperLean.DelayBramProgDp.Client

example (cfg : Config) (hc : RuntimeConfig cfg) (zero : α)
    (inputs : Nat → Input α) (time : Nat) :
    dout cfg zero inputs time = publicContract cfg zero inputs time :=
  (family_contract cfg hc zero inputs time).1

example (cfg : Config) (zero : α) (inputs : Nat → Input α) (time : Nat) :
    Circuit.graphObserve (Circuit.expectedGraph cfg) cfg zero inputs time =
      some (contract cfg zero inputs time) :=
  Circuit.graphObserve_contract cfg zero inputs time

example (cfg : Config) (zero : α) (inputs : Nat → Input α) (time : Nat) :
    Circuit.graphDout (Circuit.expectedGraph cfg) cfg zero inputs time =
      some (publicContract cfg zero inputs time) :=
  Circuit.graphDout_contract cfg zero inputs time

example (raw : Source.RawParameters) (parameters : Source.ResolvedParameters)
    (h : Source.classify raw = .runtime parameters)
    (zero : α) (inputs : Nat → Input α) (time : Nat) :
    Circuit.graphDout (Source.construction raw) (Circuit.ofResolved parameters)
      zero inputs time = some (publicContract (Circuit.ofResolved parameters) zero inputs time) :=
  (Circuit.classified_runtime_contract raw parameters h zero inputs time).2.2.2.2

example (cfg : Config) (zero : α) (inputs : Nat → Input α)
    (delay : Nat) (hd : delay < cfg.depth)
    (ha : ∀ time, advances cfg (inputs time) = true)
    (fixed : ∀ time, (inputs time).delay % cfg.depth = delay) (event : Nat) :
    observe cfg zero inputs (event + delay + 1 + cfg.latency) =
      some (eventCell inputs event) :=
  fixed_delay_delivery cfg zero inputs delay hd ha fixed event

example (cfg : Config) (zero : α) (inputs : Nat → Input α) (time event : Nat) :
    observe cfg zero inputs time = some (eventCell inputs event) ↔
      ∃ r, sampleClock cfg inputs time cfg.latency = some r ∧
        LatestAt cfg inputs r (readAddress cfg inputs r) event :=
  delivered_event_iff cfg zero inputs time event

example (cfg : Config) (zero : α) (inputs : Nat → Input α)
    (time event : Nat)
    (ha : ∀ t, advances cfg (inputs t) = true)
    (service : LatestAt cfg inputs time (readAddress cfg inputs time) event) :
    dout cfg zero inputs (time + cfg.latency) = some (inputs event).data :=
  selected_payload_preserved cfg zero inputs time event ha service

example (cfg : Config) (width : Nat) (data : Nat → BitVec width)
    (time : Nat) :
    dout cfg (0 : BitVec width) (fixedDelayInputs data 0)
      (time + 1 + cfg.latency) = some (data time) :=
  all_payload_widths_preserved cfg width data time

example (cfg : Config) (hc : RuntimeConfig cfg) (delay : Nat) (hd : delay < cfg.depth) :
    ∃ inputs : Nat → Input Nat, ∀ event,
      observe cfg 0 inputs (event + delay + 1 + cfg.latency) =
        some (⟨some event, event + 1⟩ : Cell Nat) :=
  every_delay_productive_witness cfg hc delay hd

example (latency : Int) (checkbox : String) :
    Source.classify ⟨0, latency, checkbox⟩ = .empty :=
  Source.zero_width_precedes_other_domains latency checkbox

example (bits latency : Nat) :
    Source.classify ⟨.ofNat (bits + 1), .ofNat latency, "on"⟩ =
      .runtime ⟨bits + 1, latency, true⟩ :=
  Source.asynchronous_parameter_family bits latency

example : Source.classify Source.libraryMaskDefaults = .empty :=
  Source.mask_is_empty

example : Source.classify Source.initializerFallback = .runtime ⟨10, 2, false⟩ :=
  Source.fallback_is_runtime

example (bits latency : Nat) (checkbox : String) :
    Source.classify ⟨.ofNat (bits + 1), .negSucc latency, checkbox⟩ =
      .vendorUnresolved .negativeLatency :=
  Source.negative_latency_is_unresolved bits latency checkbox

example :
    observe retuningConfig 0 retuningInputs 1 = some ⟨some 0, 7⟩ ∧
    observe retuningConfig 0 retuningInputs 2 = some ⟨some 0, 7⟩ ∧
    observe retuningConfig 0 retuningInputs 3 = some ⟨some 2, 7⟩ ∧
    observe retuningConfig 0 retuningInputs 4 = some ⟨some 1, 7⟩ :=
  retuning_duplicates_and_reorders

example (time : Nat) :
    observe retuningConfig 0 avoidingInputs time ≠ some (eventCell avoidingInputs 0) :=
  retuning_can_lose_an_event_forever time

example (cfg : Config) (s : State cfg Nat) (x : Input Nat)
    (mode : cfg.async = true) (stall : x.en = false) :
    step cfg s x = {s with clock := s.clock + 1} :=
  (async_stall_preserves cfg s x mode stall).1

example (cfg : Config) (hc : RuntimeConfig cfg) (xs : Nat → Input Nat)
    (limit : ∀ t, (xs t).delay ≤ cfg.maxDelay)
    (t : Nat) : (run cfg 0 xs t).wrAddr ≠ (run cfg 0 xs t).rdAddr :=
  advertised_collision_free cfg hc 0 xs limit t

end CasperLean.DelayBramProgDp.Client
