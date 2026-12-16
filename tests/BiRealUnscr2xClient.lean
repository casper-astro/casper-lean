import CasperLean.Candidates

namespace Casper.BiRealUnscr2x.Client

/- Configuration clients retain the empty mask template and the inert DSP
switch, then construct an active configuration outside the default geometry. -/
example : resolve maskDefaults = .empty := mask_default_empty

example (c : Config) : 0 < period c := period_positive c

example (p : Parameters) (flag : String) :
    resolve { p with dsp48Adders := flag } = resolve p := dsp48_inert p flag

example :
    ∃ c, resolve {
        nInputs := 3, fftSize := 3, nBits := 5, binaryPoint := -2,
        addLatency := 2, convLatency := 0, bramLatency := 0,
        async := "on", bramMap := "off" } = .circuit c ∧
      c.fftBits = 2 ∧ c.lanes = 3 ∧ c.width = 5 ∧ c.binaryPoint = -2 ∧
      c.async = true ∧ c.addLatency = 2 ∧ c.convLatency = 0 := by
  simpa using every_positive_configuration 2 2 4 2 0 0 (-2) (by decide) (by decide) true false

/- CASPER-009 universal alignment: both reorder children have equal output delay
and identical valid streams across every resolved configuration. -/
example (p : Parameters) (c : Config) (hc : resolve p = .circuit c) :
    ReorderFamily.outputDelay c.even = ReorderFamily.outputDelay c.odd :=
  child_delays_always_equal p c hc

example (p : Parameters) (c : Config) (hc : resolve p = .circuit c)
    (x : Nat → Input) (ei oi : Nat → ReorderFamily.Word) (t : Nat) :
    (evenOutput c x ei t).valid = (oddOutput c x oi t).valid :=
  resolved_children_valid_equal p c hc x ei oi t

/- The public resolved theorem supplies both child contracts and every parent
wire/output equation without a premise asserting child behavior. -/
example (p : Parameters) (c : Config) (hc : resolve p = .circuit c)
    (x : Nat → Input) (ei oi : Nat → ReorderFamily.Word) :
    FamilyContract c x ei oi (executionWires c x ei oi) :=
  resolved_family_contract p c hc x ei oi

example (p : Parameters) (c : Config) (hc : resolve p = .circuit c)
    (x : Nat → Input) (ei oi : Nat → ReorderFamily.Word) (t : Nat) :
    run c x ei oi t = parentSpec c (evenOutput c x ei) (oddOutput c x oi) t :=
  (resolved_family_contract p c hc x ei oi).publicOutputs t

/- CASPER-048 saturation endpoint: the second imaginary component saturates to +7
(encoded in the low nibble as 7) instead of wrapping to -8. -/
example :
    (run (Witnesses.config 2) Witnesses.endpointInput
      Witnesses.initial Witnesses.initial 11).pol13 = some ⟨0, 8, false, 0⟩ ∧
    (run (Witnesses.config 2) Witnesses.endpointInput
      Witnesses.initial Witnesses.initial 11).pol24 = some ⟨7, 8, false, 0⟩ := by
  exact ⟨Witnesses.signed_ties_even_saturate_endpoint.2.1,
    Witnesses.signed_ties_even_saturate_endpoint.2.2⟩

/- Packing and the parent's MSB-first component decoder agree for every lane
of either numerical output, with range obligations discharged by the formula. -/
example (p : Parameters) (c : Config) (hc : resolve p = .circuit c)
    (pair : BusEvent × BusEvent) (i : Fin c.lanes) :
    decodeBus c (packWord c (formula c pair).even) i = (formula c pair).even i ∧
    decodeBus c (packWord c (formula c pair).odd) i = (formula c pair).odd i := by
  have hw : 0 < c.width := (positive_dimensions p c hc).2.2.2.2
  exact ⟨packed_component_roundtrip c hw (formula c pair).even
      (fun j => (formula_ranges c pair j).1) i,
    packed_component_roundtrip c hw (formula c pair).odd
      (fun j => (formula_ranges c pair j).2) i⟩

/- Equal numerical payloads do not identify the two physical source streams;
with CASPER-009 fixed, even origin 2 now pairs with aligned odd origin 2. -/
example :
    (run (Witnesses.config 1) (Witnesses.input (some 4))
      Witnesses.initial Witnesses.initial 11).origins =
      some (some (false, 2), some (true, 2)) :=
  Witnesses.stalled_pairing_retains_source_identity

/- Frontend MATLAB 11-class equality, strcmp vs get_var, cache v3, reuse_block,
double widening, and non-vacuous child-error cache invalidation contracts. -/
example (oldUd : SavedUserData) (stateArgs : List MatlabValue) (h : Nat)
    (hmiss : sameStateCheck false (some oldUd) stateArgs h = false) :
    let res := runInitCallback false (some oldUd) stateArgs h true false .hilbert
    res.userData = some { oldUd with stateHash := none } ∧
    res.linesDeleted = true ∧ res.blocksCleaned = false ∧ res.stateSaved = false ∧
    (∀ qArgs qHash, sameStateCheck false res.userData qArgs qHash = false) :=
  child_error_invalidates_general_cache oldUd stateArgs h .hilbert (by decide) hmiss

/- A caller may replace the entire future after a finite prefix while keeping
every output in that prefix, including sidebands and provenance, unchanged. -/
example (p : Parameters) (c : Config) (hc : resolve p = .circuit c)
    (x y : Nat → Input) (ei oi : Nat → ReorderFamily.Word) (t : Nat)
    (inputs : ∀ s, s ≤ t → x s = y s) :
    ∀ u, u ≤ t → run c x ei oi u = run c y ei oi u := by
  intro u hu
  exact resolved_run_prefix_consistency p c hc x y ei oi u
    (fun s hs => inputs s (Nat.le_trans hs hu))

/- Canonical packed metadata and ranges survive the actual child memories and
the enabled odd hold. Initial RAM words are included in the source-domain input. -/
example (p : Parameters) (c : Config) (hc : resolve p = .circuit c)
    (x : Nat → Input) (ei oi : Nat → ReorderFamily.Word)
    (legal : CanonicalInputs c x ei oi) (t : Nat) :
    (∀ word ∈ (evenOutput c x ei t).data, CanonicalWord c word) ∧
    (∀ word ∈ (oddOutput c x oi t).data, CanonicalWord c word) :=
  canonical_child_words p c hc x ei oi legal t

example (p : Parameters) (c : Config) (hc : resolve p = .circuit c)
    (x : Nat → Input) (ei oi : Nat → ReorderFamily.Word)
    (legal : CanonicalInputs c x ei oi) (t : Nat) (pair : BusEvent × BusEvent)
    (present : joined c (evenOutput c x ei) (oddOutput c x oi) t = some pair) :
    CanonicalWord c pair.1.word ∧ CanonicalWord c pair.2.word :=
  canonical_joined p c hc x ei oi legal t pair present

/- One actual service event establishes later modeled data presence. This
statement does not assert initialized source origins or persistent dvalid. -/
example (p : Parameters) (c : Config) (hc : resolve p = .circuit c)
    (x : Nat → Input) (ei oi : Nat → ReorderFamily.Word)
    (s : Nat) (service : inputEnable c x s = true) (u : Nat) :
    ∃ value, (run c x ei oi
      (s + ReorderFamily.outputDelay c.odd + 1 + u + latency c)).data = some value :=
  data_progress_after_service c (Nat.ne_of_gt (positive_dimensions p c hc).2.2.2.1)
    x ei oi s service u

/- Every successful configuration has a canonical productive input, and
unbounded input service gives joint async data/valid progress. -/
example (p : Parameters) (c : Config) (hc : resolve p = .circuit c) :
    CanonicalInputs c (productiveInput c) (fun _ => zeroBus c) (fun _ => zeroBus c) ∧
    ∀ n, ∃ t value, n ≤ t ∧
      (run c (productiveInput c) (fun _ => zeroBus c) (fun _ => zeroBus c) t).data =
        some value :=
  ⟨productive_input_canonical c,
    all_configurations_productive c (Nat.ne_of_gt (positive_dimensions p c hc).2.2.2.1)⟩

example (p : Parameters) (c : Config) (hc : resolve p = .circuit c)
    (ha : c.async = true) (x : Nat → Input) (ei oi : Nat → ReorderFamily.Word)
    (service : ∀ n, ∃ s, n ≤ s ∧ (x s).en = true) :
    ∀ n, ∃ t value, n ≤ t ∧ (run c x ei oi t).dvalid = some true ∧
      (run c x ei oi t).data = some value :=
  async_unbounded_joint_progress c (Nat.ne_of_gt (positive_dimensions p c hc).2.2.2.1)
    ha x ei oi service

end Casper.BiRealUnscr2x.Client
