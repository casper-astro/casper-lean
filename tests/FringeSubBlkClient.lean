import CasperLean.Candidates

namespace Casper.FringeSubBlk.PublicClient

example : Supported defaultConfig := default_supported

example (c : Config) : c.thetaBits = 0 ∨ 0 < c.thetaBits :=
  configuration_coverage c

example : ExactEvenMaskResolution defaultRawFields defaultConfig :=
  default_source_resolution

example : ExactEvenMaskResolution minimumPositiveRawFields minimumPositiveConfig :=
  minimum_positive_source_resolution

example : ExactEvenMaskResolution zeroWidthRawFields zeroWidthConfig :=
  zero_width_source_resolution

example : ExactEvenMaskResolution fftSixRawFields fftSixConfig :=
  fft_six_source_resolution

example {raw : RawSignedFields} {c : Config} (resolved : ExactEvenMaskResolution raw c) :
    c.channelTarget < 2 ^ c.channelBits ∧ c.pulseTarget < 2 ^ c.pulseBits :=
  exact_resolution_targets_fit resolved

example (c : Config) (p : Policies) (inputs : Nat → Input) (t : Nat) :
    Corresponds c (run c p inputs t) (history c p inputs t) :=
  run_corresponds c p inputs t

example (c : Config) (p : Policies) (inputs : Nat → Input) (t : Nat) :
    execute c p inputs t = specification c p inputs t :=
  complete_contract c p inputs t

example (c : Config) (p : Policies) (state : State) (input : Input) :
    graphStep c p state input = step c p state input :=
  graph_step_eq_step c p state input

example (c : Config) (p : Policies) (inputs : Nat → Input) (t : Nat) :
    graphRun c p inputs t = run c p inputs t :=
  graph_run_eq_run c p inputs t

example (c : Config) (p : Policies) (inputs : Nat → Input) (t : Nat) :
    graphOutput c (graphRun c p inputs t) (inputs t) = specification c p inputs t :=
  source_graph_contract c p inputs t

example (bits : Nat) (value : Int) : word bits (signed bits value) = word bits value :=
  signed_preserves_word bits value

example (bits : Nat) (value : Int) :
    -modulus bits ≤ signed (bits + 1) value ∧ signed (bits + 1) value < modulus bits :=
  signed_bounds bits value

example (value : Int) : word 0 value = 0 ∧ signed 0 value = 0 :=
  zero_width_word value

example (c : Config) (p : Policies) (inputs : Nat → Input) (t : Nat) :
    numericValue (execute c p inputs (t + 2)) =
      if c.thetaBinaryBits < 0 then
        (signed c.thetaBits (history c p inputs t).ledger.total *
          modulus c.thetaBinaryBits.natAbs, 1)
      else (signed c.thetaBits (history c p inputs t).ledger.total,
        modulus c.thetaBinaryBits.toNat) :=
  exact_fixedpoint_value c p inputs t

example (out : Output) : 0 < (numericValue out).2 := numeric_denominator_positive out

example (c : Config) (p : Policies) (inputs : Nat → Input) (t k : Nat) :
    (history c p inputs t).ledger.loadClock = some k ↔ LastLoadBefore c p inputs t k :=
  last_load_exact c p inputs t k

example (c : Config) (p : Policies) (inputs : Nat → Input) (t k : Nat)
    (origin : (history c p inputs t).ledger.loadClock = some k) :
    (history c p inputs t).ledger.seed = (inputs k).theta :=
  last_load_payload c p inputs t k origin

example (c : Config) (p : Policies) (inputs : Nat → Input) (t : Nat) :
    (run c p inputs t).phase = word c.thetaBits
      ((history c p inputs t).ledger.seed + (contributingClocks c p inputs t).length) :=
  phase_clock_accounting c p inputs t

example (c : Config) (p : Policies) (inputs : Nat → Input) (t k : Nat) :
    k ∈ contributingClocks c p inputs t ↔
      k < t ∧ actionAt c p inputs k = .increment ∧ NoLoadsAfter (loadAt c p inputs) k t :=
  contributingClocks_exact c p inputs t k

example (c : Config) (p : Policies) (inputs : Nat → Input) (t : Nat) :
    (contributingClocks c p inputs t).Nodup := contributingClocks_nodup c p inputs t

example (c : Config) (p : Policies) (inputs : Nat → Input) (t : Nat) :
    eraseTag (taggedRun c p inputs t).one = (run c p inputs t).delayOne ∧
    eraseTag (taggedRun c p inputs t).two = (run c p inputs t).delayTwo :=
  tag_erasure c p inputs t

example (c : Config) (p : Policies) (inputs : Nat → Input)
    (delivered origin : Nat) (code : Int)
    (tag : (taggedRun c p inputs delivered).two = some (origin, code)) :
    delivered = origin + 2 ∧ (execute c p inputs delivered).code = signed c.thetaBits code :=
  exact_sample_origin c p inputs delivered origin code tag

example (c : Config) (p : Policies) (inputs : Nat → Input) :
    execute c p inputs 0 = ⟨0, c.thetaBits, c.thetaBinaryBits⟩ ∧
    execute c p inputs 1 = ⟨0, c.thetaBits, c.thetaBinaryBits⟩ :=
  startup c p inputs

example (c : Config) (p : Policies) (inputs : Nat → Input) (t : Nat) :
    execute c p inputs (t + 2) =
      ⟨signed c.thetaBits (run c p inputs t).phase, c.thetaBits, c.thetaBinaryBits⟩ :=
  output_latency c p inputs t

example (c : Config) (p : Policies) (inputs : Nat → Input) (t : Nat) :
    loadAt c p inputs (t + 1) = ((inputs t).sync && pulseActive c (run c p inputs t)) :=
  loadAt_clock c p inputs t

example (c : Config) (p q : Policies) (inputs : Nat → Input)
    (sameCycle : p.cycleReset = q.cycleReset) (samePulse : p.pulseReset = q.pulseReset)
    (t : Nat) : run c p inputs t = run c q inputs t :=
  phase_policy_independent c p q inputs sameCycle samePulse t

example (c : Config) (p : Policies) (inputs : Nat → Input) (t : Nat)
    (sync : (inputs t).sync = true)
    (active : historyPulseActive c (history c p inputs t) = true) :
    (execute c p inputs (t + 4)).code = signed c.thetaBits (inputs (t + 1)).theta :=
  qualified_sync_delivery c p inputs t sync active

example (c : Config) (p : Policies) (t : Nat) :
    (execute c p (countingInputs c) (t + 2)).code = signed c.thetaBits t :=
  unbounded_progress_output c p t

example (c : Config) (p : Policies) (positive : 0 < c.thetaBits) :
    (execute c p (countingInputs c) 3).code ≠
      (execute c p (countingInputs c) 2).code :=
  positive_width_productive c p positive

example (c : Config) (t : Nat) :
    0 ≤ (countingInputs c t).theta ∧ (countingInputs c t).theta < modulus c.thetaBits :=
  counting_inputs_legal_codes c t

example (c : Config) (p : Policies) (inputs : Nat → Input)
    (targetZero : pulseTargetWord c = 0)
    (liveZero : ∀ k, (inputs k).rate.nonzero = false) (t : Nat) :
    execute c p inputs t = ⟨0, c.thetaBits, c.thetaBinaryBits⟩ :=
  zero_live_zero_pulse_output c p inputs targetZero liveZero t

example :
    (run smallConfig ⟨.controlFirst, .controlFirst, .enableFirst⟩ cycleResetInputs 3).cycle = 0 ∧
    (run smallConfig ⟨.enableFirst, .controlFirst, .enableFirst⟩ cycleResetInputs 3).cycle = 1 :=
  cycle_reset_priority_witness

example (c : Config) (p : Policies) (a b : Nat → Input) (t : Nat)
    (same : ∀ k, k < t → a k = b k) : run c p a t = run c p b t :=
  prefix_consistency c p a b t same

example (lanes fft cycles stages : Nat) :
    validateGeometry lanes fft cycles (some stages) = true ↔
      lanes = 2 ∧ 0 < cycles ∧ 0 < stages ∧ 4 ≤ fft ∧ fft ≤ 9007199254740992 ∧
      ∃ k : Nat, fft = 2^k :=
  cordic_geometry_iff lanes fft cycles stages

example (hit : Bool) : fringeAction (some (2, 9)) 6 17 hit = .reject ∧
    validateGeometry 2 6 17 none = false ∧ fringeAction none 6 17 hit = .standalone :=
  fft_six_guard hit

example {raw : RawSignedFields} {c : Config} (resolution : ExactEvenMaskResolution raw c)
    (lanes stages : Nat) (ok : validateGeometry lanes raw.fftLen.toNat c.cycleBits (some stages) = true)
    (p : Policies) (inputs : Nat → Input) (t : Nat) :
    channelEnd c (graphRun c p inputs t) = true ↔
      (history c p inputs t).channelClocks % (raw.fftLen.toNat / 2) + 1 =
        raw.fftLen.toNat / 2 :=
  admitted_fft_cadence resolution lanes stages ok p inputs t

example (h : MaskValue → Nat) (old : SavedState) (key : MaskValue) :
    sameState h old key = true ↔
      (∃ cls, old.version = some (.matrix cls 1 1 [.finite 3])) ∧
      old.hash = some (h key) ∧ old.snapshot = some key :=
  cache_hit_iff h old key

example (k : String) (nested rest : MaskArgs) (other : k ≠ "defaults")
    (missing : directValue k rest = none) :
    getVar k (.defaults nested rest) = getVar k nested :=
  recursive_defaults k nested rest other missing

example (v : MaskValue) :
    0 < geometryScalar v ↔
      ∃ (cls : String) (x : Rat), v = .matrix cls 1 1 [.finite x] ∧
        cls ∈ ["logical", "double", "single", "int8", "uint8", "int16", "uint16",
          "int32", "uint32", "int64", "uint64"] ∧ x.den = 1 ∧ 0 < x.num :=
  positive_geometry_scalar_iff v

example (lanes fft cycles stages : MaskValue) :
    validateMaskGeometry lanes fft cycles (some stages) = true ↔
      geometryScalar lanes = 2 ∧ 0 < geometryScalar cycles ∧ 0 < geometryScalar stages ∧
      4 ≤ geometryScalar fft ∧ geometryScalar fft ≤ 9007199254740992 ∧
      ∃ k : Nat, geometryScalar fft = 2^k :=
  mask_cordic_geometry_iff lanes fft cycles stages

example (lanes fft cycles : MaskValue) (cls : String)
    (r c : Nat) (data : List MaskNumber) :
    validateMaskGeometry lanes fft cycles (some (maskScalar cls 0)) = false ∧
    validateMaskGeometry lanes fft cycles (some (.matrix cls 1 1 [.nan])) = false ∧
    validateMaskGeometry lanes fft cycles (some (.matrix "char" r c data)) = false :=
  invalid_cordic_stages lanes fft cycles cls r c data

example (cls : String) (r c : Nat) (xs : List MaskNumber) :
    untypedValue (.matrix cls r c xs) = .matrix "double" r c xs :=
  untyped_matrix_exact cls r c xs

example (r c : Nat) (xs : List MaskValue) :
    untypedValue (.cell r c (xs.foldr MaskValue.cons .nil)) =
      .cell r c ((xs.map untypedValue).foldr MaskValue.cons .nil) :=
  untyped_cell_exact r c xs

example (r c s d : Nat) (xs ys : List MaskValue) :
    isequaln (.cell r c (xs.foldr MaskValue.cons .nil))
      (.cell s d (ys.foldr MaskValue.cons .nil)) = true ↔
      r = s ∧ c = d ∧ xs.map untypedValue = ys.map untypedValue :=
  isequaln_cell_iff r c s d xs ys

example (cls : String) (r c : Nat) (xs : List MaskNumber) :
    hasNaN (.matrix cls r c xs) = true ↔ MaskNumber.nan ∈ xs :=
  matrix_nan_iff cls r c xs

example (r c : Nat) (xs : List MaskValue) :
    hasNaN (.cell r c (xs.foldr MaskValue.cons .nil)) = true ↔
      ∃ x ∈ xs, hasNaN x = true :=
  cell_nan_iff r c xs

example (a b : MaskValue) :
    isequal a b = true ↔
      untypedValue a = untypedValue b ∧ hasNaN a = false ∧ hasNaN b = false :=
  isequal_iff a b

example (a b : MaskValue) : isequal a b = isequal b a :=
  isequal_symmetric a b

example (before after : List MaskValue) (x : MaskValue)
    (nan : hasNaN x = true) :
    let row := cellRow (before ++ x :: after)
    isequaln row row = true ∧ isequal row row = false :=
  paired_nan_at_any_position before after x nan

example :
    let ch := maskText (String.singleton (Char.ofNat 1))
    let yes := maskScalar "logical" 1
    isequal ch yes = true ∧ isequal yes ch = true ∧
    isequal (cellRow [maskText "v", ch]) (cellRow [maskText "v", maskScalar "uint8" 1]) = true ∧
    isequal (cellRow [maskText "v", maskScalar "double" 1]) (cellRow [maskText "v", yes]) = true :=
  char_logical_one

example (h : MaskValue → Nat) (before after : List MaskValue)
    (x y : MaskValue) :
    let key := cellRow [maskText "key"]
    let params := fun v => MaskArgs.arg "v" (cellRow (before ++ v :: after)) .nil
    let old := savedState h false key (params x)
    (saveState h old false true (some key) (params y)).isNone = true ↔
      untypedValue x = untypedValue y :=
  persistent_cell_field_iff h before after x y

example (c : Config) (p : Policies) (payload : Int) (hp : pulseTargetWord c ≠ 0) :
    (execute c p (oneSyncInputs payload) 4).code = signed c.thetaBits payload :=
  current_payload_witness c p payload hp

end Casper.FringeSubBlk.PublicClient
