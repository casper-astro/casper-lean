import CasperLean.Blocks.TwiddleGeneralFamilyModel

/-!
The parent-to-coefficient bridge is derived from the accepted coefficient
resolver and its concrete static, lookup, and oscillator contracts. In
particular neither misc delivery nor a child correctness law is assumed.
The physical clock of a delivered coefficient is distinct from the original
input event carried by its misc bus; the parent uses the latter for identity.
-/
namespace Casper.TwiddleGeneralFamily

theorem coefficient_explicit_source (p : CoeffGenFamily.Parameters)
    (a : CoeffGenFamily.Analysis) (tableBits : Nat) (multipleBits : Option Int)
    (plan : Option CoeffGenFamily.StoragePlan) (c : CoeffGenFamily.Config)
    (h : CoeffGenFamily.resolveExplicitLookup p a tableBits multipleBits plan = .ready c) :
    c.source = p := by
  unfold CoeffGenFamily.resolveExplicitLookup at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h <;> cases h <;> rfl

theorem coefficient_lookup_source (p : CoeffGenFamily.Parameters)
    (a : CoeffGenFamily.Analysis) (tableBits : Nat) (multipleBits : Int)
    (c : CoeffGenFamily.Config)
    (h : CoeffGenFamily.resolveLookup p a tableBits multipleBits = .ready c) :
    c.source = p := by
  unfold CoeffGenFamily.resolveLookup at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · exact coefficient_explicit_source _ _ _ _ _ _ h
    · split at h <;> cases h <;> rfl

theorem coefficient_oscillator_source (p : CoeffGenFamily.Parameters)
    (a : CoeffGenFamily.Analysis) (tableBits : Nat) (multipleBits : Int)
    (pipelineBits : Nat) (c : CoeffGenFamily.Config)
    (h : CoeffGenFamily.resolveOscillator p a tableBits multipleBits pipelineBits = .ready c) :
    c.source = p := by
  unfold CoeffGenFamily.resolveOscillator at h
  split at h
  · cases h
  · dsimp only at h
    split at h <;> cases h <;> rfl

theorem coefficient_dynamic_source (p : CoeffGenFamily.Parameters)
    (c : CoeffGenFamily.Config)
    (h : CoeffGenFamily.resolveDynamic p = .ready c) : c.source = p := by
  unfold CoeffGenFamily.resolveDynamic at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · exact coefficient_explicit_source _ _ _ _ _ _ h
    · split at h
      · cases h
      · split at h
        · split at h
          · cases h
          · cases h
          · exact coefficient_oscillator_source _ _ _ _ _ _ h
          · exact coefficient_lookup_source _ _ _ _ _ h
        · exact coefficient_lookup_source _ _ _ _ _ h

/-- Every child branch retains the parent parameters, including both sidebands. -/
theorem coefficient_resolve_source (p : CoeffGenFamily.Parameters)
    (c : CoeffGenFamily.Config)
    (h : CoeffGenFamily.resolve p = .ready c) : c.source = p := by
  unfold CoeffGenFamily.resolve at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h <;> cases h <;> rfl
        · exact coefficient_dynamic_source p c h

theorem coefficient_source_preserved (c : Config) :
    c.coefficient.source = coefficientParameters c.source c.rounding :=
  coefficient_resolve_source _ _ c.coefficientReady

theorem coefficient_misc_enabled (c : Config) : c.coefficient.source.misc = true := by
  rw [coefficient_source_preserved]
  rfl

theorem coefficient_async_preserved (c : Config) :
    c.coefficient.source.async = c.source.async := by
  rw [coefficient_source_preserved]
  rfl

/-- bus_create's exact word width includes both complex buses and all controls. -/
theorem packedInput_width (p : Parameters) (u : Input) :
    (packedInput p u).width = p.miscWidth := by
  unfold packedInput
  rw [BusMultFamily.packWords_width]
  cases ha : p.async <;> simp [Input.words, Parameters.miscWidth, ha] <;> omega

/-- All input Naturals are normalized to the declared port widths by bus_create. -/
theorem packedInput_bounded (p : Parameters) (u : Input) :
    (packedInput p u).bits < 2 ^ p.miscWidth := by
  have h := BusMultFamily.packWords_bounded (u.words p)
  change (packedInput p u).bits < 2 ^ (packedInput p u).width at h
  simpa only [packedInput_width] using h

theorem packedInput_modulus (p : Parameters) (u : Input) :
    (packedInput p u).bits % CoeffGenFamily.modulus p.miscWidth =
      (packedInput p u).bits :=
  Nat.mod_eq_of_lt (packedInput_bounded p u)

/-- The coefficient interpreter satisfies its independent complete contract
for arbitrary parent sync/enable histories and every admitted resolved branch. -/
theorem coefficient_independent_contract (c : Config)
    (data : CoeffGenFamily.ResolvedData) (input : Nat → Input) :
    CoeffGenFamily.FamilyContract c.coefficient data c.source.miscWidth
      (coefficientInput c.source input) (coefficientTrace c data input) :=
  CoeffGenFamily.family_contract _ _ _ _

/-- A coefficient and the exact input carrier are produced for every original
clock event after the actual selected child latency, even when enable is low.
The original enable is metadata; only coefficient scheduling is enabled. -/
theorem coefficient_delivery (c : Config) (data : CoeffGenFamily.ResolvedData)
    (input : Nat → Input) (event : Nat) :
    ∃ word,
      (coefficientTrace c data input (event + coefficientLatency c data)).coefficient =
        some word ∧
      (coefficientTrace c data input (event + coefficientLatency c data)).misc =
        some (packedInput c.source (input event)).bits := by
  have hm := coefficient_misc_enabled c
  cases hc : c.coefficient with
  | constant q =>
      have hqm : q.source.misc = true := by
        simpa [hc, CoeffGenFamily.Config.source] using hm
      obtain ⟨word, hw, _, _, _, _, _, _, _, _, hmis⟩ :=
        CoeffGenFamily.static_contract q data c.source.miscWidth
          (coefficientInput c.source input) event
      refine ⟨word, ?_, ?_⟩
      · simpa [coefficientTrace, coefficientLatency, hc, CoeffGenFamily.execute] using hw
      · simpa [coefficientTrace, coefficientLatency, hc, CoeffGenFamily.execute,
          hqm, coefficientInput, packedInput_modulus] using hmis
  | lookup q =>
      have hqm : q.source.misc = true := by
        simpa [hc, CoeffGenFamily.Config.source] using hm
      obtain ⟨word, hw, _, _⟩ := CoeffGenFamily.lookup_productive q data
        c.source.miscWidth (coefficientInput c.source input) event
      have hmis := (CoeffGenFamily.lookup_public_sidebands q data
        c.source.miscWidth (coefficientInput c.source input) event).2
      refine ⟨word, ?_, ?_⟩
      · simpa [coefficientTrace, coefficientLatency, hc, CoeffGenFamily.execute] using hw
      · simpa [coefficientTrace, coefficientLatency, hc, CoeffGenFamily.execute,
          hqm, coefficientInput, packedInput_modulus] using hmis
  | oscillator q =>
      have hqm : q.source.misc = true := by
        simpa [hc, CoeffGenFamily.Config.source] using hm
      obtain ⟨word, hw, _, _⟩ := CoeffGenFamily.oscillator_productive q data
        c.source.miscWidth (coefficientInput c.source input) event
      have hmis := (CoeffGenFamily.oscillator_public_sidebands q data
        c.source.miscWidth (coefficientInput c.source input) event).2
      refine ⟨word, ?_, ?_⟩
      · simpa [coefficientTrace, coefficientLatency, hc] using hw
      · simpa [coefficientTrace, coefficientLatency, hc, CoeffGenFamily.execute,
          hqm, coefficientInput, packedInput_modulus] using hmis

/-- Coefficient children physically initialize misc to zero. The presence of
this word does not attribute it to an original input event. -/
theorem coefficient_misc_startup (c : Config) (data : CoeffGenFamily.ResolvedData)
    (input : Nat → Input) (t : Nat) (ht : t < coefficientLatency c data) :
    (coefficientTrace c data input t).misc = some 0 := by
  have hm := coefficient_misc_enabled c
  cases hc : c.coefficient with
  | constant q => simp [coefficientLatency, hc] at ht
  | lookup q =>
      have hqm : q.source.misc = true := by
        simpa [hc, CoeffGenFamily.Config.source] using hm
      cases mode : q.mode with
      | cosin plan raw child hr =>
          have hchild := (CoeffGenFamily.lookup_child_shape q plan raw child hr mode).2.1
          have hqt : t < Casper.Blocks.CosinFamily.totalLatency child := by
            simpa [coefficientLatency, hc, CoeffGenFamily.lookupLatency, mode] using ht
          simp [coefficientTrace, hc, CoeffGenFamily.execute,
            CoeffGenFamily.lookupOutput, mode,
            Casper.Blocks.CosinFamily.miscOutput_eq_miscSpec,
            Casper.Blocks.CosinFamily.miscSpec, hqt, hqm, CoeffGenFamily.miscBits]
      | explicit plan useBram canPack wideSplit fmt width hw ew fw hfd bramL addrD =>
          have hqt : t < addrD + bramL := by
            simpa [coefficientLatency, hc, CoeffGenFamily.lookupLatency, mode] using ht
          simp [coefficientTrace, hc, CoeffGenFamily.execute, CoeffGenFamily.lookupOutput,
            mode, CoeffGenFamily.explicitLookupAt, hqt, hqm]
  | oscillator q =>
      have hqm : q.source.misc = true := by
        simpa [hc, CoeffGenFamily.Config.source] using hm
      have hqt : t < (CoeffGenFamily.oscillatorClock q data).outputLatency +
          q.extraConvertLatency := by
        simpa only [coefficientLatency, hc, CoeffGenFamily.oscillatorTotalLatency] using ht
      by_cases hfx : q.outputFormat = .fixed
      · have hz := q.extraConvertLatencyZero hfx
        have hbase : t < (CoeffGenFamily.oscillatorClock q data).outputLatency := by omega
        have hs := (Casper.FeedbackOsc.public_startup (CoeffGenFamily.oscillatorClock q data)
          (CoeffGenFamily.oscillatorInputs q c.source.miscWidth
            (coefficientInput c.source input)) t hbase).2.2
        simp [coefficientTrace, hc, CoeffGenFamily.execute, CoeffGenFamily.oscillatorPublic,
          hfx, CoeffGenFamily.oscillatorTrace, hs, hqm, CoeffGenFamily.miscBits]
      · by_cases he : t < q.extraConvertLatency
        · simp [coefficientTrace, hc, CoeffGenFamily.execute, CoeffGenFamily.oscillatorPublic,
            hfx, he, hqm, CoeffGenFamily.miscBits]
        · have hbase : t - q.extraConvertLatency <
              (CoeffGenFamily.oscillatorClock q data).outputLatency := by omega
          have hs := (Casper.FeedbackOsc.public_startup (CoeffGenFamily.oscillatorClock q data)
            (CoeffGenFamily.oscillatorInputs q c.source.miscWidth
              (coefficientInput c.source input)) (t - q.extraConvertLatency) hbase).2.2
          simp [coefficientTrace, hc, CoeffGenFamily.execute, CoeffGenFamily.oscillatorPublic,
            hfx, he, CoeffGenFamily.oscillatorTrace, hs, hqm, CoeffGenFamily.miscBits]

/-- Output code bounds are derived from the concrete child, including the
floating words emitted by the repaired singleton and oscillator routes. -/
theorem coefficient_word_bounds (c : Config) (data : CoeffGenFamily.ResolvedData)
    (input : Nat → Input) (t : Nat) (word : CoeffGenFamily.ComplexWord)
    (h : (coefficientTrace c data input t).coefficient = some word) :
    word.realBits < CoeffGenFamily.modulus word.componentWidth ∧
      word.imaginaryBits < CoeffGenFamily.modulus word.componentWidth :=
  CoeffGenFamily.execute_word_bounds c.coefficient data c.source.miscWidth
    (coefficientInput c.source input) t word h

/-- The actual coefficient counter equals the admitted-event count since the
most recent sync, for every finite prefix of an arbitrary control history. -/
theorem coefficient_counter_event_identity (p : Parameters) (input : Nat → Input)
    (bits t : Nat) :
    CoeffGenFamily.counter bits p.async (coefficientInput p input) t =
      (CoeffGenFamily.events p.async (coefficientInput p input) t).length %
        CoeffGenFamily.modulus bits :=
  CoeffGenFamily.counter_event_identity _ _ _ _

theorem coefficient_counter_reset_priority (p : Parameters) (input : Nat → Input)
    (bits t : Nat) (h : (input t).sync = true) :
    CoeffGenFamily.counter bits p.async (coefficientInput p input) (t + 1) = 0 :=
  CoeffGenFamily.counter_reset_priority _ _ _ _ h

theorem coefficient_counter_stall (p : Parameters) (input : Nat → Input)
    (bits t : Nat) (ha : p.async = true) (hr : (input t).sync = false)
    (he : (input t).enable = false) :
    CoeffGenFamily.counter bits p.async (coefficientInput p input) (t + 1) =
      CoeffGenFamily.counter bits p.async (coefficientInput p input) t := by
  simpa only [ha] using
    CoeffGenFamily.counter_stall bits (coefficientInput p input) t hr he

theorem coefficient_events_distinct (p : Parameters) (input : Nat → Input) (t : Nat) :
    (CoeffGenFamily.events p.async (coefficientInput p input) t).Nodup :=
  CoeffGenFamily.events_nodup _ _ _

theorem input_bit_bound (b : Bool) : bit b < 2 := by
  cases b <;> decide

theorem input_bit_mod_two (b : Bool) : bit b % 2 = bit b :=
  Nat.mod_eq_of_lt (input_bit_bound b)

theorem input_bit_test (b : Bool) : (bit b != 0) = b := by
  cases b <;> decide

/-- The actual low input carrier after the first parent split. -/
def inputTailWords (p : Parameters) (u : Input) : List BusMultFamily.Word :=
  [⟨1, bit u.sync⟩, ⟨p.dataWidth, u.ai⟩] ++
    (if p.async then [⟨1, bit u.enable⟩] else [])

def inputTail (p : Parameters) (u : Input) : BusMultFamily.Word :=
  BusMultFamily.packWords (inputTailWords p u)

theorem inputTail_width (p : Parameters) (u : Input) :
    (inputTail p u).width = sideWidth p := by
  unfold inputTail
  rw [BusMultFamily.packWords_width]
  cases ha : p.async <;> simp [inputTailWords, sideWidth, ha] <;> omega

theorem inputTail_bound (p : Parameters) (u : Input) :
    (inputTail p u).bits < 2 ^ sideWidth p := by
  have h := BusMultFamily.packWords_bounded (inputTailWords p u)
  change (inputTail p u).bits < 2 ^ (inputTail p u).width at h
  simpa only [inputTail_width] using h

theorem packedInput_decomposition (p : Parameters) (u : Input) :
    packedInput p u =
      ⟨p.dataWidth + sideWidth p,
        (u.bi % 2 ^ p.dataWidth) * 2 ^ sideWidth p + (inputTail p u).bits⟩ := by
  change BusMultFamily.Word.mk (p.dataWidth + (inputTail p u).width)
      ((u.bi % 2 ^ p.dataWidth) * 2 ^ (inputTail p u).width + (inputTail p u).bits) = _
  rw [inputTail_width]

theorem packedInput_bi (p : Parameters) (u : Input) :
    ((packedInput p u).bits / 2 ^ sideWidth p) % 2 ^ p.dataWidth =
      u.bi % 2 ^ p.dataWidth := by
  rw [packedInput_decomposition]
  have hh :
      ((u.bi % 2 ^ p.dataWidth) * 2 ^ sideWidth p + (inputTail p u).bits) /
          2 ^ sideWidth p = u.bi % 2 ^ p.dataWidth :=
    Casper.Blocks.CosinFamily.unpackHigh_packWords _ _ _ (inputTail_bound p u)
  change
    (((u.bi % 2 ^ p.dataWidth) * 2 ^ sideWidth p + (inputTail p u).bits) /
      2 ^ sideWidth p) % 2 ^ p.dataWidth = _
  rw [hh, Nat.mod_mod]

theorem packedInput_tail (p : Parameters) (u : Input) :
    (packedInput p u).bits % 2 ^ sideWidth p = (inputTail p u).bits := by
  rw [packedInput_decomposition]
  exact Casper.Blocks.CosinFamily.unpackLow_packWords _ _ _ (inputTail_bound p u)

theorem input_enable_field_bound (p : Parameters) (u : Input) :
    (if p.async then bit u.enable else 0) < 2 ^ (if p.async then 1 else 0) := by
  cases ha : p.async
  · simp
  · simpa [ha] using input_bit_bound u.enable

theorem input_low_field_bound (p : Parameters) (u : Input) :
    (u.ai % 2 ^ p.dataWidth) * 2 ^ (if p.async then 1 else 0) +
        (if p.async then bit u.enable else 0) <
      2 ^ (p.dataWidth + if p.async then 1 else 0) := by
  have he := input_enable_field_bound p u
  have h := BusMultFamily.packWords_bounded
    [⟨p.dataWidth, u.ai⟩,
      ⟨if p.async then 1 else 0, if p.async then bit u.enable else 0⟩]
  simpa [BusMultFamily.packWords, Nat.mod_eq_of_lt he] using h

theorem inputTail_bits (p : Parameters) (u : Input) :
    (inputTail p u).bits =
      bit u.sync * 2 ^ (p.dataWidth + if p.async then 1 else 0) +
      ((u.ai % 2 ^ p.dataWidth) * 2 ^ (if p.async then 1 else 0) +
        (if p.async then bit u.enable else 0)) := by
  cases ha : p.async <;>
    simp [inputTail, inputTailWords, BusMultFamily.packWords, ha, input_bit_mod_two]

/-- A middle-field decoder independent of the recursive bus constructor. -/
theorem packed_middle_field (upper value low width tail : Nat)
    (hv : value < 2 ^ width) (hl : low < 2 ^ tail) :
    ((upper * 2 ^ (width + tail) + (value * 2 ^ tail + low)) /
      2 ^ tail) % 2 ^ width = value := by
  have group : upper * 2 ^ (width + tail) + (value * 2 ^ tail + low) =
      (upper * 2 ^ width + value) * 2 ^ tail + low := by
    simp [Nat.pow_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  rw [group]
  have hd : ((upper * 2 ^ width + value) * 2 ^ tail + low) / 2 ^ tail =
      upper * 2 ^ width + value := by
    rw [Nat.mul_comm (upper * 2 ^ width + value) (2 ^ tail),
      Nat.mul_add_div (Nat.two_pow_pos tail), Nat.div_eq_of_lt hl, Nat.add_zero]
  rw [hd]
  simp [Nat.add_mod, Nat.mod_eq_of_lt hv]

theorem inputTail_ai (p : Parameters) (u : Input) :
    unpackAi p (inputTail p u).bits = u.ai % 2 ^ p.dataWidth := by
  unfold unpackAi
  rw [inputTail_bits]
  exact packed_middle_field _ _ _ _ _
    (Nat.mod_lt _ (Nat.two_pow_pos _)) (input_enable_field_bound p u)

theorem inputTail_sync (p : Parameters) (u : Input) :
    unpackSync p (inputTail p u).bits = u.sync := by
  unfold unpackSync
  rw [inputTail_bits]
  have hh :
      (bit u.sync * 2 ^ (p.dataWidth + if p.async then 1 else 0) +
        ((u.ai % 2 ^ p.dataWidth) * 2 ^ (if p.async then 1 else 0) +
          (if p.async then bit u.enable else 0))) /
        2 ^ (p.dataWidth + if p.async then 1 else 0) = bit u.sync :=
    Casper.Blocks.CosinFamily.unpackHigh_packWords _ _ _ (input_low_field_bound p u)
  rw [hh, input_bit_mod_two, input_bit_test]

theorem inputTail_enable (p : Parameters) (u : Input) (ha : p.async = true) :
    unpackEnable (inputTail p u).bits = u.enable := by
  unfold unpackEnable
  rw [inputTail_bits]
  simp [ha, Nat.pow_succ, Nat.add_mod, Nat.mul_mod, input_bit_mod_two, input_bit_test]

/-- Both parent splits preserve lane-bus payloads modulo their declared widths
and recover every Boolean sideband exactly. No fit hypothesis is required. -/
theorem packedInput_roundtrip (p : Parameters) (u : Input) :
    ((packedInput p u).bits / 2 ^ sideWidth p) % 2 ^ p.dataWidth =
        u.bi % 2 ^ p.dataWidth ∧
    unpackAi p ((packedInput p u).bits % 2 ^ sideWidth p) = u.ai % 2 ^ p.dataWidth ∧
    unpackSync p ((packedInput p u).bits % 2 ^ sideWidth p) = u.sync ∧
    (p.async = true →
      unpackEnable ((packedInput p u).bits % 2 ^ sideWidth p) = u.enable) := by
  refine ⟨packedInput_bi p u, ?_, ?_, ?_⟩
  · rw [packedInput_tail]
    exact inputTail_ai p u
  · rw [packedInput_tail]
    exact inputTail_sync p u
  · intro ha
    rw [packedInput_tail]
    exact inputTail_enable p u ha

/-- The child alignment law is combined with both newly wired post-multiplier
pipelines. This replaces the baseline latency witness with the complete delay. -/
theorem multiplier_pipeline_alignment (c : Config) :
    c.multiplier.miscDelay = some c.multiplier.dataDelay ∧
    postMultiplierLatency c = postPipelineLatency c.source + conversionLatency c := by
  exact ⟨BusMultFamily.misc_aligned_with_data _ _ c.multiplierReady rfl, rfl⟩

theorem multiplier_resolve_fields (p : BusMultFamily.Params) (r : BusMultFamily.Resolved)
    (hr : BusMultFamily.resolve p = .ok (some r)) :
    ¬ (p.multLatency < 0) ∧
    (p.both = true → ¬ (p.addLatency < 0)) ∧
    (p.both = true → p.floatingPoint = false → ¬ (p.convLatency < 0)) ∧
    (∃ (ex : BusMultFamily.Expanded), ∃ af bf ls,
      BusMultFamily.expandFields (if p.both then BusMultFamily.Triplet.mk (ex.a.widths.scale 2) (ex.a.points.scale 0) (ex.a.types.scale 0) else ex.a) "a" = .ok af ∧
      BusMultFamily.expandFields (if p.both then BusMultFamily.Triplet.mk (ex.b.widths.scale 2) (ex.b.points.scale 0) (ex.b.types.scale 0) else ex.b) "b" = .ok bf ∧
      r = {
        parameters := p, lanes := ls, fieldsA := af, fieldsB := bf,
        replicationA := ex.duplicationA, replicationB := ex.duplicationB,
        replicaDelay := p.replicationLatency, inputDelay := p.inputLatency,
        multDelay := p.multLatency.toNat, extraDelay := p.extraLatency,
        addDelay := if p.both then p.addLatency.toNat else 0,
        convertDelay := if p.both && !p.floatingPoint then p.convLatency.toNat else 0,
        miscDelay := if p.misc then some p.miscLatency.toNat else none }) := by
  unfold BusMultFamily.resolve at hr
  cases h1 : BusMultFamily.validMatrices p
  · simp [h1] at hr
  simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr
  cases h2 : BusMultFamily.isPlaceholder p
  · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hr
    by_cases h3 : p.fanLatency < 0
    · simp [h3] at hr
    simp only [h3, ↓reduceIte] at hr
    by_cases h4 : p.maxFanout < 1
    · simp [h4] at hr
    simp only [h4, ↓reduceIte] at hr
    by_cases h5 : p.multLatency < 0
    · simp [h5] at hr
    simp only [h5, ↓reduceIte] at hr
    cases h6 : (p.both && decide (p.addLatency < 0))
    · simp only [h6, Bool.false_eq_true, ↓reduceIte] at hr
      cases h7 : (p.both && !p.floatingPoint && decide (p.convLatency < 0))
      · simp only [h7, Bool.false_eq_true, ↓reduceIte] at hr
        cases h8 : (p.both && p.pipelineCmultEn && p.embedded && decide (p.pipelineLatency < 0))
        · simp only [h8, Bool.false_eq_true, ↓reduceIte] at hr
          cases hs : BusMultFamily.initialSetup p with
          | error e => simp [hs] at hr
          | ok s =>
            simp only [hs] at hr
            cases he : BusMultFamily.expandParameters p s with
            | error e => simp [he] at hr
            | ok ex =>
              simp only [he] at hr
              cases ha : BusMultFamily.expandFields (if p.both then BusMultFamily.Triplet.mk (ex.a.widths.scale 2) (ex.a.points.scale 0) (ex.a.types.scale 0) else ex.a) "a" with
              | error e => simp [ha] at hr
              | ok af =>
                simp only [ha] at hr
                cases hb : BusMultFamily.expandFields (if p.both then BusMultFamily.Triplet.mk (ex.b.widths.scale 2) (ex.b.points.scale 0) (ex.b.types.scale 0) else ex.b) "b" with
                | error e => simp [hb] at hr
                | ok bf =>
                  simp only [hb] at hr
                  cases hl : BusMultFamily.buildLanes p ex af bf with
                  | error e => simp [hl] at hr
                  | ok ls =>
                    simp only [hl] at hr
                    cases h9 : BusMultFamily.validImplementation p
                    · simp [h9] at hr
                    simp only [h9, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr
                    cases h10 : (p.floatingPoint && (p.floatType == 2) && decide (p.expWidth < 2 ∨ p.fracWidth < 2))
                    · simp only [h10, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Option.some.injEq] at hr
                      refine ⟨h5, ?_, ?_, ex, af, bf, ls, ha, hb, hr.symm⟩
                      · intro hboth hadd
                        simp [hboth, hadd] at h6
                      · intro hboth hfp hconv
                        simp [hboth, hfp, hconv] at h7
                    · rw [h10] at hr
                      simp at hr
        · simp [h8] at hr
      · simp [h7] at hr
    · simp [h6] at hr
  · simp [h2] at hr


end Casper.TwiddleGeneralFamily
