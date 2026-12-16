import CasperLean.Blocks.DdsConfig

/-!
# Mixer integer request, upfront validation, alignment delays and resolution

At `6989d899ee09873333fdad1b6c182869bcfa027f`, `mixer_init.m` replaces the
baseline's non-aborting `errordlg` stream-count dialog with strict upfront
`validateattributes`, `dds_counter_params` and `InvalidBramLatency` checks
ahead of `munge_block`, `delete_lines` and child drawing. It forwards
`bram_latency` as `csp_latency` to `dds` (`CASPER-275`), inserts matching
`data_delay = max(0, bram_latency - 2)` or `coefficient_delay = max(0, 2 - bram_latency)`
Delays in oscillator mode so data/phase alignment stays invariant, and supports
`mult_latency = 0` via mixer-owned combinational `rcmult` children and sync
delay bypass (`CASPER-274`).
-/

namespace Casper.Mixer

structure Request where
  freqDiv : Int
  freq : Int
  nstreams : Int
  nBits : Int
  bramLatency : Int
  multLatency : Int
  deriving DecidableEq, Repr

/-- These defaults come from the enclosing generated library mask. -/
def maskDefault : Request := ⟨2, 2, 0, 4, 2, 4⟩

/-- The initializer supplies fallbacks for `n_bits`, `bram_latency`,
`mult_latency` and `init_version`, and no fallback for the first three fields. -/
def initializerDefaults : List (String × Int) :=
  [("n_bits", 8), ("bram_latency", 2), ("mult_latency", 3), ("init_version", 4)]

/-- `mixer_init.m` line 109 forwards `bram_latency` as `csp_latency` (`CASPER-275`). -/
def ddsRequest (p : Request) : Casper.Dds.Request :=
  ⟨p.freqDiv, p.freq, p.nstreams, p.nBits, p.bramLatency⟩

def counterStep (p : Request) : Int := Casper.Dds.counterStep (ddsRequest p)
def laneCount (p : Request) : Nat := p.nstreams.toNat
def bramLatencyNat (p : Request) : Nat := p.bramLatency.toNat
def multiplierLatency (p : Request) : Nat := p.multLatency.toNat

/-- Phase/data alignment delay inserted on `din<i>` in oscillator mode when
`bram_latency > 2` (`mixer_init.m` lines 82–87, `CASPER-275`). -/
def dataDelay (p : Request) : Nat :=
  if counterStep p = 0 then 0 else (p.bramLatency - 2).toNat

/-- Phase/data alignment delay inserted on `dds/<port>` in oscillator mode when
`bram_latency < 2` (`mixer_init.m` lines 82–87, `CASPER-275`). -/
def coeffDelay (p : Request) : Nat :=
  if counterStep p = 0 then 0 else (2 - p.bramLatency).toNat

/-- Total sync pipeline latency (`mixer_init.m` line 95): `mult_latency + data_delay`. -/
def syncLatency (p : Request) : Nat :=
  multiplierLatency p + dataDelay p

/-- Ordered, aborting validation errors in `mixer_init.m` lines 49–75 and
`dds_counter_params.m` lines 4–12. Every failure throws before `munge_block`,
`delete_lines` and any child drawing. -/
inductive ValidationError where
  | negativeStreams
  | nonpositiveBits
  | negativeFreq
  | nonpositiveDivisor
  | negativeBramLatency
  | negativeMultLatency
  | invalidStreamCount
  | invalidDivisor
  | zeroOscillatorBramLatency
  deriving DecidableEq, Repr

/-- Exact short-circuit scalar-integer validation matching `mixer_init.m:49-75`
and `dds_counter_params.m:4-12`. When `nstreams = 0`, no other parameter is
validated. When `counter_step = 0`, `bram_latency = 0` is accepted; when
`counter_step ≠ 0`, `bram_latency = 0` is rejected (`mixer_init:InvalidBramLatency`).
Nonnegative `mult_latency` (including `0`) is accepted (`CASPER-274`). -/
def validateRequest (p : Request) : Option ValidationError :=
  if p.nstreams < 0 then some .negativeStreams
  else if p.nstreams = 0 then none
  else if p.nBits ≤ 0 then some .nonpositiveBits
  else if p.freq < 0 then some .negativeFreq
  else if p.freqDiv ≤ 0 then some .nonpositiveDivisor
  else if p.bramLatency < 0 then some .negativeBramLatency
  else if p.multLatency < 0 then some .negativeMultLatency
  else if ¬ Casper.Dds.PowerOfTwo p.nstreams then some .invalidStreamCount
  else if ¬ Casper.Dds.PowerOfTwo p.freqDiv ∨ p.freqDiv < p.nstreams then some .invalidDivisor
  else if counterStep p ≠ 0 ∧ p.bramLatency = 0 then some .zeroOscillatorBramLatency
  else none

inductive Resolution where
  | emptyEarly
  | rejected (err : ValidationError)
  | constants
  | oscillators
  deriving DecidableEq, Repr

/-- Exhaustive scalar-integer classification in exact source order at `6989d899e`.
Zero streams clear the parent before checking the remaining parameters; invalid
requests are rejected upfront; all valid positive-stream requests resolve directly
to constant or oscillator hardware (including `mult_latency = 0`). -/
def resolve (p : Request) : Resolution :=
  match validateRequest p with
  | some err => .rejected err
  | none =>
      if p.nstreams = 0 then .emptyEarly
      else if counterStep p = 0 then .constants
      else .oscillators

theorem defaults_distinct :
    maskDefault = ⟨2, 2, 0, 4, 2, 4⟩ ∧
    initializerDefaults =
      [("n_bits", 8), ("bram_latency", 2), ("mult_latency", 3), ("init_version", 4)] :=
  ⟨rfl, rfl⟩

/-- `CASPER-275` positive contract: `mixer_init.m` forwards `bram_latency`
directly to `dds` as `csp_latency` rather than hardcoding `2`. -/
theorem dds_forwarded_fields (p : Request) :
    (ddsRequest p).freqDiv = p.freqDiv ∧
    (ddsRequest p).freq = p.freq ∧
    (ddsRequest p).numLo = p.nstreams ∧
    (ddsRequest p).nBits = p.nBits ∧
    (ddsRequest p).latency = p.bramLatency := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem counter_step_formula (p : Request) :
    counterStep p = Casper.Dds.floorMod (p.nstreams * p.freq) p.freqDiv := rfl

theorem lane_count_matches_dds (p : Request) :
    laneCount p = Casper.Dds.laneCount (ddsRequest p) := rfl

theorem empty_priority (p : Request) (h : p.nstreams = 0) :
    validateRequest p = none ∧ resolve p = .emptyEarly ∧ laneCount p = 0 := by
  simp [validateRequest, resolve, laneCount, h]

theorem negative_streams_rejected (p : Request) (h : p.nstreams < 0) :
    validateRequest p = some .negativeStreams ∧
    resolve p = .rejected .negativeStreams ∧ laneCount p = 0 := by
  have hz : p.nstreams.toNat = 0 := by omega
  simp [validateRequest, resolve, laneCount, h, hz]

/-- `CASPER-215` positive contract: positive-stream requests with `n_bits ≤ 0`
are rejected upfront by `validateattributes(n_bits, ..., positive)` before
`munge_block`, `delete_lines` or child creation. -/
theorem zero_width_rejected (p : Request) (hn : 0 < p.nstreams) (hb : p.nBits ≤ 0) :
    validateRequest p = some .nonpositiveBits ∧
    resolve p = .rejected .nonpositiveBits := by
  simp [validateRequest, resolve, show ¬ p.nstreams < 0 by omega,
    show p.nstreams ≠ 0 by omega, hb]

/-- `CASPER-362` positive contract: exact short-circuit validation order for every
invalid scalar-integer parameter class in `mixer_init.m:49-75`. -/
theorem validation_order_exact (p : Request) :
    (p.nstreams < 0 → validateRequest p = some .negativeStreams) ∧
    (p.nstreams = 0 → validateRequest p = none) ∧
    (0 < p.nstreams → p.nBits ≤ 0 → validateRequest p = some .nonpositiveBits) ∧
    (0 < p.nstreams → 0 < p.nBits → p.freq < 0 → validateRequest p = some .negativeFreq) ∧
    (0 < p.nstreams → 0 < p.nBits → 0 ≤ p.freq → p.freqDiv ≤ 0 →
      validateRequest p = some .nonpositiveDivisor) ∧
    (0 < p.nstreams → 0 < p.nBits → 0 ≤ p.freq → 0 < p.freqDiv → p.bramLatency < 0 →
      validateRequest p = some .negativeBramLatency) ∧
    (0 < p.nstreams → 0 < p.nBits → 0 ≤ p.freq → 0 < p.freqDiv → 0 ≤ p.bramLatency →
      p.multLatency < 0 → validateRequest p = some .negativeMultLatency) ∧
    (0 < p.nstreams → 0 < p.nBits → 0 ≤ p.freq → 0 < p.freqDiv → 0 ≤ p.bramLatency →
      0 ≤ p.multLatency → ¬ Casper.Dds.PowerOfTwo p.nstreams →
      validateRequest p = some .invalidStreamCount) ∧
    (0 < p.nstreams → 0 < p.nBits → 0 ≤ p.freq → 0 < p.freqDiv → 0 ≤ p.bramLatency →
      0 ≤ p.multLatency → Casper.Dds.PowerOfTwo p.nstreams →
      (¬ Casper.Dds.PowerOfTwo p.freqDiv ∨ p.freqDiv < p.nstreams) →
      validateRequest p = some .invalidDivisor) ∧
    (0 < p.nstreams → 0 < p.nBits → 0 ≤ p.freq → Casper.Dds.PowerOfTwo p.nstreams →
      Casper.Dds.PowerOfTwo p.freqDiv → p.nstreams ≤ p.freqDiv → 0 ≤ p.multLatency →
      counterStep p ≠ 0 → p.bramLatency = 0 →
      validateRequest p = some .zeroOscillatorBramLatency) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; simp [validateRequest, h]
  · intro h; simp [validateRequest, h]
  · intro h1 h2
    simp [validateRequest, show ¬ p.nstreams < 0 by omega, show p.nstreams ≠ 0 by omega, h2]
  · intro h1 h2 h3
    simp [validateRequest, show ¬ p.nstreams < 0 by omega, show p.nstreams ≠ 0 by omega,
      show ¬ p.nBits ≤ 0 by omega, h3]
  · intro h1 h2 h3 h4
    simp [validateRequest, show ¬ p.nstreams < 0 by omega, show p.nstreams ≠ 0 by omega,
      show ¬ p.nBits ≤ 0 by omega, show ¬ p.freq < 0 by omega, h4]
  · intro h1 h2 h3 h4 h5
    simp [validateRequest, show ¬ p.nstreams < 0 by omega, show p.nstreams ≠ 0 by omega,
      show ¬ p.nBits ≤ 0 by omega, show ¬ p.freq < 0 by omega, show ¬ p.freqDiv ≤ 0 by omega, h5]
  · intro h1 h2 h3 h4 h5 h6
    simp [validateRequest, show ¬ p.nstreams < 0 by omega, show p.nstreams ≠ 0 by omega,
      show ¬ p.nBits ≤ 0 by omega, show ¬ p.freq < 0 by omega, show ¬ p.freqDiv ≤ 0 by omega,
      show ¬ p.bramLatency < 0 by omega, h6]
  · intro h1 h2 h3 h4 h5 h6 h7
    simp [validateRequest, show ¬ p.nstreams < 0 by omega, show p.nstreams ≠ 0 by omega,
      show ¬ p.nBits ≤ 0 by omega, show ¬ p.freq < 0 by omega, show ¬ p.freqDiv ≤ 0 by omega,
      show ¬ p.bramLatency < 0 by omega, show ¬ p.multLatency < 0 by omega, h7]
  · intro h1 h2 h3 h4 h5 h6 h7 h8
    simp [validateRequest, show ¬ p.nstreams < 0 by omega, show p.nstreams ≠ 0 by omega,
      show ¬ p.nBits ≤ 0 by omega, show ¬ p.freq < 0 by omega, show ¬ p.freqDiv ≤ 0 by omega,
      show ¬ p.bramLatency < 0 by omega, show ¬ p.multLatency < 0 by omega, h7, h8]
  · intro h1 h2 h3 h4 h5 h6 h7 h8 h9
    have hd : 0 < p.freqDiv := h5.1
    simp [validateRequest, show ¬ p.nstreams < 0 by omega, show p.nstreams ≠ 0 by omega,
      show ¬ p.nBits ≤ 0 by omega, show ¬ p.freq < 0 by omega, show ¬ p.freqDiv ≤ 0 by omega,
      show ¬ p.multLatency < 0 by omega, h4, h5, show ¬ p.freqDiv < p.nstreams by omega, h8, h9]

theorem valid_positive_iff (p : Request) :
    validateRequest p = none ∧ 0 < p.nstreams ↔
      0 < p.nstreams ∧ 0 < p.nBits ∧ 0 ≤ p.freq ∧
      Casper.Dds.PowerOfTwo p.nstreams ∧ Casper.Dds.PowerOfTwo p.freqDiv ∧
      p.nstreams ≤ p.freqDiv ∧ 0 ≤ p.bramLatency ∧ 0 ≤ p.multLatency ∧
      (counterStep p = 0 ∨ 0 < p.bramLatency) := by
  constructor
  · rintro ⟨hv, hp⟩
    unfold validateRequest at hv
    simp only [show ¬ p.nstreams < 0 by omega, show p.nstreams ≠ 0 by omega, ↓reduceIte] at hv
    split at hv; · cases hv
    split at hv; · cases hv
    split at hv; · cases hv
    split at hv; · cases hv
    split at hv; · cases hv
    split at hv; · cases hv
    split at hv; · cases hv
    split at hv; · cases hv
    rename_i hnb hf hfd hbl hml hpn hpd hosc
    have hpd' : Casper.Dds.PowerOfTwo p.freqDiv ∧ p.nstreams ≤ p.freqDiv := by
      constructor
      · by_contra h; exact hpd (Or.inl h)
      · by_contra h; exact hpd (Or.inr (by omega))
    have hbram : counterStep p = 0 ∨ 0 < p.bramLatency := by
      by_cases hs : counterStep p = 0
      · exact Or.inl hs
      · exact Or.inr (by
          by_contra hb
          exact hosc ⟨hs, by omega⟩)
    exact ⟨hp, by omega, by omega, of_not_not hpn, hpd'.1, hpd'.2, by omega, by omega, hbram⟩
  · rintro ⟨hp, hnb, hf, hpn, hpd, hle, hbl, hml, hbram⟩
    have hd : 0 < p.freqDiv := hpd.1
    have hosc : ¬ (counterStep p ≠ 0 ∧ p.bramLatency = 0) := by
      rcases hbram with hs | hb
      · exact fun h => h.1 hs
      · exact fun h => by omega
    refine ⟨?_, hp⟩
    simp [validateRequest, show ¬ p.nstreams < 0 by omega, show p.nstreams ≠ 0 by omega,
      show ¬ p.nBits ≤ 0 by omega, show ¬ p.freq < 0 by omega, show ¬ p.freqDiv ≤ 0 by omega,
      show ¬ p.bramLatency < 0 by omega, show ¬ p.multLatency < 0 by omega,
      hpn, hpd, show ¬ p.freqDiv < p.nstreams by omega, hosc]

theorem positive_lane_count (p : Request) (hn : 0 < p.nstreams) :
    0 < laneCount p ∧ (laneCount p : Int) = p.nstreams := by
  unfold laneCount; omega

theorem nonpositive_no_data_lanes (p : Request) (hn : p.nstreams ≤ 0) :
    laneCount p = 0 := by unfold laneCount; omega

theorem multiplier_latency_exact (p : Request) (hl : 0 ≤ p.multLatency) :
    (multiplierLatency p : Int) = p.multLatency := by
  unfold multiplierLatency; omega

theorem bram_latency_exact (p : Request) (hl : 0 ≤ p.bramLatency) :
    (bramLatencyNat p : Int) = p.bramLatency := by
  unfold bramLatencyNat; omega

theorem empty_resolution_iff (p : Request) :
    resolve p = .emptyEarly ↔ p.nstreams = 0 := by
  constructor
  · intro h
    unfold resolve at h
    cases hv : validateRequest p with
    | some e => simp [hv] at h
    | none =>
        simp only [hv] at h
        by_cases h0 : p.nstreams = 0
        · exact h0
        · by_cases hs : counterStep p = 0 <;> simp [h0, hs] at h
  · intro h
    exact (empty_priority p h).2.1

theorem resolve_rejected_iff (p : Request) (err : ValidationError) :
    resolve p = .rejected err ↔ validateRequest p = some err := by
  unfold resolve
  cases validateRequest p with
  | some e => simp
  | none =>
      by_cases h0 : p.nstreams = 0
      · simp [h0]
      · by_cases hs : counterStep p = 0 <;> simp [h0, hs]

/-- Every resolved constant mixer request satisfies all upfront invariants and
also resolves as `.constants` in `Casper.Dds`. -/
theorem constant_resolution_facts (p : Request) (h : resolve p = .constants) :
    0 < p.nstreams ∧ 0 < p.nBits ∧ 0 ≤ p.freq ∧
    Casper.Dds.PowerOfTwo p.nstreams ∧ Casper.Dds.PowerOfTwo p.freqDiv ∧
    p.nstreams ≤ p.freqDiv ∧ 0 ≤ p.bramLatency ∧ 0 ≤ p.multLatency ∧
    counterStep p = 0 ∧ Casper.Dds.resolve (ddsRequest p) = .constants := by
  unfold resolve at h
  cases hv : validateRequest p with
  | some e => simp [hv] at h
  | none =>
      simp only [hv] at h
      split at h
      · cases h
      · split at h
        · rename_i h0 hs
          have hp : 0 < p.nstreams := by
            by_contra hn
            have hlt : p.nstreams < 0 := by omega
            have := (negative_streams_rejected p hlt).1
            rw [hv] at this; cases this
          have hvp := (valid_positive_iff p).1 ⟨hv, hp⟩
          have hd : Casper.Dds.resolve (ddsRequest p) = .constants := by
            apply Casper.Dds.constant_resolution
            apply (Casper.Dds.constant_branch_iff (ddsRequest p)).2
            exact ⟨hp, hvp.2.1, hvp.2.2.1, hvp.2.2.2.1, hvp.2.2.2.2.1, hvp.2.2.2.2.2.1, hs⟩
          exact ⟨hp, hvp.2.1, hvp.2.2.1, hvp.2.2.2.1, hvp.2.2.2.2.1, hvp.2.2.2.2.2.1,
            hvp.2.2.2.2.2.2.1, hvp.2.2.2.2.2.2.2.1, hs, hd⟩
        · cases h

/-- Every resolved oscillator mixer request satisfies all upfront invariants
(including `0 < p.bramLatency` and `0 ≤ p.multLatency`), satisfies
`Casper.Dds.OscillatorDomain`, and resolves as `.oscillators` in `Casper.Dds`. -/
theorem oscillator_resolution_facts (p : Request) (h : resolve p = .oscillators) :
    0 < p.nstreams ∧ 0 < p.nBits ∧ 0 ≤ p.freq ∧
    Casper.Dds.PowerOfTwo p.nstreams ∧ Casper.Dds.PowerOfTwo p.freqDiv ∧
    p.nstreams ≤ p.freqDiv ∧ 0 < p.bramLatency ∧ 0 ≤ p.multLatency ∧
    counterStep p ≠ 0 ∧ Casper.Dds.OscillatorDomain (ddsRequest p) ∧
    Casper.Dds.resolve (ddsRequest p) = .oscillators := by
  unfold resolve at h
  cases hv : validateRequest p with
  | some e => simp [hv] at h
  | none =>
      simp only [hv] at h
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i h0 hs
          have hp : 0 < p.nstreams := by
            by_contra hn
            have hlt : p.nstreams < 0 := by omega
            have := (negative_streams_rejected p hlt).1
            rw [hv] at this; cases this
          have hvp := (valid_positive_iff p).1 ⟨hv, hp⟩
          have hbl : 0 < p.bramLatency := by
            rcases hvp.2.2.2.2.2.2.2.2 with hs0 | hb
            · exact absurd hs0 hs
            · exact hb
          have hdom : Casper.Dds.OscillatorDomain (ddsRequest p) :=
            ⟨hvp.2.2.2.2.1, hvp.2.1, hbl⟩
          have hd : Casper.Dds.resolve (ddsRequest p) = .oscillators := by
            apply Casper.Dds.oscillator_resolution
            apply (Casper.Dds.oscillator_branch_iff (ddsRequest p)).2
            exact ⟨hp, hvp.2.1, hvp.2.2.1, hvp.2.2.2.1, hvp.2.2.2.2.1, hvp.2.2.2.2.2.1, hs, hbl⟩
          exact ⟨hp, hvp.2.1, hvp.2.2.1, hvp.2.2.2.1, hvp.2.2.2.2.1, hvp.2.2.2.2.2.1,
            hbl, hvp.2.2.2.2.2.2.2.1, hs, hdom, hd⟩

theorem constants_resolution (p : Request)
    (h1 : 0 < p.nstreams) (h2 : 0 < p.nBits) (h3 : 0 ≤ p.freq)
    (h4 : Casper.Dds.PowerOfTwo p.nstreams) (h5 : Casper.Dds.PowerOfTwo p.freqDiv)
    (h6 : p.nstreams ≤ p.freqDiv) (h7 : 0 ≤ p.bramLatency) (h8 : 0 ≤ p.multLatency)
    (hs : counterStep p = 0) :
    resolve p = .constants := by
  have hv := ((valid_positive_iff p).2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, Or.inl hs⟩).1
  simp [resolve, hv, show p.nstreams ≠ 0 by omega, hs]

theorem oscillators_resolution (p : Request)
    (h1 : 0 < p.nstreams) (h2 : 0 < p.nBits) (h3 : 0 ≤ p.freq)
    (h4 : Casper.Dds.PowerOfTwo p.nstreams) (h5 : Casper.Dds.PowerOfTwo p.freqDiv)
    (h6 : p.nstreams ≤ p.freqDiv) (h7 : 0 < p.bramLatency) (h8 : 0 ≤ p.multLatency)
    (hs : counterStep p ≠ 0) :
    resolve p = .oscillators := by
  have hv := ((valid_positive_iff p).2 ⟨h1, h2, h3, h4, h5, h6, le_of_lt h7, h8, Or.inr h7⟩).1
  simp [resolve, hv, show p.nstreams ≠ 0 by omega, hs]

/-- `CASPER-275` positive contract: oscillating requests with `bram_latency = 0`
are rejected upfront (`mixer_init:InvalidBramLatency`). -/
theorem oscillator_zero_bram_rejected (p : Request)
    (h1 : 0 < p.nstreams) (h2 : 0 < p.nBits) (h3 : 0 ≤ p.freq)
    (h4 : Casper.Dds.PowerOfTwo p.nstreams) (h5 : Casper.Dds.PowerOfTwo p.freqDiv)
    (h6 : p.nstreams ≤ p.freqDiv) (h7 : 0 ≤ p.multLatency)
    (hs : counterStep p ≠ 0) (hb : p.bramLatency = 0) :
    validateRequest p = some .zeroOscillatorBramLatency ∧
    resolve p = .rejected .zeroOscillatorBramLatency := by
  have hv := (validation_order_exact p).2.2.2.2.2.2.2.2.2 h1 h2 h3 h4 h5 h6 h7 hs hb
  exact ⟨hv, (resolve_rejected_iff p .zeroOscillatorBramLatency).2 hv⟩

/-- `CASPER-275` positive contract: constant-mode requests accept `bram_latency = 0`
and all nonnegative `bram_latency`, with zero alignment delays. -/
theorem constant_zero_bram_allowed (p : Request) (h : resolve p = .constants) (bram : Nat) :
    resolve { p with bramLatency := bram } = .constants ∧
    dataDelay { p with bramLatency := bram } = 0 ∧
    coeffDelay { p with bramLatency := bram } = 0 := by
  have hf := constant_resolution_facts p h
  have hstep : counterStep { p with bramLatency := bram } = 0 := hf.2.2.2.2.2.2.2.2.1
  refine ⟨constants_resolution _ hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.1
    hf.2.2.2.2.2.1 (by dsimp; omega) hf.2.2.2.2.2.2.2.1 hstep, ?_, ?_⟩
  · simp [dataDelay, hstep]
  · simp [coeffDelay, hstep]

theorem constant_delays_zero (p : Request) (hs : counterStep p = 0) :
    dataDelay p = 0 ∧ coeffDelay p = 0 ∧ syncLatency p = multiplierLatency p := by
  simp [dataDelay, coeffDelay, syncLatency, hs]

/-- `CASPER-275` alignment invariant: for every valid oscillating request with
any `bram_latency ≥ 1`, the sum of DDS lookup latency and coefficient delay
always equals `data_delay + 2`, at most one alignment delay is nonzero, and
`sync_latency = mult_latency + data_delay` tracks the data path identically. -/
theorem phase_data_alignment_invariant (p : Request) (h : resolve p = .oscillators) :
    bramLatencyNat p + coeffDelay p = dataDelay p + 2 ∧
    (dataDelay p = 0 ∨ coeffDelay p = 0) ∧
    syncLatency p = multiplierLatency p + dataDelay p ∧
    bramLatencyNat p + coeffDelay p + multiplierLatency p = syncLatency p + 2 ∧
    (p.bramLatency = 1 → dataDelay p = 0 ∧ coeffDelay p = 1) ∧
    (p.bramLatency = 2 → dataDelay p = 0 ∧ coeffDelay p = 0) ∧
    (2 < p.bramLatency → dataDelay p = bramLatencyNat p - 2 ∧ coeffDelay p = 0) := by
  have hf := oscillator_resolution_facts p h
  have hbl := hf.2.2.2.2.2.2.1
  have hs := hf.2.2.2.2.2.2.2.2.1
  unfold syncLatency bramLatencyNat dataDelay coeffDelay
  simp only [hs, ↓reduceIte]
  refine ⟨by omega, by omega, trivial, by omega, ?_, ?_, ?_⟩
  · intro hb; omega
  · intro hb; omega
  · intro hb; omega

/-- `CASPER-274` positive contract: setting `mult_latency = 0` on any valid
constant or oscillator request resolves cleanly (never an `rcmult` port error). -/
theorem zero_mult_latency_resolved (p : Request) :
    (resolve p = .constants → resolve { p with multLatency := 0 } = .constants) ∧
    (resolve p = .oscillators → resolve { p with multLatency := 0 } = .oscillators) := by
  constructor
  · intro h
    have hf := constant_resolution_facts p h
    exact constants_resolution _ hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.1
      hf.2.2.2.2.2.1 hf.2.2.2.2.2.2.1 (by dsimp; omega) hf.2.2.2.2.2.2.2.2.1
  · intro h
    have hf := oscillator_resolution_facts p h
    exact oscillators_resolution _ hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2.1
      hf.2.2.2.2.2.1 hf.2.2.2.2.2.2.1 (by dsimp; omega) hf.2.2.2.2.2.2.2.2.1

/-- No scalar integer request is silently omitted from the classification. -/
theorem resolve_partition (p : Request) :
    resolve p = .emptyEarly ∨ (∃ err, resolve p = .rejected err) ∨
    resolve p = .constants ∨ resolve p = .oscillators := by
  cases h : resolve p with
  | emptyEarly => exact Or.inl rfl
  | rejected e => exact Or.inr (Or.inl ⟨e, rfl⟩)
  | constants => exact Or.inr (Or.inr (Or.inl rfl))
  | oscillators => exact Or.inr (Or.inr (Or.inr rfl))

theorem valid_positive_complete (p : Request) (hv : validateRequest p = none)
    (hp : 0 < p.nstreams) :
    resolve p = .constants ∨ resolve p = .oscillators := by
  by_cases hs : counterStep p = 0
  · exact Or.inl (by simp [resolve, hv, show p.nstreams ≠ 0 by omega, hs])
  · exact Or.inr (by simp [resolve, hv, show p.nstreams ≠ 0 by omega, hs])

theorem mask_default_empty : resolve maskDefault = .emptyEarly := by decide

/-- Productive valid constant request for every power-of-two stream count
`2^laneBits`, positive width `bits + 1`, nonnegative `bram`, and nonnegative
`latency` (including `0`). -/
theorem source_constant_witness (laneBits bits bram latency : Nat) :
    resolve ⟨(2 : Int) ^ laneBits, 0, (2 : Int) ^ laneBits, bits + 1, bram, latency⟩ =
      .constants := by
  have hpowN := Casper.Dds.powerOfTwo_pow laneBits
  apply constants_resolution
  · exact hpowN.1
  · dsimp; omega
  · dsimp; omega
  · exact hpowN
  · exact hpowN
  · exact le_refl _
  · dsimp; omega
  · dsimp; omega
  · simp [counterStep, ddsRequest, Casper.Dds.counterStep,
      Casper.Dds.floorMod_nonnegative_divisor _ _ (le_of_lt hpowN.1)]

/-- Productive valid oscillator request for every power-of-two stream count
`2^laneBits`, positive width `bits + 1`, positive BRAM latency `bram + 1`, and
nonnegative multiplier latency `latency` (including `0`). -/
theorem source_oscillator_witness (laneBits bits bram latency : Nat) :
    Casper.Dds.OscillatorDomain
      (ddsRequest ⟨(2 : Int) ^ (laneBits + 1), 1, (2 : Int) ^ laneBits, bits + 1,
        bram + 1, latency⟩) ∧
    resolve ⟨(2 : Int) ^ (laneBits + 1), 1, (2 : Int) ^ laneBits, bits + 1,
      bram + 1, latency⟩ = .oscillators := by
  let p : Request :=
    ⟨(2 : Int) ^ (laneBits + 1), 1, (2 : Int) ^ laneBits, bits + 1, bram + 1, latency⟩
  have hpowN := Casper.Dds.powerOfTwo_pow laneBits
  have hpowD := Casper.Dds.powerOfTwo_pow (laneBits + 1)
  have hlt : (2 : Int) ^ laneBits < (2 : Int) ^ (laneBits + 1) := by
    have hpos : (0 : Int) < (2 : Int) ^ laneBits := by positivity
    rw [pow_succ]; omega
  have hdom : Casper.Dds.OscillatorDomain (ddsRequest p) :=
    ⟨hpowD, by dsimp [p, ddsRequest]; omega, by dsimp [p, ddsRequest]; omega⟩
  refine ⟨hdom, oscillators_resolution p hpowN.1 (by dsimp [p]; omega) (by dsimp [p]; omega)
    hpowN hpowD (le_of_lt hlt) (by dsimp [p]; omega) (by dsimp [p]; omega) ?_⟩
  change Casper.Dds.floorMod (((2 : Int) ^ laneBits) * 1) ((2 : Int) ^ (laneBits + 1)) ≠ 0
  rw [Casper.Dds.floorMod_nonnegative_divisor _ _ (le_of_lt hpowD.1), mul_one,
    Int.emod_eq_of_lt (le_of_lt hpowN.1) hlt]
  exact ne_of_gt hpowN.1

/-- Concrete witnesses exercising every `ValidationError` branch in exact source
order plus zero-latency constant/oscillator acceptance (`CASPER-215`, `CASPER-274`,
`CASPER-275`, `CASPER-362`). -/
theorem invalid_requests_rejected_witnesses :
    resolve ⟨4, 1, -1, 8, 2, 3⟩ = .rejected .negativeStreams ∧
    resolve ⟨4, 1, 0, -1, -2, -3⟩ = .emptyEarly ∧
    resolve ⟨8, 1, 2, 0, 2, 3⟩ = .rejected .nonpositiveBits ∧
    resolve ⟨8, -1, 2, 8, 2, 3⟩ = .rejected .negativeFreq ∧
    resolve ⟨0, 0, 1, 8, 2, 3⟩ = .rejected .nonpositiveDivisor ∧
    resolve ⟨8, 1, 2, 8, -1, 3⟩ = .rejected .negativeBramLatency ∧
    resolve ⟨8, 1, 2, 8, 2, -1⟩ = .rejected .negativeMultLatency ∧
    resolve ⟨8, 1, 3, 8, 2, 3⟩ = .rejected .invalidStreamCount ∧
    resolve ⟨6, 1, 2, 8, 2, 3⟩ = .rejected .invalidDivisor ∧
    resolve ⟨2, 1, 4, 8, 2, 3⟩ = .rejected .invalidDivisor ∧
    resolve ⟨8, 1, 2, 8, 0, 3⟩ = .rejected .zeroOscillatorBramLatency ∧
    resolve ⟨4, 2, 4, 10, 0, 0⟩ = .constants ∧
    resolve ⟨8, 1, 1, 10, 1, 0⟩ = .oscillators ∧
    resolve ⟨8, 1, 1, 10, 5, 0⟩ = .oscillators := by decide

/-- Regression and mask-test fixtures from `tester_input.txt:28` (`mixer_test`)
and `test_oscillator_masks.m:211-252` (`testMixerLookupLatency`). -/
def fixtures : List (String × Request) :=
  [("mixer_test", ⟨8, 1, 4, 10, 2, 3⟩),
   ("testMixerLookupLatency_bram2", ⟨8, 1, 1, 10, 2, 3⟩),
   ("testMixerLookupLatency_bram5", ⟨8, 1, 1, 10, 5, 3⟩)]

theorem fixtures_valid :
    fixtures =
      [("mixer_test", ⟨8, 1, 4, 10, 2, 3⟩),
       ("testMixerLookupLatency_bram2", ⟨8, 1, 1, 10, 2, 3⟩),
       ("testMixerLookupLatency_bram5", ⟨8, 1, 1, 10, 5, 3⟩)] ∧
    fixtures.map (fun f => resolve f.2) = [.oscillators, .oscillators, .oscillators] ∧
    fixtures.map (fun f => dataDelay f.2) = [0, 0, 3] ∧
    fixtures.map (fun f => coeffDelay f.2) = [0, 0, 0] ∧
    fixtures.map (fun f => syncLatency f.2) = [3, 3, 6] := by decide

end Casper.Mixer
