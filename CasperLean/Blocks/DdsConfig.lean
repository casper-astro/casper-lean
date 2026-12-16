import CasperLean.Blocks.LoOscConfig

/-!
# DDS source request, upfront validation, counter arithmetic and resolved partition

At `6989d899ee09873333fdad1b6c182869bcfa027f`, `dds_init.m` replaces the
baseline's non-aborting `errordlg` diagnostics with strict upfront
`validateattributes` and `dds_counter_params` checks ahead of `munge_block`,
`delete_lines` and any child creation. Every scalar-integer request is
classified exhaustively: `num_lo = 0` clears early without validating the other
parameters; invalid requests are rejected upfront; all valid positive-lane
requests resolve directly to either constant or oscillator hardware.
-/

namespace Casper.Dds

structure Request where
  freqDiv : Int
  freq : Int
  numLo : Int
  nBits : Int
  latency : Int
  deriving DecidableEq, Repr

def maskDefault : Request := ⟨4, 1, 0, 8, 2⟩

def initializerDefaults : List (String × Int) :=
  [("num_lo", 1), ("n_bits", 8), ("latency", 2), ("init_version", 4)]

/-- MATLAB floor remainder, including `mod(a, 0) = a`. For a negative divisor
the sign is the divisor's, unlike Lean's nonnegative Euclidean remainder. -/
def floorMod (a b : Int) : Int :=
  if b < 0 then -((-a) % (-b)) else a % b

def laneCount (p : Request) : Nat := p.numLo.toNat
def phaseStep (p : Request) : Int := floorMod p.freq p.freqDiv
def counterStep (p : Request) : Int := floorMod (p.numLo * p.freq) p.freqDiv
def counterStart (p : Request) (lane : Nat) : Int :=
  floorMod ((lane : Int) * p.freq) p.freqDiv

/-- Iterative modular phase accumulator matching `dds_init.m` lines 80 and
109-116, avoiding uint64 overflow when `phase_index + phase_step` would wrap. -/
def phaseAccum (p : Request) : Nat → Int
  | 0 => 0
  | lane + 1 =>
      let prev := phaseAccum p lane
      let step := phaseStep p
      if p.freqDiv ≤ 0 then prev + step
      else if prev > (p.freqDiv - 1) - step then prev - ((p.freqDiv - 1) - step) - 1
      else prev + step

/-- Exact expression formatter matching `dds_integer_expression.m`: preserves
wide integer values above `flintmax = 2^53` via high/low 32-bit `uint64` words. -/
def flintmax : Nat := 9007199254740992

def ddsIntegerExpression (v : Nat) (isInt : Bool) : String :=
  if isInt && v > flintmax then
    let high := v / 2 ^ 32
    let low := v % 2 ^ 32
    "bitor(bitshift(uint64(" ++ toString high ++ "),32),uint64(" ++ toString low ++ "))"
  else
    toString v

/-- Exact log2 width used after `PowerOfTwo p.freqDiv` is validated. -/
def widthGuess (p : Request) : Nat := Nat.log2 p.freqDiv.toNat

def PowerOfTwo (n : Int) : Prop :=
  0 < n ∧ n = (2 : Int) ^ Nat.log2 n.toNat

instance (n : Int) : Decidable (PowerOfTwo n) :=
  inferInstanceAs (Decidable (0 < n ∧ n = (2 : Int) ^ Nat.log2 n.toNat))

/-- Ordered, aborting validation errors in `dds_init.m` lines 51-67 and
`dds_counter_params.m` lines 4-12. Every failure throws before `munge_block`,
`delete_lines` and child drawing. -/
inductive ValidationError where
  | negativeLanes
  | nonpositiveBits
  | negativeFreq
  | nonpositiveDivisor
  | invalidLaneCount
  | invalidDivisor
  | nonpositiveLatency
  deriving DecidableEq, Repr

/-- Exact short-circuit scalar-integer validation matching `dds_init.m:51-67`
and `dds_counter_params.m:4-12`. When `numLo = 0`, no other parameter is
validated. In the constant branch (`counterStep = 0`), `latency` is not
validated. -/
def validateRequest (p : Request) : Option ValidationError :=
  if p.numLo < 0 then some .negativeLanes
  else if p.numLo = 0 then none
  else if p.nBits ≤ 0 then some .nonpositiveBits
  else if p.freq < 0 then some .negativeFreq
  else if p.freqDiv ≤ 0 then some .nonpositiveDivisor
  else if ¬ PowerOfTwo p.numLo then some .invalidLaneCount
  else if ¬ PowerOfTwo p.freqDiv ∨ p.freqDiv < p.numLo then some .invalidDivisor
  else if counterStep p ≠ 0 ∧ p.latency ≤ 0 then some .nonpositiveLatency
  else none

inductive Branch where
  | cleared
  | rejected (err : ValidationError)
  | constants
  | oscillators
  deriving DecidableEq, Repr

def branch (p : Request) : Branch :=
  match validateRequest p with
  | some err => .rejected err
  | none =>
      if p.numLo = 0 then .cleared
      else if counterStep p = 0 then .constants
      else .oscillators

def hasSync (p : Request) : Bool := branch p == .oscillators

/-- Child metadata before `lo_osc`'s `counter_width < 3` rewrite. -/
def oscillatorRaw (p : Request) (lane : Nat) : Casper.Blocks.LoOscFamily.RawConfig :=
  ⟨p.nBits, widthGuess p, counterStart p lane, counterStep p, p.latency⟩

/-- Validated oscillator word domain: positive power-of-two divisor, positive
output width, and positive oscillator lookup latency (`validateattributes`
requires `'positive'` for `counter_step ~= 0`). -/
def OscillatorDomain (p : Request) : Prop :=
  PowerOfTwo p.freqDiv ∧ 0 < p.nBits ∧ 0 < p.latency

instance (p : Request) : Decidable (OscillatorDomain p) :=
  inferInstanceAs (Decidable (PowerOfTwo p.freqDiv ∧ 0 < p.nBits ∧ 0 < p.latency))

inductive Resolution where
  | emptyEarly
  | rejected (err : ValidationError)
  | constants
  | oscillators
  deriving DecidableEq, Repr

/-- Total classification of every scalar-integer request at `6989d899e`.
Because upfront validation enforces all width, power-of-two, divisor-size and
oscillator-latency invariants before drawing, every valid positive-lane request
resolves directly to hardware constants or oscillators. -/
def resolve (p : Request) : Resolution :=
  match branch p with
  | .cleared => .emptyEarly
  | .rejected err => .rejected err
  | .constants => .constants
  | .oscillators => .oscillators

theorem floorMod_nonnegative_divisor (a b : Int) (hb : 0 ≤ b) :
    floorMod a b = a % b := by
  simp [floorMod, show ¬ b < 0 by omega]

theorem floorMod_zero (a : Int) : floorMod a 0 = a := by
  simp [floorMod]

theorem floorMod_negative (a b : Int) (hb : b < 0) :
    floorMod a b = -((-a) % (-b)) := by simp [floorMod, hb]

theorem defaults_distinct :
    maskDefault = ⟨4, 1, 0, 8, 2⟩ ∧
    initializerDefaults =
      [("num_lo", 1), ("n_bits", 8), ("latency", 2), ("init_version", 4)] :=
  ⟨rfl, rfl⟩

theorem empty_priority (p : Request) (h : p.numLo = 0) :
    validateRequest p = none ∧ branch p = .cleared ∧ resolve p = .emptyEarly ∧
    laneCount p = 0 ∧ hasSync p = false := by
  simp [validateRequest, branch, resolve, laneCount, hasSync, h]

theorem negative_lanes_rejected (p : Request) (h : p.numLo < 0) :
    validateRequest p = some .negativeLanes ∧
    branch p = .rejected .negativeLanes ∧
    resolve p = .rejected .negativeLanes ∧
    laneCount p = 0 ∧ hasSync p = false := by
  have hz : p.numLo.toNat = 0 := by omega
  simp [validateRequest, branch, resolve, laneCount, hasSync, h, hz]

/-- CASPER-215 positive contract: positive-lane requests with zero or negative
output width are rejected upfront by `validateattributes(n_bits, ..., positive)`
before `munge_block`, `delete_lines` or child creation. -/
theorem zero_width_rejected (p : Request) (hl : 0 < p.numLo) (hw : p.nBits ≤ 0) :
    validateRequest p = some .nonpositiveBits ∧
    branch p = .rejected .nonpositiveBits ∧
    resolve p = .rejected .nonpositiveBits := by
  have h1 : ¬ p.numLo < 0 := by omega
  have h2 : p.numLo ≠ 0 := by omega
  simp [validateRequest, branch, resolve, h1, h2, hw]

/-- CASPER-362 positive contract: exact short-circuit validation order for every
invalid scalar-integer parameter class. -/
theorem validation_order_exact (p : Request) :
    (p.numLo < 0 → validateRequest p = some .negativeLanes) ∧
    (p.numLo = 0 → validateRequest p = none) ∧
    (0 < p.numLo → p.nBits ≤ 0 → validateRequest p = some .nonpositiveBits) ∧
    (0 < p.numLo → 0 < p.nBits → p.freq < 0 → validateRequest p = some .negativeFreq) ∧
    (0 < p.numLo → 0 < p.nBits → 0 ≤ p.freq → p.freqDiv ≤ 0 →
      validateRequest p = some .nonpositiveDivisor) ∧
    (0 < p.numLo → 0 < p.nBits → 0 ≤ p.freq → 0 < p.freqDiv → ¬ PowerOfTwo p.numLo →
      validateRequest p = some .invalidLaneCount) ∧
    (0 < p.numLo → 0 < p.nBits → 0 ≤ p.freq → 0 < p.freqDiv → PowerOfTwo p.numLo →
      (¬ PowerOfTwo p.freqDiv ∨ p.freqDiv < p.numLo) →
      validateRequest p = some .invalidDivisor) ∧
    (0 < p.numLo → 0 < p.nBits → 0 ≤ p.freq → PowerOfTwo p.numLo →
      PowerOfTwo p.freqDiv → p.numLo ≤ p.freqDiv →
      counterStep p ≠ 0 → p.latency ≤ 0 →
      validateRequest p = some .nonpositiveLatency) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; simp [validateRequest, h]
  · intro h; simp [validateRequest, h]
  · intro h1 h2; simp [validateRequest, show ¬ p.numLo < 0 by omega, show p.numLo ≠ 0 by omega, h2]
  · intro h1 h2 h3
    simp [validateRequest, show ¬ p.numLo < 0 by omega, show p.numLo ≠ 0 by omega,
      show ¬ p.nBits ≤ 0 by omega, h3]
  · intro h1 h2 h3 h4
    simp [validateRequest, show ¬ p.numLo < 0 by omega, show p.numLo ≠ 0 by omega,
      show ¬ p.nBits ≤ 0 by omega, show ¬ p.freq < 0 by omega, h4]
  · intro h1 h2 h3 h4 h5
    simp [validateRequest, show ¬ p.numLo < 0 by omega, show p.numLo ≠ 0 by omega,
      show ¬ p.nBits ≤ 0 by omega, show ¬ p.freq < 0 by omega, show ¬ p.freqDiv ≤ 0 by omega, h5]
  · intro h1 h2 h3 h4 h5 h6
    simp [validateRequest, show ¬ p.numLo < 0 by omega, show p.numLo ≠ 0 by omega,
      show ¬ p.nBits ≤ 0 by omega, show ¬ p.freq < 0 by omega, show ¬ p.freqDiv ≤ 0 by omega,
      h5, h6]
  · intro h1 h2 h3 h4 h5 h6 h7 h8
    have hd : 0 < p.freqDiv := h5.1
    simp [validateRequest, show ¬ p.numLo < 0 by omega, show p.numLo ≠ 0 by omega,
      show ¬ p.nBits ≤ 0 by omega, show ¬ p.freq < 0 by omega, show ¬ p.freqDiv ≤ 0 by omega,
      h4, h5, show ¬ p.freqDiv < p.numLo by omega, h7, h8]

theorem valid_positive_iff (p : Request) :
    validateRequest p = none ∧ 0 < p.numLo ↔
      0 < p.numLo ∧ 0 < p.nBits ∧ 0 ≤ p.freq ∧
      PowerOfTwo p.numLo ∧ PowerOfTwo p.freqDiv ∧ p.numLo ≤ p.freqDiv ∧
      (counterStep p = 0 ∨ 0 < p.latency) := by
  constructor
  · rintro ⟨hv, hp⟩
    unfold validateRequest at hv
    simp only [show ¬ p.numLo < 0 by omega, show p.numLo ≠ 0 by omega, ↓reduceIte] at hv
    split at hv; · cases hv
    split at hv; · cases hv
    split at hv; · cases hv
    split at hv; · cases hv
    split at hv; · cases hv
    split at hv; · cases hv
    rename_i hnb hf hfd hpn hpd hlat
    have hpd' : PowerOfTwo p.freqDiv ∧ p.numLo ≤ p.freqDiv := by
      constructor
      · by_contra h; exact hpd (Or.inl h)
      · by_contra h; exact hpd (Or.inr (by omega))
    have hlat' : counterStep p = 0 ∨ 0 < p.latency := by
      by_cases hs : counterStep p = 0
      · exact Or.inl hs
      · exact Or.inr (by
          by_contra hl
          exact hlat ⟨hs, by omega⟩)
    exact ⟨hp, by omega, by omega, of_not_not hpn, hpd'.1, hpd'.2, hlat'⟩
  · rintro ⟨hp, hnb, hf, hpn, hpd, hle, hlat⟩
    have hd : 0 < p.freqDiv := hpd.1
    have hlat' : ¬ (counterStep p ≠ 0 ∧ p.latency ≤ 0) := by
      rcases hlat with hs | hl
      · exact fun h => h.1 hs
      · exact fun h => by omega
    refine ⟨?_, hp⟩
    simp [validateRequest, show ¬ p.numLo < 0 by omega, show p.numLo ≠ 0 by omega,
      show ¬ p.nBits ≤ 0 by omega, show ¬ p.freq < 0 by omega, show ¬ p.freqDiv ≤ 0 by omega,
      hpn, hpd, show ¬ p.freqDiv < p.numLo by omega, hlat']

theorem constant_branch_iff (p : Request) :
    branch p = .constants ↔
      0 < p.numLo ∧ 0 < p.nBits ∧ 0 ≤ p.freq ∧
      PowerOfTwo p.numLo ∧ PowerOfTwo p.freqDiv ∧ p.numLo ≤ p.freqDiv ∧
      counterStep p = 0 := by
  constructor
  · intro hb
    unfold branch at hb
    cases hv : validateRequest p with
    | some e => simp [hv] at hb
    | none =>
        simp only [hv] at hb
        split at hb
        · cases hb
        · split at hb
          · rename_i h0 hs
            have hp : 0 < p.numLo := by
              by_contra h
              have hn : p.numLo < 0 := by omega
              have := (negative_lanes_rejected p hn).1
              rw [hv] at this; cases this
            have hvp := (valid_positive_iff p).1 ⟨hv, hp⟩
            exact ⟨hp, hvp.2.1, hvp.2.2.1, hvp.2.2.2.1, hvp.2.2.2.2.1, hvp.2.2.2.2.2.1, hs⟩
          · cases hb
  · rintro ⟨hp, hnb, hf, hpn, hpd, hle, hs⟩
    have hv := ((valid_positive_iff p).2 ⟨hp, hnb, hf, hpn, hpd, hle, Or.inl hs⟩).1
    simp [branch, hv, show p.numLo ≠ 0 by omega, hs]

theorem oscillator_branch_iff (p : Request) :
    branch p = .oscillators ↔
      0 < p.numLo ∧ 0 < p.nBits ∧ 0 ≤ p.freq ∧
      PowerOfTwo p.numLo ∧ PowerOfTwo p.freqDiv ∧ p.numLo ≤ p.freqDiv ∧
      counterStep p ≠ 0 ∧ 0 < p.latency := by
  constructor
  · intro hb
    unfold branch at hb
    cases hv : validateRequest p with
    | some e => simp [hv] at hb
    | none =>
        simp only [hv] at hb
        split at hb
        · cases hb
        · split at hb
          · cases hb
          · rename_i h0 hs
            have hp : 0 < p.numLo := by
              by_contra h
              have hn : p.numLo < 0 := by omega
              have := (negative_lanes_rejected p hn).1
              rw [hv] at this; cases this
            have hvp := (valid_positive_iff p).1 ⟨hv, hp⟩
            have hlat : 0 < p.latency := by
              rcases hvp.2.2.2.2.2.2 with hs0 | hl
              · exact absurd hs0 hs
              · exact hl
            exact ⟨hp, hvp.2.1, hvp.2.2.1, hvp.2.2.2.1, hvp.2.2.2.2.1, hvp.2.2.2.2.2.1, hs, hlat⟩
  · rintro ⟨hp, hnb, hf, hpn, hpd, hle, hs, hl⟩
    have hv := ((valid_positive_iff p).2 ⟨hp, hnb, hf, hpn, hpd, hle, Or.inr hl⟩).1
    simp [branch, hv, show p.numLo ≠ 0 by omega, hs]

theorem nonpositive_no_lanes (p : Request) (h : p.numLo ≤ 0) :
    laneCount p = 0 := by unfold laneCount; omega

theorem positive_lane_count (p : Request) (h : 0 < p.numLo) :
    0 < laneCount p ∧ (laneCount p : Int) = p.numLo := by
  unfold laneCount
  omega

theorem constant_resolution (p : Request) (hb : branch p = .constants) :
    resolve p = .constants := by
  simp [resolve, hb]

theorem oscillator_resolution (p : Request) (hb : branch p = .oscillators) :
    resolve p = .oscillators := by
  simp [resolve, hb]

theorem resolve_constant_iff (p : Request) :
    resolve p = .constants ↔ branch p = .constants := by
  unfold resolve; cases branch p <;> simp

theorem resolve_oscillator_iff (p : Request) :
    resolve p = .oscillators ↔ branch p = .oscillators := by
  unfold resolve; cases branch p <;> simp

theorem resolve_rejected_iff (p : Request) (err : ValidationError) :
    resolve p = .rejected err ↔ validateRequest p = some err := by
  unfold resolve branch
  cases validateRequest p with
  | some e => simp
  | none =>
      by_cases h0 : p.numLo = 0
      · simp [h0]
      · by_cases hs : counterStep p = 0 <;> simp [h0, hs]

theorem valid_oscillator_domain (p : Request) (h : resolve p = .oscillators) :
    OscillatorDomain p := by
  have hb := (oscillator_branch_iff p).1 ((resolve_oscillator_iff p).1 h)
  exact ⟨hb.2.2.2.2.1, hb.2.1, hb.2.2.2.2.2.2.2⟩

theorem constant_ignores_latency (p : Request) (hb : branch p = .constants) (latency : Int) :
    resolve { p with latency := latency } = .constants := by
  have hc := (constant_branch_iff p).1 hb
  apply constant_resolution
  apply (constant_branch_iff _).2
  exact hc

theorem resolve_partition (p : Request) :
    resolve p = .emptyEarly ∨ (∃ err, resolve p = .rejected err) ∨
    resolve p = .constants ∨ resolve p = .oscillators := by
  cases h : resolve p with
  | emptyEarly => exact Or.inl rfl
  | rejected e => exact Or.inr (Or.inl ⟨e, rfl⟩)
  | constants => exact Or.inr (Or.inr (Or.inl rfl))
  | oscillators => exact Or.inr (Or.inr (Or.inr rfl))

theorem valid_positive_complete (p : Request) (hv : validateRequest p = none) (hp : 0 < p.numLo) :
    resolve p = .constants ∨ resolve p = .oscillators := by
  by_cases hs : counterStep p = 0
  · exact Or.inl (by simp [resolve, branch, hv, show p.numLo ≠ 0 by omega, hs])
  · exact Or.inr (by simp [resolve, branch, hv, show p.numLo ≠ 0 by omega, hs])

theorem child_word_domain (p : Request) (h : OscillatorDomain p) (lane : Nat) :
    Casper.Blocks.LoOscFamily.WordDomain (oscillatorRaw p lane) := by
  apply Casper.Blocks.LoOscFamily.positive_bits_nonnegative_width_domain
  · exact h.2.1
  · change (0 : Int) ≤ (widthGuess p : Int)
    omega
  · change 0 ≤ p.latency
    have hl := h.2.2; omega

theorem child_raw_fields (p : Request) (lane : Nat) :
    (oscillatorRaw p lane).bitWidth = p.nBits ∧
    (oscillatorRaw p lane).counterWidth = widthGuess p ∧
    (oscillatorRaw p lane).counterStart = counterStart p lane ∧
    (oscillatorRaw p lane).counterStep = counterStep p ∧
    (oscillatorRaw p lane).latency = p.latency := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The overflow-free iterative accumulator in `dds_init.m` produces the exact
modular lane phase `(lane * freq) mod freq_div` for every lane. -/
theorem phaseAccum_eq_counterStart (p : Request) (hd : 0 < p.freqDiv) (lane : Nat) :
    phaseAccum p lane = counterStart p lane := by
  have hd0 : 0 ≤ p.freqDiv := le_of_lt hd
  have hstep_range : 0 ≤ phaseStep p ∧ phaseStep p < p.freqDiv := by
    rw [phaseStep, floorMod_nonnegative_divisor _ _ hd0]
    exact ⟨Int.emod_nonneg _ (ne_of_gt hd), Int.emod_lt_of_pos _ hd⟩
  induction lane with
  | zero =>
      simp [phaseAccum, counterStart, floorMod_nonnegative_divisor _ _ hd0]
  | succ k ih =>
      unfold phaseAccum
      rw [ih]
      simp only [show ¬ p.freqDiv ≤ 0 by omega, ↓reduceIte]
      have hprev_range : 0 ≤ counterStart p k ∧ counterStart p k < p.freqDiv := by
        rw [counterStart, floorMod_nonnegative_divisor _ _ hd0]
        exact ⟨Int.emod_nonneg _ (ne_of_gt hd), Int.emod_lt_of_pos _ hd⟩
      have hnext : counterStart p (k + 1) = (counterStart p k + phaseStep p) % p.freqDiv := by
        simp only [counterStart, phaseStep, floorMod_nonnegative_divisor _ _ hd0]
        rw [← Int.add_emod]
        congr 1
        push_cast
        ring
      rw [hnext]
      split
      · rename_i hwrap
        have hsum_lo : p.freqDiv ≤ counterStart p k + phaseStep p := by omega
        have hsum_hi : counterStart p k + phaseStep p < 2 * p.freqDiv := by omega
        have hsub : counterStart p k - (p.freqDiv - 1 - phaseStep p) - 1 =
            (counterStart p k + phaseStep p) - p.freqDiv := by omega
        rw [hsub]
        have hmod : (counterStart p k + phaseStep p) % p.freqDiv =
            (counterStart p k + phaseStep p - p.freqDiv) % p.freqDiv := by
          conv_lhs => rw [show counterStart p k + phaseStep p =
            (counterStart p k + phaseStep p - p.freqDiv) + p.freqDiv by omega]
          rw [Int.add_emod_right]
        rw [hmod, Int.emod_eq_of_lt (by omega) (by omega)]
      · rename_i hnowrap
        have hsum_hi : counterStart p k + phaseStep p < p.freqDiv := by omega
        have hsum_lo : 0 ≤ counterStart p k + phaseStep p := by omega
        rw [Int.emod_eq_of_lt hsum_lo hsum_hi]

/-- Exact bitmask/shift equivalence for `dds_counter_params.m` lines 16-22:
reducing `freq` modulo `2^w` before shifting left by `k = log2(num_lo)` equals
`(2^k * freq) mod 2^w`. -/
theorem dds_counter_params_bitshift (k w : Nat) (freq : Int) :
    ((freq % ((2 : Int) ^ w)) * ((2 : Int) ^ k)) % ((2 : Int) ^ w) =
      (((2 : Int) ^ k) * freq) % ((2 : Int) ^ w) := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, mul_comm]

/-- Exact wide-divisor equivalence for `dds_counter_params.m` lines 25-35:
for `k ≤ w`, `(freq mod 2^(w - k)) * 2^k = (2^k * freq) mod 2^w`. -/
theorem dds_counter_params_high_width (k w : Nat) (hkw : k ≤ w) (freq : Int) :
    (freq % ((2 : Int) ^ (w - k))) * ((2 : Int) ^ k) =
      (((2 : Int) ^ k) * freq) % ((2 : Int) ^ w) := by
  have hpow : ((2 : Int) ^ w) = ((2 : Int) ^ k) * ((2 : Int) ^ (w - k)) := by
    rw [← pow_add, Nat.add_sub_of_le hkw]
  rw [hpow, Int.mul_emod_mul_of_pos _ _ (by positivity), mul_comm]

/-- Exact 32-bit high/low split roundtrip for `dds_integer_expression.m`. -/
theorem dds_integer_expression_roundtrip (v : Nat) :
    (v / 2 ^ 32) * 2 ^ 32 + v % 2 ^ 32 = v := by
  rw [Nat.mul_comm]
  exact Nat.div_add_mod v (2 ^ 32)

theorem dds_integer_expression_examples :
    ddsIntegerExpression 42 true = "42" ∧
    ddsIntegerExpression flintmax true = "9007199254740992" ∧
    ddsIntegerExpression (flintmax + 1) true =
      "bitor(bitshift(uint64(2097152),32),uint64(1))" ∧
    ddsIntegerExpression (flintmax + 2147483649) true =
      "bitor(bitshift(uint64(2097152),32),uint64(2147483649))" ∧
    ddsIntegerExpression (flintmax + 1) false = "9007199254740993" := by decide

theorem mask_default_empty : resolve maskDefault = .emptyEarly := by decide

theorem invalid_requests_rejected_witnesses :
    resolve ⟨4, 1, -1, 8, 2⟩ = .rejected .negativeLanes ∧
    resolve ⟨8, 1, 2, 0, 2⟩ = .rejected .nonpositiveBits ∧
    resolve ⟨1, 0, 1, 0, 2⟩ = .rejected .nonpositiveBits ∧
    resolve ⟨8, -1, 2, 8, 2⟩ = .rejected .negativeFreq ∧
    resolve ⟨0, 0, 1, 8, 2⟩ = .rejected .nonpositiveDivisor ∧
    resolve ⟨-4, 1, 2, 8, 2⟩ = .rejected .nonpositiveDivisor ∧
    resolve ⟨8, 1, 3, 8, 2⟩ = .rejected .invalidLaneCount ∧
    resolve ⟨6, 1, 2, 8, 2⟩ = .rejected .invalidDivisor ∧
    resolve ⟨2, 1, 4, 8, 2⟩ = .rejected .invalidDivisor ∧
    resolve ⟨8, 1, 2, 8, 0⟩ = .rejected .nonpositiveLatency ∧
    resolve ⟨8, 1, 2, 8, -1⟩ = .rejected .nonpositiveLatency := by decide

theorem constant_zero_and_negative_latency_witness :
    resolve ⟨4, 2, 4, 10, 0⟩ = .constants ∧
    resolve ⟨4, 2, 4, 10, -5⟩ = .constants := by decide

theorem denominator_one_is_constant (frequency : Nat) (bits : Nat) (latency : Int) :
    branch ⟨1, frequency, 1, bits + 1, latency⟩ = .constants := by
  apply (constant_branch_iff _).2
  refine ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by change PowerOfTwo 1; decide,
    by change PowerOfTwo 1; decide, by dsimp; omega, ?_⟩
  simp [counterStep, floorMod]

/-- Every power-of-two integer is recognized, not only the defaults. -/
theorem powerOfTwo_pow (width : Nat) : PowerOfTwo ((2 : Int) ^ width) := by
  refine ⟨by positivity, ?_⟩
  have hc : ((2 : Int) ^ width).toNat = 2 ^ width := by
    rw [show (2 : Int) ^ width = ((2 ^ width : Nat) : Int) by norm_cast]
    rfl
  rw [hc, Nat.log2_eq_log_two, Nat.log_pow (by decide)]

/-- Productive valid oscillator request for every power-of-two lane count
`2^laneBits`, positive output width `bits + 1`, and positive latency `latency + 1`. -/
theorem source_oscillator_witness (laneBits bits latency : Nat) :
    OscillatorDomain ⟨(2 : Int) ^ (laneBits + 1), 1, (2 : Int) ^ laneBits, bits + 1, latency + 1⟩ ∧
    resolve ⟨(2 : Int) ^ (laneBits + 1), 1, (2 : Int) ^ laneBits, bits + 1, latency + 1⟩ =
      .oscillators := by
  let p : Request := ⟨(2 : Int) ^ (laneBits + 1), 1, (2 : Int) ^ laneBits, bits + 1, latency + 1⟩
  have hpowN : PowerOfTwo ((2 : Int) ^ laneBits) := powerOfTwo_pow laneBits
  have hpowD : PowerOfTwo ((2 : Int) ^ (laneBits + 1)) := powerOfTwo_pow (laneBits + 1)
  have hlt : (2 : Int) ^ laneBits < (2 : Int) ^ (laneBits + 1) := by
    have hpos : (0 : Int) < (2 : Int) ^ laneBits := by positivity
    rw [pow_succ]
    omega
  have hd : OscillatorDomain p := ⟨hpowD, by dsimp [p]; omega, by dsimp [p]; omega⟩
  refine ⟨hd, oscillator_resolution p ?_⟩
  apply (oscillator_branch_iff p).2
  refine ⟨hpowN.1, by dsimp [p]; omega, by dsimp [p]; omega, hpowN, hpowD, le_of_lt hlt, ?_,
    by dsimp [p]; omega⟩
  change floorMod (((2 : Int) ^ laneBits) * 1) ((2 : Int) ^ (laneBits + 1)) ≠ 0
  rw [floorMod_nonnegative_divisor _ _ (le_of_lt hpowD.1), mul_one,
    Int.emod_eq_of_lt (le_of_lt hpowN.1) hlt]
  exact ne_of_gt hpowN.1

/-- Productive valid constant request for every power-of-two lane count
`2^laneBits`, positive output width `bits + 1`, and arbitrary signed `latency`. -/
theorem source_constant_witness (laneBits bits : Nat) (latency : Int) :
    resolve ⟨(2 : Int) ^ laneBits, 0, (2 : Int) ^ laneBits, bits + 1, latency⟩ = .constants := by
  let p : Request := ⟨(2 : Int) ^ laneBits, 0, (2 : Int) ^ laneBits, bits + 1, latency⟩
  have hpowN : PowerOfTwo ((2 : Int) ^ laneBits) := powerOfTwo_pow laneBits
  apply constant_resolution
  apply (constant_branch_iff p).2
  refine ⟨hpowN.1, by dsimp [p]; omega, by dsimp [p]; omega, hpowN, hpowN, le_refl _, ?_⟩
  simp [p, counterStep, floorMod_nonnegative_divisor _ _ (le_of_lt hpowN.1)]

/-- Both CASPER-344 regression fixture rows resolve cleanly at `6989d899e`. -/
def fixtures : List (String × Request) :=
  [("dds_osc_test", ⟨4, 1, 2, 8, 3⟩), ("dds_const_test", ⟨4, 2, 4, 10, 1⟩)]

theorem fixtures_valid :
    fixtures = [("dds_osc_test", ⟨4, 1, 2, 8, 3⟩), ("dds_const_test", ⟨4, 2, 4, 10, 1⟩)] ∧
    fixtures.map (fun f => resolve f.2) = [.oscillators, .constants] ∧
    fixtures.map (fun f => counterStep f.2) = [2, 0] ∧
    fixtures.map (fun f => widthGuess f.2) = [2, 2] := by decide

end Casper.Dds
