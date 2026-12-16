import CasperLean.Mathlib

/-!
# Resolved configuration boundary for the exact `lo_osc` catalog entry

The source accepts MATLAB expressions, not only naturals. `RawConfig` therefore
retains all five resolved integers, including negative values. The source's
`n_bits = 0` empty branch has priority over conversion to a word model.

`ResolveResult.outside` means outside this positive-width, nonnegative-latency
integer-word representation. It is **not** a claim that the CASPER initializer
itself rejects that input: nonempty values are passed to vendor primitives with
no corresponding source guards. MATLAB evaluation and
vendor parameter legality are separate correspondence boundaries.
-/

namespace Casper.Blocks.LoOscFamily

/-- The five evaluated mask parameters, in semantic rather than mask order. -/
structure RawConfig where
  bitWidth : Int
  counterWidth : Int
  counterStart : Int
  counterStep : Int
  latency : Int
  deriving DecidableEq, Repr

/-- `lo_osc_init.m:56–64`: widening is selected using the original signed width. -/
def effectiveWidth (raw : RawConfig) : Int :=
  if raw.counterWidth < 3 then raw.counterWidth + 2 else raw.counterWidth

def effectiveStart (raw : RawConfig) : Int :=
  if raw.counterWidth < 3 then raw.counterStart * 4 else raw.counterStart

def effectiveStep (raw : RawConfig) : Int :=
  if raw.counterWidth < 3 then raw.counterStep * 4 else raw.counterStep

/-- A nonempty represented circuit. Start and step remain signed integers;
their modular interpretation is supplied by the executable Counter model. -/
structure Config where
  bitWidth : Nat
  width : Nat
  latency : Nat
  start : Int
  step : Int
  width_pos : 0 < width
  bitWidth_pos : 0 < bitWidth
  deriving DecidableEq, Repr

/-- Representation domain, deliberately separate from vendor legality. -/
def WordDomain (raw : RawConfig) : Prop :=
  0 < raw.bitWidth ∧ 0 < effectiveWidth raw ∧ 0 ≤ raw.latency

instance (raw : RawConfig) : Decidable (WordDomain raw) :=
  inferInstanceAs (Decidable (0 < raw.bitWidth ∧ 0 < effectiveWidth raw ∧ 0 ≤ raw.latency))

def resolvedConfig (raw : RawConfig) (h : WordDomain raw) : Config where
  bitWidth := raw.bitWidth.toNat
  width := (effectiveWidth raw).toNat
  latency := raw.latency.toNat
  start := effectiveStart raw
  step := effectiveStep raw
  width_pos := by have hw := h.2.1; omega
  bitWidth_pos := by have hb := h.1; omega

inductive ResolveResult where
  | empty
  | running (config : Config)
  | outside (raw : RawConfig)
  deriving DecidableEq, Repr

/-- `n_bits=0` returns before Counter/sincos generation. Other inputs either
resolve to the named mathematical primitive domain or remain explicitly raw. -/
def resolve (raw : RawConfig) : ResolveResult :=
  if raw.bitWidth = 0 then .empty
  else if h : WordDomain raw then .running (resolvedConfig raw h)
  else .outside raw

/-- Exact library mask values, `0|3|4|4|2`; initializer defaults contain only vmc_parameter_version = 1. -/
def libraryDefault : RawConfig := ⟨0, 4, 4, 3, 2⟩

theorem effectiveWidth_low (raw : RawConfig) (h : raw.counterWidth < 3) :
    effectiveWidth raw = raw.counterWidth + 2 := by
  simp [effectiveWidth, h]

theorem effectiveStart_low (raw : RawConfig) (h : raw.counterWidth < 3) :
    effectiveStart raw = raw.counterStart * 4 := by
  simp [effectiveStart, h]

theorem effectiveStep_low (raw : RawConfig) (h : raw.counterWidth < 3) :
    effectiveStep raw = raw.counterStep * 4 := by
  simp [effectiveStep, h]

theorem low_rewrite (raw : RawConfig) (h : raw.counterWidth < 3) :
    effectiveWidth raw = raw.counterWidth + 2 ∧
      effectiveStart raw = raw.counterStart * 4 ∧
      effectiveStep raw = raw.counterStep * 4 := by
  simp [effectiveWidth, effectiveStart, effectiveStep, h]

theorem high_rewrite (raw : RawConfig) (h : 3 ≤ raw.counterWidth) :
    effectiveWidth raw = raw.counterWidth ∧
      effectiveStart raw = raw.counterStart ∧ effectiveStep raw = raw.counterStep := by
  have hn : ¬ raw.counterWidth < 3 := by omega
  simp [effectiveWidth, effectiveStart, effectiveStep, hn]

theorem resolve_empty_priority (raw : RawConfig) (h : raw.bitWidth = 0) :
    resolve raw = .empty := by
  simp [resolve, h]

/-- Empty output width suppresses even negative widths/latencies and arbitrary
signed start/step before the word-domain adapter is consulted. -/
theorem empty_arbitrary_parameters (width start step latency : Int) :
    resolve ⟨0, width, start, step, latency⟩ = .empty := by
  simp [resolve]

theorem resolve_empty_iff (raw : RawConfig) :
    resolve raw = .empty ↔ raw.bitWidth = 0 := by
  by_cases hz : raw.bitWidth = 0
  · simp [resolve, hz]
  · by_cases hw : WordDomain raw <;> simp [resolve, hz, hw]

theorem resolve_valid (raw : RawConfig) (h : WordDomain raw) :
    resolve raw = .running (resolvedConfig raw h) := by
  have hn : raw.bitWidth ≠ 0 := by have hb := h.1; omega
  simp [resolve, hn, h]

theorem resolve_running_fields (raw : RawConfig) (c : Config)
    (h : resolve raw = .running c) :
    WordDomain raw ∧ c.bitWidth = raw.bitWidth.toNat ∧
      c.width = (effectiveWidth raw).toNat ∧ c.latency = raw.latency.toNat ∧
      c.start = effectiveStart raw ∧ c.step = effectiveStep raw := by
  unfold resolve at h
  split at h
  · contradiction
  · split at h
    next hw =>
      cases h
      exact ⟨hw, rfl, rfl, rfl, rfl, rfl⟩
    next => contradiction

theorem resolve_running_iff (raw : RawConfig) :
    (∃ c, resolve raw = .running c) ↔ WordDomain raw := by
  constructor
  · rintro ⟨c, h⟩
    exact (resolve_running_fields raw c h).1
  · intro h
    exact ⟨resolvedConfig raw h, resolve_valid raw h⟩

/-- No signed value is silently coerced to a natural when outside the domain. -/
theorem resolve_outside_iff (raw : RawConfig) :
    resolve raw = .outside raw ↔ raw.bitWidth ≠ 0 ∧ ¬ WordDomain raw := by
  by_cases hz : raw.bitWidth = 0
  · simp [resolve, hz]
  · by_cases hw : WordDomain raw <;> simp [resolve, hz, hw]

theorem resolve_partition (raw : RawConfig) :
    resolve raw = .empty ∨ (∃ c, resolve raw = .running c) ∨
      resolve raw = .outside raw := by
  by_cases hz : raw.bitWidth = 0
  · exact Or.inl (resolve_empty_priority raw hz)
  · by_cases hw : WordDomain raw
    · exact Or.inr (Or.inl ⟨resolvedConfig raw hw, resolve_valid raw hw⟩)
    · exact Or.inr (Or.inr ((resolve_outside_iff raw).2 ⟨hz, hw⟩))

theorem resolve_running_preserves_integers (raw : RawConfig) (c : Config)
    (h : resolve raw = .running c) :
    (c.bitWidth : Int) = raw.bitWidth ∧ (c.width : Int) = effectiveWidth raw ∧
      (c.latency : Int) = raw.latency ∧ c.start = effectiveStart raw ∧
      c.step = effectiveStep raw := by
  obtain ⟨hw, hb, hd, hl, hs, hi⟩ := resolve_running_fields raw c h
  have hp := hw.1
  have hpw := hw.2.1
  have hpl := hw.2.2
  refine ⟨?_, ?_, ?_, hs, hi⟩ <;> omega

theorem libraryDefault_empty : resolve libraryDefault = .empty := by
  decide

theorem width_neg_two (raw : RawConfig) (h : raw.counterWidth = -2) :
    effectiveWidth raw = 0 := by
  simp [effectiveWidth, h]

theorem width_neg_one (raw : RawConfig) (h : raw.counterWidth = -1) :
    effectiveWidth raw = 1 := by
  simp [effectiveWidth, h]

theorem width_zero (raw : RawConfig) (h : raw.counterWidth = 0) :
    effectiveWidth raw = 2 := by
  simp [effectiveWidth, h]

theorem width_one (raw : RawConfig) (h : raw.counterWidth = 1) :
    effectiveWidth raw = 3 := by
  simp [effectiveWidth, h]

theorem width_two (raw : RawConfig) (h : raw.counterWidth = 2) :
    effectiveWidth raw = 4 := by
  simp [effectiveWidth, h]

/-- The source comment's minimum-address-width rationale is not a guard:
original width zero yields two address bits, not at least three. -/
theorem width_zero_comment_counterexample (raw : RawConfig) (h : raw.counterWidth = 0) :
    ¬ 3 ≤ effectiveWidth raw := by
  rw [width_zero raw h]
  omega

theorem positive_bits_nonnegative_width_domain (raw : RawConfig)
    (hb : 0 < raw.bitWidth) (hw : 0 ≤ raw.counterWidth) (hl : 0 ≤ raw.latency) :
    WordDomain raw := by
  refine ⟨hb, ?_, hl⟩
  unfold effectiveWidth
  split <;> omega

/-- Parameterized productive-domain witness, including original width zero,
zero latency, and arbitrary signed starts and steps. Vendor legality remains
separate from this represented-domain existence statement. -/
theorem positive_configuration_exists (bits width latency : Nat)
    (hb : 0 < bits) (start step : Int) :
    ∃ c, resolve ⟨bits, width, start, step, latency⟩ = .running c := by
  apply (resolve_running_iff _).2
  apply positive_bits_nonnegative_width_domain
  · change (0 : Int) < (bits : Int)
    exact_mod_cast hb
  · change (0 : Int) ≤ (width : Int)
    omega
  · change (0 : Int) ≤ (latency : Int)
    omega

theorem negative_bits_outside (raw : RawConfig) (h : raw.bitWidth < 0) :
    resolve raw = .outside raw := by
  apply (resolve_outside_iff raw).2
  constructor
  · omega
  · intro hw
    have hp := hw.1
    omega

theorem negative_latency_outside (raw : RawConfig)
    (hb : raw.bitWidth ≠ 0) (h : raw.latency < 0) :
    resolve raw = .outside raw := by
  apply (resolve_outside_iff raw).2
  refine ⟨hb, ?_⟩
  intro hw
  have hp := hw.2.2
  omega

theorem nonpositive_effective_width_outside (raw : RawConfig)
    (hb : raw.bitWidth ≠ 0) (h : raw.counterWidth ≤ -2) :
    resolve raw = .outside raw := by
  apply (resolve_outside_iff raw).2
  refine ⟨hb, ?_⟩
  intro hw
  have hp := hw.2.1
  have hl : raw.counterWidth < 3 := by omega
  rw [effectiveWidth_low raw hl] at hp
  omega

end Casper.Blocks.LoOscFamily
