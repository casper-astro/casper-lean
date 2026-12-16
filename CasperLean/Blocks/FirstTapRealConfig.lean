import Std

/-!
# Resolved configuration and MATLAB frontend of `casper_library_pfbs/first_tap_real`

Pinned source: `xzackli/mlib_devel` commit `6989d899ee09873333fdad1b6c182869bcfa027f`,
`casper_library/casper_library_pfbs.slx`, subsystem SID 82.

Part 1 (`Casper.FirstTapReal`) formalizes the resolved signed-integer configuration
space, exact dyadic delay `2^(PFBSize-n_inputs) * n_pol_blocks`, source-ordered
elaboration classification, and productive parameter families:
- `first_tap_real_init.m` validates `n_pol_blocks` as a positive integer scalar
  (numeric class only, no logical coercion) ahead of `same_state` and `check_mask_type`.
- `validate_delay_bram.m` validates `DelayLen` (integer in `[0, 2^53]`, converting
  logical to double) and, for `DelayLen > 0`, validates `bram_latency` (positive
  integer in `[1, 2^53]`) and enforces `DelayLen > bram_latency + 1` with the fixed
  formatted diagnostic (CASPER-336), all ahead of cache lookup and redraw.
- Negative exponents remain accepted whenever `n_pol_blocks` cancels the power-of-two
  denominator and the resulting integer delay satisfies `bram_latency + 1 < D ≤ 2^53`.

Part 2 (`Casper.FirstTapReal.Mask`) formalizes evaluated MATLAB values (all 11
numeric/logical classes plus UTF-16 `char` and nested `cell` arrays, `±∞`, real and
imaginary `NaN`, arbitrary empty shapes), exact `isequal`/`isequaln`/`sameValues` and
scalar-cell `strcmp`, `get_var` odd-key lookup, `same_state`/`save_state` version-3
typed snapshots, `first_tap_real_init` callback order and defaults, `pfb_coeff_gen_calc`
CASPER-187 window normalization, `validate_delay_bram` / `delay_bram_address_count`,
and `reuse_block` handle resolution with omitted-parameter preservation.
-/

namespace Casper.FirstTapReal

structure RawConfig where
  pfbSize : Int
  nInputs : Int
  nPolBlocks : Int
  bitWidthIn : Int
  coeffBitWidth : Int
  dataWidth : Int
  coeffWidth : Int
  multLatency : Int
  bramLatency : Int
  totalTaps : Int
  windowType : String
  fwidth : String
  useHDL : Bool
  useEmbedded : Bool
  deriving DecidableEq, Repr

namespace RawConfig

def exponent (r : RawConfig) : Int := r.pfbSize - r.nInputs

/-- Numerator of the exact source delay, before any natural-number conversion. -/
def delayNumerator (r : RawConfig) : Int :=
  if 0 ≤ r.exponent then ((2 ^ r.exponent.toNat : Nat) : Int) * r.nPolBlocks
  else r.nPolBlocks

/-- Positive denominator of the exact source delay. -/
def delayDenominator (r : RawConfig) : Nat :=
  if 0 ≤ r.exponent then 1 else 2 ^ (-r.exponent).toNat

def delayQuotient (r : RawConfig) : Int :=
  r.delayNumerator / (r.delayDenominator : Int)

def Integral (r : RawConfig) : Prop :=
  r.delayNumerator % (r.delayDenominator : Int) = 0

/-- Exact `flintmax` upper bound `2^53` enforced by `validate_delay_bram.m`. -/
def DelayWithinFlintmax (r : RawConfig) : Prop :=
  r.delayNumerator ≤ ((2 ^ 53 : Nat) : Int) * (r.delayDenominator : Int)

/-- Formal primitive-domain checks outside MATLAB mask validation. -/
def PrimitiveLegal (r : RawConfig) : Prop :=
  0 < r.dataWidth ∧ 0 < r.coeffBitWidth ∧
  r.coeffBitWidth < r.coeffWidth ∧
  0 ≤ r.multLatency

/-- Full productive resolved domain at `6989d899e`.
Requires positive `n_pol_blocks`, exact integral delay `D ≤ 2^53`,
strictly positive `bram_latency`, `D > bram_latency + 1`, and legal primitive widths
and multiplier latency. Binary-point, window, tap-count and implementation metadata
are not silently restricted. -/
def Legal (r : RawConfig) : Prop :=
  r.PrimitiveLegal ∧
  0 < r.nPolBlocks ∧
  r.Integral ∧
  r.DelayWithinFlintmax ∧
  0 < r.bramLatency ∧
  (r.bramLatency + 1) * (r.delayDenominator : Int) < r.delayNumerator

instance (r : RawConfig) : Decidable r.Integral :=
  inferInstanceAs (Decidable (r.delayNumerator % (r.delayDenominator : Int) = 0))

instance (r : RawConfig) : Decidable r.DelayWithinFlintmax :=
  inferInstanceAs (Decidable (r.delayNumerator ≤ ((2 ^ 53 : Nat) : Int) * (r.delayDenominator : Int)))

instance (r : RawConfig) : Decidable r.PrimitiveLegal :=
  inferInstanceAs (Decidable (0 < r.dataWidth ∧ 0 < r.coeffBitWidth ∧
    r.coeffBitWidth < r.coeffWidth ∧ 0 ≤ r.multLatency))

instance (r : RawConfig) : Decidable r.Legal :=
  inferInstanceAs (Decidable (r.PrimitiveLegal ∧ 0 < r.nPolBlocks ∧ r.Integral ∧
    r.DelayWithinFlintmax ∧ 0 < r.bramLatency ∧
    (r.bramLatency + 1) * (r.delayDenominator : Int) < r.delayNumerator))

theorem delayDenominator_pos (r : RawConfig) : 0 < r.delayDenominator := by
  unfold delayDenominator
  split
  · decide
  · exact Nat.two_pow_pos _

theorem delayDenominator_int_pos (r : RawConfig) :
    0 < (r.delayDenominator : Int) := by
  have h := delayDenominator_pos r
  omega

theorem nonnegative_exponent (r : RawConfig) (h : 0 ≤ r.exponent) :
    r.delayNumerator = ((2 ^ r.exponent.toNat : Nat) : Int) * r.nPolBlocks ∧
    r.delayDenominator = 1 := by
  simp [delayNumerator, delayDenominator, h]

theorem negative_exponent (r : RawConfig) (h : r.exponent < 0) :
    r.delayNumerator = r.nPolBlocks ∧
    r.delayDenominator = 2 ^ (-r.exponent).toNat := by
  have hn : ¬ 0 ≤ r.exponent := by omega
  simp [delayNumerator, delayDenominator, hn]

theorem delayNumerator_pos_of_pol_pos (r : RawConfig) (h : 0 < r.nPolBlocks) :
    0 < r.delayNumerator := by
  unfold delayNumerator
  split
  · have hp : (0 : Int) < ((2 ^ r.exponent.toNat : Nat) : Int) :=
      Int.natCast_pos.mpr (Nat.two_pow_pos _)
    exact Int.mul_pos hp h
  · exact h

theorem integral_exact (r : RawConfig) (h : r.Integral) :
    r.delayNumerator = r.delayQuotient * (r.delayDenominator : Int) := by
  exact (Int.ediv_mul_cancel_of_emod_eq_zero h).symm

theorem legal_quotient_bound (r : RawConfig) (h : r.Legal) :
    r.bramLatency + 1 < r.delayQuotient := by
  have hexact := integral_exact r h.2.2.1
  have hden := delayDenominator_int_pos r
  apply Int.lt_of_not_ge
  intro hle
  have hmul := Int.mul_le_mul_of_nonneg_right hle (by omega : 0 ≤ (r.delayDenominator : Int))
  have hshort := h.2.2.2.2.2
  omega

theorem legal_quotient_flintmax (r : RawConfig) (h : r.Legal) :
    r.delayQuotient ≤ ((2 ^ 53 : Nat) : Int) := by
  have hexact := integral_exact r h.2.2.1
  have hden := delayDenominator_int_pos r
  have hcap : r.delayNumerator ≤ ((2 ^ 53 : Nat) : Int) * (r.delayDenominator : Int) := h.2.2.2.1
  apply Int.le_of_not_gt
  intro hgt
  have hle : ((2 ^ 53 : Nat) : Int) + 1 ≤ r.delayQuotient := by omega
  have hmul := Int.mul_le_mul_of_nonneg_right hle (by omega : 0 ≤ (r.delayDenominator : Int))
  have hadd : (((2 ^ 53 : Nat) : Int) + 1) * (r.delayDenominator : Int) =
      ((2 ^ 53 : Nat) : Int) * (r.delayDenominator : Int) + (r.delayDenominator : Int) := by
    rw [Int.add_mul, Int.one_mul]
  omega

end RawConfig

structure Config where
  raw : RawConfig
  legal : raw.Legal

/-- Total formal-domain adapter; failed signed values never become accepted
through `Int.toNat` clamping. -/
def resolve (r : RawConfig) : Option Config :=
  if h : r.Legal then some ⟨r, h⟩ else none

/-- Source-ordered elaboration classification at `6989d899e`.
Reflects parent `first_tap_real_init` (`n_pol_blocks` positive check), followed by
child `validate_delay_bram` (`DelayLen` integer and `≤ flintmax`, then `bram_latency`
positive and `≤ flintmax`, then `DelayLen > bram_latency + 1` CASPER-336 check),
followed by formal primitive width and multiplier-latency checks. -/
inductive ResolutionOutcome where
  | parentPolBlocksError
  | nonIntegralDelay
  | delayExceedsFlintmax
  | nonPositiveBramLatency
  | latencyExceedsFlintmax
  | sourceLengthError
  | primitiveDomainError
  | productive
  deriving DecidableEq, Repr

def classify (r : RawConfig) : ResolutionOutcome :=
  if r.nPolBlocks ≤ 0 then .parentPolBlocksError
  else if ¬ r.Integral then .nonIntegralDelay
  else if ¬ r.DelayWithinFlintmax then .delayExceedsFlintmax
  else if r.bramLatency ≤ 0 then .nonPositiveBramLatency
  else if ((2 ^ 53 : Nat) : Int) < r.bramLatency then .latencyExceedsFlintmax
  else if r.delayNumerator ≤ (r.bramLatency + 1) * (r.delayDenominator : Int) then
    .sourceLengthError
  else if r.PrimitiveLegal then .productive
  else .primitiveDomainError

theorem classify_parent_pol_error_iff (r : RawConfig) :
    classify r = .parentPolBlocksError ↔ r.nPolBlocks ≤ 0 := by
  unfold classify
  split
  · simp_all
  · repeat (first | split | simp_all)

theorem classify_nonintegral_iff (r : RawConfig) :
    classify r = .nonIntegralDelay ↔ 0 < r.nPolBlocks ∧ ¬ r.Integral := by
  unfold classify
  split
  · simp_all; omega
  · split
    · simp_all
    · repeat (first | split | simp_all)

theorem classify_delay_flintmax_iff (r : RawConfig) :
    classify r = .delayExceedsFlintmax ↔
      0 < r.nPolBlocks ∧ r.Integral ∧ ¬ r.DelayWithinFlintmax := by
  unfold classify
  split
  · simp_all; omega
  · split
    · simp_all
    · split
      · simp_all
      · repeat (first | split | simp_all)

theorem classify_nonpositive_latency_iff (r : RawConfig) :
    classify r = .nonPositiveBramLatency ↔
      0 < r.nPolBlocks ∧ r.Integral ∧ r.DelayWithinFlintmax ∧ r.bramLatency ≤ 0 := by
  unfold classify
  split
  · simp_all; omega
  · split
    · simp_all
    · split
      · simp_all
      · split
        · simp_all
        · repeat (first | split | simp_all)

theorem classify_latency_flintmax_iff (r : RawConfig) :
    classify r = .latencyExceedsFlintmax ↔
      0 < r.nPolBlocks ∧ r.Integral ∧ r.DelayWithinFlintmax ∧
      ((2 ^ 53 : Nat) : Int) < r.bramLatency := by
  unfold classify
  split
  · simp_all; omega
  · split
    · simp_all
    · split
      · simp_all
      · split
        · simp_all; omega
        · split
          · simp_all
          · repeat (first | split | simp_all)

theorem classify_source_error_iff (r : RawConfig) :
    classify r = .sourceLengthError ↔
      0 < r.nPolBlocks ∧ r.Integral ∧ r.DelayWithinFlintmax ∧
      0 < r.bramLatency ∧ r.bramLatency ≤ ((2 ^ 53 : Nat) : Int) ∧
      r.delayNumerator ≤ (r.bramLatency + 1) * (r.delayDenominator : Int) := by
  unfold classify
  split
  · simp_all; omega
  · split
    · simp_all
    · split
      · simp_all
      · split
        · simp_all; omega
        · split
          · simp_all; omega
          · split
            · simp_all
            · split <;> simp_all <;> omega

theorem classify_primitive_error_iff (r : RawConfig) :
    classify r = .primitiveDomainError ↔
      0 < r.nPolBlocks ∧ r.Integral ∧ r.DelayWithinFlintmax ∧
      0 < r.bramLatency ∧
      (r.bramLatency + 1) * (r.delayDenominator : Int) < r.delayNumerator ∧
      ¬ r.PrimitiveLegal := by
  unfold classify
  have hden := RawConfig.delayDenominator_int_pos r
  split
  · simp_all; omega
  · split
    · simp_all
    · split
      · simp_all
      · split
        · simp_all; omega
        · split
          · rename_i h1 h2 h3 h4 h5
            simp only [reduceCtorEq, false_iff, not_and]
            intro _ _ hcap _ hlt _
            have hcap' : r.delayNumerator ≤ ((2 ^ 53 : Nat) : Int) * (r.delayDenominator : Int) := hcap
            have hle : ((2 ^ 53 : Nat) : Int) + 1 ≤ r.bramLatency := by omega
            have hmul := Int.mul_le_mul_of_nonneg_right
              (show ((2 ^ 53 : Nat) : Int) ≤ r.bramLatency + 1 by omega)
              (by omega : 0 ≤ (r.delayDenominator : Int))
            omega
          · split
            · simp_all; omega
            · split <;> simp_all <;> omega

theorem classify_productive_iff (r : RawConfig) :
    classify r = .productive ↔ r.Legal := by
  unfold classify
  have hden := RawConfig.delayDenominator_int_pos r
  split
  · simp_all [RawConfig.Legal]; omega
  · split
    · simp_all [RawConfig.Legal]
    · split
      · simp_all [RawConfig.Legal]
      · split
        · simp_all [RawConfig.Legal]; omega
        · split
          · rename_i h1 h2 h3 h4 h5
            simp only [reduceCtorEq, false_iff]
            intro hl
            have hcap : r.delayNumerator ≤ ((2 ^ 53 : Nat) : Int) * (r.delayDenominator : Int) := hl.2.2.2.1
            have hlt := hl.2.2.2.2.2
            have hmul := Int.mul_le_mul_of_nonneg_right
              (show ((2 ^ 53 : Nat) : Int) ≤ r.bramLatency + 1 by omega)
              (by omega : 0 ≤ (r.delayDenominator : Int))
            omega
          · split
            · simp_all [RawConfig.Legal]
            · split <;> simp_all [RawConfig.Legal]

theorem resolve_isSome_iff (r : RawConfig) :
    (resolve r).isSome = true ↔ r.Legal := by
  by_cases h : r.Legal <;> simp [resolve, h]

theorem resolve_none_iff (r : RawConfig) :
    resolve r = none ↔ ¬ r.Legal := by
  by_cases h : r.Legal <;> simp [resolve, h]

theorem resolve_config (c : Config) : resolve c.raw = some c := by
  cases c with
  | mk raw legal => simp [resolve, legal]

theorem resolve_some_raw {r : RawConfig} {c : Config}
    (h : resolve r = some c) : c.raw = r := by
  by_cases hr : r.Legal
  · simp only [resolve, hr, ↓reduceDIte, Option.some.injEq] at h
    cases h
    rfl
  · simp [resolve, hr] at h

theorem configuration_coverage (r : RawConfig) :
    (r.Legal ∧ ∃ c, resolve r = some c) ∨ (¬ r.Legal ∧ resolve r = none) := by
  by_cases h : r.Legal
  · exact Or.inl ⟨h, ⟨⟨r, h⟩, by simp [resolve, h]⟩⟩
  · exact Or.inr ⟨h, by simp [resolve, h]⟩

/-- Exhaustive signed reasons for leaving the productive model domain at `6989d899e`. -/
theorem outside_domain_iff (r : RawConfig) :
    ¬ r.Legal ↔ r.dataWidth ≤ 0 ∨ r.coeffBitWidth ≤ 0 ∨
      r.coeffWidth ≤ r.coeffBitWidth ∨ r.multLatency < 0 ∨
      r.nPolBlocks ≤ 0 ∨ ¬ r.Integral ∨ ¬ r.DelayWithinFlintmax ∨
      r.bramLatency ≤ 0 ∨
      r.delayNumerator ≤ (r.bramLatency + 1) * (r.delayDenominator : Int) := by
  constructor
  · intro hnot
    by_cases hn : r.dataWidth ≤ 0
    · exact Or.inl hn
    apply Or.inr
    by_cases hc : r.coeffBitWidth ≤ 0
    · exact Or.inl hc
    apply Or.inr
    by_cases hk : r.coeffWidth ≤ r.coeffBitWidth
    · exact Or.inl hk
    apply Or.inr
    by_cases hm : r.multLatency < 0
    · exact Or.inl hm
    apply Or.inr
    by_cases hp : r.nPolBlocks ≤ 0
    · exact Or.inl hp
    apply Or.inr
    by_cases hi : ¬ r.Integral
    · exact Or.inl hi
    apply Or.inr
    by_cases hf : ¬ r.DelayWithinFlintmax
    · exact Or.inl hf
    apply Or.inr
    by_cases hl : r.bramLatency ≤ 0
    · exact Or.inl hl
    apply Or.inr
    by_cases hs : r.delayNumerator ≤ (r.bramLatency + 1) * (r.delayDenominator : Int)
    · exact hs
    exfalso
    exact hnot ⟨⟨by omega, by omega, by omega, by omega⟩, by omega,
      Classical.not_not.mp hi, Classical.not_not.mp hf, by omega, by omega⟩
  · rintro (hn | hc | hk | hm | hp | hi | hf | hl | hs) hlegal
    · have := hlegal.1.1; omega
    · have := hlegal.1.2.1; omega
    · have := hlegal.1.2.2.1; omega
    · have := hlegal.1.2.2.2; omega
    · have := hlegal.2.1; omega
    · exact hi hlegal.2.2.1
    · exact hf hlegal.2.2.2.1
    · have := hlegal.2.2.2.2.1; omega
    · have := hlegal.2.2.2.2.2; omega

theorem classification_resolve (r : RawConfig) :
    classify r = .productive ↔ (resolve r).isSome = true :=
  (classify_productive_iff r).trans (resolve_isSome_iff r).symm

/-- Fixed CASPER-204 behavior: any nonpositive `n_pol_blocks` (including zero)
is rejected immediately by `first_tap_real_init` ahead of `delay_bram_init`. -/
theorem nonpositive_polarizations_rejected (r : RawConfig) (h : r.nPolBlocks ≤ 0) :
    classify r = .parentPolBlocksError ∧ resolve r = none := by
  have hc := (classify_parent_pol_error_iff r).2 h
  refine ⟨hc, (resolve_none_iff r).2 ?_⟩
  intro hl
  have hp := hl.2.1
  omega

theorem parent_pol_error_not_productive (r : RawConfig)
    (h : classify r = .parentPolBlocksError) : resolve r = none :=
  (nonpositive_polarizations_rejected r ((classify_parent_pol_error_iff r).1 h)).2

theorem source_error_not_productive (r : RawConfig)
    (h : classify r = .sourceLengthError) : resolve r = none := by
  apply (resolve_none_iff r).2
  intro hl
  have he := ((classify_source_error_iff r).1 h).2.2.2.2.2
  have ha := hl.2.2.2.2.2
  omega

theorem legal_metadata_choices (r : RawConfig) (b t : Int) (window fwidth : String)
    (hdl embedded : Bool) :
    ({ r with bitWidthIn := b, totalTaps := t, windowType := window, fwidth := fwidth,
              useHDL := hdl, useEmbedded := embedded }).Legal ↔ r.Legal := Iff.rfl

/-- Complete negative-exponent class: divisibility cancels the dyadic
denominator, and the same flintmax, positive latency, length and primitive
restrictions apply. Quantified over every negative exponent and raw record. -/
theorem negative_exponent_domain (r : RawConfig) (he : r.exponent < 0) :
    r.Legal ↔ r.PrimitiveLegal ∧ 0 < r.nPolBlocks ∧
      r.nPolBlocks % ((2 ^ (-r.exponent).toNat : Nat) : Int) = 0 ∧
      r.nPolBlocks ≤ ((2 ^ 53 : Nat) : Int) * ((2 ^ (-r.exponent).toNat : Nat) : Int) ∧
      0 < r.bramLatency ∧
      (r.bramLatency + 1) * ((2 ^ (-r.exponent).toNat : Nat) : Int) < r.nPolBlocks := by
  have h := RawConfig.negative_exponent r he
  simp only [RawConfig.Legal, RawConfig.Integral, RawConfig.DelayWithinFlintmax, h.1, h.2]

theorem legal_common_exponent_shift (r : RawConfig) (z : Int) :
    ({ r with pfbSize := r.pfbSize + z, nInputs := r.nInputs + z }).Legal ↔ r.Legal := by
  have h : (r.pfbSize + z) - (r.nInputs + z) = r.pfbSize - r.nInputs := by omega
  simp only [RawConfig.Legal, RawConfig.PrimitiveLegal, RawConfig.Integral,
    RawConfig.DelayWithinFlintmax, RawConfig.delayNumerator, RawConfig.delayDenominator,
    RawConfig.exponent, h]
  rfl

namespace Config

def N (c : Config) : Nat := c.raw.dataWidth.toNat
def C (c : Config) : Nat := c.raw.coeffBitWidth.toNat
def K (c : Config) : Nat := c.raw.coeffWidth.toNat
def M (c : Config) : Nat := c.raw.multLatency.toNat
def L (c : Config) : Nat := c.raw.bramLatency.toNat
def D (c : Config) : Nat := c.raw.delayQuotient.toNat
def inputBP (c : Config) : Int := c.raw.bitWidthIn - 1
def coeffBP (c : Config) : Int := c.raw.coeffBitWidth - 1
def productBP (c : Config) : Int := c.inputBP + c.coeffBP

theorem N_pos (c : Config) : 0 < c.N := by
  have h := c.legal.1
  simp only [RawConfig.PrimitiveLegal, N] at *
  omega

theorem C_pos (c : Config) : 0 < c.C := by
  have h := c.legal.1
  simp only [RawConfig.PrimitiveLegal, C] at *
  omega

theorem C_lt_K (c : Config) : c.C < c.K := by
  have h := c.legal.1
  simp only [RawConfig.PrimitiveLegal, C, K] at *
  omega

theorem L_pos (c : Config) : 0 < c.L := by
  have h := c.legal.2.2.2.2.1
  simp only [L]
  omega

theorem delay_gt_latency (c : Config) : c.L + 1 < c.D := by
  have h := RawConfig.legal_quotient_bound c.raw c.legal
  have hl := c.legal.2.2.2.2.1
  simp only [L, D] at *
  omega

theorem D_bounded (c : Config) : c.D ≤ 2 ^ 53 := by
  have h := RawConfig.legal_quotient_flintmax c.raw c.legal
  have hq := RawConfig.legal_quotient_bound c.raw c.legal
  have hl := c.legal.2.2.2.2.1
  simp only [D]
  omega

theorem D_pos (c : Config) : 0 < c.D := by
  have h := c.delay_gt_latency
  omega

theorem D_ge_three (c : Config) : 3 ≤ c.D := by
  have hl := c.L_pos
  have hd := c.delay_gt_latency
  omega

theorem widths_exact (c : Config) :
    (c.N : Int) = c.raw.dataWidth ∧ (c.C : Int) = c.raw.coeffBitWidth ∧
    (c.K : Int) = c.raw.coeffWidth := by
  have h := c.legal.1
  simp only [RawConfig.PrimitiveLegal, N, C, K] at *
  omega

theorem latencies_exact (c : Config) :
    (c.M : Int) = c.raw.multLatency ∧ (c.L : Int) = c.raw.bramLatency := by
  have h := c.legal.1
  have hl := c.legal.2.2.2.2.1
  simp only [RawConfig.PrimitiveLegal, M, L] at *
  omega

theorem delay_exact (c : Config) :
    c.raw.delayNumerator = (c.D : Int) * (c.raw.delayDenominator : Int) := by
  have hq := RawConfig.legal_quotient_bound c.raw c.legal
  have hl := c.legal.2.2.2.2.1
  have hn : 0 ≤ c.raw.delayQuotient := by omega
  have hc : (c.D : Int) = c.raw.delayQuotient := by
    unfold D
    omega
  rw [hc]
  exact RawConfig.integral_exact c.raw c.legal.2.2.1

end Config

/-- Saved library-mask defaults, with conventional actual input widths selected for
this witness. Note that `first_tap_real_init.m` defaults are `{'n_pol_blocks', 1, 'block_version', 1}`,
distinct from the saved SLX mask values below. -/
def defaultRaw : RawConfig where
  pfbSize := 6
  nInputs := 2
  nPolBlocks := 8
  bitWidthIn := 8
  coeffBitWidth := 8
  dataWidth := 8
  coeffWidth := 32
  multLatency := 1
  bramLatency := 3
  totalTaps := 4
  windowType := "hamming"
  fwidth := "1"
  useHDL := true
  useEmbedded := false

def defaultConfig : Config := ⟨defaultRaw, by decide⟩

theorem default_parameters :
    defaultConfig.N = 8 ∧ defaultConfig.C = 8 ∧ defaultConfig.K = 32 ∧
    defaultConfig.M = 1 ∧ defaultConfig.L = 3 ∧ defaultConfig.D = 128 := by decide

theorem default_resolves : resolve defaultRaw = some defaultConfig :=
  resolve_config defaultConfig

/-- Every positive actual data/coefficient/tail width, every positive RAM
latency `l + 1`, every multiplier latency, every delay `D = l + extra + 3 ≤ 2^53`,
every binary point and all four flag pairs have a legal productive witness. -/
def standardRaw (dataPred coeffPred tailPred ramLatencyPred multLatency extra : Nat)
    (bitWidth : Int) (hdl embedded : Bool) : RawConfig where
  pfbSize := 0
  nInputs := 0
  nPolBlocks := ((ramLatencyPred + extra + 3 : Nat) : Int)
  bitWidthIn := bitWidth
  coeffBitWidth := ((coeffPred + 1 : Nat) : Int)
  dataWidth := ((dataPred + 1 : Nat) : Int)
  coeffWidth := ((coeffPred + tailPred + 2 : Nat) : Int)
  multLatency := multLatency
  bramLatency := ((ramLatencyPred + 1 : Nat) : Int)
  totalTaps := 0
  windowType := "userwindow"
  fwidth := "arbitrary metadata"
  useHDL := hdl
  useEmbedded := embedded

def standardConfig (dataPred coeffPred tailPred ramLatencyPred multLatency extra : Nat)
    (bitWidth : Int) (hdl embedded : Bool)
    (hcap : ramLatencyPred + extra + 3 ≤ 2 ^ 53) : Config :=
  ⟨standardRaw dataPred coeffPred tailPred ramLatencyPred multLatency extra bitWidth hdl embedded,
   by
    simp [RawConfig.Legal, RawConfig.PrimitiveLegal, RawConfig.Integral,
      RawConfig.DelayWithinFlintmax, RawConfig.delayNumerator,
      RawConfig.delayDenominator, RawConfig.exponent, standardRaw]
    omega⟩

theorem standard_parameters (n c k l m d : Nat) (bp : Int) (hdl embedded : Bool)
    (hcap : l + d + 3 ≤ 2 ^ 53) :
    (standardConfig n c k l m d bp hdl embedded hcap).N = n + 1 ∧
    (standardConfig n c k l m d bp hdl embedded hcap).C = c + 1 ∧
    (standardConfig n c k l m d bp hdl embedded hcap).K = c + k + 2 ∧
    (standardConfig n c k l m d bp hdl embedded hcap).L = l + 1 ∧
    (standardConfig n c k l m d bp hdl embedded hcap).M = m ∧
    (standardConfig n c k l m d bp hdl embedded hcap).D = l + d + 3 ∧
    (standardConfig n c k l m d bp hdl embedded hcap).inputBP = bp - 1 := by
  simp [standardConfig, standardRaw, Config.N, Config.C, Config.K, Config.M,
    Config.L, Config.D, Config.inputBP, RawConfig.delayQuotient,
    RawConfig.delayNumerator, RawConfig.delayDenominator, RawConfig.exponent] <;> omega

def negativeExponentRaw : RawConfig :=
  { defaultRaw with pfbSize := -1, nInputs := 0, nPolBlocks := 256 }

def negativeExponentConfig : Config := ⟨negativeExponentRaw, by decide⟩

/-- A negative exponent is productive when polarization blocks cancel its
denominator and the resulting delay fits within `flintmax`. -/
theorem negative_exponent_witness :
    negativeExponentRaw.exponent = -1 ∧
    negativeExponentConfig.D = 128 ∧
    resolve negativeExponentRaw = some negativeExponentConfig := by
  exact ⟨rfl, rfl, resolve_config negativeExponentConfig⟩

/-- CASPER-204 fixed witness: `n_pol_blocks = 0` is rejected by `first_tap_real_init`
ahead of child initialization, even with invalid latency or widths. -/
theorem zero_pol_rejected_witness :
    classify { defaultRaw with nPolBlocks := 0, bramLatency := -7, coeffBitWidth := -3 } =
      .parentPolBlocksError ∧
    resolve { defaultRaw with nPolBlocks := 0, bramLatency := -7, coeffBitWidth := -3 } =
      none := by decide

theorem negative_delay_witness :
    classify { defaultRaw with nPolBlocks := -1 } = .parentPolBlocksError := by decide

theorem zero_bram_latency_witness :
    classify { defaultRaw with pfbSize := 0, nInputs := 0, nPolBlocks := 4, bramLatency := 0 } =
      .nonPositiveBramLatency := by decide

theorem one_delay_witness :
    classify { defaultRaw with pfbSize := 0, nInputs := 0, nPolBlocks := 1, bramLatency := 1 } =
      .sourceLengthError := by decide

theorem source_boundary_witness :
    classify { defaultRaw with pfbSize := 0, nInputs := 0, nPolBlocks := 4 } =
      .sourceLengthError := by decide

theorem delay_exceeds_flintmax_witness :
    classify { defaultRaw with pfbSize := 54, nInputs := 0, nPolBlocks := 1 } =
      .delayExceedsFlintmax := by decide

theorem fractional_delay_witness :
    classify { defaultRaw with pfbSize := -1, nInputs := 0, nPolBlocks := 11 } =
      .nonIntegralDelay := by decide

theorem fractional_short_delay_witness :
    classify { defaultRaw with pfbSize := -1, nInputs := 0, nPolBlocks := 1 } =
      .nonIntegralDelay := by decide

theorem negative_latency_witness :
    classify { defaultRaw with multLatency := -1 } = .primitiveDomainError := by decide

theorem empty_tail_witness :
    classify { defaultRaw with coeffWidth := 8 } = .primitiveDomainError := by decide

/-- Width-one data, width-one coefficients, zero multiplier latency, unit BRAM latency,
minimum delay `D = 3`, and negative binary points are all productive. -/
theorem small_productive_witness :
    classify (standardRaw 0 0 0 0 0 0 (-2) true true) = .productive := by decide

end Casper.FirstTapReal

namespace Casper.FirstTapReal.Mask

/-!
## Evaluated MATLAB values, comparisons, callbacks, validation, and `reuse_block`

Covers all 11 numeric/logical MATLAB classes plus UTF-16 `char` and nested `cell`
arrays, `±∞` distinctness, real and imaginary `NaN`, arbitrary empty shapes,
exact `isequal`/`isequaln`/`sameValues`, scalar-cell `strcmp`, `get_var`,
`same_state`/`save_state` version-3 snapshots, `first_tap_real_init`,
`pfb_coeff_gen_calc` (CASPER-187), `validate_delay_bram` / `delay_bram_address_count`
(CASPER-336 / CASPER-204), and `reuse_block` handle resolution with omitted-parameter
preservation.
-/

inductive Class where
  | double | single | int8 | uint8 | int16 | uint16 | int32 | uint32
  | int64 | uint64 | logical | char
  deriving DecidableEq, Repr

def className : Class → String
  | .double => "double"
  | .single => "single"
  | .int8 => "int8"
  | .uint8 => "uint8"
  | .int16 => "int16"
  | .uint16 => "uint16"
  | .int32 => "int32"
  | .uint32 => "uint32"
  | .int64 => "int64"
  | .uint64 => "uint64"
  | .logical => "logical"
  | .char => "char"

def isNumericClass : Class → Bool
  | .logical | .char => false
  | _ => true

inductive Part where
  | finite (q : Rat)
  | nan | posInf | negInf
  deriving DecidableEq, Repr

structure Number where
  re : Part
  im : Part := .finite 0
  deriving DecidableEq, Repr

inductive Value where
  | array (cls : Class) (shape : List Nat) (complexStorage : Bool) (data : List Number)
  | cell (shape : List Nat) (data : List Value)
  deriving Repr

def units (c : Char) : List Nat :=
  let n := c.toNat
  if n < 65536 then [n]
  else [0xd800 + (n - 65536) / 1024, 0xdc00 + (n - 65536) % 1024]

def integer (i : Int) : Number := ⟨.finite i, .finite 0⟩
def scalar (c : Class) (i : Int) : Value := .array c [1, 1] false [integer i]
def num (i : Int) : Value := scalar .double i
def flag (b : Bool) : Value := scalar .logical (if b then 1 else 0)
def posInfVal (c : Class) : Value := .array c [1, 1] false [⟨.posInf, .finite 0⟩]
def negInfVal (c : Class) : Value := .array c [1, 1] false [⟨.negInf, .finite 0⟩]
def imagNanVal (c : Class) (r : Rat) : Value := .array c [1, 1] true [⟨.finite r, .nan⟩]

def text (s : String) : Value :=
  let u := s.toList.flatMap units
  .array .char (if u.isEmpty then [0, 0] else [1, u.length]) false
    (u.map fun (n : Nat) => integer n)

def row (vs : List Value) : Value := .cell [1, vs.length] vs
def emptyDefaults : Value := .cell [0, 0] []
def missing : Value := .array .double [1, 1] false [⟨.nan, .finite 0⟩]

/-- Prefix traversal with explicit cell arities. Class erasure is allowed
only for ordinary MATLAB comparisons. Each shape survives even at numel 0. -/
inductive Token where
  | leaf (cls : Option Class) (shape : List Nat) (data : List Number)
  | frame (shape : List Nat) (arity : Nat)
  deriving DecidableEq, Repr

def tokens (strict : Bool) : Value → List Token
  | .array c dims _ xs => [.leaf (if strict then some c else none) dims xs]
  | .cell dims xs => .frame dims xs.length :: xs.flatMap (tokens strict)

def noNaN : Token → Bool
  | .frame .. => true
  | .leaf _ _ xs => xs.all fun x => decide (x.re ≠ .nan ∧ x.im ≠ .nan)

def isequaln (a b : Value) : Bool := decide (tokens false a = tokens false b)
def isequal (a b : Value) : Bool := isequaln a b && (tokens false a).all noNaN
def sameValues (a b : Value) : Bool := decide (tokens true a = tokens true b)

/-- MATLAB `strcmp(v, target)` returning scalar logical true: matches a `char` array
with exact UTF-16 code units, OR a 1x1 cell containing a matching `char` array
(one level of scalar-cell unwrapping only; never numeric coercion). -/
def strcmpScalar (v : Value) (target : String) : Bool :=
  let u := target.toList.flatMap units
  let expectedDims := if u.isEmpty then [0, 0] else [1, u.length]
  let expectedData := u.map fun (n : Nat) => integer n
  match v with
  | .array .char dims _ xs => decide (dims = expectedDims ∧ xs = expectedData)
  | .cell [1, 1] [inner] =>
    match inner with
    | .array .char dims _ xs => decide (dims = expectedDims ∧ xs = expectedData)
    | _ => false
  | _ => false

theorem numeric_equality (a b : Class) (s t : List Nat) (x y : List Number) (r i : Bool) :
    isequaln (.array a s r x) (.array b t i y) = true ↔ s = t ∧ x = y := by
  simp [isequaln, tokens]

theorem typed_equality (a b : Class) (s t : List Nat) (x y : List Number) (r i : Bool) :
    sameValues (.array a s r x) (.array b t i y) = true ↔ a = b ∧ s = t ∧ x = y := by
  simp [sameValues, tokens]

theorem ordinary_equality (a b : Class) (s t : List Nat) (x y : List Number) (r i : Bool) :
    isequal (.array a s r x) (.array b t i y) = true ↔
      s = t ∧ x = y ∧ ∀ v ∈ x, v.re ≠ .nan ∧ v.im ≠ .nan := by
  simp [isequal, isequaln, tokens, noNaN, and_assoc]

theorem cell_comparison (s t : List Nat) (x y : List Value) :
    sameValues (.cell s x) (.cell t y) = true ↔
      s = t ∧ x.length = y.length ∧ x.flatMap (tokens true) = y.flatMap (tokens true) := by
  simp [sameValues, tokens, and_assoc]

theorem nested_class_miss (a b : Class) (h : a ≠ b) (n : Int) (tail : List Value) :
    sameValues (row [row (scalar a n :: tail)]) (row [row (scalar b n :: tail)]) = false := by
  simp [row, scalar, sameValues, tokens, h]

theorem same_empty_shape (a b : Class) (s t : List Nat) :
    isequal (.array a s false []) (.array b t false []) = true ↔ s = t := by
  simp [isequal, isequaln, tokens, noNaN]

theorem class_names_and_numeric :
    [Class.double, .single, .int8, .uint8, .int16, .uint16, .int32, .uint32,
      .int64, .uint64, .logical, .char].map className =
      ["double", "single", "int8", "uint8", "int16", "uint16", "int32", "uint32",
       "int64", "uint64", "logical", "char"] ∧
    [Class.double, .single, .int8, .uint8, .int16, .uint16, .int32, .uint32,
      .int64, .uint64, .logical, .char].map isNumericClass =
      [true, true, true, true, true, true, true, true, true, true, false, false] := ⟨rfl, rfl⟩

theorem code_unit_rule (c : Char) :
    units c = if c.toNat < 65536 then [c.toNat]
      else [55296 + (c.toNat - 65536) / 1024, 56320 + (c.toNat - 65536) % 1024] := rfl

theorem inf_distinctness (a b : Class) :
    isequal (posInfVal a) (negInfVal b) = false ∧
    isequaln (posInfVal a) (negInfVal b) = false ∧
    isequal (posInfVal a) (posInfVal b) = true ∧
    isequal (negInfVal a) (negInfVal b) = true := by
  simp [posInfVal, negInfVal, isequal, isequaln, tokens, noNaN]

theorem imaginary_nan_semantics (a b : Class) (r : Rat) :
    isequal (imagNanVal a r) (imagNanVal b r) = false ∧
    isequaln (imagNanVal a r) (imagNanVal b r) = true ∧
    (sameValues (imagNanVal a r) (imagNanVal b r) = true ↔ a = b) := by
  simp [imagNanVal, isequal, isequaln, sameValues, tokens, noNaN]

theorem utf16_shapes_and_strcmp :
    isequal (text "𝄞") (.array .uint16 [1, 2] false [integer 55348, integer 56606]) = true ∧
    isequal (text "A") (scalar .uint8 65) = true ∧
    isequal (flag true) (num 1) = true ∧
    sameValues (num 1) (.array .double [1, 1] true [integer 1]) = true ∧
    isequal (num 1) (.array .double [1, 1] true [⟨.finite 1, .finite 1⟩]) = false ∧
    isequal (.array .double [0, 0] false []) (.array .double [0, 2] false []) = false ∧
    isequal (.array .double [0, 2] false []) (.array .double [2, 0] false []) = false ∧
    sameValues (.cell [0, 2] []) (.cell [2, 0] []) = false ∧
    isequaln missing missing = true ∧
    isequal (row [missing]) (row [missing]) = false ∧
    strcmpScalar (text "off") "off" = true ∧
    strcmpScalar (row [text "off"]) "off" = true ∧
    strcmpScalar (row [row [text "off"]]) "off" = false ∧
    strcmpScalar (row [text "off", text "off"]) "off" = false ∧
    strcmpScalar (scalar .uint8 65) "A" = false := by
  simp only [isequal, isequaln, sameValues, strcmpScalar, text, row, num, scalar, flag, missing,
    tokens, List.flatMap_cons, List.flatMap_nil]
  decide

/-! ### `get_var` odd-key lookup and `same_state`/`save_state` version-3 cache -/

inductive Arg where
  | pair (name : String) (value : Value)
  | defaults (entries : List Arg)
  deriving Repr

def pairs : List Arg → List (String × Value)
  | [] => []
  | .pair k v :: rest => (k, v) :: pairs rest
  | .defaults xs :: rest =>
    let inner := (pairs xs).flatMap fun (k, v) => [text k, v]
    ("defaults", if inner.isEmpty then emptyDefaults else row inner) :: pairs rest

def flatArgs (args : List Arg) : Value := row ((pairs args).flatMap fun (k, v) => [text k, v])

/-- Raw cell-valued defaults can also arrive as ordinary evaluated arguments.
`get_var` compares `varname` against elements of the cell array `names = varargin(1:2:end)`,
so only `char` elements matching `varname` hit (never numeric or nested-cell keys). -/
def scanCells (name : String) : List Value → Option Value × Option Value
  | k :: v :: rest =>
    let later := scanCells name rest
    let direct := if sameValues k (text name) then some v else later.1
    let nested := if sameValues k (text "defaults") then
        match v with
        | .cell _ xs =>
          let sub := scanCells name xs
          some (sub.1.getD (sub.2.getD missing))
        | _ => some missing
      else later.2
    (direct, nested)
  | _ => (none, none)

def rawDefaults (name : String) : Value → Value
  | .cell _ xs =>
    let found := scanCells name xs
    found.1.getD (found.2.getD missing)
  | _ => missing

def fallback (name : String) : List Arg → Value
  | [] => missing
  | .pair k v :: rest => if k = "defaults" then rawDefaults name v else fallback name rest
  | .defaults xs :: _ => ((pairs xs).lookup name).getD (fallback name xs)

def getVar (name : String) (args : List Arg) : Value :=
  ((pairs args).lookup name).getD (fallback name args)

theorem first_key (k : String) (v : Value) (tail : List Arg) :
    getVar k (.pair k v :: tail) = v := by simp [getVar, pairs]

theorem skip_value (k n : String) (v : Value) (tail : List Arg)
    (h : k ≠ n) (hd : k ≠ "defaults") :
    getVar n (.pair k v :: tail) = getVar n tail := by
  simp [getVar, pairs, List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm h), fallback, hd]

theorem recurse_defaults (n : String) (xs rest : List Arg) (hn : n ≠ "defaults") :
    getVar n (.defaults xs :: rest) =
      ((pairs rest).lookup n).getD (getVar n xs) := by
  simp [getVar, pairs, List.lookup_cons, fallback, beq_eq_false_iff_ne.mpr hn]

theorem raw_defaults_lookup (n : String) (v : Value) (tail : List Arg)
    (h : n ≠ "defaults") :
    getVar n (.pair "defaults" v :: tail) =
      ((pairs tail).lookup n).getD (rawDefaults n v) := by
  simp [getVar, pairs, List.lookup_cons, beq_eq_false_iff_ne.mpr h, fallback]

theorem lookup_order :
    isequal (getVar "k" [.pair "x" (text "k"), .defaults [.pair "k" (num 0)],
      .pair "k" (num 7), .pair "k" (num 9)]) (num 7) = true ∧
    isequal (getVar "k" [.pair "x" (text "defaults"),
      .defaults [.pair "y" (num 0), .defaults [.pair "k" (num 2)]],
      .defaults [.pair "k" (num 3)]]) (num 2) = true ∧
    isequaln (getVar "absent" [.defaults []]) missing = true := by
  simp [getVar, pairs, fallback, List.lookup_cons, num, missing, scalar, isequal, isequaln,
    tokens, noNaN, integer]

/-! ### CASPER-187 window menu and `pfb_coeff_gen_calc` dispatch -/

/-- Exact 17 `WindowType` popup entries in `first_tap_real_mask.xml` (SID 82). -/
def windowOptions : List String :=
  ["bartlett", "barthannwin", "blackman", "blackmanharris", "bohamwin",
   "chebwin", "flattopwin", "gausswin", "hamming", "hann", "kaiser",
   "nuttallwin", "parzenwin", "rectwin", "tukeywin", "triang", "userwindow"]

inductive WindowCall where
  | ramp
  | matlab (name : String) (samples : Nat)
  | python (name : String) (samples : Nat)
  | rethrow
  deriving DecidableEq, Repr

inductive WindowStatus where
  | available | undefinedFunction | otherError
  deriving DecidableEq, Repr

/-- `pfb_coeff_gen_calc.m` non-debug normalization uses `strcmp(WindowType, 'bohamwin')`
(accepting both `'bohamwin'` and `{'bohamwin'}`) and maps it to `'bohmanwin'` before
MATLAB `window(...)` and the `MATLAB:UndefinedFunction` Python `int32` fallback. -/
def normalizeWindow (w : Value) (rawName : String) : String :=
  if strcmpScalar w "bohamwin" then "bohmanwin" else rawName

def coefficientCall (w : Value) (rawName : String) (count : Nat) (debug : Bool)
    (status : WindowStatus) : WindowCall :=
  if debug then .ramp else
    let name := normalizeWindow w rawName
    match status with
    | .available => .matlab name count
    | .undefinedFunction => .python name (min count 2147483647)
    | .otherError => .rethrow

theorem popup_contract : windowOptions =
    ["bartlett", "barthannwin", "blackman", "blackmanharris", "bohamwin",
     "chebwin", "flattopwin", "gausswin", "hamming", "hann", "kaiser",
     "nuttallwin", "parzenwin", "rectwin", "tukeywin", "triang", "userwindow"] ∧
    windowOptions.length = 17 ∧ windowOptions[4]? = some "bohamwin" ∧
    windowOptions[16]? = some "userwindow" := ⟨rfl, rfl, rfl, rfl⟩

theorem bohman_dispatch (count : Nat) :
    coefficientCall (text "bohamwin") "bohamwin" count false .available =
      .matlab "bohmanwin" count ∧
    coefficientCall (text "bohamwin") "bohamwin" count false .undefinedFunction =
      .python "bohmanwin" (min count 2147483647) ∧
    coefficientCall (row [text "bohamwin"]) "bohamwin" count false .available =
      .matlab "bohmanwin" count := by
  have h1 : strcmpScalar (text "bohamwin") "bohamwin" = true := by decide
  have h2 : strcmpScalar (row [text "bohamwin"]) "bohamwin" = true := by decide
  simp [coefficientCall, normalizeWindow, h1, h2]

theorem other_windows (w : String) (n : Nat) (h : strcmpScalar (text w) "bohamwin" = false) :
    coefficientCall (text w) w n false .available = .matlab w n ∧
    coefficientCall (text w) w n false .undefinedFunction = .python w (min n 2147483647) := by
  simp [coefficientCall, normalizeWindow, h]

theorem debug_bypasses_window (w : Value) (raw : String) (n : Nat) (s : WindowStatus) :
    coefficientCall w raw n true s = .ramp ∧
    coefficientCall w raw n false .otherError = .rethrow := ⟨rfl, rfl⟩

/-! ### `first_tap_real` mask callback order, `use_hdl` callback, and cache -/

def onOff (b : Bool) : String := if b then "on" else "off"

/-- Exact 12-argument `<Initialization>` order in `first_tap_real_mask.xml` (SID 82):
note `n_pol_blocks` is parameter #2 in the dialog, but argument #9 in the callback. -/
def parentArgs (r : RawConfig) (fw : Value) : List Arg :=
  [.pair "PFBSize" (num r.pfbSize), .pair "CoeffBitWidth" (num r.coeffBitWidth),
   .pair "TotalTaps" (num r.totalTaps), .pair "BitWidthIn" (num r.bitWidthIn),
   .pair "WindowType" (text r.windowType), .pair "mult_latency" (num r.multLatency),
   .pair "bram_latency" (num r.bramLatency), .pair "n_inputs" (num r.nInputs),
   .pair "n_pol_blocks" (num r.nPolBlocks), .pair "fwidth" fw,
   .pair "use_hdl" (text (onOff r.useHDL)), .pair "use_embedded" (text (onOff r.useEmbedded))]

/-- Exact initializer fallback list in `first_tap_real_init.m` line 43. -/
def parentDefaults : List Arg :=
  [.pair "n_pol_blocks" (num 1), .pair "block_version" (num 1)]

theorem parent_defaults_exact :
    parentDefaults = [.pair "n_pol_blocks" (num 1), .pair "block_version" (num 1)] := rfl

theorem parent_callback_order (r : RawConfig) (fw : Value) :
    (pairs (parentArgs r fw)).map Prod.fst =
      ["PFBSize", "CoeffBitWidth", "TotalTaps", "BitWidthIn", "WindowType",
       "mult_latency", "bram_latency", "n_inputs", "n_pol_blocks",
       "fwidth", "use_hdl", "use_embedded"] := by
  simp [parentArgs, pairs]

theorem saved_callback :
    parentArgs defaultRaw (num 1) =
      [.pair "PFBSize" (num 6), .pair "CoeffBitWidth" (num 8),
       .pair "TotalTaps" (num 4), .pair "BitWidthIn" (num 8),
       .pair "WindowType" (text "hamming"), .pair "mult_latency" (num 1),
       .pair "bram_latency" (num 3), .pair "n_inputs" (num 2),
       .pair "n_pol_blocks" (num 8), .pair "fwidth" (num 1),
       .pair "use_hdl" (text "on"), .pair "use_embedded" (text "off")] := rfl

/-- `use_hdl` checkbox callback in `first_tap_real_mask.xml` (12 mask visibilities). -/
def hdlCallback (hdl : Value) (embedded : Bool) : Bool × List Bool :=
  if strcmpScalar hdl "on" then (false, List.replicate 11 true ++ [false])
  else (embedded, List.replicate 12 true)

theorem hdl_callback_exact (e : Bool) :
    hdlCallback (text "on") e = (false, List.replicate 11 true ++ [false]) ∧
    hdlCallback (row [text "on"]) e = (false, List.replicate 11 true ++ [false]) ∧
    hdlCallback (text "off") e = (e, List.replicate 12 true) := by
  have h1 : strcmpScalar (text "on") "on" = true := by decide
  have h2 : strcmpScalar (row [text "on"]) "on" = true := by decide
  have h3 : strcmpScalar (text "off") "on" = false := by decide
  simp [hdlCallback, h1, h2, h3]

structure Cache where
  version : Option Value := none
  state : Option Nat := none
  snapshot : Option Value := none
  parameters : List (String × Value) := []

def sameState (cache : Cache) (hash : Nat) (key : Value) : Bool :=
  cache.version.any (fun v => isequal v (num 3)) &&
    cache.state == some hash && cache.snapshot.any (fun v => sameValues v key)

theorem hit_iff (cache : Cache) (hash : Nat) (key : Value) :
    sameState cache hash key = true ↔
      (∃ v, cache.version = some v ∧ isequal v (num 3) = true) ∧
      cache.state = some hash ∧
      ∃ v, cache.snapshot = some v ∧ tokens true v = tokens true key := by
  rcases cache with ⟨_ | v, s, _ | x, p⟩ <;> simp [sameState, sameValues, and_assoc]

theorem collision_miss (v : Option Value) (h : Nat) (old new : Value)
    (p : List (String × Value)) (diff : tokens true old ≠ tokens true new) :
    sameState ⟨v, some h, some old, p⟩ h new = false := by
  simp [sameState, sameValues, diff]

theorem version_three (c : Class) (s : List Nat) (z : Bool) (xs : List Number) :
    isequal (.array c s z xs) (num 3) = true ↔ s = [1, 1] ∧ xs = [integer 3] := by
  rw [num, scalar, ordinary_equality]
  simp [integer]
  intro _ eq
  subst xs
  simp

theorem old_cache_miss (s : Option Nat) (key : Value) (h : Nat)
    (p : List (String × Value)) : sameState ⟨none, s, none, p⟩ h key = false := rfl

def savedFields (args : List Arg) : List (String × Value) := (pairs args).reverse

def saveState (library : Bool) (hash : Nat) (key : Value) (params : List Arg) : Cache :=
  if library then { parameters := savedFields params }
  else ⟨some (num 3), some hash, some key, savedFields params⟩

theorem save_contract (h : Nat) (key : Value) (p : List Arg) :
    saveState false h key p = ⟨some (num 3), some h, some key, (pairs p).reverse⟩ ∧
    saveState true h key p = ⟨none, none, none, (pairs p).reverse⟩ ∧
    sameState (saveState false h key p) h key = true ∧
    sameState (saveState true h key p) h key = false := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  have hv : isequal (num 3) (num 3) = true := by
    simp [isequal, isequaln, num, scalar, tokens, noNaN, integer]
  simp [sameState, saveState, sameValues, hv]

def isEmptyValue : Value → Bool
  | .array _ s _ _ | .cell s _ => s.contains 0

inductive Evaluation where
  | skipped | empty | nonempty | failed (message : String)

def evalError : Evaluation → Option String
  | .skipped | .empty => none
  | .nonempty => some "casper:emptyMaskParamError"
  | .failed error => some error

def preflight (evaluation : String → Evaluation) (args : List Arg) : Option String :=
  (pairs args).findSome? fun (name, v) => if isEmptyValue v then evalError (evaluation name) else none

theorem empty_before_hash (n : String) (s : List Nat) (xs : List Arg)
    (h : 0 ∈ s) (ev : String → Evaluation) (bad : ev n = .nonempty) :
    preflight ev (.pair n (.cell s []) :: xs) = some "casper:emptyMaskParamError" := by
  simp [preflight, pairs, isEmptyValue, h, bad, evalError]

def topClass : Value → Option Class
  | .array c .. => some c
  | .cell .. => none

def parametersMatch (old fresh : List (String × Value)) : Bool :=
  let names := ((old ++ fresh).map Prod.fst).eraseDups
  names.all fun k =>
    match old.lookup k, fresh.lookup k with
    | some a, some b => isequaln a b && decide (topClass a = topClass b)
    | _, _ => false

structure Host where
  library : Bool
  maskOK : Bool
  cache : Cache
  hash : Value → Nat
  evaluation : String → Evaluation

inductive Save where
  | odd | unchanged | write (cache : Cache)

def saveRequest (host : Host) (separate : Option Value) (params : List Arg)
    (odd persistentFlag : Bool) : Save :=
  if odd then .odd else
  let key := separate.getD (flatArgs params)
  let h := host.hash key
  let next := saveState host.library h key params
  if separate.isSome && persistentFlag && !host.library &&
      sameState host.cache h key && parametersMatch host.cache.parameters next.parameters then
    .unchanged
  else .write next

theorem separate_save (host : Host) (key : Value) (params : List Arg) (persistentFlag : Bool) :
    saveRequest host (some key) params false persistentFlag =
      if persistentFlag = true ∧ host.library = false ∧
          sameState host.cache (host.hash key) key = true ∧
          parametersMatch host.cache.parameters (pairs params).reverse = true
      then .unchanged else .write (saveState host.library (host.hash key) key params) := by
  cases h : host.library <;> simp [saveRequest, saveState, h, savedFields, and_assoc]

theorem ordinary_save (host : Host) (params : List Arg) (p : Bool) (opt : Option Value) :
    saveRequest host none params false p =
      .write (saveState host.library (host.hash (flatArgs params)) (flatArgs params) params) ∧
    saveRequest host opt params true p = .odd := ⟨rfl, rfl⟩

/-! ### Typed validation in `first_tap_real_init.m` and `validate_delay_bram.m` -/

inductive Attribute where
  | numeric | scalar | real | finite | integer | nonnegative | positive | flintmax
  deriving DecidableEq, Repr

inductive Diagnostic where
  | invalid (caller field : String) (failure : Attribute)
  | geometry (message : String)
  deriving DecidableEq, Repr

/-- `validateattributes(n_pol_blocks, {'numeric'}, {'scalar', 'real', 'finite', 'integer', 'positive'}, ...)`
in `first_tap_real_init.m`. Note: NO logical-to-double conversion, so `.logical` fails `.numeric`. -/
def checkPositiveNumericScalar : Value → Except Attribute Nat
  | .cell .. => .error .numeric
  | .array c dims z xs =>
    if !isNumericClass c then .error .numeric
    else if dims ≠ [1, 1] then .error .scalar
    else if z then .error .real
    else match xs with
    | [⟨.finite q, _⟩] =>
      if q.den ≠ 1 then .error .integer
      else if q.num ≤ 0 then .error .positive
      else .ok q.num.toNat
    | [_] => .error .finite
    | _ => .error .scalar

def validatePolBlocks (v : Value) : Except Diagnostic Nat :=
  match checkPositiveNumericScalar v with
  | .error e => .error (.invalid "first_tap_real_init" "n_pol_blocks" e)
  | .ok n => .ok n

/-- `islogical` inputs undergo `double(...)` conversion before `validateattributes`
in `validate_delay_bram.m` and `delay_bram_address_count.m`. -/
def checkBramScalar : Value → Except Attribute Nat
  | .cell .. => .error .numeric
  | .array c dims z xs =>
    if c = .char then .error .numeric
    else if dims ≠ [1, 1] then .error .scalar
    else if z then .error .real
    else match xs with
    | [⟨.finite q, _⟩] =>
      if q.den ≠ 1 then .error .integer
      else if q.num < 0 then .error .nonnegative
      else .ok q.num.toNat
    | [_] => .error .finite
    | _ => .error .scalar

def diagnostic (d l : Nat) : String :=
  "delay_bram_init: delay value (" ++ toString d ++ ") must exceed BRAM latency (" ++
  toString l ++ ") by at least two clocks."

def addressCount (d l : Nat) : Nat := if l < 1 ∨ d - l < 2 then 0 else d - l

inductive Validation where
  | reject (reason : Diagnostic)
  | bypass
  | draw (depth latency : Nat)
  deriving DecidableEq, Repr

def validateDelay (depth latency : Value) : Validation :=
  match checkBramScalar depth with
  | .error e => .reject (.invalid "delay_bram_init" "DelayLen" e)
  | .ok d =>
    if d > 2 ^ 53 then .reject (.invalid "delay_bram_init" "DelayLen" .flintmax)
    else if d = 0 then .bypass
    else match checkBramScalar latency with
    | .error e => .reject (.invalid "delay_bram_address_count" "bram_latency" e)
    | .ok l =>
      let count := addressCount d l
      if l = 0 then .reject (.invalid "delay_bram_init" "bram_latency" .positive)
      else if l > 2 ^ 53 then .reject (.invalid "delay_bram_init" "bram_latency" .flintmax)
      else if count = 0 then .reject (.geometry (diagnostic d l))
      else .draw d l

/-- `double(x)` normalization applied to `TotalTaps` in `first_tap_real_init.m` line 50. -/
def toDouble : Value → Value
  | .array _ dims z xs => .array .double dims z xs
  | v => v

inductive ParentResult where
  | invalid (reason : Diagnostic)
  | failure (reason : String)
  | retained
  | update (writes : List (String × String × Value)) (annotation : String × Value) (saved : Cache)

/-- Full `first_tap_real_init.m` control order:
1. `defaults = {'n_pol_blocks', 1, 'block_version', 1}`
2. `validateattributes(n_pol_blocks, ...)` BEFORE `same_state` and `check_mask_type`
3. `same_state` preflight and version-3 cache check BEFORE `check_mask_type`
4. `check_mask_type(blk, 'first_tap_real')`
5. `TotalTaps = double(get_var(...))`, `set_param([blk,'/Mult'], 'use_embedded', ...)`,
   `set_param([blk,'/Mult'], 'use_behavioral_HDL', ...)`, `AttributesFormatString = 'taps=%d'`,
   `save_state(...)`. -/
def parentInit (host : Host) (args : List Arg) : ParentResult :=
  let state := Arg.defaults parentDefaults :: args
  let key := flatArgs state
  match validatePolBlocks (getVar "n_pol_blocks" state) with
  | .error err => .invalid err
  | .ok _ =>
    match preflight host.evaluation state with
    | some err => .failure err
    | none =>
      if sameState host.cache (host.hash key) key then .retained
      else if !host.maskOK then .failure "casper:MaskTypeMismatch"
      else
        let taps := toDouble (getVar "TotalTaps" state)
        let hdl := getVar "use_hdl" state
        let emb := getVar "use_embedded" state
        .update [("Mult", "use_embedded", emb), ("Mult", "use_behavioral_HDL", hdl)]
          ("taps=%d", taps) (saveState host.library (host.hash key) key state)

theorem pol_validation_before_cache (host : Host) (args : List Arg) (e : Diagnostic)
    (bad : validatePolBlocks (getVar "n_pol_blocks" (.defaults parentDefaults :: args)) = .error e) :
    parentInit host args = .invalid e := by
  simp [parentInit, bad]

theorem pol_validation_rejects_zero_and_logical :
    validatePolBlocks (num 0) = .error (.invalid "first_tap_real_init" "n_pol_blocks" .positive) ∧
    validatePolBlocks (num (-2)) = .error (.invalid "first_tap_real_init" "n_pol_blocks" .positive) ∧
    validatePolBlocks (flag true) = .error (.invalid "first_tap_real_init" "n_pol_blocks" .numeric) ∧
    validatePolBlocks (text "1") = .error (.invalid "first_tap_real_init" "n_pol_blocks" .numeric) ∧
    validatePolBlocks (posInfVal .double) = .error (.invalid "first_tap_real_init" "n_pol_blocks" .finite) ∧
    validatePolBlocks (negInfVal .double) = .error (.invalid "first_tap_real_init" "n_pol_blocks" .finite) ∧
    validatePolBlocks (imagNanVal .double 1) = .error (.invalid "first_tap_real_init" "n_pol_blocks" .real) ∧
    validatePolBlocks (scalar .uint8 4) = .ok 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [validatePolBlocks, checkPositiveNumericScalar, isNumericClass,
      num, flag, text, scalar, integer, posInfVal, negInfVal, imagNanVal] <;> decide

theorem parent_default_pol_is_one :
    getVar "n_pol_blocks" [.defaults parentDefaults] = num 1 ∧
    validatePolBlocks (getVar "n_pol_blocks" [.defaults parentDefaults]) = .ok 1 := by
  have hv : getVar "n_pol_blocks" [.defaults parentDefaults] = num 1 := by
    simp [getVar, pairs, fallback, parentDefaults, List.lookup_cons]
  refine ⟨hv, ?_⟩
  rw [hv]
  simp [validatePolBlocks, checkPositiveNumericScalar, isNumericClass, num, scalar, integer]

theorem parent_hit (host : Host) (args : List Arg) (n : Nat)
    (vok : validatePolBlocks (getVar "n_pol_blocks" (.defaults parentDefaults :: args)) = .ok n)
    (ok : preflight host.evaluation (.defaults parentDefaults :: args) = none)
    (hit : sameState host.cache (host.hash (flatArgs (.defaults parentDefaults :: args)))
      (flatArgs (.defaults parentDefaults :: args)) = true) :
    parentInit host args = .retained := by
  simp [parentInit, vok, ok, hit]

theorem parent_update (host : Host) (args : List Arg) (n : Nat)
    (vok : validatePolBlocks (getVar "n_pol_blocks" (.defaults parentDefaults :: args)) = .ok n)
    (ok : preflight host.evaluation (.defaults parentDefaults :: args) = none)
    (miss : sameState host.cache (host.hash (flatArgs (.defaults parentDefaults :: args)))
      (flatArgs (.defaults parentDefaults :: args)) = false)
    (mask : host.maskOK = true) :
    let state := Arg.defaults parentDefaults :: args
    let key := flatArgs state
    parentInit host args = .update
      [("Mult", "use_embedded", getVar "use_embedded" state),
       ("Mult", "use_behavioral_HDL", getVar "use_hdl" state)]
      ("taps=%d", toDouble (getVar "TotalTaps" state))
      (saveState host.library (host.hash key) key state) := by
  simp [parentInit, vok, ok, miss, mask]

theorem parent_preflight (host : Host) (args : List Arg) (n : Nat) (e : String)
    (vok : validatePolBlocks (getVar "n_pol_blocks" (.defaults parentDefaults :: args)) = .ok n)
    (err : preflight host.evaluation (.defaults parentDefaults :: args) = some e) :
    parentInit host args = .failure e := by
  simp [parentInit, vok, err]

theorem versionless_parent (host : Host) (args : List Arg)
    (legacy : host.cache.version = none) : parentInit host args ≠ .retained := by
  cases h1 : validatePolBlocks (getVar "n_pol_blocks" (.defaults parentDefaults :: args))
  · simp [parentInit, h1]
  · cases h2 : preflight host.evaluation (.defaults parentDefaults :: args)
    · simp only [parentInit, h1, h2, sameState, legacy, Option.any_none, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
      split <;> simp
    · simp [parentInit, h1, h2]

theorem bram_scalar_nat (n : Nat) : checkBramScalar (num n) = .ok n := by
  simp only [num, scalar, integer, checkBramScalar]
  change (if (1 : Nat) ≠ 1 then Except.error Attribute.integer else
    if (n : Int) < 0 then .error .nonnegative else .ok (n : Int).toNat) = _
  simp

theorem invalid_depth_first (depth latency : Value) (e : Attribute)
    (h : checkBramScalar depth = .error e) :
    validateDelay depth latency = .reject (.invalid "delay_bram_init" "DelayLen" e) := by
  rw [validateDelay, h]

theorem zero_skips_latency (latency : Value) : validateDelay (num 0) latency = .bypass := rfl

theorem invalid_latency_caller (d : Nat) (hd : 0 < d) (hb : d ≤ 2 ^ 53)
    (latency : Value) (e : Attribute) (h : checkBramScalar latency = .error e) :
    validateDelay (num d) latency =
      .reject (.invalid "delay_bram_address_count" "bram_latency" e) := by
  simp [validateDelay, bram_scalar_nat, Nat.not_lt.mpr hb, Nat.ne_of_gt hd, h]

theorem validation_partition (d l : Nat) :
    validateDelay (num d) (num l) =
      if 2 ^ 53 < d then .reject (.invalid "delay_bram_init" "DelayLen" .flintmax)
      else if d = 0 then .bypass
      else if l = 0 then .reject (.invalid "delay_bram_init" "bram_latency" .positive)
      else if 2 ^ 53 < l then .reject (.invalid "delay_bram_init" "bram_latency" .flintmax)
      else if d ≤ l + 1 then .reject (.geometry
        ("delay_bram_init: delay value (" ++ toString d ++ ") must exceed BRAM latency (" ++
          toString l ++ ") by at least two clocks."))
      else .draw d l := by
  simp only [validateDelay, bram_scalar_nat, addressCount, diagnostic, gt_iff_lt]
  repeat' first | rfl | split | omega

theorem validated_config (c : Config) :
    validateDelay (num c.D) (num c.L) = .draw c.D c.L := by
  rw [validation_partition]
  have := c.L_pos
  have := c.delay_gt_latency
  have := c.D_bounded
  repeat' first | rfl | split | omega

theorem address_count_contract (d l : Nat) :
    addressCount d l = if 0 < l ∧ l + 2 ≤ d then d - l else 0 := by
  unfold addressCount
  split <;> split <;> first | rfl | omega

theorem positive_ring_iff (d l : Nat) :
    validateDelay (num d) (num l) = .draw d l ↔ d ≤ 2 ^ 53 ∧ 0 < l ∧ l + 2 ≤ d := by
  rw [validation_partition]
  repeat' first | split | (constructor <;> intro h <;> first | contradiction | rfl | omega)

theorem typed_bram_failures :
    validateDelay (text "1") missing = .reject (.invalid "delay_bram_init" "DelayLen" .numeric) ∧
    validateDelay (.array .double [0, 2] false []) missing =
      .reject (.invalid "delay_bram_init" "DelayLen" .scalar) ∧
    validateDelay (.array .double [1, 1] true [integer 1]) missing =
      .reject (.invalid "delay_bram_init" "DelayLen" .real) ∧
    validateDelay (posInfVal .double) missing =
      .reject (.invalid "delay_bram_init" "DelayLen" .finite) ∧
    validateDelay (negInfVal .double) missing =
      .reject (.invalid "delay_bram_init" "DelayLen" .finite) ∧
    validateDelay (imagNanVal .double 1) missing =
      .reject (.invalid "delay_bram_init" "DelayLen" .real) ∧
    validateDelay (flag true) missing =
      .reject (.invalid "delay_bram_address_count" "bram_latency" .finite) ∧
    validateDelay (.array .single [1, 1] false [⟨.finite (1 / 2), .finite 0⟩]) missing =
      .reject (.invalid "delay_bram_init" "DelayLen" .integer) ∧
    validateDelay (num 4) (num (-1)) =
      .reject (.invalid "delay_bram_address_count" "bram_latency" .nonnegative) ∧
    validateDelay (num 2) (flag true) = .reject (.geometry
      "delay_bram_init: delay value (2) must exceed BRAM latency (1) by at least two clocks.") ∧
    validateDelay (num 4) (flag false) =
      .reject (.invalid "delay_bram_init" "bram_latency" .positive) ∧
    validateDelay (num 4) (flag true) = .draw 4 1 := by decide +kernel

end Casper.FirstTapReal.Mask
