/- Magnitude envelopes for the actual source twiddle implementations. -/
import CasperLean.FFT.BiplexNormHeadroom

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Stage two rotates by a unit coefficient and retains its real saturating
endpoint, costing at most one source LSB. -/
theorem biplexMixedStageTwiddled_two_norm_le (p : BiplexCoreP)
    (q : BusConvertQuant) (o : Ovf) (x y shift : ℕ → ℕ)
    (t0 lane index : ℕ) (hn : 2 ≤ p.FFTSize)
    (hw : 0 < (biplexCoreStageParams p 2).inputBitWidth)
    (hb : 0 ≤ biplexCoreBinPt p) (hl : lane < p.nInputs) :
    ‖biplexMixedStageTwiddled p q o x y shift t0 lane 1 index‖ ≤
      ‖biplexMixedObservedComplex p q o x y shift t0 lane 1
        (biplexSwap (2 ^ (p.FFTSize - 2)) index 1).1
        (biplexSwap (2 ^ (p.FFTSize - 2)) index 1).2‖ +
        ((2 : ℚ) ^ (-biplexCoreBinPt p) : ℝ) := by
  rw [biplexMixedStageTwiddled_two p q o x y shift t0 lane index hn hw hb hl]
  have hc : ‖biplexTwoCoefficient (biplexStageTwoSelect p index)‖ = 1 := by
    unfold biplexTwoCoefficient
    split_ifs <;> simp
  have he := biplexMixedStageTwoError_bound p q o x y shift t0 lane index hw hl
  rw [biplexCore_stage_binpt p 2 hb] at he
  have ht := norm_add_le
    (biplexTwoCoefficient (biplexStageTwoSelect p index) *
      biplexMixedObservedComplex p q o x y shift t0 lane 1
        (biplexSwap (2 ^ (p.FFTSize - 2)) index 1).1
        (biplexSwap (2 ^ (p.FFTSize - 2)) index 1).2)
    (biplexMixedStageTwoError p q o x y shift t0 lane index)
  rw [norm_mul, hc, one_mul] at ht
  exact le_trans ht (add_le_add le_rfl he)

/-- Actual stored coefficients have norm at most two from their source
format. A safe table conversion adds at most one complex output LSB. -/
theorem biplexMixedStageTwiddled_table_norm_le (p : BiplexCoreP)
    (d : BiplexCoreSyncDomain p) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index : ℕ)
    (hq : q.mode ≠ .truncate) (hk : 3 ≤ k + 1) (hN : k + 1 ≤ p.FFTSize)
    (hw : 1 < (biplexCoreStageParams p (k + 1)).inputBitWidth)
    (hl : lane < p.nInputs)
    (hB : BiplexMixedTablePredecessorHeadroom p q o x y shift t0 lane k index) :
    ‖biplexMixedStageTwiddled p q o x y shift t0 lane k index‖ ≤
      2 * ‖biplexMixedObservedComplex p q o x y shift t0 lane k
        (biplexSwap (2 ^ (p.FFTSize - (k + 1))) index 1).1
        (biplexSwap (2 ^ (p.FFTSize - (k + 1))) index 1).2‖ +
        ((2 : ℚ) ^ (-biplexCoreBinPt p) : ℝ) := by
  rw [biplexMixedStageTwiddled_table p q o x y shift t0 lane k index
    (biplexCore_sync_stage_domain p d (k + 1) (by omega) hN) hk d.binpt_nonneg hl]
  have hc := biplexStageStoredCoefficient_coarse p k index (by rw [d.coeff_width]; omega)
  have he := biplexMixedStageTableError_nearest_of_predecessor_headroom p d q o
    x y shift t0 lane k index hq hw hl hB
  have ht := norm_add_le
    (biplexStageStoredCoefficient p k index *
      biplexMixedObservedComplex p q o x y shift t0 lane k
        (biplexSwap (2 ^ (p.FFTSize - (k + 1))) index 1).1
        (biplexSwap (2 ^ (p.FFTSize - (k + 1))) index 1).2)
    (biplexMixedStageTableError p q o x y shift t0 lane k index)
  rw [norm_mul] at ht
  exact le_trans ht (add_le_add (mul_le_mul_of_nonneg_right hc (norm_nonneg _)) he)

/-- A magnitude allowance for the pass, quarter-turn and actual table paths.
The table coefficient factor is a format bound, independent of ROM accuracy. -/
noncomputable def biplexTwiddleNormEnvelope (bp : ℤ) (k : ℕ) (R : ℝ) : ℝ :=
  if k = 0 then R
  else if k = 1 then R + ((2 : ℚ) ^ (-bp) : ℝ)
  else 2 * R + ((2 : ℚ) ^ (-bp) : ℝ)

/-- A bound on the preceding B lane controls the actual twiddle magnitude
once the table converter's sufficient predecessor guard is met. -/
theorem biplexMixedStageTwiddled_norm_envelope (p : BiplexCoreP)
    (d : BiplexCoreSyncDomain p) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index : ℕ) (R : ℝ)
    (hq : q.mode ≠ .truncate) (hN : k + 1 ≤ p.FFTSize)
    (hw : 1 < (biplexCoreStageParams p (k + 1)).inputBitWidth)
    (hl : lane < p.nInputs)
    (hbound : ‖biplexMixedObservedComplex p q o x y shift t0 lane k
      (biplexSwap (2 ^ (p.FFTSize - (k + 1))) index 1).1
      (biplexSwap (2 ^ (p.FFTSize - (k + 1))) index 1).2‖ ≤ R)
    (hB : 3 ≤ k + 1 → BiplexMixedTablePredecessorHeadroom p q o x y shift t0 lane k index) :
    ‖biplexMixedStageTwiddled p q o x y shift t0 lane k index‖ ≤
      biplexTwiddleNormEnvelope (biplexCoreBinPt p) k R := by
  by_cases h0 : k = 0
  · subst k
    rw [biplexMixedStageTwiddled_pass p q o x y shift t0 lane index d.binpt_nonneg hl]
    simpa [biplexTwiddleNormEnvelope] using hbound
  · by_cases h1 : k = 1
    · subst k
      have hw' : 1 < (biplexCoreStageParams p 2).inputBitWidth := by simpa using hw
      have h := biplexMixedStageTwiddled_two_norm_le p q o x y shift t0 lane index
        hN (by omega) d.binpt_nonneg hl
      apply le_trans h
      simp only [biplexTwiddleNormEnvelope, Nat.one_ne_zero, ↓reduceIte]
      exact add_le_add hbound le_rfl
    · have hk : 3 ≤ k + 1 := by omega
      have h := biplexMixedStageTwiddled_table_norm_le p d q o x y shift t0 lane k index
        hq hk hN hw hl (hB hk)
      apply le_trans h
      simp only [biplexTwiddleNormEnvelope, h0, h1, ↓reduceIte]
      linarith

/-- The predecessor norm threshold derived from the actual table converter
width, coefficient width and binary points. -/
noncomputable def biplexMixedTableInputLimit (p : BiplexCoreP) (k : ℕ) : ℝ :=
  let tp := butterflyTwiddleParams (fftStageNButterfly (biplexCoreStageParams p (k + 1)))
  ((biplexDyadic (tp.binPtIn + tp.coeffBitWidth - 1)
    (((2 : ℤ) ^ tp.inputBitWidth - 2) * (2 : ℤ) ^ (tp.coeffBitWidth - 1))) : ℝ) / 2

/-- The table guard can be established by a bound on the observed predecessor
at its exact source commutator coordinate. -/
theorem biplexMixedTableHeadroom_of_bound (p : BiplexCoreP)
    (q : BusConvertQuant) (o : Ovf) (x y shift : ℕ → ℕ)
    (t0 lane k index : ℕ) (R : ℝ) (hl : lane < p.nInputs) (hb : 0 ≤ biplexCoreBinPt p)
    (hbound : ‖biplexMixedObservedComplex p q o x y shift t0 lane k
      (biplexSwap (2 ^ (p.FFTSize - (k + 1))) index 1).1
      (biplexSwap (2 ^ (p.FFTSize - (k + 1))) index 1).2‖ ≤ R)
    (hR : R ≤ biplexMixedTableInputLimit p k) :
    BiplexMixedTablePredecessorHeadroom p q o x y shift t0 lane k index := by
  have he := biplexMixedComplexPairB p q o x y shift t0 lane k index hl hb
  dsimp only at he
  change ‖biplexPackedComplex (biplexCoreStageParams p (k + 1)).nInputs
      (biplexCoreStageParams p (k + 1)).inputBitWidth
      (fftStageNBinPt (biplexCoreStageParams p (k + 1)))
      (biplexLocalPairB (biplexCoreStageParams p (k + 1))
        (biplexMixedLocalTrace p q o x y shift t0 k) index) lane‖ ≤
    biplexMixedTableInputLimit p k
  rw [he]
  exact le_trans hbound hR

/-- Format-only inequalities on a predecessor magnitude allowance establish
both table and final-converter headroom for the actual source stage. -/
theorem biplexMixedStageHeadroom_of_norm_bound (p : BiplexCoreP)
    (d : BiplexCoreSyncDomain p) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index : ℕ) (R : ℝ)
    (hq : q.mode ≠ .truncate) (hN : k + 1 ≤ p.FFTSize)
    (hw : 1 < (biplexCoreStageParams p (k + 1)).inputBitWidth)
    (hl : lane < p.nInputs)
    (hA : ‖biplexMixedObservedComplex p q o x y shift t0 lane k
      (biplexSwap (2 ^ (p.FFTSize - (k + 1))) index 0).1
      (biplexSwap (2 ^ (p.FFTSize - (k + 1))) index 0).2‖ ≤ R)
    (hB : ‖biplexMixedObservedComplex p q o x y shift t0 lane k
      (biplexSwap (2 ^ (p.FFTSize - (k + 1))) index 1).1
      (biplexSwap (2 ^ (p.FFTSize - (k + 1))) index 1).2‖ ≤ R)
    (htable : 3 ≤ k + 1 → R ≤ biplexMixedTableInputLimit p k)
    (houtput : R + biplexTwiddleNormEnvelope (biplexCoreBinPt p) k R ≤
      (biplexOutputOperandHeadroom (fftStageNButterfly (biplexCoreStageParams p (k + 1)))
        (biplexMixedStageControl p shift t0 k index) : ℝ) *
        ((2 : ℚ) ^ (-biplexCoreBinPt p) : ℝ)) :
    BiplexMixedStageOperandHeadroom p q o x y shift t0 lane k index := by
  have ht : 3 ≤ k + 1 → BiplexMixedTablePredecessorHeadroom p q o x y shift t0 lane k index := by
    intro hk
    exact biplexMixedTableHeadroom_of_bound p q o x y shift t0 lane k index R hl
      d.binpt_nonneg hB (htable hk)
  have he := biplexMixedStageTwiddled_norm_envelope p d q o x y shift t0 lane k index R
    hq hN hw hl hB ht
  refine ⟨?_, ht⟩
  apply biplexMixedOutputHeadroom_of_norms p q o x y shift t0 lane k index hl d.binpt_nonneg
  exact le_trans (add_le_add hA he) houtput

end Casper.FFT
