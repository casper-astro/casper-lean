/- Sufficient input-side headroom for the actual table output converter.
The frame lookup is physically consumed at generated stages `3 ≤ stage ≤ FFTSize`;
outside that domain these formulas concern only its total Lean definition. -/
import CasperLean.FFT.BiplexTableCoarse
import CasperLean.FFT.BiplexNumericalError

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- One integer unit of guard on each side of the signed target interval
absorbs every implemented quantizer's rounding choice. -/
theorem biplexRound_guard (q : Quant) (w c : ℕ) (hw : 0 < w) (z : ℤ)
    (hz : |z| ≤ ((2 : ℤ) ^ w - 2) * (2 : ℤ) ^ c) :
    BiplexSignedRange (w + 1) (round q z c) := by
  let D : ℤ := (2 : ℤ) ^ c
  let M : ℤ := (2 : ℤ) ^ w
  have hD : 0 < D := by dsimp [D]; positivity
  have hM : 2 ≤ M := by
    have h := pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ 2) hw
    simpa [M] using h
  have herr : -D ≤ D * round q z c - z ∧
      D * round q z c - z ≤ D := by
    by_cases hq : q = .truncate
    · subst q
      obtain ⟨hl, hu⟩ := biplexRound_truncate_error z c
      constructor <;> dsimp [D] <;> omega
    · obtain ⟨hl, hu⟩ := biplexRound_nearest_error q hq z c
      constructor <;> dsimp [D] <;> omega
  have habs : -(M - 2) * D ≤ z ∧ z ≤ (M - 2) * D := by
    obtain ⟨hl, hu⟩ := abs_le.mp hz
    constructor <;> dsimp [D, M] <;> nlinarith
  have hlow : D * (-(M - 1)) ≤ D * round q z c := by
    nlinarith [habs.1, herr.1]
  have hhigh : D * round q z c ≤ D * (M - 1) := by
    nlinarith [habs.2, herr.2]
  have hlow' : -(M - 1) ≤ round q z c :=
    (mul_le_mul_iff_of_pos_left hD).mp hlow
  have hhigh' : round q z c ≤ M - 1 :=
    (mul_le_mul_iff_of_pos_left hD).mp hhigh
  unfold BiplexSignedRange
  simpa [M] using (show -M ≤ round q z c ∧ round q z c < M by omega)

/-- A guard on the actual full-precision table product integer is sufficient
for the table converter's signed output range, for every source quantizer. -/
theorem biplexTable_requant_guard (p : TwiddleP) (q : BusConvertQuant)
    (hw : 0 < p.inputBitWidth) (hc : 1 < p.coeffBitWidth) (z : ℤ)
    (hz : |z| ≤ ((2 : ℤ) ^ p.inputBitWidth - 2) *
      (2 : ℤ) ^ (p.coeffBitWidth - 1)) :
    BiplexSignedRange (p.inputBitWidth + 1)
      (requant q.mode z (p.binPtIn + p.coeffBitWidth - 1) p.binPtIn) := by
  have hbp : p.binPtIn < p.binPtIn + (p.coeffBitWidth : ℤ) - 1 := by omega
  have hdiff : (p.binPtIn + (p.coeffBitWidth : ℤ) - 1 - p.binPtIn).toNat =
      p.coeffBitWidth - 1 := by omega
  simpa [requant, show ¬p.binPtIn ≥ p.binPtIn + (p.coeffBitWidth : ℤ) - 1 by omega,
    hdiff] using biplexRound_guard q.mode p.inputBitWidth (p.coeffBitWidth - 1) hw z hz

/-- The actual exact full-precision product integer stays within one guarded
target interval if the decoded source coefficient and predecessor B have
sufficient norm headroom. No ideal coefficient value is used. -/
theorem biplexTableInteger_guard_of_input_norm (p : TwiddleP)
    (hw : 0 < p.inputBitWidth) (hc : 1 < p.coeffBitWidth)
    (coefficient b lane component : ℕ)
    (hf : coefficient < 2 ^ (2 * p.coeffBitWidth))
    (hl : lane < p.nInputs) (hcomponent : component < 2)
    (hhead :
      ‖biplexPackedComplex 1 p.coeffBitWidth ((p.coeffBitWidth : ℤ) - 1)
          coefficient 0‖ *
        ‖biplexPackedComplex p.nInputs p.inputBitWidth p.binPtIn b lane‖ ≤
        ((biplexDyadic (p.binPtIn + p.coeffBitWidth - 1)
          (((2 : ℤ) ^ p.inputBitWidth - 2) *
            (2 : ℤ) ^ (p.coeffBitWidth - 1))) : ℝ)) :
    |biplexTableInteger p coefficient b (2 * lane + component)| ≤
      ((2 : ℤ) ^ p.inputBitWidth - 2) * (2 : ℤ) ^ (p.coeffBitWidth - 1) := by
  let bp : ℤ := p.binPtIn + p.coeffBitWidth - 1
  let bound : ℤ := ((2 : ℤ) ^ p.inputBitWidth - 2) *
    (2 : ℤ) ^ (p.coeffBitWidth - 1)
  have hprod : ‖biplexTableProductComplex p coefficient b lane‖ ≤
      ((biplexDyadic bp bound : ℚ) : ℝ) := by
    rw [biplexTableProductComplex_mul p coefficient b lane hf hl, norm_mul]
    exact hhead
  have hpair := biplexTableInteger_complex p hw (by omega) coefficient b lane hl
  have hdyadic : biplexDyadic bp
      (biplexTableInteger p coefficient b (2 * lane + component)) =
      biplexTableProductComponent p coefficient b lane component := by
    interval_cases component
    · simpa [bp, biplexTableProductComponent] using congrArg Prod.fst hpair
    · simpa [bp, biplexTableProductComponent] using congrArg Prod.snd hpair
  have hcomp : |((biplexDyadic bp
      (biplexTableInteger p coefficient b (2 * lane + component)) : ℚ) : ℝ)| ≤
      ‖biplexTableProductComplex p coefficient b lane‖ := by
    interval_cases component
    · have hr : (biplexTableProductComplex p coefficient b lane).re =
          ((biplexDyadic bp (biplexTableInteger p coefficient b (2 * lane)) : ℚ) : ℝ) := by
        change ((biplexTableProductComponent p coefficient b lane 0 : ℚ) : ℝ) = _
        exact congrArg (fun x : ℚ => (x : ℝ)) hdyadic.symm
      simpa only [hr, Nat.add_zero] using
        Complex.abs_re_le_norm (biplexTableProductComplex p coefficient b lane)
    · have hi : (biplexTableProductComplex p coefficient b lane).im =
          ((biplexDyadic bp (biplexTableInteger p coefficient b (2 * lane + 1)) : ℚ) : ℝ) := by
        change ((biplexTableProductComponent p coefficient b lane 1 : ℚ) : ℝ) = _
        exact congrArg (fun x : ℚ => (x : ℝ)) hdyadic.symm
      simpa only [hi] using
        Complex.abs_im_le_norm (biplexTableProductComplex p coefficient b lane)
  have hrat : |biplexDyadic bp
      (biplexTableInteger p coefficient b (2 * lane + component))| ≤
      biplexDyadic bp bound := by
    exact_mod_cast le_trans hcomp hprod
  have hpow : (0 : ℚ) < (2 : ℚ) ^ (-bp) := by positivity
  unfold biplexDyadic at hrat
  rw [abs_mul, abs_of_pos hpow, ← Int.cast_abs] at hrat
  have hboundQ : ((|biplexTableInteger p coefficient b (2 * lane + component)| : ℤ) : ℚ) ≤
      (bound : ℚ) := (mul_le_mul_iff_of_pos_right hpow).mp hrat
  exact_mod_cast hboundQ

/-- The table converter cannot overflow under decoded source operand
headroom. This is a derived range for the actual requantized integer, not an
assumption about the converter's output. -/
theorem biplexTableFrame_noOverflow_of_input_norm (p : TwiddleP)
    (q : BusConvertQuant) (hw : 0 < p.inputBitWidth)
    (hc : 1 < p.coeffBitWidth) (stage index b lane component : ℕ)
    (hl : lane < p.nInputs) (hcomponent : component < 2)
    (hhead :
      ‖biplexStoredCoefficient p stage index‖ *
        ‖biplexPackedComplex p.nInputs p.inputBitWidth p.binPtIn b lane‖ ≤
        ((biplexDyadic (p.binPtIn + p.coeffBitWidth - 1)
          (((2 : ℤ) ^ p.inputBitWidth - 2) *
            (2 : ℤ) ^ (p.coeffBitWidth - 1))) : ℝ)) :
    BiplexSignedRange (p.inputBitWidth + 1)
      (requant q.mode
        (biplexTableInteger p (biplexTableFrameCoefficient p stage index).bits b
          (2 * lane + component))
        (p.binPtIn + p.coeffBitWidth - 1) p.binPtIn) := by
  let coefficient := (biplexTableFrameCoefficient p stage index).bits
  have hword : coefficient < 2 ^ (2 * p.coeffBitWidth) :=
    biplexTableFrameCoefficient_fit p stage index
  have hhead' :
      ‖biplexPackedComplex 1 p.coeffBitWidth ((p.coeffBitWidth : ℤ) - 1)
        coefficient 0‖ *
        ‖biplexPackedComplex p.nInputs p.inputBitWidth p.binPtIn b lane‖ ≤
        ((biplexDyadic (p.binPtIn + p.coeffBitWidth - 1)
          (((2 : ℤ) ^ p.inputBitWidth - 2) *
            (2 : ℤ) ^ (p.coeffBitWidth - 1))) : ℝ) := by
    simpa only [coefficient, biplexStoredCoefficient] using hhead
  have hinteger := biplexTableInteger_guard_of_input_norm p hw hc coefficient b lane component
    hword hl hcomponent hhead'
  exact biplexTable_requant_guard p q hw hc
    (biplexTableInteger p coefficient b (2 * lane + component)) hinteger

/-- Either actual overflow policy leaves the table converter's quantized
integer unchanged under the same source operand headroom. -/
theorem biplexTableFrame_decoded_eq_requant_of_input_norm (p : TwiddleP)
    (q : BusConvertQuant) (o : Ovf) (hw : 0 < p.inputBitWidth)
    (hc : 1 < p.coeffBitWidth) (stage index b lane component : ℕ)
    (hl : lane < p.nInputs) (hcomponent : component < 2)
    (hhead :
      ‖biplexStoredCoefficient p stage index‖ *
        ‖biplexPackedComplex p.nInputs p.inputBitWidth p.binPtIn b lane‖ ≤
        ((biplexDyadic (p.binPtIn + p.coeffBitWidth - 1)
          (((2 : ℤ) ^ p.inputBitWidth - 2) *
            (2 : ℤ) ^ (p.coeffBitWidth - 1))) : ℝ)) :
    biplexDecoded o q.mode (p.inputBitWidth + 1)
        (p.binPtIn + p.coeffBitWidth - 1) p.binPtIn
        (biplexTableInteger p (biplexTableFrameCoefficient p stage index).bits b
          (2 * lane + component)) =
      requant q.mode
        (biplexTableInteger p (biplexTableFrameCoefficient p stage index).bits b
          (2 * lane + component))
        (p.binPtIn + p.coeffBitWidth - 1) p.binPtIn := by
  rw [biplexDecoded_eq o q.mode (p.inputBitWidth + 1)
    (p.binPtIn + p.coeffBitWidth - 1) p.binPtIn _ (by omega)]
  exact biplexFit_exact o (p.inputBitWidth + 1) _ (by omega)
    (biplexTableFrame_noOverflow_of_input_norm p q hw hc stage index b lane component
      hl hcomponent hhead)

/-- A source-side bound on the actual generated stored coefficient and the
preceding B lane makes the real table converter's rounding safe. -/
theorem biplexTableFrameResidual_nearest_of_input_norm (p : TwiddleP)
    (q : BusConvertQuant) (o : Ovf) (hq : q.mode ≠ .truncate)
    (hw : 0 < p.inputBitWidth) (hc : 1 < p.coeffBitWidth)
    (stage index b lane component : ℕ)
    (hl : lane < p.nInputs) (hcomponent : component < 2)
    (hhead :
      ‖biplexStoredCoefficient p stage index‖ *
        ‖biplexPackedComplex p.nInputs p.inputBitWidth p.binPtIn b lane‖ ≤
        ((biplexDyadic (p.binPtIn + p.coeffBitWidth - 1)
          (((2 : ℤ) ^ p.inputBitWidth - 2) *
            (2 : ℤ) ^ (p.coeffBitWidth - 1))) : ℝ)) :
    -(2 : ℚ) ^ (-p.binPtIn) / 2 ≤
        biplexTableResidual p q o (biplexTableFrameCoefficient p stage index).bits b
          (2 * lane + component) ∧
      biplexTableResidual p q o (biplexTableFrameCoefficient p stage index).bits b
          (2 * lane + component) ≤ (2 : ℚ) ^ (-p.binPtIn) / 2 := by
  let coefficient := (biplexTableFrameCoefficient p stage index).bits
  have hword : coefficient < 2 ^ (2 * p.coeffBitWidth) :=
    biplexTableFrameCoefficient_fit p stage index
  have hhead' :
      ‖biplexPackedComplex 1 p.coeffBitWidth ((p.coeffBitWidth : ℤ) - 1)
        coefficient 0‖ *
        ‖biplexPackedComplex p.nInputs p.inputBitWidth p.binPtIn b lane‖ ≤
        ((biplexDyadic (p.binPtIn + p.coeffBitWidth - 1)
          (((2 : ℤ) ^ p.inputBitWidth - 2) *
            (2 : ℤ) ^ (p.coeffBitWidth - 1))) : ℝ) := by
    simpa only [coefficient, biplexStoredCoefficient] using hhead
  have hinteger := biplexTableInteger_guard_of_input_norm p hw hc coefficient b lane component
    hword hl hcomponent hhead'
  have hr := biplexTable_requant_guard p q hw hc
    (biplexTableInteger p coefficient b (2 * lane + component)) hinteger
  exact biplexTableResidual_nearest p q o hq coefficient b (2 * lane + component) hr

/-- The same source-side headroom makes truncation's table residual smaller
than one output LSB, for either actual overflow policy. -/
theorem biplexTableFrameResidual_truncate_of_input_norm (p : TwiddleP)
    (o : Ovf) (hw : 0 < p.inputBitWidth) (hc : 1 < p.coeffBitWidth)
    (stage index b lane component : ℕ)
    (hl : lane < p.nInputs) (hcomponent : component < 2)
    (hhead :
      ‖biplexStoredCoefficient p stage index‖ *
        ‖biplexPackedComplex p.nInputs p.inputBitWidth p.binPtIn b lane‖ ≤
        ((biplexDyadic (p.binPtIn + p.coeffBitWidth - 1)
          (((2 : ℤ) ^ p.inputBitWidth - 2) *
            (2 : ℤ) ^ (p.coeffBitWidth - 1))) : ℝ)) :
    -(2 : ℚ) ^ (-p.binPtIn) <
        biplexTableResidual p .truncate o (biplexTableFrameCoefficient p stage index).bits b
          (2 * lane + component) ∧
      biplexTableResidual p .truncate o (biplexTableFrameCoefficient p stage index).bits b
          (2 * lane + component) ≤ 0 := by
  let coefficient := (biplexTableFrameCoefficient p stage index).bits
  have hword : coefficient < 2 ^ (2 * p.coeffBitWidth) :=
    biplexTableFrameCoefficient_fit p stage index
  have hhead' :
      ‖biplexPackedComplex 1 p.coeffBitWidth ((p.coeffBitWidth : ℤ) - 1)
        coefficient 0‖ *
        ‖biplexPackedComplex p.nInputs p.inputBitWidth p.binPtIn b lane‖ ≤
        ((biplexDyadic (p.binPtIn + p.coeffBitWidth - 1)
          (((2 : ℤ) ^ p.inputBitWidth - 2) *
            (2 : ℤ) ^ (p.coeffBitWidth - 1))) : ℝ) := by
    simpa only [coefficient, biplexStoredCoefficient] using hhead
  have hinteger := biplexTableInteger_guard_of_input_norm p hw hc coefficient b lane component
    hword hl hcomponent hhead'
  have hr := biplexTable_requant_guard p .truncate hw hc
    (biplexTableInteger p coefficient b (2 * lane + component)) hinteger
  exact biplexTableResidual_truncate p o coefficient b (2 * lane + component) hr

/-- The format-only `‖stored coefficient‖ ≤ 2` discharges the coefficient
factor. This practical sufficient condition refers solely to predecessor B. -/
theorem biplexTableFrameResidual_nearest_of_predecessor_norm (p : TwiddleP)
    (q : BusConvertQuant) (o : Ovf) (hq : q.mode ≠ .truncate)
    (hw : 1 < p.inputBitWidth) (hc : 1 < p.coeffBitWidth)
    (stage index b lane component : ℕ)
    (hl : lane < p.nInputs) (hcomponent : component < 2)
    (hB : ‖biplexPackedComplex p.nInputs p.inputBitWidth p.binPtIn b lane‖ ≤
      ((biplexDyadic (p.binPtIn + p.coeffBitWidth - 1)
        (((2 : ℤ) ^ p.inputBitWidth - 2) *
          (2 : ℤ) ^ (p.coeffBitWidth - 1))) : ℝ) / 2) :
    -(2 : ℚ) ^ (-p.binPtIn) / 2 ≤
        biplexTableResidual p q o (biplexTableFrameCoefficient p stage index).bits b
          (2 * lane + component) ∧
      biplexTableResidual p q o (biplexTableFrameCoefficient p stage index).bits b
          (2 * lane + component) ≤ (2 : ℚ) ^ (-p.binPtIn) / 2 := by
  apply biplexTableFrameResidual_nearest_of_input_norm p q o hq (by omega) hc
    stage index b lane component hl hcomponent
  calc
    ‖biplexStoredCoefficient p stage index‖ *
        ‖biplexPackedComplex p.nInputs p.inputBitWidth p.binPtIn b lane‖ ≤
      2 * ‖biplexPackedComplex p.nInputs p.inputBitWidth p.binPtIn b lane‖ := by
        exact mul_le_mul_of_nonneg_right
          (biplexStoredCoefficient_coarse p stage index (by omega)) (norm_nonneg _)
    _ ≤ _ := by linarith

/-- The same predecessor-only headroom gives truncation's one-sided LSB
bound on the actual generated table converter. -/
theorem biplexTableFrameResidual_truncate_of_predecessor_norm (p : TwiddleP)
    (o : Ovf) (hw : 1 < p.inputBitWidth) (hc : 1 < p.coeffBitWidth)
    (stage index b lane component : ℕ)
    (hl : lane < p.nInputs) (hcomponent : component < 2)
    (hB : ‖biplexPackedComplex p.nInputs p.inputBitWidth p.binPtIn b lane‖ ≤
      ((biplexDyadic (p.binPtIn + p.coeffBitWidth - 1)
        (((2 : ℤ) ^ p.inputBitWidth - 2) *
          (2 : ℤ) ^ (p.coeffBitWidth - 1))) : ℝ) / 2) :
    -(2 : ℚ) ^ (-p.binPtIn) <
        biplexTableResidual p .truncate o (biplexTableFrameCoefficient p stage index).bits b
          (2 * lane + component) ∧
      biplexTableResidual p .truncate o (biplexTableFrameCoefficient p stage index).bits b
          (2 * lane + component) ≤ 0 := by
  apply biplexTableFrameResidual_truncate_of_input_norm p o (by omega) hc
    stage index b lane component hl hcomponent
  calc
    ‖biplexStoredCoefficient p stage index‖ *
        ‖biplexPackedComplex p.nInputs p.inputBitWidth p.binPtIn b lane‖ ≤
      2 * ‖biplexPackedComplex p.nInputs p.inputBitWidth p.binPtIn b lane‖ := by
        exact mul_le_mul_of_nonneg_right
          (biplexStoredCoefficient_coarse p stage index (by omega)) (norm_nonneg _)
    _ ≤ _ := by linarith

end Casper.FFT
