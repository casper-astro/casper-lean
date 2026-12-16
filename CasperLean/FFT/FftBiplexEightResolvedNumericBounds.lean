/- Numeric bounds for the recorded-ROM final butterfly. -/
import CasperLean.FFT.FftBiplexEightResolvedNumericTrace

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The already-proved bound on either decoded output of source stage two. -/
noncomputable def fftBiplexEightResolvedPredecessorBound : ℝ := 1 / 4 + 5 / 262144

theorem fftBiplexEightResolvedCoefficient_norm (index : ℕ) :
    ‖fftBiplexEightResolvedCoefficient index‖ ≤ 2 := by
  exact biplexCoefficient_coarse 18 (fftBiplexEightResolvedCoefficientWord index) (by omega)

/-- The resolved table converter is in range using only a bound on the
decoded B operand; no ROM-to-root or converter-range premise is required. -/
theorem fftBiplexEightResolvedTableError_bound (index b : ℕ)
    (hB : ‖fftBiplexEightDecode b‖ ≤ fftBiplexEightResolvedPredecessorBound) :
    ‖fftBiplexEightResolvedTableError index b‖ ≤ (1 / 131072 : ℝ) := by
  let tp := fftBiplexEightNumericTwiddleP
  let coeff := fftBiplexEightResolvedCoefficientWord index
  have hcoeff := fftBiplexEightResolvedCoefficient_norm index
  have hproduct : ‖fftBiplexEightResolvedCoefficient index‖ * ‖fftBiplexEightDecode b‖ ≤
      (131071 / 65536 : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg (fftBiplexEightDecode b))
    dsimp [fftBiplexEightResolvedPredecessorBound] at hB
    linarith
  have hguard :
      ‖biplexPackedComplex 1 tp.coeffBitWidth ((tp.coeffBitWidth : ℤ) - 1) coeff 0‖ *
        ‖biplexPackedComplex tp.nInputs tp.inputBitWidth tp.binPtIn b 0‖ ≤
      ((biplexDyadic (tp.binPtIn + tp.coeffBitWidth - 1)
        (((2 : ℤ) ^ tp.inputBitWidth - 2) * (2 : ℤ) ^ (tp.coeffBitWidth - 1))) : ℝ) := by
    change ‖fftBiplexEightResolvedCoefficient index‖ * ‖fftBiplexEightDecode b‖ ≤
      ((biplexDyadic 34 (((2 : ℤ)^18 - 2) * (2 : ℤ)^17)) : ℝ)
    have he : ((biplexDyadic 34 (((2 : ℤ)^18 - 2) * (2 : ℤ)^17)) : ℝ) =
        (131071 / 65536 : ℝ) := by norm_num [biplexDyadic]
    rw [he]
    exact hproduct
  have hr (c : ℕ) (hc : c < 2) : BiplexSignedRange (tp.inputBitWidth+1)
      (requant BusConvertQuant.roundInf.mode (biplexTableInteger tp coeff b (2*0+c))
        (tp.binPtIn+tp.coeffBitWidth-1) tp.binPtIn) := by
    have hf : coeff < 2 ^ (2 * tp.coeffBitWidth) := by
      change fftBiplexEightResolvedCoefficientWord index < 2^36
      exact fftBiplexEightResolvedCoefficientWord_fitted index
    have hi := biplexTableInteger_guard_of_input_norm tp (by decide) (by decide)
      coeff b 0 c hf (by decide) hc hguard
    exact biplexTable_requant_guard tp .roundInf (by decide) (by decide) _ hi
  have h := biplexTableErrorComplex_nearest tp .roundInf .saturate coeff b 0
    (by decide) hr
  change ‖fftBiplexEightResolvedTableError index b‖ ≤ ((2 : ℚ)^(-17 : ℤ) : ℝ) at h
  norm_num at h ⊢
  exact h

/-- The actual widened table output stays bounded using its recorded-word
coefficient and its proved table-converter error. -/
theorem fftBiplexEightResolvedB_bound (index b : ℕ)
    (hB : ‖fftBiplexEightDecode b‖ ≤ fftBiplexEightResolvedPredecessorBound) :
    ‖biplexPackedComplex 1 19 17 (fftBiplexEightResolvedB index b) 0‖ ≤
      2 * fftBiplexEightResolvedPredecessorBound + 1 / 131072 := by
  rw [fftBiplexEightResolvedB_algebra]
  calc
    _ ≤ ‖fftBiplexEightResolvedCoefficient index * fftBiplexEightDecode b‖ +
        ‖fftBiplexEightResolvedTableError index b‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_mul]
      have hm := mul_le_mul (fftBiplexEightResolvedCoefficient_norm index) hB
        (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
      have he := fftBiplexEightResolvedTableError_bound index b hB
      linarith

/-- Both components of the final converter fit from the two decoded input
norm bounds. The result includes the actual widened table output. -/
theorem fftBiplexEightResolvedOutputError_bound (index a b port : ℕ)
    (hA : ‖fftBiplexEightDecode a‖ ≤ fftBiplexEightResolvedPredecessorBound)
    (hB : ‖fftBiplexEightDecode b‖ ≤ fftBiplexEightResolvedPredecessorBound) :
    ‖fftBiplexEightResolvedOutputError index a b port‖ ≤ (1 / 131072 : ℝ) := by
  let bf := fftBiplexEightNumericButterflyP
  let B := fftBiplexEightResolvedB index b
  have htwiddle := fftBiplexEightResolvedB_bound index b hB
  change ‖biplexPackedComplex 1 19 17 B 0‖ ≤
    2 * fftBiplexEightResolvedPredecessorBound + 1 / 131072 at htwiddle
  have hr (c : ℕ) (hc : c < 2) :
      BiplexOutputRepresentable bf .roundInf 0 (biplexArithmeticInteger bf a B port c) := by
    apply biplexOutput_representable_of_operand_headroom bf .roundInf 0 a B port c
      (by decide) (by change c < 2; exact hc)
    have ha := biplexPackedComponent_abs_le_norm 1 18 a 0 c 17 hc
    have hb := biplexPackedComponent_abs_le_norm 1 19 B 0 c 17 hc
    simp only [Nat.mul_one, Nat.mul_zero, Nat.zero_add] at ha hb
    have hunit : ((2 : ℚ)^(-17 : ℤ) : ℝ) = (1 / 131072 : ℝ) := by norm_num
    rw [hunit] at ha hb
    change (|ofBits true 18 (field (List.replicate 2 18) a c)| : ℝ) *
      (1 / 131072 : ℝ) ≤ ‖fftBiplexEightDecode a‖ at ha
    change (|ofBits true 19 (field (List.replicate 2 19) B c)| : ℝ) *
      (1 / 131072 : ℝ) ≤ ‖biplexPackedComplex 1 19 17 B 0‖ at hb
    simp only [List.replicate_succ, List.replicate_zero] at ha hb
    have hsum :
        ((|ofBits true 18 (field (List.replicate 2 18) a c)| +
          |ofBits true 19 (field (List.replicate 2 19) B c)| : ℤ) : ℝ) ≤ 262140 := by
      push_cast
      dsimp [fftBiplexEightResolvedPredecessorBound] at hA htwiddle
      linarith
    have hsum' :
        (|ofBits true 18 (field (List.replicate 2 18) a c)| +
          |ofBits true 19 (field (List.replicate 2 19) B c)| : ℤ) ≤ 262140 := by
      exact_mod_cast hsum
    change (|ofBits true 18 (field (List.replicate 2 18) a c)| +
      |ofBits true 19 (field (List.replicate 2 19) B c)| : ℤ) ≤ 262140
    exact hsum'
  have h0 := biplexOutputResidual_nearest bf .roundInf .saturate (by decide) 0
    (biplexArithmeticInteger bf a B port 0) (by decide) (hr 0 (by omega))
  have h1 := biplexOutputResidual_nearest bf .roundInf .saturate (by decide) 0
    (biplexArithmeticInteger bf a B port 1) (by decide) (hr 1 (by omega))
  simp only [neg_div] at h0 h1
  have hnorm := biplexRatComplex_norm_box _ _ _ _ (abs_le.mpr h0) (abs_le.mpr h1)
  have he (x : ℚ) : x/2+x/2=x := by ring
  rw [he] at hnorm
  have hbp : bf.binPtIn = 17 := by decide
  rw [hbp] at hnorm
  norm_num at hnorm
  change ‖fftBiplexEightResolvedOutputError index a b port‖ ≤
    (1 / 131072 : ℝ) at hnorm
  exact hnorm

/-- The final-stage residual relative to the concrete forward root is
bounded from the two predecessor norms and the recorded coefficient error. -/
theorem fftBiplexEightResolvedStage3_residual_bound (index a b port : ℕ) (hp : port < 2)
    (hA : ‖fftBiplexEightDecode a‖ ≤ fftBiplexEightResolvedPredecessorBound)
    (hB : ‖fftBiplexEightDecode b‖ ≤ fftBiplexEightResolvedPredecessorBound) :
    let W := biplexStageRoot (fftBiplexCoreParams fftBiplexEightP) (biplexForwardRoot 3) 2 index
    ‖fftBiplexEightDecode (fftBiplexEightResolvedStage3 index a b port) -
      (1 / 2 : ℂ) * (if port = 0 then fftBiplexEightDecode a + W * fftBiplexEightDecode b
        else fftBiplexEightDecode a - W * fftBiplexEightDecode b)‖ ≤
      fftBiplexEightResolvedPredecessorBound / 131072 + 3 / 262144 := by
  let W := biplexStageRoot (fftBiplexCoreParams fftBiplexEightP) (biplexForwardRoot 3) 2 index
  let D := (fftBiplexEightResolvedCoefficient index - W) * fftBiplexEightDecode b +
    fftBiplexEightResolvedTableError index b
  have hD : ‖D‖ ≤ 2 / 131072 * fftBiplexEightResolvedPredecessorBound + 1 / 131072 := by
    dsimp only [D]
    calc
      _ ≤ ‖(fftBiplexEightResolvedCoefficient index - W) * fftBiplexEightDecode b‖ +
          ‖fftBiplexEightResolvedTableError index b‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_mul]
        have hm := mul_le_mul (fftBiplexEightResolvedCoefficient_discrepancy index) hB
          (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2 / 131072)
        have he := fftBiplexEightResolvedTableError_bound index b hB
        exact add_le_add hm he
  have he := fftBiplexEightResolvedOutputError_bound index a b port hA hB
  have hidentity :
      fftBiplexEightDecode (fftBiplexEightResolvedStage3 index a b port) -
        (1 / 2 : ℂ) * (if port = 0 then fftBiplexEightDecode a + W * fftBiplexEightDecode b
          else fftBiplexEightDecode a - W * fftBiplexEightDecode b) =
      (1 / 2 : ℂ) * (if port = 0 then D else -D) +
        fftBiplexEightResolvedOutputError index a b port := by
    rw [fftBiplexEightResolvedStage3_algebra index a b port hp]
    dsimp only [D]
    split_ifs <;> ring
  dsimp only
  rw [hidentity]
  calc
    _ ≤ ‖(1 / 2 : ℂ) * (if port = 0 then D else -D)‖ +
        ‖fftBiplexEightResolvedOutputError index a b port‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_mul]
      have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
      rw [hhalf]
      have hsign : ‖if port = 0 then D else -D‖ = ‖D‖ := by split_ifs <;> simp
      rw [hsign]
      linarith

end Casper.FFT
