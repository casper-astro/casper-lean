/- Kernel-checked root accuracy of the explicit eight-point coefficient ROM. -/
import CasperLean.FFT.FftBiplexEightResolvedRom

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The source stage-three bit-reversed phase and real shared sign circuitry. -/
def fftBiplexEightResolvedCoefficientWord (index : ℕ) : ℕ :=
  let phase := reverseBits 2 (index % 4)
  cosinRunSharedResolvedLookup fftBiplexEightResolvedCosinP
    fftBiplexEightResolvedWords false phase * 2^18 +
  cosinRunSharedResolvedLookup fftBiplexEightResolvedCosinP
    fftBiplexEightResolvedWords true phase

def fftBiplexEightResolvedCoefficient (index : ℕ) : ℂ :=
  biplexPackedComplex 1 18 17 (fftBiplexEightResolvedCoefficientWord index) 0

private def resolvedSigned (index component : ℕ) : ℤ :=
  ofBits true 18 (field [18,18] (fftBiplexEightResolvedCoefficientWord index) component)

/-- The four packed words follow the physical phase order, with the shared
negative unit endpoint -131071 retained exactly. -/
theorem fftBiplexEightResolvedCoefficientWord_values :
    fftBiplexEightResolvedCoefficientWord 0 = 131071*2^18 ∧
    fftBiplexEightResolvedCoefficientWord 1 = 131073 ∧
    fftBiplexEightResolvedCoefficientWord 2 = 92682*2^18+169462 ∧
    fftBiplexEightResolvedCoefficientWord 3 = 169462*2^18+169462 := by
  obtain ⟨h00,h01,h10,h11,h20,h21,h30,h31⟩ := fftBiplexEightResolvedLookup_fields
  have r0 : reverseBits 2 0=0 := by decide
  have r1 : reverseBits 2 1=2 := by decide
  have r2 : reverseBits 2 2=1 := by decide
  have r3 : reverseBits 2 3=3 := by decide
  norm_num [fftBiplexEightResolvedCoefficientWord,r0,r1,r2,r3,
    h00,h01,h10,h11,h20,h21,h30,h31]

private theorem resolvedSigned_fields :
    resolvedSigned 0 0=131071 ∧ resolvedSigned 0 1=0 ∧
    resolvedSigned 1 0=0 ∧ resolvedSigned 1 1= -131071 ∧
    resolvedSigned 2 0=92682 ∧ resolvedSigned 2 1= -92682 ∧
    resolvedSigned 3 0= -92682 ∧ resolvedSigned 3 1= -92682 := by
  obtain ⟨h0,h1,h2,h3⟩ := fftBiplexEightResolvedCoefficientWord_values
  norm_num [resolvedSigned,h0,h1,h2,h3,Casper.field,ofBits]

private theorem resolved_coefficient_signed (index : ℕ) :
    fftBiplexEightResolvedCoefficient index =
      ⟨(resolvedSigned index 0 : ℝ)/131072,(resolvedSigned index 1 : ℝ)/131072⟩ := by
  apply Complex.ext
  · change ((biplexDyadic 17 (resolvedSigned index 0) : ℚ) : ℝ) = _
    norm_num [biplexDyadic]
    ring
  · change ((biplexDyadic 17 (resolvedSigned index 1) : ℚ) : ℝ) = _
    norm_num [biplexDyadic]
    ring

private theorem resolvedEight_forward_root_exact :
    biplexForwardRoot 3 =
      ⟨Real.sqrt 2 / 2, -(Real.sqrt 2 / 2)⟩ := by
  apply Complex.ext
  · rw [biplexForwardRoot_re]
    rw [show (2 : ℝ) * Real.pi / (2 : ℝ) ^ 3 = Real.pi / 4 by ring,
      Real.cos_pi_div_four]
  · rw [biplexForwardRoot_im]
    rw [show (2 : ℝ) * Real.pi / (2 : ℝ) ^ 3 = Real.pi / 4 by ring,
      Real.sin_pi_div_four]

private theorem resolvedEight_stage_root_zero :
    biplexStageRoot (fftBiplexCoreParams fftBiplexEightP)
      (biplexForwardRoot 3) 2 0 = 1 := by
  change (biplexForwardRoot 3) ^ 0 = 1
  simp

private theorem resolvedEight_stage_root_one :
    biplexStageRoot (fftBiplexCoreParams fftBiplexEightP)
      (biplexForwardRoot 3) 2 1 = -Complex.I := by
  change (biplexForwardRoot 3) ^ 2 = -Complex.I
  simpa using biplexForwardRoot_quarter 3 (by decide)

private theorem resolvedEight_stage_root_two :
    biplexStageRoot (fftBiplexCoreParams fftBiplexEightP)
      (biplexForwardRoot 3) 2 2 =
      ⟨Real.sqrt 2 / 2, -(Real.sqrt 2 / 2)⟩ := by
  change (biplexForwardRoot 3) ^ 1 = _
  simpa using resolvedEight_forward_root_exact

private theorem resolvedEight_stage_root_three :
    biplexStageRoot (fftBiplexCoreParams fftBiplexEightP)
      (biplexForwardRoot 3) 2 3 =
      ⟨-(Real.sqrt 2 / 2), -(Real.sqrt 2 / 2)⟩ := by
  change (biplexForwardRoot 3) ^ 3 = _
  have hquarter : (biplexForwardRoot 3) ^ 2 = -Complex.I := by
    simpa using biplexForwardRoot_quarter 3 (by decide)
  rw [show (biplexForwardRoot 3) ^ 3 =
    biplexForwardRoot 3 * (biplexForwardRoot 3) ^ 2 by ring,
    hquarter, resolvedEight_forward_root_exact]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

/-- A rational interval for the diagonal root is proved from `(√2)^2 = 2`;
there is no floating-point evaluation in this certificate proof. -/
private theorem resolvedEight_sqrt_rounding :
    |(92682 : ℝ) / 131072 - Real.sqrt 2 / 2| ≤ 1 / 131072 := by
  have hs : (Real.sqrt 2) ^ 2 = (2 : ℝ) := by norm_num
  have hnonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hlo : (92681 / 65536 : ℝ) ≤ Real.sqrt 2 := by nlinarith
  have hhi : Real.sqrt 2 ≤ (92683 / 65536 : ℝ) := by nlinarith
  rw [abs_le]
  constructor <;> nlinarith

private theorem resolvedEight_complex_component_error
    (z : ℂ) (hre : |z.re| ≤ (1 / 131072 : ℝ))
    (him : |z.im| ≤ (1 / 131072 : ℝ)) :
    ‖z‖ ≤ (2 / 131072 : ℝ) := by
  have hmax : max |z.re| |z.im| ≤ (1 / 131072 : ℝ) := max_le hre him
  calc
    ‖z‖ ≤ Real.sqrt 2 * max |z.re| |z.im| := Complex.norm_le_sqrt_two_mul_max z
    _ ≤ Real.sqrt 2 * (1 / 131072 : ℝ) :=
      mul_le_mul_of_nonneg_left hmax (Real.sqrt_nonneg _)
    _ ≤ (3 / 2 : ℝ) * (1 / 131072 : ℝ) := by
      gcongr
      exact le_of_lt Real.sqrt_two_lt_three_halves
    _ ≤ (2 / 131072 : ℝ) := by norm_num

private theorem resolved_coefficient_discrepancy_base (index : ℕ) (hi : index < 4) :
    ‖fftBiplexEightResolvedCoefficient index -
      biplexStageRoot (fftBiplexCoreParams fftBiplexEightP)
        (biplexForwardRoot 3) 2 index‖ ≤ (2 / 131072 : ℝ) := by
  rcases resolvedSigned_fields with ⟨h00, h01, h10, h11, h20, h21, h30, h31⟩
  interval_cases index
  · rw [resolved_coefficient_signed,
      resolvedEight_stage_root_zero, h00, h01]
    norm_num [Complex.norm_def, Complex.normSq_apply]
  · rw [resolved_coefficient_signed,
      resolvedEight_stage_root_one, h10, h11]
    norm_num [Complex.norm_def, Complex.normSq_apply]
  · rw [resolved_coefficient_signed,
      resolvedEight_stage_root_two, h20, h21]
    apply resolvedEight_complex_component_error
    · simpa using resolvedEight_sqrt_rounding
    · simp only [Complex.sub_im, Int.cast_neg, Int.cast_ofNat,
        sub_neg_eq_add]
      rw [show (-92682 : ℝ) / 131072 + Real.sqrt 2 / 2 =
        -((92682 : ℝ) / 131072 - Real.sqrt 2 / 2) by ring, abs_neg]
      exact resolvedEight_sqrt_rounding
  · rw [resolved_coefficient_signed,
      resolvedEight_stage_root_three, h30, h31]
    apply resolvedEight_complex_component_error
    · simp only [Complex.sub_re, Int.cast_neg, Int.cast_ofNat,
        sub_neg_eq_add]
      rw [show (-92682 : ℝ) / 131072 + Real.sqrt 2 / 2 =
        -((92682 : ℝ) / 131072 - Real.sqrt 2 / 2) by ring, abs_neg]
      exact resolvedEight_sqrt_rounding
    · simp only [Complex.sub_im, Int.cast_neg, Int.cast_ofNat,
        sub_neg_eq_add]
      rw [show (-92682 : ℝ) / 131072 + Real.sqrt 2 / 2 =
        -((92682 : ℝ) / 131072 - Real.sqrt 2 / 2) by ring, abs_neg]
      exact resolvedEight_sqrt_rounding

/-- The declared packed words fit the actual 36-bit complex coefficient bus. -/
theorem fftBiplexEightResolvedCoefficientWord_fitted (index : ℕ) :
    fftBiplexEightResolvedCoefficientWord index < 2^36 := by
  have hm : index%4<4 := Nat.mod_lt _ (by omega)
  have he : fftBiplexEightResolvedCoefficientWord index =
      fftBiplexEightResolvedCoefficientWord (index%4) := by
    simp [fftBiplexEightResolvedCoefficientWord]
  rw [he]
  obtain ⟨h0,h1,h2,h3⟩ := fftBiplexEightResolvedCoefficientWord_values
  interval_cases h : index%4 <;> norm_num [h0,h1,h2,h3]

/-- Every frame index of the resolved ROM is within two source LSBs of its
correctly ordered forward root. No Float certificate is a premise. -/
theorem fftBiplexEightResolvedCoefficient_discrepancy (index : ℕ) :
    ‖fftBiplexEightResolvedCoefficient index -
      biplexStageRoot (fftBiplexCoreParams fftBiplexEightP)
        (biplexForwardRoot 3) 2 index‖ ≤ (2/131072 : ℝ) := by
  have hc : fftBiplexEightResolvedCoefficient index =
      fftBiplexEightResolvedCoefficient (index%4) := by
    simp [fftBiplexEightResolvedCoefficient,fftBiplexEightResolvedCoefficientWord]
  have hr : biplexStageRoot (fftBiplexCoreParams fftBiplexEightP)
      (biplexForwardRoot 3) 2 index =
      biplexStageRoot (fftBiplexCoreParams fftBiplexEightP)
        (biplexForwardRoot 3) 2 (index%4) := by
    simp [biplexStageRoot,fftBiplexCoreParams,fftBiplexEightP]
  rw [hc,hr]
  exact resolved_coefficient_discrepancy_base _ (Nat.mod_lt _ (by omega))

end Casper.FFT
