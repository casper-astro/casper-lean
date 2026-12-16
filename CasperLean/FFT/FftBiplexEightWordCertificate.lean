/- Finite decoded-word certificate for the actual eight-point source ROM. -/
import CasperLean.FFT.FftBiplexEightCoefficientCertificate
import Mathlib.Tactic.NormNum.RealSqrt

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The actual source table word at physical stage-three index `index`. -/
noncomputable def fftBiplexEightRomWord (index : ℕ) : ℕ :=
  let c := fftBiplexCoreParams fftBiplexEightP
  let sp := biplexCoreStageParams c 3
  let tp := butterflyTwiddleParams (fftStageNButterfly sp)
  (biplexTableFrameCoefficient tp 3 index).bits

/-- One signed 18-bit component decoded from that actual generated word. -/
noncomputable def fftBiplexEightRomSigned (index component : ℕ) : ℤ :=
  ofBits true 18 (field [18, 18] (fftBiplexEightRomWord index) component)

/-- Explicit finite facts that a separate source Float/packing proof may
establish. The certificate records the shared table unit endpoints with
magnitude `131071`; the physical address order is `0,2,1,3`. A direct
evaluation of the current source lookup yielded these pairs, but that
evaluation is evidence only and is not used as a proof of this predicate. -/
def FftBiplexEightRomWordCertificate : Prop :=
  fftBiplexEightRomSigned 0 0 = 131071 ∧
  fftBiplexEightRomSigned 0 1 = 0 ∧
  fftBiplexEightRomSigned 1 0 = 0 ∧
  fftBiplexEightRomSigned 1 1 = -131071 ∧
  fftBiplexEightRomSigned 2 0 = 92682 ∧
  fftBiplexEightRomSigned 2 1 = -92682 ∧
  fftBiplexEightRomSigned 3 0 = -92682 ∧
  fftBiplexEightRomSigned 3 1 = -92682

/-- The generated source's physical lookup visits address `0,2,1,3` in
cycles 0 through 3. This identifies the ordering in the word certificate. -/
theorem fftBiplexEight_rom_address_order :
    let c := fftBiplexCoreParams fftBiplexEightP
    let sp := biplexCoreStageParams c 3
    let tp := butterflyTwiddleParams (fftStageNButterfly sp)
    (∀ i < 4,
      biplexTableFrameCoefficient tp 3 i =
        coeffGenStageDefaultLookup (twiddleGeneralCoeffParams tp) 3
          (if i = 0 then 0 else if i = 1 then 2 else if i = 2 then 1 else 3)) := by
  dsimp only
  intro i hi
  have h := biplexTableFrameCoefficient_stageThree
    (butterflyTwiddleParams
      (fftStageNButterfly
        (biplexCoreStageParams (fftBiplexCoreParams fftBiplexEightP) 3)))
    (by decide) i
  interval_cases i <;> simpa using h

/-- The real and imaginary parts of the source coefficient are exactly the
two signed integers scaled by the actual 17-bit coefficient binary point. -/
theorem fftBiplexEight_stored_coefficient_of_signed (index : ℕ) :
    biplexStageStoredCoefficient (fftBiplexCoreParams fftBiplexEightP) 2 index =
      ⟨(fftBiplexEightRomSigned index 0 : ℝ) / 131072,
       (fftBiplexEightRomSigned index 1 : ℝ) / 131072⟩ := by
  change biplexPackedComplex 1 18 17 (fftBiplexEightRomWord index) 0 = _
  apply Complex.ext
  · change ((biplexDyadic 17 (fftBiplexEightRomSigned index 0) : ℚ) : ℝ) =
        (fftBiplexEightRomSigned index 0 : ℝ) / 131072
    norm_num [biplexDyadic]
    ring
  · change ((biplexDyadic 17 (fftBiplexEightRomSigned index 1) : ℚ) : ℝ) =
        (fftBiplexEightRomSigned index 1 : ℝ) / 131072
    norm_num [biplexDyadic]
    ring

private theorem fftBiplexEight_forward_root_exact :
    biplexForwardRoot 3 =
      ⟨Real.sqrt 2 / 2, -(Real.sqrt 2 / 2)⟩ := by
  apply Complex.ext
  · rw [biplexForwardRoot_re]
    rw [show (2 : ℝ) * Real.pi / (2 : ℝ) ^ 3 = Real.pi / 4 by ring,
      Real.cos_pi_div_four]
  · rw [biplexForwardRoot_im]
    rw [show (2 : ℝ) * Real.pi / (2 : ℝ) ^ 3 = Real.pi / 4 by ring,
      Real.sin_pi_div_four]

private theorem fftBiplexEight_stage_root_zero :
    biplexStageRoot (fftBiplexCoreParams fftBiplexEightP)
      (biplexForwardRoot 3) 2 0 = 1 := by
  change (biplexForwardRoot 3) ^ 0 = 1
  simp

private theorem fftBiplexEight_stage_root_one :
    biplexStageRoot (fftBiplexCoreParams fftBiplexEightP)
      (biplexForwardRoot 3) 2 1 = -Complex.I := by
  change (biplexForwardRoot 3) ^ 2 = -Complex.I
  simpa using biplexForwardRoot_quarter 3 (by decide)

private theorem fftBiplexEight_stage_root_two :
    biplexStageRoot (fftBiplexCoreParams fftBiplexEightP)
      (biplexForwardRoot 3) 2 2 =
      ⟨Real.sqrt 2 / 2, -(Real.sqrt 2 / 2)⟩ := by
  change (biplexForwardRoot 3) ^ 1 = _
  simpa using fftBiplexEight_forward_root_exact

private theorem fftBiplexEight_stage_root_three :
    biplexStageRoot (fftBiplexCoreParams fftBiplexEightP)
      (biplexForwardRoot 3) 2 3 =
      ⟨-(Real.sqrt 2 / 2), -(Real.sqrt 2 / 2)⟩ := by
  change (biplexForwardRoot 3) ^ 3 = _
  have hquarter : (biplexForwardRoot 3) ^ 2 = -Complex.I := by
    simpa using biplexForwardRoot_quarter 3 (by decide)
  rw [show (biplexForwardRoot 3) ^ 3 =
    biplexForwardRoot 3 * (biplexForwardRoot 3) ^ 2 by ring,
    hquarter, fftBiplexEight_forward_root_exact]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

/-- A rational interval for the diagonal root is proved from `(√2)^2 = 2`;
there is no floating-point evaluation in this certificate proof. -/
private theorem fftBiplexEight_sqrt_rounding :
    |(92682 : ℝ) / 131072 - Real.sqrt 2 / 2| ≤ 1 / 131072 := by
  have hs : (Real.sqrt 2) ^ 2 = (2 : ℝ) := by norm_num
  have hnonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hlo : (92681 / 65536 : ℝ) ≤ Real.sqrt 2 := by nlinarith
  have hhi : Real.sqrt 2 ≤ (92683 / 65536 : ℝ) := by nlinarith
  rw [abs_le]
  constructor <;> nlinarith

private theorem fftBiplexEight_complex_component_error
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

/-- The finite signed-word facts certify every one of the four actual ROM
coefficients against the correctly ordered forward root. -/
theorem fftBiplexEight_coefficient_discrepancy_of_word_certificate
    (hcert : FftBiplexEightRomWordCertificate) (index : ℕ) (hi : index < 4) :
    ‖biplexStageStoredCoefficient (fftBiplexCoreParams fftBiplexEightP) 2 index -
      biplexStageRoot (fftBiplexCoreParams fftBiplexEightP)
        (biplexForwardRoot 3) 2 index‖ ≤ (2 / 131072 : ℝ) := by
  rcases hcert with ⟨h00, h01, h10, h11, h20, h21, h30, h31⟩
  interval_cases index
  · rw [fftBiplexEight_stored_coefficient_of_signed,
      fftBiplexEight_stage_root_zero, h00, h01]
    norm_num [Complex.norm_def, Complex.normSq_apply]
  · rw [fftBiplexEight_stored_coefficient_of_signed,
      fftBiplexEight_stage_root_one, h10, h11]
    norm_num [Complex.norm_def, Complex.normSq_apply]
  · rw [fftBiplexEight_stored_coefficient_of_signed,
      fftBiplexEight_stage_root_two, h20, h21]
    apply fftBiplexEight_complex_component_error
    · simpa using fftBiplexEight_sqrt_rounding
    · simp only [Complex.sub_im, Int.cast_neg, Int.cast_ofNat,
        sub_neg_eq_add]
      rw [show (-92682 : ℝ) / 131072 + Real.sqrt 2 / 2 =
        -((92682 : ℝ) / 131072 - Real.sqrt 2 / 2) by ring, abs_neg]
      exact fftBiplexEight_sqrt_rounding
  · rw [fftBiplexEight_stored_coefficient_of_signed,
      fftBiplexEight_stage_root_three, h30, h31]
    apply fftBiplexEight_complex_component_error
    · simp only [Complex.sub_re, Int.cast_neg, Int.cast_ofNat,
        sub_neg_eq_add]
      rw [show (-92682 : ℝ) / 131072 + Real.sqrt 2 / 2 =
        -((92682 : ℝ) / 131072 - Real.sqrt 2 / 2) by ring, abs_neg]
      exact fftBiplexEight_sqrt_rounding
    · simp only [Complex.sub_im, Int.cast_neg, Int.cast_ofNat,
        sub_neg_eq_add]
      rw [show (-92682 : ℝ) / 131072 + Real.sqrt 2 / 2 =
        -((92682 : ℝ) / 131072 - Real.sqrt 2 / 2) by ring, abs_neg]
      exact fftBiplexEight_sqrt_rounding

/-- All four decoded-word facts together discharge the static ROM certificate.
The antecedent remains a concrete obligation about the actual Float-generated
source words; this theorem does not assert those words satisfy it. -/
theorem fftBiplexEight_static_rom_bound_of_word_certificate
    (hcert : FftBiplexEightRomWordCertificate) :
    fftBiplexEightCoefficientDiscrepancyMax ≤ (2 / 131072 : ℝ) := by
  unfold fftBiplexEightCoefficientDiscrepancyMax
  apply Finset.sup'_le
  intro i hi
  exact fftBiplexEight_coefficient_discrepancy_of_word_certificate hcert i
    (Finset.mem_range.mp hi)

/-- A five-LSB physical one-eighth forward-DFT theorem from eight concrete
signed integers decoded from the four actual source ROM words. The original
fitted input frame and source timing remain explicit. -/
theorem fftBiplexEight_sem_forward_dft_five_lsb_of_word_certificate
    (fuel T t0 frame : ℕ) (x : Bool → ℕ → ℕ) (j : Fin 8) (odd : Bool)
    (hfit : ∀ pol n, n < 8 → x pol (t0 + 1 + 8 * frame + n) < 2 ^ 36)
    (ht : fbrOutputFrameStart fftBiplexEightP t0 + frame * 8 + j.val ≤ T)
    (hnorm : FftBiplexEightFrameInputNorm x t0 frame)
    (hcert : FftBiplexEightRomWordCertificate) :
    ∃ output : TV,
      ((Netlist.sem fuel (fftBiplex fftBiplexEightP) (fftBiplexEightInputs x T t0) T)[
        if odd then 2 else 1]?.bind
          (·[fbrOutputFrameStart fftBiplexEightP t0 + frame * 8 + j.val]?)).getD none =
        some output ∧
      output.ty = {w := 36} ∧
      ‖fftBiplexEightDecode output.bits - (1 / 8 : ℂ) *
        dft 8 (biplexForwardRoot 3)
          (fun n => fftBiplexEightDecode (x odd (t0 + 1 + 8 * frame + n))) j.val‖ ≤
        (5 / 131072 : ℝ) := by
  exact fftBiplexEight_sem_forward_dft_five_lsb_of_rom_certificate
    fuel T t0 frame x j odd hfit ht hnorm
    (fftBiplexEight_static_rom_bound_of_word_certificate hcert)

end Casper.FFT
