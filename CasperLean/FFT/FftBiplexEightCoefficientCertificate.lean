/- Static actual-ROM coefficient certificate for the eight-point source FFT. -/
import CasperLean.FFT.FftBiplexEightInputHeadroom
import CasperLean.FFT.BiplexCoefficientPeriod

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed
open Finset

/-- The maximum discrepancy between the four distinct generated stage-three
source coefficients and their corresponding forward roots. This is an exact
symbolic expression over the actual Float-generated ROM words. -/
noncomputable def fftBiplexEightCoefficientDiscrepancyMax : ℝ :=
  (range 4).sup' (by simp) (fun i =>
    ‖biplexStageStoredCoefficient (fftBiplexCoreParams fftBiplexEightP) 2 i -
      biplexStageRoot (fftBiplexCoreParams fftBiplexEightP)
        (biplexForwardRoot 3) 2 i‖)

/-- The concrete source coefficient and forward root have the same four-index
period, at the actual general-table stage. -/
theorem fftBiplexEight_coefficient_discrepancy_period (index : ℕ) :
    biplexStageStoredCoefficient (fftBiplexCoreParams fftBiplexEightP) 2
        (index + 4) -
      biplexStageRoot (fftBiplexCoreParams fftBiplexEightP)
        (biplexForwardRoot 3) 2 (index + 4) =
    biplexStageStoredCoefficient (fftBiplexCoreParams fftBiplexEightP) 2 index -
      biplexStageRoot (fftBiplexCoreParams fftBiplexEightP)
        (biplexForwardRoot 3) 2 index := by
  simpa [fftBiplexCoreParams, fftBiplexEightP] using
    biplexStageCoefficientDiscrepancy_halfFrame
      (fftBiplexCoreParams fftBiplexEightP) (biplexForwardRoot 3) 2 index
      (by decide)

private theorem fftBiplexEight_coefficient_discrepancy_add_four_mul
    (index q : ℕ) :
    biplexStageStoredCoefficient (fftBiplexCoreParams fftBiplexEightP) 2
        (index + 4 * q) -
      biplexStageRoot (fftBiplexCoreParams fftBiplexEightP)
        (biplexForwardRoot 3) 2 (index + 4 * q) =
    biplexStageStoredCoefficient (fftBiplexCoreParams fftBiplexEightP) 2 index -
      biplexStageRoot (fftBiplexCoreParams fftBiplexEightP)
        (biplexForwardRoot 3) 2 index := by
  induction q with
  | zero => simp
  | succ q ih =>
      calc
        _ = biplexStageStoredCoefficient (fftBiplexCoreParams fftBiplexEightP) 2
              (index + 4 * q) -
            biplexStageRoot (fftBiplexCoreParams fftBiplexEightP)
              (biplexForwardRoot 3) 2 (index + 4 * q) := by
                simpa [Nat.mul_succ, Nat.add_assoc] using
                  fftBiplexEight_coefficient_discrepancy_period (index + 4 * q)
        _ = _ := ih

/-- Every physical index uses one of the four static certificate entries,
independently of frame number and input data. -/
theorem fftBiplexEight_coefficient_discrepancy_le_max (index : ℕ) :
    ‖biplexStageStoredCoefficient (fftBiplexCoreParams fftBiplexEightP) 2 index -
      biplexStageRoot (fftBiplexCoreParams fftBiplexEightP)
        (biplexForwardRoot 3) 2 index‖ ≤
      fftBiplexEightCoefficientDiscrepancyMax := by
  have hmod : index % 4 < 4 := Nat.mod_lt _ (by omega)
  have hbase : ‖biplexStageStoredCoefficient
        (fftBiplexCoreParams fftBiplexEightP) 2 (index % 4) -
      biplexStageRoot (fftBiplexCoreParams fftBiplexEightP)
        (biplexForwardRoot 3) 2 (index % 4)‖ ≤
      fftBiplexEightCoefficientDiscrepancyMax := by
    unfold fftBiplexEightCoefficientDiscrepancyMax
    exact Finset.le_sup' (s := range 4)
      (fun i => ‖biplexStageStoredCoefficient
        (fftBiplexCoreParams fftBiplexEightP) 2 i -
          biplexStageRoot (fftBiplexCoreParams fftBiplexEightP)
            (biplexForwardRoot 3) 2 i‖) (mem_range.mpr hmod)
  have heq : index = index % 4 + 4 * (index / 4) := by omega
  rw [heq, fftBiplexEight_coefficient_discrepancy_add_four_mul]
  exact hbase

/-- The input-dependent weighted ROM term is bounded by a static coefficient
certificate times the stage-two magnitude guaranteed by the physical input
frame norm. -/
theorem fftBiplexEight_rom_weighted_max_le_coefficient_max
    (x : Bool → ℕ → ℕ) (t0 frame : ℕ)
    (hfit : ∀ pol n, n < 8 → x pol (t0 + 1 + 8 * frame + n) < 2 ^ 36)
    (hnorm : FftBiplexEightFrameInputNorm x t0 frame) :
    fftBiplexEightRomDiscrepancyMax x t0 frame ≤
      fftBiplexEightCoefficientDiscrepancyMax *
        (1 / 4 + 5 / 262144 : ℝ) := by
  unfold fftBiplexEightRomDiscrepancyMax
  apply Finset.sup'_le
  intro j hj
  have hj8 : j < 8 := mem_range.mp hj
  let index := 8 * frame + j
  have hswap := fftBiplexEight_swap_frame_bounds 2 frame index 1
    (by decide) (by decide) (by dsimp [index]; omega)
    (by dsimp [index]; omega)
  have hp : (biplexSwap 1 index 1).2 < 2 := by
    simpa [biplexSwap] using
      (Nat.mod_lt (index / 1) (by omega : 0 < 2))
  have hB := fftBiplexEight_stage_two_norm_of_frame_input x t0 frame
    (biplexSwap 1 index 1).1 (biplexSwap 1 index 1).2 hfit hnorm
    (by simpa using hswap.1) (by simpa using hswap.2) hp
  have hC := fftBiplexEight_coefficient_discrepancy_le_max index
  have hδ : 0 ≤ fftBiplexEightCoefficientDiscrepancyMax :=
    le_trans (norm_nonneg _) (fftBiplexEight_coefficient_discrepancy_le_max 0)
  change ‖biplexStageStoredCoefficient (fftBiplexCoreParams fftBiplexEightP) 2 index -
    biplexStageRoot (fftBiplexCoreParams fftBiplexEightP)
      (biplexForwardRoot 3) 2 index‖ *
    ‖biplexMixedObservedComplex (fftBiplexCoreParams fftBiplexEightP)
      .roundInf .saturate
      (fbrPacked fftBiplexEightP (fftBiplexEightValues x) false)
      (fbrPacked fftBiplexEightP (fftBiplexEightValues x) true)
      (fun _ => 0) t0 0 2
      (biplexSwap 1 index 1).1 (biplexSwap 1 index 1).2‖ ≤ _
  exact (mul_le_mul_of_nonneg_right hC (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hB hδ)

/-- Physical one-eighth forward-DFT accuracy with an input-independent
four-entry certificate for the actual generated source ROM. No numerical
accuracy of that ROM is assumed here. -/
theorem fftBiplexEight_sem_forward_dft_static_rom_bound
    (fuel T t0 frame : ℕ) (x : Bool → ℕ → ℕ) (j : Fin 8) (odd : Bool)
    (hfit : ∀ pol n, n < 8 → x pol (t0 + 1 + 8 * frame + n) < 2 ^ 36)
    (ht : fbrOutputFrameStart fftBiplexEightP t0 + frame * 8 + j.val ≤ T)
    (hnorm : FftBiplexEightFrameInputNorm x t0 frame) :
    ∃ output : TV,
      ((Netlist.sem fuel (fftBiplex fftBiplexEightP) (fftBiplexEightInputs x T t0) T)[
        if odd then 2 else 1]?.bind
          (·[fbrOutputFrameStart fftBiplexEightP t0 + frame * 8 + j.val]?)).getD none =
        some output ∧
      output.ty = {w := 36} ∧
      ‖fftBiplexEightDecode output.bits - (1 / 8 : ℂ) *
        dft 8 (biplexForwardRoot 3)
          (fun n => fftBiplexEightDecode (x odd (t0 + 1 + 8 * frame + n))) j.val‖ ≤
        (1 / 8 + 5 / 524288 : ℝ) * fftBiplexEightCoefficientDiscrepancyMax +
          (1 / 32768 : ℝ) := by
  obtain ⟨output, houtput, hty, hbound⟩ :=
    fftBiplexEight_sem_forward_dft_rom_max_of_frame_input_norm fuel T t0 frame
      x j odd hfit ht hnorm
  refine ⟨output, houtput, hty, ?_⟩
  have hrom := fftBiplexEight_rom_weighted_max_le_coefficient_max x t0 frame
    hfit hnorm
  linarith

/-- A future independently proved certificate that the four actual source
ROM coefficients are within two source LSBs of their forward roots implies
a five-LSB physical output guarantee. The certificate is an explicit premise. -/
theorem fftBiplexEight_sem_forward_dft_five_lsb_of_rom_certificate
    (fuel T t0 frame : ℕ) (x : Bool → ℕ → ℕ) (j : Fin 8) (odd : Bool)
    (hfit : ∀ pol n, n < 8 → x pol (t0 + 1 + 8 * frame + n) < 2 ^ 36)
    (ht : fbrOutputFrameStart fftBiplexEightP t0 + frame * 8 + j.val ≤ T)
    (hnorm : FftBiplexEightFrameInputNorm x t0 frame)
    (hcert : fftBiplexEightCoefficientDiscrepancyMax ≤ (2 / 131072 : ℝ)) :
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
  obtain ⟨output, houtput, hty, hbound⟩ :=
    fftBiplexEight_sem_forward_dft_static_rom_bound fuel T t0 frame x j odd
      hfit ht hnorm
  refine ⟨output, houtput, hty, ?_⟩
  linarith

end Casper.FFT
