/- A fully finite-format table-stage residual bound. Deliberately coarse:
it does not replace the separate obligation to certify small ROM error. -/
import CasperLean.FFT.BiplexOutputCoarse

namespace Casper.FFT
open Casper Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Actual table-stage residual with no assumed operand magnitude,
representability or stored-ROM closeness. The selected physical shift and
reference gain mismatch remain explicit. The ideal root is only unit-disc. -/
theorem biplexScaledResidual_table_coarse (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index port : ℕ) (ω : ℂ) (gain : ℕ → ℂ)
    (d : FftStageNSyncDistTableDomain (biplexCoreStageParams p (k+1)))
    (hb : 0≤biplexCoreBinPt p) (hp : port<2) (hl : lane<p.nInputs) (hω : ‖ω‖≤1) :
    let sp := biplexCoreStageParams p (k+1)
    let Amax : ℝ := ((2*biplexFormatMagnitude sp.inputBitWidth (fftStageNBinPt sp):ℚ):ℝ)
    let Tmax : ℝ := ((2*biplexFormatMagnitude (sp.inputBitWidth+1) (fftStageNBinPt sp):ℚ):ℝ)+2*Amax
    let Omax : ℝ := ((2*biplexFormatMagnitude (biplexLocalComponentWidth sp) (fftStageNBinPt sp):ℚ):ℝ)+
      (Amax+((2*biplexFormatMagnitude (butterflyArithmeticBWidth (fftStageNButterfly sp)) (fftStageNBinPt sp):ℚ):ℝ))
    let S := biplexStageScale p shift t0 k index
    ‖biplexScaledObservedResidual p.FFTSize ω gain
      (biplexLocalObservedComplex p q o x y shift t0 lane) (k+1) index port‖≤
      ‖S-gain (k+1)‖*(Amax+Amax)+‖S‖*(3*Amax+Tmax)+Omax := by
  let sp := biplexCoreStageParams p (k+1)
  have hbp := biplexCore_stage_binpt p (k+1) hb
  have hc : 0<p.coeffBitWidth := by have h := d.coeff_width; change p.coeffBitWidth=18 at h; omega
  have hm (t r : ℕ) : ‖biplexLocalObservedComplex p q o x y shift t0 lane k t r‖≤
      ((2*biplexFormatMagnitude sp.inputBitWidth (fftStageNBinPt sp):ℚ):ℝ) := by
    rw [hbp]
    exact biplexObservedComplex_coarse p q o x y shift t0 lane k t r d.input_width_pos hl
  have hr : ‖biplexStageRoot p ω k index‖≤1 := by
    unfold biplexStageRoot
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hω
  have h := biplexScaledResidual_table_norm p q o x y shift t0 lane k index port ω gain d hb hp hl
  dsimp only at h ⊢
  refine le_trans h ?_
  have hC := biplexStageStoredCoefficient_root_coarse p k index ω hc hω
  have hT := biplexStageTableError_coarse p q o x y shift t0 lane k index d.input_width_pos hc hl
  have hO := biplexStageOutputError_coarse p q o x y shift t0 lane k index port d.input_width_pos hp hl
  dsimp only at hT hO
  gcongr
  · exact hm _ _
  · simpa only [one_mul] using mul_le_mul hr (hm _ _) (norm_nonneg _)
      (show (0:ℝ)≤1 by norm_num)
  · exact hm _ _

end Casper.FFT
