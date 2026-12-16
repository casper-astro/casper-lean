/- Coarse finite-format bounds on the actual source-selected mixed-memory trace.
These include arbitrary overflow and do not certify small ROM approximation. -/
import CasperLean.FFT.BiplexMixedTable
import CasperLean.FFT.BiplexOutputCoarse

namespace Casper.FFT
open Casper Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Source-format magnitude of every observed mixed-memory packed lane. -/
theorem biplexMixedObservedComplex_coarse (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index port : ℕ)
    (hw : 0<biplexCoreStageWidth p (k+1)) (hl : lane<p.nInputs) :
    ‖biplexMixedObservedComplex p q o x y shift t0 lane k index port‖≤
      ((2*biplexFormatMagnitude (biplexCoreStageWidth p (k+1)) (biplexCoreBinPt p):ℚ):ℝ) := by
  exact biplexPackedComplex_bound p.nInputs _ _ lane (biplexCoreBinPt p) hw hl

/-- Actual mixed table-converter error is bounded without representability
or stored-coefficient approximation hypotheses. -/
theorem biplexMixedStageTableError_coarse (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index : ℕ)
    (hw : 0<(biplexCoreStageParams p (k+1)).inputBitWidth)
    (hc : 0<p.coeffBitWidth) (hl : lane<p.nInputs) :
    let sp := biplexCoreStageParams p (k+1)
    ‖biplexMixedStageTableError p q o x y shift t0 lane k index‖≤
      ((2*biplexFormatMagnitude (sp.inputBitWidth+1) (fftStageNBinPt sp):ℚ):ℝ)+
        2*((2*biplexFormatMagnitude sp.inputBitWidth (fftStageNBinPt sp):ℚ):ℝ) := by
  exact biplexTableErrorComplex_coarse _ q o _ _ lane
    (biplexTableFrameCoefficient_fit _ _ index) hw hc hl

/-- The final converter bound uses the real selected-memory control sample,
including both additional BRAM alignment latencies when present. -/
theorem biplexMixedStageOutputError_coarse (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index port : ℕ)
    (hw : 0<(biplexCoreStageParams p (k+1)).inputBitWidth) (hp : port<2) (hl : lane<p.nInputs) :
    let sp := biplexCoreStageParams p (k+1)
    ‖biplexMixedStageOutputError p q o x y shift t0 lane k index port‖≤
      ((2*biplexFormatMagnitude (biplexLocalComponentWidth sp) (fftStageNBinPt sp):ℚ):ℝ)+
        (((2*biplexFormatMagnitude sp.inputBitWidth (fftStageNBinPt sp):ℚ):ℝ)+
          ((2*biplexFormatMagnitude (butterflyArithmeticBWidth (fftStageNButterfly sp)) (fftStageNBinPt sp):ℚ):ℝ)) := by
  exact biplexLocalOutputError_coarse _ q o index _ _ _ port lane (biplexLocalShift_lt _ _ _) hw hp hl

/-- A bound on the actual mixed table envelope with no abstract numerical
premises. The physical selected-clock gain mismatch is retained explicitly.
The finite coefficient bound of three is coarse, not a ROM-accuracy result. -/
theorem biplexMixedStageErrorEnvelope_table_coarse (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index port : ℕ) (ω : ℂ) (gain : ℕ → ℂ)
    (d : FftStageNSyncDomain (biplexCoreStageParams p (k+1))) (hstage : 3≤k+1)
    (hb : 0≤biplexCoreBinPt p) (hp : port<2) (hl : lane<p.nInputs) (hω : ‖ω‖≤1) :
    let sp := biplexCoreStageParams p (k+1)
    let Amax : ℝ := ((2*biplexFormatMagnitude sp.inputBitWidth (fftStageNBinPt sp):ℚ):ℝ)
    let Tmax : ℝ := ((2*biplexFormatMagnitude (sp.inputBitWidth+1) (fftStageNBinPt sp):ℚ):ℝ)+2*Amax
    let Omax : ℝ := ((2*biplexFormatMagnitude (biplexLocalComponentWidth sp) (fftStageNBinPt sp):ℚ):ℝ)+
      (Amax+((2*biplexFormatMagnitude (butterflyArithmeticBWidth (fftStageNButterfly sp)) (fftStageNBinPt sp):ℚ):ℝ))
    let S := biplexMixedStageScale p shift t0 k index
    biplexMixedStageErrorEnvelope p q o x y shift t0 lane k index port ω gain≤
      ‖S-gain (k+1)‖*(Amax+Amax)+‖S‖*(3*Amax+Tmax)+Omax := by
  let sp := biplexCoreStageParams p (k+1)
  have hdom := biplexMixedTable_butterfly_domain sp d hstage
  have hw : 0<sp.inputBitWidth := hdom.table.input_width_pos
  have hc : 0<p.coeffBitWidth := by
    have h := hdom.table.coeff_width
    change p.coeffBitWidth=18 at h
    omega
  have hm (t r : ℕ) : ‖biplexMixedObservedComplex p q o x y shift t0 lane k t r‖≤
      ((2*biplexFormatMagnitude sp.inputBitWidth (fftStageNBinPt sp):ℚ):ℝ) := by
    rw [biplexCore_stage_binpt p (k+1) hb]
    exact biplexMixedObservedComplex_coarse p q o x y shift t0 lane k t r hw hl
  have hr : ‖biplexStageRoot p ω k index‖≤1 := by
    unfold biplexStageRoot
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hω
  have hC := biplexStageStoredCoefficient_root_coarse p k index ω hc hω
  have hT := biplexMixedStageTableError_coarse p q o x y shift t0 lane k index hw hc hl
  have hO := biplexMixedStageOutputError_coarse p q o x y shift t0 lane k index port hw hp hl
  rw [biplexMixedStageErrorEnvelope_table p q o x y shift t0 lane k index port ω gain d hstage hb hl]
  dsimp only at hT hO ⊢
  simp only [norm_mul]
  have hab (A B : ℂ) : ‖if port=0 then A+B else A-B‖≤‖A‖+‖B‖ := by
    split_ifs
    · exact norm_add_le _ _
    · exact norm_sub_le _ _
  have htw (E : ℂ) : ‖if port=0 then E else -E‖=‖E‖ := by split_ifs <;> simp
  rw [htw]
  refine add_le_add (add_le_add ?_ ?_) hO
  · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine le_trans (hab _ _) ?_
    rw [norm_mul]
    exact add_le_add (hm _ _) (by
      simpa only [one_mul] using mul_le_mul hr (hm _ _) (norm_nonneg _) (show (0:ℝ)≤1 by norm_num))
  · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_mul]
    exact add_le_add (mul_le_mul hC (hm _ _) (norm_nonneg _) (by norm_num)) hT

/-- The actual mixed observed residual inherits that same source envelope. -/
theorem biplexMixedScaledResidual_table_coarse (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index port : ℕ) (ω : ℂ) (gain : ℕ → ℂ)
    (d : FftStageNSyncDomain (biplexCoreStageParams p (k+1))) (hstage : 3≤k+1)
    (hb : 0≤biplexCoreBinPt p) (hp : port<2) (hl : lane<p.nInputs) (hω : ‖ω‖≤1) :
    let sp := biplexCoreStageParams p (k+1)
    let Amax : ℝ := ((2*biplexFormatMagnitude sp.inputBitWidth (fftStageNBinPt sp):ℚ):ℝ)
    let Tmax : ℝ := ((2*biplexFormatMagnitude (sp.inputBitWidth+1) (fftStageNBinPt sp):ℚ):ℝ)+2*Amax
    let Omax : ℝ := ((2*biplexFormatMagnitude (biplexLocalComponentWidth sp) (fftStageNBinPt sp):ℚ):ℝ)+
      (Amax+((2*biplexFormatMagnitude (butterflyArithmeticBWidth (fftStageNButterfly sp)) (fftStageNBinPt sp):ℚ):ℝ))
    let S := biplexMixedStageScale p shift t0 k index
    ‖biplexScaledObservedResidual p.FFTSize ω gain
      (biplexMixedObservedComplex p q o x y shift t0 lane) (k+1) index port‖≤
      ‖S-gain (k+1)‖*(Amax+Amax)+‖S‖*(3*Amax+Tmax)+Omax := by
  have hw := (biplexMixedTable_butterfly_domain _ d hstage).table.input_width_pos
  exact le_trans (biplexMixedStageErrorEnvelope_bound p q o x y shift t0 lane k index port ω gain hw hb hp hl)
    (biplexMixedStageErrorEnvelope_table_coarse p q o x y shift t0 lane k index port ω gain d hstage hb hp hl hω)

end Casper.FFT
