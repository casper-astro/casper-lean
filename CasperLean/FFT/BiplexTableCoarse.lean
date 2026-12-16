/- Coarse source table bounds, including overflow. These are not estimates
of how accurately the generated machine ROM approximates trigonometric roots. -/
import CasperLean.FFT.BiplexFormatBounds

namespace Casper.FFT
open Casper Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- A normalized packed coefficient has complex norm at most two from its
signed component format alone. This applies even to an arbitrary raw word. -/
theorem biplexCoefficient_coarse (w word : ℕ) (hw : 0<w) :
    ‖biplexPackedComplex 1 w ((w:ℤ)-1) word 0‖≤2 := by
  have h := biplexPackedComplex_bound 1 w word 0 ((w:ℤ)-1) hw (by omega)
  simpa [biplexFormatMagnitude_normalized w hw] using h

/-- The actually generated settled coefficient respects the same coarse
range, with no unproved real-trigonometric or floating-point identity. -/
theorem biplexStoredCoefficient_coarse (p : TwiddleP) (stage index : ℕ)
    (hw : 0<p.coeffBitWidth) : ‖biplexStoredCoefficient p stage index‖≤2 :=
  biplexCoefficient_coarse p.coeffBitWidth _ hw

/-- Actual table conversion, including arbitrary overflow, is bounded by its
finite output range plus the magnitude of its exact full-width product. -/
theorem biplexTableErrorComplex_coarse (p : TwiddleP) (q : BusConvertQuant) (o : Ovf)
    (coefficient b lane : ℕ) (hf : coefficient<2^(2*p.coeffBitWidth))
    (hw : 0<p.inputBitWidth) (hc : 0<p.coeffBitWidth) (hl : lane<p.nInputs) :
    ‖biplexTableErrorComplex p q o coefficient b lane‖≤
      ((2*biplexFormatMagnitude (p.inputBitWidth+1) p.binPtIn:ℚ):ℝ)+
        2*((2*biplexFormatMagnitude p.inputBitWidth p.binPtIn:ℚ):ℝ) := by
  have h := biplexTableNow_complex p q o coefficient b lane hf hw hc hl
  have he : biplexTableErrorComplex p q o coefficient b lane=
      biplexPackedComplex p.nInputs (p.inputBitWidth+1) p.binPtIn (biplexTableNow p q o coefficient b).bits lane-
      biplexPackedComplex 1 p.coeffBitWidth ((p.coeffBitWidth:ℤ)-1) coefficient 0*
        biplexPackedComplex p.nInputs p.inputBitWidth p.binPtIn b lane := by
    rw [h]
    ring
  rw [he]
  refine le_trans (norm_sub_le _ _) ?_
  rw [norm_mul]
  gcongr
  · exact biplexPackedComplex_bound _ _ _ _ _ (by omega) hl
  · exact biplexCoefficient_coarse _ _ hc
  · exact biplexPackedComplex_bound _ _ _ _ _ hw hl

/-- Coarse norm of the source coefficient at a real core stage. -/
theorem biplexStageStoredCoefficient_coarse (p : BiplexCoreP) (k index : ℕ)
    (hc : 0<p.coeffBitWidth) : ‖biplexStageStoredCoefficient p k index‖≤2 :=
  biplexStoredCoefficient_coarse _ _ _ hc

/-- A bound of three on actual stored coefficient versus a unit-disc root
follows from formats alone. It is deliberately not a small ROM-accuracy claim. -/
theorem biplexStageStoredCoefficient_root_coarse (p : BiplexCoreP) (k index : ℕ)
    (ω : ℂ) (hc : 0<p.coeffBitWidth) (hω : ‖ω‖≤1) :
    ‖biplexStageStoredCoefficient p k index-biplexStageRoot p ω k index‖≤3 := by
  have hr : ‖biplexStageRoot p ω k index‖≤1 := by
    unfold biplexStageRoot
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hω
  have h := norm_sub_le (biplexStageStoredCoefficient p k index) (biplexStageRoot p ω k index)
  linarith [biplexStageStoredCoefficient_coarse p k index hc]

/-- Actual per-stage table converter residual, now without abstract input
magnitude, representability, or ROM-accuracy hypotheses. -/
theorem biplexStageTableError_coarse (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index : ℕ)
    (hw : 0<(biplexCoreStageParams p (k+1)).inputBitWidth)
    (hc : 0<p.coeffBitWidth) (hl : lane<p.nInputs) :
    let sp := biplexCoreStageParams p (k+1)
    ‖biplexStageTableError p q o x y shift t0 lane k index‖≤
      ((2*biplexFormatMagnitude (sp.inputBitWidth+1) (fftStageNBinPt sp):ℚ):ℝ)+
        2*((2*biplexFormatMagnitude sp.inputBitWidth (fftStageNBinPt sp):ℚ):ℝ) := by
  exact biplexTableErrorComplex_coarse _ q o _ _ lane
    (biplexTableFrameCoefficient_fit _ _ index) hw hc hl

end Casper.FFT
