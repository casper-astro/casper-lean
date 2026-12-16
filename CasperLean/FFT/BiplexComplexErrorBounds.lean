/- Complex norm bounds for the actual source conversion residuals. -/
import CasperLean.FFT.BiplexComplexTable

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Component bounds give a conservative complex norm bound. -/
theorem biplexRatComplex_norm_box (re im er ei : ℚ) (hr : |re|≤er) (hi : |im|≤ei) :
    ‖biplexRatComplex re im‖≤((er+ei:ℚ):ℝ) := by
  have hr' : |(re:ℝ)|≤(er:ℝ) := by exact_mod_cast hr
  have hi' : |(im:ℝ)|≤(ei:ℝ) := by exact_mod_cast hi
  have h := Complex.norm_le_abs_re_add_abs_im (biplexRatComplex re im)
  dsimp only [biplexRatComplex] at h ⊢
  push_cast
  linarith

/-- Half-LSB bounds for both components give at most one LSB complex error.
The premise names exactly the source final converter's two actual inputs. -/
theorem biplexLocalOutputError_nearest (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (index shift a b port lane : ℕ) (hw : 0<p.inputBitWidth) (hq : q.mode≠.truncate)
    (hr : ∀ c<2, BiplexOutputRepresentable (fftStageNButterfly p) q shift
      (biplexArithmeticInteger (fftStageNButterfly p) a (biplexLocalB p q o index b) port (2*lane+c))) :
    ‖biplexLocalOutputError p q o index shift a b port lane‖≤((2:ℚ)^(-fftStageNBinPt p):ℝ) := by
  have h (c : ℕ) (hc : c<2) := biplexOutputResidual_nearest (fftStageNButterfly p) q o hq shift
    (biplexArithmeticInteger (fftStageNButterfly p) a (biplexLocalB p q o index b) port (2*lane+c)) hw (hr c hc)
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  simp only [neg_div] at h0 h1
  have hnorm := biplexRatComplex_norm_box _ _ _ _ (abs_le.mpr h0) (abs_le.mpr h1)
  have he (x : ℚ) : x/2+x/2=x := by ring
  rw [he] at hnorm
  simpa [biplexLocalOutputError,fftStageNButterfly] using hnorm

/-- Truncation's per-component range yields a two-LSB complex bound. -/
theorem biplexLocalOutputError_truncate (p : FftStageNP) (o : Ovf)
    (index shift a b port lane : ℕ) (hw : 0<p.inputBitWidth)
    (hr : ∀ c<2, BiplexOutputRepresentable (fftStageNButterfly p) .truncate shift
      (biplexArithmeticInteger (fftStageNButterfly p) a (biplexLocalB p .truncate o index b) port (2*lane+c))) :
    ‖biplexLocalOutputError p .truncate o index shift a b port lane‖≤(2*((2:ℚ)^(-fftStageNBinPt p)):ℝ) := by
  have h (c : ℕ) (hc : c<2) :
      |biplexOutputResidual (fftStageNButterfly p) .truncate o shift
        (biplexArithmeticInteger (fftStageNButterfly p) a (biplexLocalB p .truncate o index b) port (2*lane+c))|≤
        (2:ℚ)^(-fftStageNBinPt p) := by
    have hh := biplexOutputResidual_truncate (fftStageNButterfly p) o shift
      (biplexArithmeticInteger (fftStageNButterfly p) a (biplexLocalB p .truncate o index b) port (2*lane+c)) hw (hr c hc)
    apply abs_le.mpr
    constructor
    · exact le_of_lt hh.1
    · exact le_trans hh.2 (by positivity)
  have hn := biplexRatComplex_norm_box _ _ _ _ (h 0 (by omega)) (h 1 (by omega))
  simpa [biplexLocalOutputError,two_mul] using hn

/-- The table converter's two half-LSB errors obey the same complex bound. -/
theorem biplexTableErrorComplex_nearest (p : TwiddleP) (q : BusConvertQuant) (o : Ovf)
    (coefficient b lane : ℕ) (hq : q.mode≠.truncate)
    (hr : ∀ c<2, BiplexSignedRange (p.inputBitWidth+1)
      (requant q.mode (biplexTableInteger p coefficient b (2*lane+c))
        (p.binPtIn+p.coeffBitWidth-1) p.binPtIn)) :
    ‖biplexTableErrorComplex p q o coefficient b lane‖≤((2:ℚ)^(-p.binPtIn):ℝ) := by
  have h (c : ℕ) (hc : c<2) := biplexTableResidual_nearest p q o hq coefficient b (2*lane+c) (hr c hc)
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  simp only [neg_div] at h0 h1
  have hn := biplexRatComplex_norm_box _ _ _ _ (abs_le.mpr h0) (abs_le.mpr h1)
  have he (x : ℚ) : x/2+x/2=x := by ring
  rw [he] at hn
  simpa [biplexTableErrorComplex] using hn

end Casper.FFT
