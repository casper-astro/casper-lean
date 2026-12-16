/- Actual complex table output and its distinct stored-word/conversion errors. -/
import CasperLean.FFT.BiplexComplexResidual
import CasperLean.FFT.BiplexComplexTableInputs

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Both real table-converter residuals, in physical complex units. -/
def biplexTableErrorComplex (p : TwiddleP) (q : BusConvertQuant) (o : Ovf)
    (coefficient b lane : ℕ) : ℂ :=
  biplexRatComplex (biplexTableResidual p q o coefficient b (2*lane))
    (biplexTableResidual p q o coefficient b (2*lane+1))

/-- Actual complex output of the table child: multiplication by the stored
coefficient followed by precisely the two real conversion residuals. -/
theorem biplexTableNow_complex (p : TwiddleP) (q : BusConvertQuant) (o : Ovf)
    (coefficient b lane : ℕ) (hf : coefficient<2^(2*p.coeffBitWidth))
    (hw : 0<p.inputBitWidth) (hc : 0<p.coeffBitWidth) (hl : lane<p.nInputs) :
    biplexPackedComplex p.nInputs (p.inputBitWidth+1) p.binPtIn
      (biplexTableNow p q o coefficient b).bits lane=
      biplexPackedComplex 1 p.coeffBitWidth ((p.coeffBitWidth:ℤ)-1) coefficient 0*
        biplexPackedComplex p.nInputs p.inputBitWidth p.binPtIn b lane+
      biplexTableErrorComplex p q o coefficient b lane := by
  rw [←biplexTableProductComplex_mul p coefficient b lane hf hl]
  have hr := biplexTableNow_component p q o hw hc coefficient b lane 0 hl (by omega)
  have hi := biplexTableNow_component p q o hw hc coefficient b lane 1 hl (by omega)
  apply Complex.ext
  · simpa [biplexPackedComplex,biplexComponent,biplexTableProductComplex,biplexTableErrorComplex,biplexRatComplex]
      using congrArg (fun r : ℚ => (r:ℝ)) hr
  · simpa [biplexPackedComplex,biplexComponent,biplexTableProductComplex,biplexTableErrorComplex,biplexRatComplex]
      using congrArg (fun r : ℚ => (r:ℝ)) hi

def biplexStageTableError (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index : ℕ) : ℂ :=
  let sp := biplexCoreStageParams p (k+1)
  let tp := butterflyTwiddleParams (fftStageNButterfly sp)
  let b := biplexLocalPairB sp (biplexLocalTrace p q o x y shift t0 k) index
  biplexTableErrorComplex tp q o (biplexTableFrameCoefficient tp sp.FFTStage index).bits b lane

def biplexStageStoredCoefficient (p : BiplexCoreP) (k index : ℕ) : ℂ :=
  let sp := biplexCoreStageParams p (k+1)
  biplexStoredCoefficient (butterflyTwiddleParams (fftStageNButterfly sp)) sp.FFTStage index

/-- Actual table B in observed predecessor coordinates. The coefficient is the
real generated ROM lookup at the already-proved source frame address. -/
theorem biplexStageTwiddled_table (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index : ℕ)
    (d : FftStageNSyncDistTableDomain (biplexCoreStageParams p (k+1)))
    (hb : 0≤biplexCoreBinPt p) (hl : lane<p.nInputs) :
    let ij := biplexSwap (2^(p.FFTSize-(k+1))) index 1
    biplexStageTwiddled p q o x y shift t0 lane k index=
      biplexStageStoredCoefficient p k index*
        biplexLocalObservedComplex p q o x y shift t0 lane k ij.1 ij.2+
      biplexStageTableError p q o x y shift t0 lane k index := by
  let sp := biplexCoreStageParams p (k+1)
  let tp := butterflyTwiddleParams (fftStageNButterfly sp)
  have htype := butterflyGeneralTable_type (fftStageNButterfly sp) sp.FFTStage (fsdTable_butterfly_domain sp d)
  have hwidth : butterflyArithmeticBWidth (fftStageNButterfly sp)=sp.inputBitWidth+1 := by
    rw [butterflyArithmeticBWidth,htype]
    rfl
  have h1 : sp.FFTStage≠1 := by have hs := d.stage_lower; change 3 ≤ sp.FFTStage at hs; omega
  have h2 : sp.FFTStage≠2 := by have hs := d.stage_lower; change 3 ≤ sp.FFTStage at hs; omega
  dsimp only
  unfold biplexStageTwiddled
  change biplexPackedComplex sp.nInputs (butterflyArithmeticBWidth (fftStageNButterfly sp))
    (fftStageNBinPt sp) (biplexLocalB sp q o index _) lane=_
  rw [hwidth]
  simp only [biplexLocalB,h1,h2,↓reduceIte]
  have h := biplexTableNow_complex tp q o (biplexTableFrameCoefficient tp sp.FFTStage index).bits
    (biplexLocalPairB sp (biplexLocalTrace p q o x y shift t0 k) index) lane
    (biplexTableFrameCoefficient_fit tp sp.FFTStage index) d.input_width_pos
    (by change 0<sp.coeffBitWidth; rw [d.coeff_width]; omega) hl
  change biplexPackedComplex sp.nInputs (sp.inputBitWidth+1) (fftStageNBinPt sp) _ lane=_ at h
  rw [h]
  change biplexStageStoredCoefficient p k index*
    biplexPackedComplex sp.nInputs sp.inputBitWidth (fftStageNBinPt sp)
      (biplexLocalPairB sp (biplexLocalTrace p q o x y shift t0 k) index) lane+_=_
  rw [biplexComplexPairB p q o x y shift t0 lane k index hl hb]
  rfl

/-- Root discrepancy is explicitly on the decoded real stored coefficient;
table conversion remains a separate additive term. -/
theorem biplexStageTwiddleError_table (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index : ℕ) (ω : ℂ)
    (d : FftStageNSyncDistTableDomain (biplexCoreStageParams p (k+1)))
    (hb : 0≤biplexCoreBinPt p) (hl : lane<p.nInputs) :
    let ij := biplexSwap (2^(p.FFTSize-(k+1))) index 1
    biplexStageTwiddleError p q o x y shift t0 lane k index ω=
      (biplexStageStoredCoefficient p k index-biplexStageRoot p ω k index)*
        biplexLocalObservedComplex p q o x y shift t0 lane k ij.1 ij.2+
      biplexStageTableError p q o x y shift t0 lane k index := by
  dsimp only
  rw [biplexStageTwiddleError,biplexStageTwiddled_table p q o x y shift t0 lane k index d hb hl]
  ring

end Casper.FFT
