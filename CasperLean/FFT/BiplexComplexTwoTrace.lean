/- The real stage-two rotation in observed machine predecessor coordinates. -/
import CasperLean.FFT.BiplexComplexTwoRotation

namespace Casper.FFT
open Casper Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

def biplexStageTwoSelect (p : BiplexCoreP) (index : ℕ) : ℕ :=
  (index%2^(p.FFTSize-1))/2^(p.FFTSize-2)%2

def biplexStageTwoError (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane index : ℕ) : ℂ :=
  let sp := biplexCoreStageParams p 2
  biplexTwoRotationError (butterflyTwiddleParams (fftStageNButterfly sp))
    (biplexStageTwoSelect p index)
    (biplexLocalPairB sp (biplexLocalTrace p q o x y shift t0 1) index) lane

/-- Source dispatch determines the unchanged B width at stage two. -/
theorem biplexStageTwo_bwidth (p : BiplexCoreP) (hn : 2 ≤ p.FFTSize) :
    butterflyArithmeticBWidth (fftStageNButterfly (biplexCoreStageParams p 2))=
      (biplexCoreStageParams p 2).inputBitWidth := by
  have hc : (fftStageNButterfly (biplexCoreStageParams p 2)).coeffs=[0,1] := by
    simp [fftStageNButterfly,biplexCoreStageParams,fftStageNCoeffs,List.range_succ]
  have hs : (fftStageNButterfly (biplexCoreStageParams p 2)).stepPeriod=
      (fftStageNButterfly (biplexCoreStageParams p 2)).FFTSize-2 := by
    simp only [fftStageNButterfly,biplexCoreStageParams,fftStageNDistance]
    omega
  rw [butterflyArithmeticBWidth,butterflyStageTwo_type _ hc hs]
  rfl

/-- Actual stage-two B is the selected exact quarter-turn plus its sole
saturating endpoint displacement, on the actual commutated predecessor. -/
theorem biplexStageTwiddled_two (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane index : ℕ) (hn : 2 ≤ p.FFTSize)
    (hw : 0<(biplexCoreStageParams p 2).inputBitWidth)
    (hb : 0≤biplexCoreBinPt p) (hl : lane<p.nInputs) :
    let ij := biplexSwap (2^(p.FFTSize-2)) index 1
    biplexStageTwiddled p q o x y shift t0 lane 1 index=
      biplexTwoCoefficient (biplexStageTwoSelect p index)*
        biplexLocalObservedComplex p q o x y shift t0 lane 1 ij.1 ij.2+
      biplexStageTwoError p q o x y shift t0 lane index := by
  let sp := biplexCoreStageParams p 2
  let tp := butterflyTwiddleParams (fftStageNButterfly sp)
  dsimp only
  unfold biplexStageTwiddled
  dsimp only
  rw [biplexStageTwo_bwidth p hn]
  change biplexPackedComplex sp.nInputs sp.inputBitWidth (fftStageNBinPt sp)
    (biplexLocalB sp q o index _) lane=_
  have h2 : sp.FFTStage=2 := rfl
  simp only [biplexLocalB,h2,show ¬(2:ℕ)=1 by decide,↓reduceIte]
  have h := biplexStageTwoNow_complex tp (biplexStageTwoSelect p index)
    (biplexLocalPairB sp (biplexLocalTrace p q o x y shift t0 1) index) lane hw hl
  change biplexPackedComplex sp.nInputs sp.inputBitWidth (fftStageNBinPt sp) _ lane=_ at h
  change biplexPackedComplex sp.nInputs sp.inputBitWidth (fftStageNBinPt sp)
    (biplexStageTwoNow tp (biplexStageTwoSelect p index)
      (biplexLocalPairB sp (biplexLocalTrace p q o x y shift t0 1) index)).bits lane=_
  rw [h]
  change biplexTwoCoefficient (biplexStageTwoSelect p index)*
    biplexPackedComplex sp.nInputs sp.inputBitWidth (fftStageNBinPt sp)
      (biplexLocalPairB sp (biplexLocalTrace p q o x y shift t0 1) index) lane+_=_
  rw [biplexComplexPairB p q o x y shift t0 lane 1 index hl hb]
  rfl

/-- Stage-two endpoint error has a source-format one-LSB bound. -/
theorem biplexStageTwoError_bound (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane index : ℕ)
    (hw : 0<(biplexCoreStageParams p 2).inputBitWidth) (hl : lane<p.nInputs) :
    ‖biplexStageTwoError p q o x y shift t0 lane index‖ ≤
      ((2:ℚ)^(-fftStageNBinPt (biplexCoreStageParams p 2)):ℝ) := by
  exact biplexTwoRotationError_bound _ _ _ _ hw hl

/-- For any reference root, retain both coefficient discrepancy and the actual
saturating endpoint error separately. -/
theorem biplexStageTwiddleError_two (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane index : ℕ) (ω : ℂ) (hn : 2 ≤ p.FFTSize)
    (hw : 0<(biplexCoreStageParams p 2).inputBitWidth)
    (hb : 0≤biplexCoreBinPt p) (hl : lane<p.nInputs) :
    let ij := biplexSwap (2^(p.FFTSize-2)) index 1
    biplexStageTwiddleError p q o x y shift t0 lane 1 index ω=
      (biplexTwoCoefficient (biplexStageTwoSelect p index)-biplexStageRoot p ω 1 index)*
        biplexLocalObservedComplex p q o x y shift t0 lane 1 ij.1 ij.2+
      biplexStageTwoError p q o x y shift t0 lane index := by
  dsimp only
  rw [biplexStageTwiddleError,biplexStageTwiddled_two p q o x y shift t0 lane index hn hw hb hl]
  ring

end Casper.FFT
