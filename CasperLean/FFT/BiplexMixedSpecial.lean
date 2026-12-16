/- Exact pass and stage-two twiddles for a mixed-memory source trace. -/
import CasperLean.FFT.BiplexMixedTable
import CasperLean.FFT.BiplexComplexTwoBound

namespace Casper.FFT
open Casper Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The first source stage passes its decoded B input on either memory path. -/
theorem biplexMixedStageTwiddled_pass (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane index : ℕ)
    (hb : 0≤biplexCoreBinPt p) (hl : lane<p.nInputs) :
    let ij := biplexSwap (2^(p.FFTSize-1)) index 1
    biplexMixedStageTwiddled p q o x y shift t0 lane 0 index=
      biplexMixedObservedComplex p q o x y shift t0 lane 0 ij.1 ij.2 := by
  have hwidth : butterflyArithmeticBWidth (fftStageNButterfly (biplexCoreStageParams p 1))=
      (biplexCoreStageParams p 1).inputBitWidth := by
    simp [butterflyArithmeticBWidth,ButterflyP.twiddleType,fftStageNButterfly,biplexCoreStageParams,fftStageNCoeffs]
  have hB (b : ℕ) : biplexLocalB (biplexCoreStageParams p 1) q o index b=b := by
    simp [biplexLocalB,biplexCoreStageParams]
  dsimp only
  unfold biplexMixedStageTwiddled
  simp only [Nat.zero_add,hwidth,hB]
  exact biplexMixedComplexPairB p q o x y shift t0 lane 0 index hl hb

/-- Stage one has no twiddle discrepancy relative to any reference root. -/
theorem biplexMixedStageTwiddleError_pass (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane index : ℕ) (ω : ℂ)
    (hb : 0≤biplexCoreBinPt p) (hl : lane<p.nInputs) :
    biplexMixedStageTwiddleError p q o x y shift t0 lane 0 index ω=0 := by
  rw [biplexMixedStageTwiddleError,biplexMixedStageTwiddled_pass p q o x y shift t0 lane index hb hl]
  simp [biplexStageRoot,reverseBits]

/-- The mixed-memory pass-stage envelope contains no twiddle error. -/
theorem biplexMixedStageErrorEnvelope_pass (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane index port : ℕ) (ω : ℂ) (gain : ℕ → ℂ)
    (hb : 0≤biplexCoreBinPt p) (hl : lane<p.nInputs) :
    let M := biplexMixedObservedComplex p q o x y shift t0 lane
    let a := biplexSwap (2^(p.FFTSize-1)) index 0
    let b := biplexSwap (2^(p.FFTSize-1)) index 1
    let A := M 0 a.1 a.2
    let B := M 0 b.1 b.2
    let W := biplexStageRoot p ω 0 index
    let S := biplexMixedStageScale p shift t0 0 index
    biplexMixedStageErrorEnvelope p q o x y shift t0 lane 0 index port ω gain=
      ‖(S-gain 1)*(if port=0 then A+W*B else A-W*B)‖+
        ‖biplexMixedStageOutputError p q o x y shift t0 lane 0 index port‖ := by
  dsimp only [biplexMixedStageErrorEnvelope]
  rw [biplexMixedStageTwiddleError_pass p q o x y shift t0 lane index ω hb hl]
  split_ifs <;> simp

/-- Real saturating-negation endpoint on the mixed trace's source paired B. -/
def biplexMixedStageTwoError (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane index : ℕ) : ℂ :=
  let sp := biplexCoreStageParams p 2
  biplexTwoRotationError (butterflyTwiddleParams (fftStageNButterfly sp))
    (biplexStageTwoSelect p index)
    (biplexLocalPairB sp (biplexMixedLocalTrace p q o x y shift t0 1) index) lane

/-- The actual source stage-two output is the selected quarter-turn plus the
real saturating endpoint error, for either source memory implementation. -/
theorem biplexMixedStageTwiddled_two (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane index : ℕ) (hn : 2 ≤ p.FFTSize)
    (hw : 0<(biplexCoreStageParams p 2).inputBitWidth)
    (hb : 0≤biplexCoreBinPt p) (hl : lane<p.nInputs) :
    let ij := biplexSwap (2^(p.FFTSize-2)) index 1
    biplexMixedStageTwiddled p q o x y shift t0 lane 1 index=
      biplexTwoCoefficient (biplexStageTwoSelect p index)*
        biplexMixedObservedComplex p q o x y shift t0 lane 1 ij.1 ij.2+
      biplexMixedStageTwoError p q o x y shift t0 lane index := by
  let sp := biplexCoreStageParams p 2
  let tp := butterflyTwiddleParams (fftStageNButterfly sp)
  dsimp only
  unfold biplexMixedStageTwiddled
  dsimp only
  rw [biplexStageTwo_bwidth p hn]
  change biplexPackedComplex sp.nInputs sp.inputBitWidth (fftStageNBinPt sp)
    (biplexLocalB sp q o index _) lane=_
  have h2 : sp.FFTStage=2 := rfl
  simp only [biplexLocalB,h2,show ¬(2:ℕ)=1 by decide,↓reduceIte]
  have h := biplexStageTwoNow_complex tp (biplexStageTwoSelect p index)
    (biplexLocalPairB sp (biplexMixedLocalTrace p q o x y shift t0 1) index) lane hw hl
  change biplexPackedComplex sp.nInputs sp.inputBitWidth (fftStageNBinPt sp) _ lane=_ at h
  change biplexPackedComplex sp.nInputs sp.inputBitWidth (fftStageNBinPt sp)
    (biplexStageTwoNow tp (biplexStageTwoSelect p index)
      (biplexLocalPairB sp (biplexMixedLocalTrace p q o x y shift t0 1) index)).bits lane=_
  rw [h]
  change biplexTwoCoefficient (biplexStageTwoSelect p index)*
    biplexPackedComplex sp.nInputs sp.inputBitWidth (fftStageNBinPt sp)
      (biplexLocalPairB sp (biplexMixedLocalTrace p q o x y shift t0 1) index) lane+_=_
  rw [biplexMixedComplexPairB p q o x y shift t0 lane 1 index hl hb]
  rfl

/-- Its complex endpoint error is at most one source LSB. -/
theorem biplexMixedStageTwoError_bound (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane index : ℕ)
    (hw : 0<(biplexCoreStageParams p 2).inputBitWidth) (hl : lane<p.nInputs) :
    ‖biplexMixedStageTwoError p q o x y shift t0 lane index‖ ≤
      ((2:ℚ)^(-fftStageNBinPt (biplexCoreStageParams p 2)):ℝ) := by
  exact biplexTwoRotationError_bound _ _ _ _ hw hl

/-- The concrete forward-root discrepancy at stage two is exactly the real
saturating endpoint, with no rounding or ROM approximation assumption. -/
theorem biplexMixedStageTwiddleError_two_forward (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane index : ℕ) (hn : 2 ≤ p.FFTSize)
    (hw : 0<(biplexCoreStageParams p 2).inputBitWidth)
    (hb : 0≤biplexCoreBinPt p) (hl : lane<p.nInputs) :
    biplexMixedStageTwiddleError p q o x y shift t0 lane 1 index (biplexForwardRoot p.FFTSize)=
      biplexMixedStageTwoError p q o x y shift t0 lane index := by
  unfold biplexMixedStageTwiddleError
  rw [biplexMixedStageTwiddled_two p q o x y shift t0 lane index hn hw hb hl]
  rw [biplexStageRoot_two_forward p index hn]
  ring

/-- In the mixed stage-two envelope, the concrete forward-root twiddle term
is the actual saturating endpoint displacement, bounded above separately. -/
theorem biplexMixedStageErrorEnvelope_two_forward (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane index port : ℕ) (gain : ℕ → ℂ)
    (hn : 2 ≤ p.FFTSize) (hw : 0<(biplexCoreStageParams p 2).inputBitWidth)
    (hb : 0≤biplexCoreBinPt p) (hl : lane<p.nInputs) :
    let M := biplexMixedObservedComplex p q o x y shift t0 lane
    let a := biplexSwap (2^(p.FFTSize-2)) index 0
    let b := biplexSwap (2^(p.FFTSize-2)) index 1
    let A := M 1 a.1 a.2
    let B := M 1 b.1 b.2
    let W := biplexStageRoot p (biplexForwardRoot p.FFTSize) 1 index
    let S := biplexMixedStageScale p shift t0 1 index
    let E := biplexMixedStageTwoError p q o x y shift t0 lane index
    biplexMixedStageErrorEnvelope p q o x y shift t0 lane 1 index port
      (biplexForwardRoot p.FFTSize) gain=
      ‖(S-gain 2)*(if port=0 then A+W*B else A-W*B)‖+
        ‖S*(if port=0 then E else -E)‖+
          ‖biplexMixedStageOutputError p q o x y shift t0 lane 1 index port‖ := by
  dsimp only [biplexMixedStageErrorEnvelope]
  rw [biplexMixedStageTwiddleError_two_forward p q o x y shift t0 lane index hn hw hb hl]

end Casper.FFT
