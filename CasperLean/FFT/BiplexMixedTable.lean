/- Generated table-coefficient error decomposition for both memory branches. -/
import CasperLean.FFT.BiplexMixedBudget

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Either source memory branch binds the same real table-butterfly domain
when the selected stage is at least three. -/
theorem biplexMixedTable_butterfly_domain (p : FftStageNP) (d : FftStageNSyncDomain p)
    (hstage : 3≤p.FFTStage) : ButterflyGeneralTableDomain (fftStageNButterfly p) p.FFTStage := by
  cases d with
  | distPass h => have := h.stage_one; omega
  | distTwo h => have := h.stage_two; omega
  | distTable h => exact fsdTable_butterfly_domain p h
  | bramPass _ h => have := h.stage_one; omega
  | bramTwo _ h => have := h.stage_two; omega
  | bramTable word h => exact fsbTable_butterfly_domain p word h

/-- Source table-converter residual on the actual mixed-memory paired B. -/
def biplexMixedStageTableError (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index : ℕ) : ℂ :=
  let sp := biplexCoreStageParams p (k+1)
  let tp := butterflyTwiddleParams (fftStageNButterfly sp)
  let b := biplexLocalPairB sp (biplexMixedLocalTrace p q o x y shift t0 k) index
  biplexTableErrorComplex tp q o (biplexTableFrameCoefficient tp sp.FFTStage index).bits b lane

/-- Actual mixed-memory table multiplication uses the generated stored
coefficient and the decoded predecessor plus its real converter residual. -/
theorem biplexMixedStageTwiddled_table (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index : ℕ)
    (d : FftStageNSyncDomain (biplexCoreStageParams p (k+1))) (hstage : 3≤k+1)
    (hb : 0≤biplexCoreBinPt p) (hl : lane<p.nInputs) :
    let ij := biplexSwap (2^(p.FFTSize-(k+1))) index 1
    biplexMixedStageTwiddled p q o x y shift t0 lane k index=
      biplexStageStoredCoefficient p k index*
        biplexMixedObservedComplex p q o x y shift t0 lane k ij.1 ij.2+
      biplexMixedStageTableError p q o x y shift t0 lane k index := by
  let sp := biplexCoreStageParams p (k+1)
  let tp := butterflyTwiddleParams (fftStageNButterfly sp)
  have hdom := biplexMixedTable_butterfly_domain sp d hstage
  have htype := butterflyGeneralTable_type (fftStageNButterfly sp) sp.FFTStage hdom
  have hwidth : butterflyArithmeticBWidth (fftStageNButterfly sp)=sp.inputBitWidth+1 := by
    rw [butterflyArithmeticBWidth,htype]
    rfl
  have h1 : sp.FFTStage≠1 := by change k+1≠1; omega
  have h2 : sp.FFTStage≠2 := by change k+1≠2; omega
  dsimp only
  unfold biplexMixedStageTwiddled
  change biplexPackedComplex sp.nInputs (butterflyArithmeticBWidth (fftStageNButterfly sp))
    (fftStageNBinPt sp) (biplexLocalB sp q o index _) lane=_
  rw [hwidth]
  simp only [biplexLocalB,h1,h2,↓reduceIte]
  have h := biplexTableNow_complex tp q o (biplexTableFrameCoefficient tp sp.FFTStage index).bits
    (biplexLocalPairB sp (biplexMixedLocalTrace p q o x y shift t0 k) index) lane
    (biplexTableFrameCoefficient_fit tp sp.FFTStage index) hdom.table.input_width_pos
    (by rw [hdom.table.coeff_width]; omega) hl
  change biplexPackedComplex sp.nInputs (sp.inputBitWidth+1) (fftStageNBinPt sp) _ lane=_ at h
  rw [h]
  change biplexStageStoredCoefficient p k index*
    biplexPackedComplex sp.nInputs sp.inputBitWidth (fftStageNBinPt sp)
      (biplexLocalPairB sp (biplexMixedLocalTrace p q o x y shift t0 k) index) lane+_=_
  rw [biplexMixedComplexPairB p q o x y shift t0 lane k index hl hb]
  rfl

/-- The table twiddle error splits into the exact generated stored-coefficient
versus ideal-root discrepancy and the real source converter residual. -/
theorem biplexMixedStageTwiddleError_table (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index : ℕ) (ω : ℂ)
    (d : FftStageNSyncDomain (biplexCoreStageParams p (k+1))) (hstage : 3≤k+1)
    (hb : 0≤biplexCoreBinPt p) (hl : lane<p.nInputs) :
    let ij := biplexSwap (2^(p.FFTSize-(k+1))) index 1
    biplexMixedStageTwiddleError p q o x y shift t0 lane k index ω=
      (biplexStageStoredCoefficient p k index-biplexStageRoot p ω k index)*
        biplexMixedObservedComplex p q o x y shift t0 lane k ij.1 ij.2+
      biplexMixedStageTableError p q o x y shift t0 lane k index := by
  dsimp only
  rw [biplexMixedStageTwiddleError,
    biplexMixedStageTwiddled_table p q o x y shift t0 lane k index d hstage hb hl]
  ring

/-- The actual mixed-memory local envelope exposes that same ROM/conversion
split without assuming any coefficient error bound or absence of overflow. -/
theorem biplexMixedStageErrorEnvelope_table (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index port : ℕ) (ω : ℂ) (gain : ℕ → ℂ)
    (d : FftStageNSyncDomain (biplexCoreStageParams p (k+1))) (hstage : 3≤k+1)
    (hb : 0≤biplexCoreBinPt p) (hl : lane<p.nInputs) :
    let M := biplexMixedObservedComplex p q o x y shift t0 lane
    let a := biplexSwap (2^(p.FFTSize-(k+1))) index 0
    let b := biplexSwap (2^(p.FFTSize-(k+1))) index 1
    let A := M k a.1 a.2
    let B := M k b.1 b.2
    let W := biplexStageRoot p ω k index
    let C := biplexStageStoredCoefficient p k index
    let S := biplexMixedStageScale p shift t0 k index
    let E := (C-W)*B+biplexMixedStageTableError p q o x y shift t0 lane k index
    biplexMixedStageErrorEnvelope p q o x y shift t0 lane k index port ω gain=
      ‖(S-gain (k+1))*(if port=0 then A+W*B else A-W*B)‖+
        ‖S*(if port=0 then E else -E)‖+
          ‖biplexMixedStageOutputError p q o x y shift t0 lane k index port‖ := by
  dsimp only [biplexMixedStageErrorEnvelope]
  rw [biplexMixedStageTwiddleError_table p q o x y shift t0 lane k index ω d hstage hb hl]

end Casper.FFT
