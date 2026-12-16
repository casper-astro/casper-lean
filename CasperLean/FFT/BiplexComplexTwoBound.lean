/- Stage-two source residual at the physical decoded-core boundary. -/
import CasperLean.FFT.BiplexComplexTwoRoot

namespace Casper.FFT
open Casper Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The concrete forward-root stage-two discrepancy is exactly its actual
saturating endpoint displacement. -/
theorem biplexStageTwiddleError_two_forward (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane index : ℕ) (hn : 2 ≤ p.FFTSize)
    (hw : 0<(biplexCoreStageParams p 2).inputBitWidth)
    (hb : 0≤biplexCoreBinPt p) (hl : lane<p.nInputs) :
    biplexStageTwiddleError p q o x y shift t0 lane 1 index (biplexForwardRoot p.FFTSize)=
      biplexStageTwoError p q o x y shift t0 lane index := by
  rw [biplexStageTwiddleError_two p q o x y shift t0 lane index _ hn hw hb hl]
  rw [biplexStageRoot_two_forward p index hn]
  simp

/-- Intentional source scaling is retained. When its reference gain agrees
with the actual sampled control, only endpoint and final-converter errors remain. -/
theorem biplexScaledResidual_two_forward (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane index port : ℕ) (gain : ℕ → ℂ)
    (hn : 2 ≤ p.FFTSize) (hw : 0<(biplexCoreStageParams p 2).inputBitWidth)
    (hb : 0≤biplexCoreBinPt p) (hp : port<2) (hl : lane<p.nInputs)
    (hg : gain 2=biplexStageScale p shift t0 1 index) :
    biplexScaledObservedResidual p.FFTSize (biplexForwardRoot p.FFTSize) gain
      (biplexLocalObservedComplex p q o x y shift t0 lane) 2 index port=
      biplexStageScale p shift t0 1 index *
        (if port=0 then biplexStageTwoError p q o x y shift t0 lane index
          else -biplexStageTwoError p q o x y shift t0 lane index)+
      biplexStageOutputError p q o x y shift t0 lane 1 index port := by
  rw [biplexScaledResidual_source p q o x y shift t0 lane 1 index port _ gain hw hb hp hl]
  rw [biplexStageTwiddleError_two_forward p q o x y shift t0 lane index hn hw hb hl,hg]
  simp

/-- Unconditional endpoint bound; final converter overflow/rounding is still
its actual explicit residual, not an assumed no-overflow operation. -/
theorem biplexScaledResidual_two_forward_norm (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane index port : ℕ) (gain : ℕ → ℂ)
    (hn : 2 ≤ p.FFTSize) (hw : 0<(biplexCoreStageParams p 2).inputBitWidth)
    (hb : 0≤biplexCoreBinPt p) (hp : port<2) (hl : lane<p.nInputs)
    (hg : gain 2=biplexStageScale p shift t0 1 index) :
    ‖biplexScaledObservedResidual p.FFTSize (biplexForwardRoot p.FFTSize) gain
      (biplexLocalObservedComplex p q o x y shift t0 lane) 2 index port‖ ≤
      ‖biplexStageScale p shift t0 1 index‖*
        ((2:ℚ)^(-fftStageNBinPt (biplexCoreStageParams p 2)):ℝ)+
      ‖biplexStageOutputError p q o x y shift t0 lane 1 index port‖ := by
  rw [biplexScaledResidual_two_forward p q o x y shift t0 lane index port gain hn hw hb hp hl hg]
  refine le_trans (norm_add_le _ _) ?_
  simp only [norm_mul]
  gcongr
  have h := biplexStageTwoError_bound p q o x y shift t0 lane index hw hl
  split_ifs <;> simpa only [norm_neg] using h

/-- With explicit source converter representability, nearest rounding gives
one further complex LSB bound. The stage-two endpoint needs no range premise. -/
theorem biplexScaledResidual_two_forward_nearest (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane index port : ℕ) (gain : ℕ → ℂ)
    (hn : 2 ≤ p.FFTSize) (hw : 0<(biplexCoreStageParams p 2).inputBitWidth)
    (hb : 0≤biplexCoreBinPt p) (hp : port<2) (hl : lane<p.nInputs)
    (hg : gain 2=biplexStageScale p shift t0 1 index) (hq : q.mode≠.truncate)
    (hr : let sp := biplexCoreStageParams p 2
      let previous := biplexLocalTrace p q o x y shift t0 1
      let a := biplexLocalPairA sp previous index
      let b := biplexLocalPairB sp previous index
      ∀ c<2, BiplexOutputRepresentable (fftStageNButterfly sp) q
        (biplexStageControl p shift t0 1 index)
        (biplexArithmeticInteger (fftStageNButterfly sp) a (biplexLocalB sp q o index b) port (2*lane+c))) :
    ‖biplexScaledObservedResidual p.FFTSize (biplexForwardRoot p.FFTSize) gain
      (biplexLocalObservedComplex p q o x y shift t0 lane) 2 index port‖ ≤
      ‖biplexStageScale p shift t0 1 index‖*
        ((2:ℚ)^(-fftStageNBinPt (biplexCoreStageParams p 2)):ℝ)+
        ((2:ℚ)^(-fftStageNBinPt (biplexCoreStageParams p 2)):ℝ) := by
  refine le_trans (biplexScaledResidual_two_forward_norm p q o x y shift t0 lane index port gain
    hn hw hb hp hl hg) ?_
  gcongr
  exact biplexLocalOutputError_nearest _ q o index _ _ _ port lane hw hq hr

end Casper.FFT
