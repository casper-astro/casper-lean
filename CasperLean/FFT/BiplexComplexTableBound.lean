/- A concrete conditional local error budget for actual stock table stages. -/
import CasperLean.FFT.BiplexComplexScaledResidual
import CasperLean.FFT.BiplexComplexErrorBounds

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Explicit actual table and final converter input range conditions. These
are numerical inequalities on source integers, not a stage-correctness oracle. -/
structure BiplexStageTableRanges (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index port : ℕ) : Prop where
  table : let sp := biplexCoreStageParams p (k+1)
    let tp := butterflyTwiddleParams (fftStageNButterfly sp)
    let b := biplexLocalPairB sp (biplexLocalTrace p q o x y shift t0 k) index
    let coefficient := (biplexTableFrameCoefficient tp sp.FFTStage index).bits
    ∀ c<2, BiplexSignedRange (tp.inputBitWidth+1)
      (requant q.mode (biplexTableInteger tp coefficient b (2*lane+c))
        (tp.binPtIn+tp.coeffBitWidth-1) tp.binPtIn)
  output : let sp := biplexCoreStageParams p (k+1)
    let bf := fftStageNButterfly sp
    let previous := biplexLocalTrace p q o x y shift t0 k
    let a := biplexLocalPairA sp previous index
    let b := biplexLocalPairB sp previous index
    ∀ c<2, BiplexOutputRepresentable bf q (biplexStageControl p shift t0 k index)
      (biplexArithmeticInteger bf a (biplexLocalB sp q o index b) port (2*lane+c))

/-- Source coefficient discrepancy, operand magnitude and explicit converter
ranges suffice for a per-stage bound usable at the physical DFT boundary. -/
theorem biplexScaledResidual_table_nearest (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index port : ℕ) (ω : ℂ) (gain : ℕ → ℂ)
    (d : FftStageNSyncDistTableDomain (biplexCoreStageParams p (k+1)))
    (hb : 0≤biplexCoreBinPt p) (hp : port<2) (hl : lane<p.nInputs) (hq : q.mode≠.truncate)
    (hg : gain (k+1)=biplexStageScale p shift t0 k index)
    (ranges : BiplexStageTableRanges p q o x y shift t0 lane k index port)
    (ρ B : ℝ)
    (hρ : ‖biplexStageStoredCoefficient p k index-biplexStageRoot p ω k index‖≤ρ)
    (hB : let ij := biplexSwap (2^(p.FFTSize-(k+1))) index 1
      ‖biplexLocalObservedComplex p q o x y shift t0 lane k ij.1 ij.2‖≤B) :
    ‖biplexScaledObservedResidual p.FFTSize ω gain
      (biplexLocalObservedComplex p q o x y shift t0 lane) (k+1) index port‖≤
      ‖biplexStageScale p shift t0 k index‖*(ρ*B+((2:ℚ)^(-biplexCoreBinPt p):ℝ))+
        ((2:ℚ)^(-biplexCoreBinPt p):ℝ) := by
  let sp := biplexCoreStageParams p (k+1)
  let tp := butterflyTwiddleParams (fftStageNButterfly sp)
  have hbp : fftStageNBinPt sp=biplexCoreBinPt p := biplexCore_stage_binpt p _ hb
  have ht : ‖biplexStageTableError p q o x y shift t0 lane k index‖≤((2:ℚ)^(-biplexCoreBinPt p):ℝ) := by
    have h := biplexTableErrorComplex_nearest tp q o
      (biplexTableFrameCoefficient tp sp.FFTStage index).bits
      (biplexLocalPairB sp (biplexLocalTrace p q o x y shift t0 k) index) lane hq ranges.table
    change ‖biplexStageTableError p q o x y shift t0 lane k index‖≤((2:ℚ)^(-fftStageNBinPt sp):ℝ) at h
    rwa [hbp] at h
  have ho : ‖biplexStageOutputError p q o x y shift t0 lane k index port‖≤((2:ℚ)^(-biplexCoreBinPt p):ℝ) := by
    have h := biplexLocalOutputError_nearest sp q o index (biplexStageControl p shift t0 k index)
      (biplexLocalPairA sp (biplexLocalTrace p q o x y shift t0 k) index)
      (biplexLocalPairB sp (biplexLocalTrace p q o x y shift t0 k) index)
      port lane d.input_width_pos hq ranges.output
    change ‖biplexStageOutputError p q o x y shift t0 lane k index port‖≤((2:ℚ)^(-fftStageNBinPt sp):ℝ) at h
    rwa [hbp] at h
  have h := biplexScaledResidual_table_norm p q o x y shift t0 lane k index port ω gain d hb hp hl
  dsimp only at h hB
  rw [hg] at h
  simp only [sub_self,norm_zero,zero_mul,zero_add] at h
  refine le_trans h ?_
  have hρ0 := le_trans (norm_nonneg _) hρ
  gcongr

end Casper.FFT
