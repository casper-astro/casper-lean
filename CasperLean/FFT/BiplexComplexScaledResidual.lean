/- Actual local errors relative to any stage-constant reference gain. -/
import CasperLean.FFT.BiplexComplexTable
import CasperLean.FFT.BiplexSourceGain

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Intentional gain is kept in the reference; only the sampled gain mismatch,
real twiddle discrepancy and final conversion remain in the residual. -/
theorem biplexScaledResidual_source (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index port : ℕ) (ω : ℂ) (gain : ℕ → ℂ)
    (hw : 0<(biplexCoreStageParams p (k+1)).inputBitWidth)
    (hb : 0≤biplexCoreBinPt p) (hp : port<2) (hl : lane<p.nInputs) :
    let M := biplexLocalObservedComplex p q o x y shift t0 lane
    let a := biplexSwap (2^(p.FFTSize-(k+1))) index 0
    let b := biplexSwap (2^(p.FFTSize-(k+1))) index 1
    let A := M k a.1 a.2
    let B := M k b.1 b.2
    let W := biplexStageRoot p ω k index
    let S := biplexStageScale p shift t0 k index
    let E := biplexStageTwiddleError p q o x y shift t0 lane k index ω
    biplexScaledObservedResidual p.FFTSize ω gain M (k+1) index port=
      (S-gain (k+1))*(if port=0 then A+W*B else A-W*B)+
        S*(if port=0 then E else -E)+biplexStageOutputError p q o x y shift t0 lane k index port := by
  dsimp only
  rw [biplexScaledObservedResidual,biplexLocalObservedComplex_step p q o x y shift t0 lane k index port hw hb hp hl]
  simp only [Nat.add_sub_cancel,biplexStageTwiddleError,biplexStageRoot]
  split_ifs <;> ring

/-- For a generated table stage, the numerical terms are exactly stored-ROM
root discrepancy times B, table conversion and final output conversion. -/
theorem biplexScaledResidual_table (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index port : ℕ) (ω : ℂ) (gain : ℕ → ℂ)
    (d : FftStageNSyncDistTableDomain (biplexCoreStageParams p (k+1)))
    (hb : 0≤biplexCoreBinPt p) (hp : port<2) (hl : lane<p.nInputs) :
    let M := biplexLocalObservedComplex p q o x y shift t0 lane
    let a := biplexSwap (2^(p.FFTSize-(k+1))) index 0
    let b := biplexSwap (2^(p.FFTSize-(k+1))) index 1
    let A := M k a.1 a.2
    let B := M k b.1 b.2
    let W := biplexStageRoot p ω k index
    let C := biplexStageStoredCoefficient p k index
    let S := biplexStageScale p shift t0 k index
    let E := (C-W)*B+biplexStageTableError p q o x y shift t0 lane k index
    biplexScaledObservedResidual p.FFTSize ω gain M (k+1) index port=
      (S-gain (k+1))*(if port=0 then A+W*B else A-W*B)+
        S*(if port=0 then E else -E)+biplexStageOutputError p q o x y shift t0 lane k index port := by
  dsimp only
  rw [biplexScaledResidual_source p q o x y shift t0 lane k index port ω gain d.input_width_pos hb hp hl]
  rw [biplexStageTwiddleError_table p q o x y shift t0 lane k index ω d hb hl]

private theorem sum_diff_norm (a b : ℂ) (port : ℕ) :
    ‖if port=0 then a+b else a-b‖≤‖a‖+‖b‖ := by
  split_ifs
  · exact norm_add_le _ _
  · exact norm_sub_le _ _

/-- Per-stage usable bound, directly on the physical core's observed residual.
The ROM term concerns the real generated coefficient word; converter terms
are explicit source residuals, not hypothesized stage-to-ideal equalities. -/
theorem biplexScaledResidual_table_norm (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index port : ℕ) (ω : ℂ) (gain : ℕ → ℂ)
    (d : FftStageNSyncDistTableDomain (biplexCoreStageParams p (k+1)))
    (hb : 0≤biplexCoreBinPt p) (hp : port<2) (hl : lane<p.nInputs) :
    let M := biplexLocalObservedComplex p q o x y shift t0 lane
    let a := biplexSwap (2^(p.FFTSize-(k+1))) index 0
    let b := biplexSwap (2^(p.FFTSize-(k+1))) index 1
    let W := biplexStageRoot p ω k index
    let C := biplexStageStoredCoefficient p k index
    let S := biplexStageScale p shift t0 k index
    ‖biplexScaledObservedResidual p.FFTSize ω gain M (k+1) index port‖≤
      ‖S-gain (k+1)‖*(‖M k a.1 a.2‖+‖W‖*‖M k b.1 b.2‖)+
        ‖S‖*(‖C-W‖*‖M k b.1 b.2‖+‖biplexStageTableError p q o x y shift t0 lane k index‖)+
        ‖biplexStageOutputError p q o x y shift t0 lane k index port‖ := by
  dsimp only
  rw [biplexScaledResidual_table p q o x y shift t0 lane k index port ω gain d hb hp hl]
  refine le_trans (norm_add_le _ _) ?_
  gcongr
  refine le_trans (norm_add_le _ _) ?_
  simp only [norm_mul]
  gcongr
  · simpa only [norm_mul] using sum_diff_norm
      (biplexLocalObservedComplex p q o x y shift t0 lane k
        (biplexSwap (2^(p.FFTSize-(k+1))) index 0).1 (biplexSwap (2^(p.FFTSize-(k+1))) index 0).2)
      (biplexStageRoot p ω k index*biplexLocalObservedComplex p q o x y shift t0 lane k
        (biplexSwap (2^(p.FFTSize-(k+1))) index 1).1 (biplexSwap (2^(p.FFTSize-(k+1))) index 1).2) port
  · have h := norm_add_le
      ((biplexStageStoredCoefficient p k index-biplexStageRoot p ω k index)*
        biplexLocalObservedComplex p q o x y shift t0 lane k
          (biplexSwap (2^(p.FFTSize-(k+1))) index 1).1 (biplexSwap (2^(p.FFTSize-(k+1))) index 1).2)
      (biplexStageTableError p q o x y shift t0 lane k index)
    split_ifs <;> simpa only [norm_neg,norm_mul] using h

/-- A matched source/reference shift eliminates the scaling mismatch. Only
the physical dynamic sample needs checking; growth/static modes match directly. -/
theorem biplexStageScale_eq_reference (p : BiplexCoreP) (dynamic : ℕ → Bool)
    (shift : ℕ → ℕ) (t0 k index : ℕ)
    (h : (biplexCoreStageParams p (k+1)).bitgrowth=false →
      (biplexCoreStageParams p (k+1)).hardcodeShifts=false →
      decide (biplexStageControl p shift t0 k index=1)=dynamic (k+1)) :
    biplexStageScale p shift t0 k index=biplexSourceGain p dynamic (k+1) :=
  (biplexSourceGain_eq_sample p dynamic (k+1) _ h).symm

end Casper.FFT
