/- Source-stage residual relative to an ideal coefficient, without replacing execution. -/
import CasperLean.FFT.BiplexComplexTrace

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The reference root power uses exactly the source temporal exponent. -/
def biplexStageRoot (p : BiplexCoreP) (ω : ℂ) (k index : ℕ) : ℂ :=
  let D := 2^(p.FFTSize-(k+1))
  ω^(D*reverseBits k (index/D%2^k))

/-- Actual special/table twiddle discrepancy from the chosen reference root.
No claim about ROM numbers, conversion, or saturation is assumed by this definition. -/
def biplexStageTwiddleError (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index : ℕ) (ω : ℂ) : ℂ :=
  let ij := biplexSwap (2^(p.FFTSize-(k+1))) index 1
  biplexStageTwiddled p q o x y shift t0 lane k index-
    biplexStageRoot p ω k index*biplexLocalObservedComplex p q o x y shift t0 lane k ij.1 ij.2

/-- The actual observed residual separates intentional scaling, actual twiddle
discrepancy and final conversion. It applies to pass, stage-two and table paths. -/
theorem biplexObservedResidual_source (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index port : ℕ) (ω : ℂ)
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
    biplexObservedResidual p.FFTSize ω M (k+1) index port=
      (S-1)*(if port=0 then A+W*B else A-W*B)+
        S*(if port=0 then E else -E)+biplexStageOutputError p q o x y shift t0 lane k index port := by
  dsimp only
  rw [biplexObservedResidual,biplexLocalObservedComplex_step p q o x y shift t0 lane k index port hw hb hp hl]
  simp only [Nat.add_sub_cancel,biplexStageTwiddleError,biplexStageRoot]
  split_ifs <;> ring

private theorem signed_add_norm (a b : ℂ) (port : ℕ) :
    ‖if port=0 then a+b else a-b‖≤‖a‖+‖b‖ := by
  split_ifs
  · exact norm_add_le _ _
  · exact norm_sub_le _ _

/-- A useful per-stage bound with scaling kept separate, valid even when a
source converter overflows. Smaller converter bounds require explicit range. -/
theorem biplexObservedResidual_source_norm (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index port : ℕ) (ω : ℂ)
    (hw : 0<(biplexCoreStageParams p (k+1)).inputBitWidth)
    (hb : 0≤biplexCoreBinPt p) (hp : port<2) (hl : lane<p.nInputs) :
    let M := biplexLocalObservedComplex p q o x y shift t0 lane
    let a := biplexSwap (2^(p.FFTSize-(k+1))) index 0
    let b := biplexSwap (2^(p.FFTSize-(k+1))) index 1
    let W := biplexStageRoot p ω k index
    let S := biplexStageScale p shift t0 k index
    ‖biplexObservedResidual p.FFTSize ω M (k+1) index port‖≤
      ‖S-1‖*(‖M k a.1 a.2‖+‖W‖*‖M k b.1 b.2‖)+
        ‖S‖*‖biplexStageTwiddleError p q o x y shift t0 lane k index ω‖+
        ‖biplexStageOutputError p q o x y shift t0 lane k index port‖ := by
  dsimp only
  rw [biplexObservedResidual_source p q o x y shift t0 lane k index port ω hw hb hp hl]
  refine le_trans (norm_add_le _ _) ?_
  gcongr
  refine le_trans (norm_add_le _ _) ?_
  simp only [norm_mul]
  gcongr
  · simpa only [norm_mul] using signed_add_norm
      (biplexLocalObservedComplex p q o x y shift t0 lane k
        (biplexSwap (2^(p.FFTSize-(k+1))) index 0).1 (biplexSwap (2^(p.FFTSize-(k+1))) index 0).2)
      (biplexStageRoot p ω k index*biplexLocalObservedComplex p q o x y shift t0 lane k
        (biplexSwap (2^(p.FFTSize-(k+1))) index 1).1 (biplexSwap (2^(p.FFTSize-(k+1))) index 1).2) port
  · split_ifs <;> simp

end Casper.FFT
