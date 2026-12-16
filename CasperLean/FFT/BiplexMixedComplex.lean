/- Exact local complex arithmetic at source-selected mixed-memory clocks. -/
import CasperLean.FFT.BiplexMixedError
import CasperLean.FFT.BiplexComplexScaledResidual

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Actual dynamic-shift sample at this stage's chosen memory frame clock. -/
def biplexMixedStageControl (p : BiplexCoreP) (shift : ℕ → ℕ) (t0 k index : ℕ) : ℕ :=
  let sp := biplexCoreStageParams p (k+1)
  biplexLocalShift sp shift (biplexMixedFrameStart sp (t0+biplexCoreSyncLatency p k)+index)

def biplexMixedStageTwiddled (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index : ℕ) : ℂ :=
  let sp := biplexCoreStageParams p (k+1)
  let b := biplexLocalPairB sp (biplexMixedLocalTrace p q o x y shift t0 k) index
  biplexPackedComplex sp.nInputs (butterflyArithmeticBWidth (fftStageNButterfly sp))
    (fftStageNBinPt sp) (biplexLocalB sp q o index b) lane

def biplexMixedStageOutputError (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index port : ℕ) : ℂ :=
  let sp := biplexCoreStageParams p (k+1)
  let previous := biplexMixedLocalTrace p q o x y shift t0 k
  biplexLocalOutputError sp q o index (biplexMixedStageControl p shift t0 k index)
    (biplexLocalPairA sp previous index) (biplexLocalPairB sp previous index) port lane

def biplexMixedStageScale (p : BiplexCoreP) (shift : ℕ → ℕ) (t0 k index : ℕ) : ℂ :=
  (biplexShiftScale (biplexOutputDown (fftStageNButterfly (biplexCoreStageParams p (k+1)))
    (biplexMixedStageControl p shift t0 k index)):ℂ)

private theorem mixed_decode_input (p : BiplexCoreP) (lane k word : ℕ)
    (hb : 0≤biplexCoreBinPt p) :
    biplexPackedComplex (biplexCoreStageParams p (k+1)).nInputs
      (biplexCoreStageParams p (k+1)).inputBitWidth
      (fftStageNBinPt (biplexCoreStageParams p (k+1))) word lane=
      biplexDecodeComplex p lane k word := by
  rw [biplexCore_stage_binpt p _ hb]
  rfl

/-- The real commutator A mask does not alter any declared complex lane. -/
theorem biplexMixedComplexPairA (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index : ℕ) (hl : lane<p.nInputs)
    (hb : 0≤biplexCoreBinPt p) :
    let sp := biplexCoreStageParams p (k+1)
    let ij := biplexSwap (fftStageNDepth sp) index 0
    biplexPackedComplex sp.nInputs sp.inputBitWidth (fftStageNBinPt sp)
      (biplexLocalPairA sp (biplexMixedLocalTrace p q o x y shift t0 k) index) lane=
      biplexMixedObservedComplex p q o x y shift t0 lane k ij.1 ij.2 := by
  dsimp only
  unfold biplexLocalPairA
  dsimp only
  unfold fsdPackedWidth
  rw [biplexPackedComplex_mask (biplexCoreStageParams p (k+1)).nInputs
    (biplexCoreStageParams p (k+1)).inputBitWidth _ _ lane hl,mixed_decode_input p lane k _ hb]
  have hs : (biplexSwap (fftStageNDepth (biplexCoreStageParams p (k+1))) index 0).2<2 := Nat.mod_lt _ (by omega)
  by_cases h : (biplexSwap (fftStageNDepth (biplexCoreStageParams p (k+1))) index 0).2=0
  · simp only [h,↓reduceIte]
    rfl
  · have h1 : (biplexSwap (fftStageNDepth (biplexCoreStageParams p (k+1))) index 0).2=1 := by omega
    simp only [h1,Nat.one_ne_zero,↓reduceIte]
    rfl

/-- B's asymmetric raw bypass and masked RAM path preserve the same decoded lane. -/
theorem biplexMixedComplexPairB (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index : ℕ) (hl : lane<p.nInputs)
    (hb : 0≤biplexCoreBinPt p) :
    let sp := biplexCoreStageParams p (k+1)
    let ij := biplexSwap (fftStageNDepth sp) index 1
    biplexPackedComplex sp.nInputs sp.inputBitWidth (fftStageNBinPt sp)
      (biplexLocalPairB sp (biplexMixedLocalTrace p q o x y shift t0 k) index) lane=
      biplexMixedObservedComplex p q o x y shift t0 lane k ij.1 ij.2 := by
  dsimp only
  unfold biplexLocalPairB
  dsimp only
  unfold fsdPackedWidth
  have hs : (biplexSwap (fftStageNDepth (biplexCoreStageParams p (k+1))) index 1).2<2 := Nat.mod_lt _ (by omega)
  by_cases h : (biplexSwap (fftStageNDepth (biplexCoreStageParams p (k+1))) index 1).2=0
  · simp only [h,↓reduceIte]
    exact mixed_decode_input p lane k _ hb
  · have h1 : (biplexSwap (fftStageNDepth (biplexCoreStageParams p (k+1))) index 1).2=1 := by omega
    simp only [h1,Nat.one_ne_zero,↓reduceIte]
    rw [biplexPackedComplex_mask (biplexCoreStageParams p (k+1)).nInputs
      (biplexCoreStageParams p (k+1)).inputBitWidth _ _ lane hl]
    exact mixed_decode_input p lane k _ hb

/-- Exact source arithmetic on the mixed-memory predecessor coordinates. -/
theorem biplexMixedObservedComplex_step (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index port : ℕ)
    (hw : 0<(biplexCoreStageParams p (k+1)).inputBitWidth)
    (hb : 0≤biplexCoreBinPt p) (hp : port<2) (hl : lane<p.nInputs) :
    let ij := biplexSwap (2^(p.FFTSize-(k+1))) index 0
    let A := biplexMixedObservedComplex p q o x y shift t0 lane k ij.1 ij.2
    let B := biplexMixedStageTwiddled p q o x y shift t0 lane k index
    biplexMixedObservedComplex p q o x y shift t0 lane (k+1) index port=
      biplexMixedStageScale p shift t0 k index*(if port=0 then A+B else A-B)+
        biplexMixedStageOutputError p q o x y shift t0 lane k index port := by
  dsimp only
  unfold biplexMixedObservedComplex
  rw [biplexDecodeComplex_next p lane k _ hb]
  change biplexLocalComplex _ q o index _ _ _ port lane=_
  rw [biplexLocalComplex_algebra _ q o index _ _ _ port lane (biplexLocalShift_lt _ shift _) hw hp hl]
  dsimp only
  rw [biplexMixedComplexPairA p q o x y shift t0 lane k index hl hb]
  rfl

/-- Difference between the real selected twiddle and a reference root; the
actual stage-two endpoint and generated ROM values remain in this term. -/
def biplexMixedStageTwiddleError (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index : ℕ) (ω : ℂ) : ℂ :=
  let ij := biplexSwap (2^(p.FFTSize-(k+1))) index 1
  biplexMixedStageTwiddled p q o x y shift t0 lane k index-
    biplexStageRoot p ω k index*biplexMixedObservedComplex p q o x y shift t0 lane k ij.1 ij.2

/-- The mixed-memory observed residual separates actual sampled gain mismatch,
twiddle discrepancy and final conversion, without any equality assumption. -/
theorem biplexMixedScaledResidual_source (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index port : ℕ) (ω : ℂ) (gain : ℕ → ℂ)
    (hw : 0<(biplexCoreStageParams p (k+1)).inputBitWidth)
    (hb : 0≤biplexCoreBinPt p) (hp : port<2) (hl : lane<p.nInputs) :
    let M := biplexMixedObservedComplex p q o x y shift t0 lane
    let a := biplexSwap (2^(p.FFTSize-(k+1))) index 0
    let b := biplexSwap (2^(p.FFTSize-(k+1))) index 1
    let A := M k a.1 a.2
    let B := M k b.1 b.2
    let W := biplexStageRoot p ω k index
    let S := biplexMixedStageScale p shift t0 k index
    let E := biplexMixedStageTwiddleError p q o x y shift t0 lane k index ω
    biplexScaledObservedResidual p.FFTSize ω gain M (k+1) index port=
      (S-gain (k+1))*(if port=0 then A+W*B else A-W*B)+
        S*(if port=0 then E else -E)+biplexMixedStageOutputError p q o x y shift t0 lane k index port := by
  dsimp only
  rw [biplexScaledObservedResidual,biplexMixedObservedComplex_step p q o x y shift t0 lane k index port hw hb hp hl]
  simp only [Nat.add_sub_cancel,biplexMixedStageTwiddleError,biplexStageRoot]
  split_ifs <;> ring

/-- A matching reference shift removes the scaling mismatch. The condition
uses the physical memory-selected control clock on dynamic stages. -/
theorem biplexMixedStageScale_eq_reference (p : BiplexCoreP) (dynamic : ℕ → Bool)
    (shift : ℕ → ℕ) (t0 k index : ℕ)
    (h : (biplexCoreStageParams p (k+1)).bitgrowth=false →
      (biplexCoreStageParams p (k+1)).hardcodeShifts=false →
      decide (biplexMixedStageControl p shift t0 k index=1)=dynamic (k+1)) :
    biplexMixedStageScale p shift t0 k index=biplexSourceGain p dynamic (k+1) :=
  (biplexSourceGain_eq_sample p dynamic (k+1) _ h).symm

end Casper.FFT
