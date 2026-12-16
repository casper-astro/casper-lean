/- Exact complex source recurrence in the observed machine trace's formats. -/
import CasperLean.FFT.BiplexComplexLocal

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

def biplexStageControl (p : BiplexCoreP) (shift : ℕ → ℕ) (t0 k index : ℕ) : ℕ :=
  let sp := biplexCoreStageParams p (k+1)
  biplexLocalShift sp shift (fsdFrameStart sp (t0+biplexCoreSyncLatency p k)+index)

def biplexStageTwiddled (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index : ℕ) : ℂ :=
  let sp := biplexCoreStageParams p (k+1)
  let b := biplexLocalPairB sp (biplexLocalTrace p q o x y shift t0 k) index
  biplexPackedComplex sp.nInputs (butterflyArithmeticBWidth (fftStageNButterfly sp))
    (fftStageNBinPt sp) (biplexLocalB sp q o index b) lane

def biplexStageOutputError (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index port : ℕ) : ℂ :=
  let sp := biplexCoreStageParams p (k+1)
  let previous := biplexLocalTrace p q o x y shift t0 k
  biplexLocalOutputError sp q o index (biplexStageControl p shift t0 k index)
    (biplexLocalPairA sp previous index) (biplexLocalPairB sp previous index) port lane

def biplexStageScale (p : BiplexCoreP) (shift : ℕ → ℕ) (t0 k index : ℕ) : ℂ :=
  (biplexShiftScale (biplexOutputDown (fftStageNButterfly (biplexCoreStageParams p (k+1)))
    (biplexStageControl p shift t0 k index)):ℂ)

/-- Actual next-stage width and BP agree with decoding the local physical port. -/
theorem biplexDecodeComplex_next (p : BiplexCoreP) (lane k word : ℕ)
    (hb : 0≤biplexCoreBinPt p) :
    biplexDecodeComplex p lane (k+1) word=
      let sp := biplexCoreStageParams p (k+1)
      biplexPackedComplex sp.nInputs (biplexLocalComponentWidth sp) (fftStageNBinPt sp) word lane := by
  dsimp only
  rw [biplexCore_stage_binpt p _ hb]
  unfold biplexDecodeComplex biplexPackedComplex biplexComponent biplexLocalComponentWidth
  rw [biplexCore_stage_width_succ p (k+1) (by omega)]
  rfl

private theorem decode_input (p : BiplexCoreP) (lane k word : ℕ)
    (hb : 0≤biplexCoreBinPt p) :
    biplexPackedComplex (biplexCoreStageParams p (k+1)).nInputs
      (biplexCoreStageParams p (k+1)).inputBitWidth
      (fftStageNBinPt (biplexCoreStageParams p (k+1))) word lane=
      biplexDecodeComplex p lane k word := by
  rw [biplexCore_stage_binpt p _ hb]
  rfl

/-- The source A mask does not alter the decoded predecessor lane. -/
theorem biplexComplexPairA (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index : ℕ) (hl : lane<p.nInputs)
    (hb : 0≤biplexCoreBinPt p) :
    let sp := biplexCoreStageParams p (k+1)
    let ij := biplexSwap (fftStageNDepth sp) index 0
    biplexPackedComplex sp.nInputs sp.inputBitWidth (fftStageNBinPt sp)
      (biplexLocalPairA sp (biplexLocalTrace p q o x y shift t0 k) index) lane=
      biplexLocalObservedComplex p q o x y shift t0 lane k ij.1 ij.2 := by
  dsimp only
  unfold biplexLocalPairA
  dsimp only
  unfold fsdPackedWidth
  rw [biplexPackedComplex_mask (biplexCoreStageParams p (k+1)).nInputs
    (biplexCoreStageParams p (k+1)).inputBitWidth _ _ lane hl,decode_input p lane k _ hb]
  have hs : (biplexSwap (fftStageNDepth (biplexCoreStageParams p (k+1))) index 0).2<2 := Nat.mod_lt _ (by omega)
  by_cases h : (biplexSwap (fftStageNDepth (biplexCoreStageParams p (k+1))) index 0).2=0
  · simp only [h,↓reduceIte]
    rfl
  · have h1 : (biplexSwap (fftStageNDepth (biplexCoreStageParams p (k+1))) index 0).2=1 := by omega
    simp only [h1,Nat.one_ne_zero,↓reduceIte]
    rfl

/-- The asymmetric B raw bypass/mask also preserves the decoded predecessor. -/
theorem biplexComplexPairB (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index : ℕ) (hl : lane<p.nInputs)
    (hb : 0≤biplexCoreBinPt p) :
    let sp := biplexCoreStageParams p (k+1)
    let ij := biplexSwap (fftStageNDepth sp) index 1
    biplexPackedComplex sp.nInputs sp.inputBitWidth (fftStageNBinPt sp)
      (biplexLocalPairB sp (biplexLocalTrace p q o x y shift t0 k) index) lane=
      biplexLocalObservedComplex p q o x y shift t0 lane k ij.1 ij.2 := by
  dsimp only
  unfold biplexLocalPairB
  dsimp only
  unfold fsdPackedWidth
  have hs : (biplexSwap (fftStageNDepth (biplexCoreStageParams p (k+1))) index 1).2<2 := Nat.mod_lt _ (by omega)
  by_cases h : (biplexSwap (fftStageNDepth (biplexCoreStageParams p (k+1))) index 1).2=0
  · simp only [h,↓reduceIte]
    exact decode_input p lane k _ hb
  · have h1 : (biplexSwap (fftStageNDepth (biplexCoreStageParams p (k+1))) index 1).2=1 := by omega
    simp only [h1,Nat.one_ne_zero,↓reduceIte]
    rw [biplexPackedComplex_mask (biplexCoreStageParams p (k+1)).nInputs
    (biplexCoreStageParams p (k+1)).inputBitWidth _ _ lane hl]
    exact decode_input p lane k _ hb

/-- Exact observed stage: the real coefficient/special twiddle, intentional
source scaling and output-conversion residual, at the original pair indices. -/
theorem biplexLocalObservedComplex_step (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index port : ℕ)
    (hw : 0<(biplexCoreStageParams p (k+1)).inputBitWidth)
    (hb : 0≤biplexCoreBinPt p) (hp : port<2) (hl : lane<p.nInputs) :
    let ij := biplexSwap (2^(p.FFTSize-(k+1))) index 0
    let A := biplexLocalObservedComplex p q o x y shift t0 lane k ij.1 ij.2
    let B := biplexStageTwiddled p q o x y shift t0 lane k index
    biplexLocalObservedComplex p q o x y shift t0 lane (k+1) index port=
      biplexStageScale p shift t0 k index*(if port=0 then A+B else A-B)+
        biplexStageOutputError p q o x y shift t0 lane k index port := by
  dsimp only
  unfold biplexLocalObservedComplex
  rw [biplexDecodeComplex_next p lane k _ hb]
  change biplexLocalComplex _ q o index _ _ _ port lane=_
  rw [biplexLocalComplex_algebra _ q o index _ _ _ port lane (biplexLocalShift_lt _ shift _) hw hp hl]
  dsimp only
  rw [biplexComplexPairA p q o x y shift t0 lane k index hl hb]
  rfl

end Casper.FFT
