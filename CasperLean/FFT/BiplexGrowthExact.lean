/- Final converter exactness from the source's emitted full-precision format.
The equal-width condition deliberately excludes general-table B's extra bit. -/
import CasperLean.FFT.BiplexComplexTwoBound
import CasperLean.FFT.BiplexComplexPass

namespace Casper.FFT
open Casper Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- With growth enabled and equal input component widths, the actual output
converter is representable for arbitrary raw packed words. -/
theorem biplexGrowth_representable (p : ButterflyP) (q : BusConvertQuant)
    (shift a b port i : ℕ) (hg : p.bitgrowth=true)
    (he : butterflyArithmeticBWidth p=p.inputBitWidth)
    (hw : 0<p.inputBitWidth) (hi : i<2*p.nInputs) :
    BiplexOutputRepresentable p q shift (biplexArithmeticInteger p a b port i) := by
  have h := biplexArithmeticInteger_range p a b port i hw hi
  rw [he] at h
  simpa [BiplexOutputRepresentable,biplexOutputWidth,biplexOutputInput,biplexOutputInputBp,
    hg,requant_same] using h

/-- Unchanged binary point and the emitted full sum width remove both
rounding and overflow, for every actual quantizer and overflow mode. -/
theorem biplexGrowth_residual_zero (p : ButterflyP) (q : BusConvertQuant) (o : Ovf)
    (shift a b port i : ℕ) (hg : p.bitgrowth=true)
    (he : butterflyArithmeticBWidth p=p.inputBitWidth)
    (hw : 0<p.inputBitWidth) (hi : i<2*p.nInputs) :
    biplexOutputResidual p q o shift (biplexArithmeticInteger p a b port i)=0 := by
  apply biplexOutputResidual_zero p q o shift _ hw
    (biplexGrowth_representable p q shift a b port i hg he hw hi)
  simp [biplexQuantDen,biplexOutputInputBp,hg]

/-- Both actual components' final residuals vanish without input fit or
numerical hypotheses. An earlier stage-two saturating negation is untouched. -/
theorem biplexLocalOutputError_growth_zero (p : FftStageNP) (q : BusConvertQuant) (o : Ovf)
    (index shift a b port lane : ℕ) (hg : p.bitgrowth=true)
    (he : butterflyArithmeticBWidth (fftStageNButterfly p)=p.inputBitWidth)
    (hw : 0<p.inputBitWidth) (hl : lane<p.nInputs) :
    biplexLocalOutputError p q o index shift a b port lane=0 := by
  have h (c : ℕ) (hc : c<2) := biplexGrowth_residual_zero (fftStageNButterfly p) q o shift a
    (biplexLocalB p q o index b) port (2*lane+c) hg he hw (by change 2*lane+c<2*p.nInputs; omega)
  have h0 := h 0 (by omega)
  simp only [Nat.add_zero] at h0
  unfold biplexLocalOutputError
  dsimp only
  rw [h0,h 1 (by omega)]
  apply Complex.ext <;> simp [biplexRatComplex]

/-- The source cap condition is exact: growth stops once the next requested
width would exceed maxBits. It is not replaced by unbounded ideal growth. -/
theorem biplexCore_growth_iff (p : BiplexCoreP) (stage : ℕ) (hs : 1 ≤ stage)
    (hg : p.bitgrowth=true) :
    biplexCoreStageGrowth p stage=true ↔ p.inputBitWidth+stage≤p.maxBits := by
  simp only [biplexCoreStageGrowth,biplexCoreStageWidth,hg,↓reduceIte,Bool.true_and,decide_eq_true_eq]
  omega

/-- A source cap large enough for the next bit enables the emitted stage. -/
theorem biplexCore_growth_uncapped (p : BiplexCoreP) (stage : ℕ) (hs : 1 ≤ stage)
    (hg : p.bitgrowth=true) (hc : p.inputBitWidth+stage≤p.maxBits) :
    (biplexCoreStageParams p stage).bitgrowth=true :=
  (biplexCore_growth_iff p stage hs hg).mpr hc

/-- No control sample can change the scale of an actually growing source stage. -/
theorem biplexStageScale_growth (p : BiplexCoreP) (shift : ℕ → ℕ) (t0 k index : ℕ)
    (hg : (biplexCoreStageParams p (k+1)).bitgrowth=true) :
    biplexStageScale p shift t0 k index=1 := by
  simp [biplexStageScale,biplexOutputDown,biplexShiftScale,fftStageNButterfly,hg]

/-- The stage reference gain also follows the actual growth decision. -/
theorem biplexSourceGain_growth (p : BiplexCoreP) (dynamic : ℕ → Bool) (stage : ℕ)
    (hg : (biplexCoreStageParams p stage).bitgrowth=true) :
    biplexSourceGain p dynamic stage=1 := by
  simp [biplexSourceGain,biplexSourceDown,hg]

/-- Actual temporal output converter residual, with source format conditions
rather than assumed numerical representability. -/
theorem biplexStageOutputError_growth_zero (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index port : ℕ)
    (hg : (biplexCoreStageParams p (k+1)).bitgrowth=true)
    (he : butterflyArithmeticBWidth (fftStageNButterfly (biplexCoreStageParams p (k+1)))=
      (biplexCoreStageParams p (k+1)).inputBitWidth)
    (hw : 0<(biplexCoreStageParams p (k+1)).inputBitWidth) (hl : lane<p.nInputs) :
    biplexStageOutputError p q o x y shift t0 lane k index port=0 :=
  biplexLocalOutputError_growth_zero _ q o index _ _ _ port lane hg he hw hl

/-- Positive actual stage width follows from the requested input width and the
same cap that enables the next growth bit. -/
theorem biplexCore_uncapped_width_pos (p : BiplexCoreP) (stage : ℕ) (hs : 1 ≤ stage)
    (hw : 0<p.inputBitWidth) (hc : p.inputBitWidth+stage≤p.maxBits) :
    0<(biplexCoreStageParams p stage).inputBitWidth := by
  exact biplexCore_stage_width_pos p stage hs hw (by intro _; omega)

end Casper.FFT
