/- Full-precision pass/stage-two growth for both source memory choices. -/
import CasperLean.FFT.BiplexMixedSpecial
import CasperLean.FFT.BiplexGrowthStages

namespace Casper.FFT
open Casper Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- When the source emits a growth bit, its selected-clock scale is one. -/
theorem biplexMixedStageScale_growth (p : BiplexCoreP) (shift : ℕ → ℕ) (t0 k index : ℕ)
    (hg : (biplexCoreStageParams p (k+1)).bitgrowth=true) :
    biplexMixedStageScale p shift t0 k index=1 := by
  simp [biplexMixedStageScale,biplexOutputDown,biplexShiftScale,fftStageNButterfly,hg]

/-- The source growing converter is exact for equal-width operands regardless
of the selected memory branch and dynamic control clock. -/
theorem biplexMixedStageOutputError_growth_zero (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane k index port : ℕ)
    (hg : (biplexCoreStageParams p (k+1)).bitgrowth=true)
    (he : butterflyArithmeticBWidth (fftStageNButterfly (biplexCoreStageParams p (k+1)))=
      (biplexCoreStageParams p (k+1)).inputBitWidth)
    (hw : 0<(biplexCoreStageParams p (k+1)).inputBitWidth) (hl : lane<p.nInputs) :
    biplexMixedStageOutputError p q o x y shift t0 lane k index port=0 :=
  biplexLocalOutputError_growth_zero _ q o index _ _ _ port lane hg he hw hl

/-- Under the actual source cap, mixed stage one has no arithmetic residual. -/
theorem biplexMixedScaledResidual_pass_uncapped (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane index port : ℕ) (ω : ℂ) (dynamic : ℕ → Bool)
    (hg : p.bitgrowth=true) (hc : p.inputBitWidth+1≤p.maxBits) (hw : 0<p.inputBitWidth)
    (hb : 0≤biplexCoreBinPt p) (hp : port<2) (hl : lane<p.nInputs) :
    biplexScaledObservedResidual p.FFTSize ω (biplexSourceGain p dynamic)
      (biplexMixedObservedComplex p q o x y shift t0 lane) 1 index port=0 := by
  have hg1 := biplexCore_growth_uncapped p 1 (by omega) hg hc
  have hw1 := biplexCore_uncapped_width_pos p 1 (by omega) hw hc
  have hgain : biplexSourceGain p dynamic 1=biplexMixedStageScale p shift t0 0 index := by
    rw [biplexSourceGain_growth p dynamic 1 hg1,biplexMixedStageScale_growth p shift t0 0 index hg1]
  rw [biplexMixedScaledResidual_source p q o x y shift t0 lane 0 index port ω _ hw1 hb hp hl,
    biplexMixedStageTwiddleError_pass p q o x y shift t0 lane index ω hb hl,hgain,
    biplexMixedStageOutputError_growth_zero p q o x y shift t0 lane 0 index port hg1
      (biplexPass_bwidth p) hw1 hl]
  simp

/-- With the source's second growth bit available, the mixed stage-two
residual is exactly its real saturating-negation endpoint displacement. -/
theorem biplexMixedScaledResidual_two_uncapped (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane index port : ℕ) (dynamic : ℕ → Bool)
    (hn : 2 ≤ p.FFTSize) (hg : p.bitgrowth=true) (hc : p.inputBitWidth+2≤p.maxBits)
    (hw : 0<p.inputBitWidth) (hb : 0≤biplexCoreBinPt p) (hp : port<2) (hl : lane<p.nInputs) :
    biplexScaledObservedResidual p.FFTSize (biplexForwardRoot p.FFTSize) (biplexSourceGain p dynamic)
      (biplexMixedObservedComplex p q o x y shift t0 lane) 2 index port=
      if port=0 then biplexMixedStageTwoError p q o x y shift t0 lane index
      else -biplexMixedStageTwoError p q o x y shift t0 lane index := by
  have hg2 := biplexCore_growth_uncapped p 2 (by omega) hg hc
  have hw2 := biplexCore_uncapped_width_pos p 2 (by omega) hw hc
  have hgain : biplexSourceGain p dynamic 2=biplexMixedStageScale p shift t0 1 index := by
    rw [biplexSourceGain_growth p dynamic 2 hg2,biplexMixedStageScale_growth p shift t0 1 index hg2]
  rw [biplexMixedScaledResidual_source p q o x y shift t0 lane 1 index port _ _ hw2 hb hp hl,
    biplexMixedStageTwiddleError_two_forward p q o x y shift t0 lane index hn hw2 hb hl,hgain,
    biplexMixedStageScale_growth p shift t0 1 index hg2,
    biplexMixedStageOutputError_growth_zero p q o x y shift t0 lane 1 index port hg2
      (biplexStageTwo_bwidth p hn) hw2 hl]
  simp

/-- The mixed stage-two residual is bounded by one retained-source LSB,
without any extra overflow, reference-shift or input-fit assumptions. -/
theorem biplexMixedScaledResidual_two_uncapped_norm (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane index port : ℕ) (dynamic : ℕ → Bool)
    (hn : 2 ≤ p.FFTSize) (hg : p.bitgrowth=true) (hc : p.inputBitWidth+2≤p.maxBits)
    (hw : 0<p.inputBitWidth) (hb : 0≤biplexCoreBinPt p) (hp : port<2) (hl : lane<p.nInputs) :
    ‖biplexScaledObservedResidual p.FFTSize (biplexForwardRoot p.FFTSize) (biplexSourceGain p dynamic)
      (biplexMixedObservedComplex p q o x y shift t0 lane) 2 index port‖ ≤
      ((2:ℚ)^(-biplexCoreBinPt p):ℝ) := by
  rw [biplexMixedScaledResidual_two_uncapped p q o x y shift t0 lane index port dynamic hn hg hc hw hb hp hl]
  have h := biplexMixedStageTwoError_bound p q o x y shift t0 lane index
    (biplexCore_uncapped_width_pos p 2 (by omega) hw hc) hl
  rw [biplexCore_stage_binpt p 2 hb] at h
  split_ifs <;> simpa only [norm_neg] using h

end Casper.FFT
