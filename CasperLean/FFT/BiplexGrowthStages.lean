/- Source-cap-aware numerical closure of growing pass and stage-two butterflies. -/
import CasperLean.FFT.BiplexGrowthExact

namespace Casper.FFT
open Casper Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The actual pass-through source child has no extra B component bit. -/
theorem biplexPass_bwidth (p : BiplexCoreP) :
    butterflyArithmeticBWidth (fftStageNButterfly (biplexCoreStageParams p 1))=
      (biplexCoreStageParams p 1).inputBitWidth := by
  simp [butterflyArithmeticBWidth,ButterflyP.twiddleType,fftStageNButterfly,biplexCoreStageParams,fftStageNCoeffs]

/-- The first actual source converter is representable for every raw input
when maxBits permits the source's requested first growth bit. -/
theorem biplexPassGrowth_representable (p : BiplexCoreP) (q : BusConvertQuant)
    (shift a b port i : ℕ) (hg : p.bitgrowth=true) (hc : p.inputBitWidth+1≤p.maxBits)
    (hw : 0<p.inputBitWidth) (hi : i<2*p.nInputs) :
    BiplexOutputRepresentable (fftStageNButterfly (biplexCoreStageParams p 1)) q shift
      (biplexArithmeticInteger (fftStageNButterfly (biplexCoreStageParams p 1)) a b port i) :=
  biplexGrowth_representable _ q shift a b port i
    (biplexCore_growth_uncapped p 1 (by omega) hg hc) (biplexPass_bwidth p)
    (biplexCore_uncapped_width_pos p 1 (by omega) hw hc) hi

/-- The second actual source converter is representable even after the real
saturating rotation: the child supplies iw-bit fields, not ideal integers. -/
theorem biplexTwoGrowth_representable (p : BiplexCoreP) (q : BusConvertQuant)
    (shift a b port i : ℕ) (hn : 2 ≤ p.FFTSize) (hg : p.bitgrowth=true)
    (hc : p.inputBitWidth+2≤p.maxBits) (hw : 0<p.inputBitWidth) (hi : i<2*p.nInputs) :
    BiplexOutputRepresentable (fftStageNButterfly (biplexCoreStageParams p 2)) q shift
      (biplexArithmeticInteger (fftStageNButterfly (biplexCoreStageParams p 2)) a b port i) :=
  biplexGrowth_representable _ q shift a b port i
    (biplexCore_growth_uncapped p 2 (by omega) hg hc) (biplexStageTwo_bwidth p hn)
    (biplexCore_uncapped_width_pos p 2 (by omega) hw hc) hi

/-- No first-stage final rounding/overflow residual remains under the source cap. -/
theorem biplexStageOutputError_pass_uncapped (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane index port : ℕ) (hg : p.bitgrowth=true)
    (hc : p.inputBitWidth+1≤p.maxBits) (hw : 0<p.inputBitWidth) (hl : lane<p.nInputs) :
    biplexStageOutputError p q o x y shift t0 lane 0 index port=0 :=
  biplexStageOutputError_growth_zero p q o x y shift t0 lane 0 index port
    (biplexCore_growth_uncapped p 1 (by omega) hg hc) (biplexPass_bwidth p)
    (biplexCore_uncapped_width_pos p 1 (by omega) hw hc) hl

/-- Stage-two final conversion is exact; its earlier negation endpoint remains
an independent real source effect. -/
theorem biplexStageOutputError_two_uncapped (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane index port : ℕ) (hn : 2 ≤ p.FFTSize) (hg : p.bitgrowth=true)
    (hc : p.inputBitWidth+2≤p.maxBits) (hw : 0<p.inputBitWidth) (hl : lane<p.nInputs) :
    biplexStageOutputError p q o x y shift t0 lane 1 index port=0 :=
  biplexStageOutputError_growth_zero p q o x y shift t0 lane 1 index port
    (biplexCore_growth_uncapped p 2 (by omega) hg hc) (biplexStageTwo_bwidth p hn)
    (biplexCore_uncapped_width_pos p 2 (by omega) hw hc) hl

/-- Pass-stage observed residual vanishes for the actual source reference gain,
all quantizers/overflow modes and arbitrary raw packed operands. -/
theorem biplexScaledResidual_pass_uncapped (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane index port : ℕ) (ω : ℂ) (dynamic : ℕ → Bool)
    (hg : p.bitgrowth=true) (hc : p.inputBitWidth+1≤p.maxBits) (hw : 0<p.inputBitWidth)
    (hb : 0≤biplexCoreBinPt p) (hp : port<2) (hl : lane<p.nInputs) :
    biplexScaledObservedResidual p.FFTSize ω (biplexSourceGain p dynamic)
      (biplexLocalObservedComplex p q o x y shift t0 lane) 1 index port=0 := by
  have hg1 := biplexCore_growth_uncapped p 1 (by omega) hg hc
  have hgain : biplexSourceGain p dynamic 1=biplexStageScale p shift t0 0 index := by
    rw [biplexSourceGain_growth p dynamic 1 hg1,biplexStageScale_growth p shift t0 0 index hg1]
  rw [biplexScaledResidual_pass p q o x y shift t0 lane index port ω _
    (biplexCore_uncapped_width_pos p 1 (by omega) hw hc) hb hp hl hgain]
  exact biplexStageOutputError_pass_uncapped p q o x y shift t0 lane index port hg hc hw hl

/-- Under actual uncapped growth, the entire stage-two residual is precisely
plus/minus the true saturating-negation endpoint displacement. -/
theorem biplexScaledResidual_two_uncapped (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane index port : ℕ) (dynamic : ℕ → Bool)
    (hn : 2 ≤ p.FFTSize) (hg : p.bitgrowth=true) (hc : p.inputBitWidth+2≤p.maxBits)
    (hw : 0<p.inputBitWidth) (hb : 0≤biplexCoreBinPt p) (hp : port<2) (hl : lane<p.nInputs) :
    biplexScaledObservedResidual p.FFTSize (biplexForwardRoot p.FFTSize) (biplexSourceGain p dynamic)
      (biplexLocalObservedComplex p q o x y shift t0 lane) 2 index port=
      if port=0 then biplexStageTwoError p q o x y shift t0 lane index
      else -biplexStageTwoError p q o x y shift t0 lane index := by
  have hg2 := biplexCore_growth_uncapped p 2 (by omega) hg hc
  have hgain : biplexSourceGain p dynamic 2=biplexStageScale p shift t0 1 index := by
    rw [biplexSourceGain_growth p dynamic 2 hg2,biplexStageScale_growth p shift t0 1 index hg2]
  rw [biplexScaledResidual_two_forward p q o x y shift t0 lane index port _ hn
    (biplexCore_uncapped_width_pos p 2 (by omega) hw hc) hb hp hl hgain,
    biplexStageScale_growth p shift t0 1 index hg2,
    biplexStageOutputError_two_uncapped p q o x y shift t0 lane index port hn hg hc hw hl]
  simp

/-- One source LSB bounds stage two without any assumed representability,
coefficient equality or sampled-shift agreement. -/
theorem biplexScaledResidual_two_uncapped_norm (p : BiplexCoreP) (q : BusConvertQuant) (o : Ovf)
    (x y shift : ℕ → ℕ) (t0 lane index port : ℕ) (dynamic : ℕ → Bool)
    (hn : 2 ≤ p.FFTSize) (hg : p.bitgrowth=true) (hc : p.inputBitWidth+2≤p.maxBits)
    (hw : 0<p.inputBitWidth) (hb : 0≤biplexCoreBinPt p) (hp : port<2) (hl : lane<p.nInputs) :
    ‖biplexScaledObservedResidual p.FFTSize (biplexForwardRoot p.FFTSize) (biplexSourceGain p dynamic)
      (biplexLocalObservedComplex p q o x y shift t0 lane) 2 index port‖ ≤
      ((2:ℚ)^(-biplexCoreBinPt p):ℝ) := by
  rw [biplexScaledResidual_two_uncapped p q o x y shift t0 lane index port dynamic hn hg hc hw hb hp hl]
  have h := biplexStageTwoError_bound p q o x y shift t0 lane index
    (biplexCore_uncapped_width_pos p 2 (by omega) hw hc) hl
  rw [biplexCore_stage_binpt p 2 hb] at h
  split_ifs <;> simpa only [norm_neg] using h

end Casper.FFT
