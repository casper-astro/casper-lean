/- Source-level stage parameter and empty-branch facts. -/
import CasperLean.Blocks.FftStageN
import CasperLean.Blocks.CoeffGenStageLemmas

namespace Casper.Blocks
open Casper.HW

/-- The source empty branch runs before stage-domain and child checks. -/
theorem fftStageN_empty (p : FftStageNP) (h : p.FFTSize=0 ∨ p.nInputs=0) :
    fftStageN p = .ok (Netlist.mk [] [] fftStageNName) := by
  simp [fftStageN,h,pure,Except.pure]

/-- The source rewrites binary point minus one before creating either delay path or butterfly. -/
theorem fftStageN_binPt_default (p : FftStageNP) (h : p.binPtIn= -1) :
    fftStageNBinPt p = (p.inputBitWidth:ℤ)-1 := by
  simp [fftStageNBinPt,h]

theorem fftStageN_binPt_explicit (p : FftStageNP) (h : p.binPtIn≠ -1) :
    fftStageNBinPt p = p.binPtIn := by
  simp [fftStageNBinPt,h]

/-- BRAM requests are forced off when the source delay is below BRAM latency. -/
theorem fftStageN_bram_forced_off (p : FftStageNP) (h : fftStageNDepth p<p.bramLatency) :
    fftStageNUsesBram p=false := by
  simp [fftStageNUsesBram,h]

theorem fftStageN_bram_selected (p : FftStageNP) (h : p.delaysBram=true)
    (hd : p.bramLatency≤fftStageNDepth p) : fftStageNUsesBram p=true := by
  simp [fftStageNUsesBram,h,show ¬fftStageNDepth p<p.bramLatency by omega]

/-- The stage requests the same in-order coefficient vector as the verified table
path, and uses the source's FFTSize minus stage step period. -/
theorem fftStageNButterfly_coeffs (p : FftStageNP) (hs : 2≤p.FFTStage) :
    (fftStageNButterfly p).coeffs = coeffGenStageCoeffs p.FFTStage := by
  simp [fftStageNButterfly,fftStageNCoeffs,coeffGenStageCoeffs,show p.FFTStage≠1 by omega]

theorem fftStageNButterfly_step (p : FftStageNP) :
    (fftStageNButterfly p).stepPeriod = (fftStageNDistance p : ℤ) := rfl

theorem fftStageNButterfly_binPt (p : FftStageNP) :
    (fftStageNButterfly p).binPtIn = fftStageNBinPt p := rfl

/-- Distances below the BRAM latency preserve the original requested datapath
while selecting the distributed child, regardless of the BRAM mask. -/
theorem fftStageN_forced_delay_kind (p : FftStageNP) (h : fftStageNDepth p<p.bramLatency)
    (delaySem ramSem syncSem butterflySem : FftStageSem) :
    (fftStageNNodes p delaySem ramSem syncSem butterflySem).find? (fun x => x.1=FSN.delay0) =
      some (FSN.delay0, Prim.lib "casper_library_bus/bus_delay" (fftStageNDelayMask p)
        (if p.async then 2 else 1) 1 delaySem) := by
  have hb := fftStageN_bram_forced_off p h
  cases ha : p.async <;> simp [fftStageNNodes,hb,ha]

end Casper.Blocks
