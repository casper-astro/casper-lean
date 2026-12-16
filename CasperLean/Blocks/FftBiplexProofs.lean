/- Source dispatcher and parameter facts for fft_biplex. -/
import CasperLean.Blocks.FftBiplex
import CasperLean.Blocks.BiplexCplxUnscramblerProofs

namespace Casper.Blocks
open Casper.HW

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

@[simp] theorem fftBiplex_zero_fft (p : FftBiplexP) (h : p.FFTSize=0) :
    fftBiplex p=.error "FFTSize cannot be zero" := by
  simp [fftBiplex,h]
  rfl

@[simp] theorem fftBiplex_zero_inputs (p : FftBiplexP)
    (hn : p.FFTSize≠0) (h : p.nInputs=0) :
    fftBiplex p=.error "n_inputs cannot be zero" := by
  simp [fftBiplex,hn,h]
  rfl

/-- The generator preserves the source mask-normalized children and cleanup. -/
theorem fftBiplex_generate (p : FftBiplexP)
    (hn : 0<p.FFTSize) (hi : 0<p.nInputs) (hname : fftBiplexDataNamesUnique p=true)
    (core : Netlist BiplexNode) (unscr : Netlist BiplexCplxUnscramblerV)
    (hc : biplexCore (fftBiplexCoreParams p)=.ok core)
    (hu : biplexCplxUnscrambler (fftBiplexUnscramblerParams p)=.ok unscr) :
    fftBiplex p=.ok (fftBiplexRaw p).clean := by
  simp [fftBiplex,hn.ne',hi.ne',hname,hc,hu]
  rfl

/-- Actual source naming collision at valid positive stream and lane counts. -/
theorem fftBiplex_concatenated_name_collision :
    fftBiplexName (.dataIn 1 10)=fftBiplexName (.dataIn 11 0) := by decide

/-- One concrete source mask reaches that collision. This is a model-domain
witness for the transcription and is not a new Simulink validation result. -/
theorem fftBiplex_data_name_collision_witness :
    fftBiplexDataNamesUnique {nStreams:=12,nInputs:=6}=false := by decide

/-- Normalizing a singleton multiplier mask replicates its actual code. -/
theorem fftBiplex_mult_singleton (p : FftBiplexP) (x : ℕ)
    (h : p.multSpec=[x]) : fftBiplexMultSpec p=List.replicate p.FFTSize x := by
  simp [fftBiplexMultSpec,h]

/-- The source special -1 BP is normalized before passing it to the child. -/
theorem fftBiplex_binpt_sentinel (p : FftBiplexP) (h : p.binPtIn= -1) :
    (fftBiplexCoreParams p).binPtIn=(p.inputBitWidth : ℤ)-1 := by
  simp [fftBiplexCoreParams,fftBiplexBinPt,h]

end Casper.Blocks
