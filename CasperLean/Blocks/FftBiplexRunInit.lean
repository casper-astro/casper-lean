/- Discharge wrapper child initialization against the proved source generators. -/
import CasperLean.Blocks.FftBiplexRunOutput
import CasperLean.Blocks.BiplexCplxUnscramblerInit
import CasperLean.Blocks.BiplexCoreSyncDomain

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Positive FFT size proves that the actual unscrambler initializer succeeds;
only the independently generated core remains to be supplied. -/
theorem fftBiplexRunDomain_of_core (p : FftBiplexP)
    (hn : 0<p.FFTSize) (hi : 0<p.nInputs) (hs : 0<p.nStreams)
    (hname : fftBiplexDataNamesUnique p=true)
    (hc : ∃ core, biplexCore (fftBiplexCoreParams p)=.ok core) :
    FftBiplexRunDomain p := by
  refine ⟨hn,hi,hs,hname,hc,?_⟩
  refine ⟨biplexCplxUnscramblerRaw (fftBiplexUnscramblerParams p),?_⟩
  apply biplexCplxUnscrambler_generate_nonzero
  simpa [fftBiplexUnscramblerParams] using hn

/-- On the established synchronous core domain both original parent children
succeed; no child-semantic equation is assumed. -/
theorem fftBiplexRunDomain_sync (p : FftBiplexP)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (hname : fftBiplexDataNamesUnique p=true) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q)
    (ho : p.overflow=twiddleGeneralOverflowString o) : FftBiplexRunDomain p := by
  have hmul : 0<p.nInputs*p.nStreams := by
    simpa [fftBiplexCoreParams,fftBiplexBusNum] using d.inputs_pos
  have hi : 0<p.nInputs := by
    by_contra hh
    have he : p.nInputs=0 := by omega
    simp [he] at hmul
  have hs : 0<p.nStreams := by
    by_contra hh
    have he : p.nStreams=0 := by omega
    simp [he] at hmul
  have hn : 0<p.FFTSize := by
    have hh := d.fft_min
    simp [fftBiplexCoreParams] at hh
    omega
  apply fftBiplexRunDomain_of_core p hn hi hs hname
  apply biplexCore_sync_success _ d q o
  · simpa [fftBiplexCoreParams] using hq
  · simpa [fftBiplexCoreParams] using ho

/-- The actual inputs wired to the source's complex unscrambler. -/
def fbrUnscrInputs (p : FftBiplexP) (ins : Array FbrStream) (T : ℕ) : Array FbrStream :=
  let c := fbrCore p ins T
  ([fbrAt c T 1,fbrAt c T 2,fbrAt c T 0] ++ if p.async then [fbrAt c T 4] else []).toArray

/-- A physical child output is exactly the separately proved original
unscrambler runner, for arbitrary optional/type-varying input streams. -/
theorem fbrUnscrambler_child (p : FftBiplexP) (hn : 0<p.FFTSize)
    (ins : Array FbrStream) (T q : ℕ) (hq : q<(if p.async then 4 else 3)) :
    fbrAt (fbrUnscrambler p ins T) T q=
      fbrAt (bcurOutputs (fftBiplexUnscramblerParams p) (fbrUnscrInputs p ins T) T) T q := by
  have he : (fftBiplexUnscramblerParams p).FFTSize=p.FFTSize := rfl
  change (((List.range (if p.async then 4 else 3)).toArray.map fun k =>
    (Netlist.sem 64 (biplexCplxUnscrambler (fftBiplexUnscramblerParams p))
      (fbrUnscrInputs p ins T) T)[k]?.getD (Array.replicate (T+1) none))[q]?.getD
        (Array.replicate (T+1) none)) = _
  rw [biplexCplxUnscrambler_sem_nonzero _ (by simpa [he] using hn)]
  simp [hq,fbrAt]

end Casper.Blocks
