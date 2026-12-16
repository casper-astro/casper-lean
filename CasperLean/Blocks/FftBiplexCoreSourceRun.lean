/- Actual generated source-wrapper execution for an arbitrary core result. -/
import CasperLean.Blocks.FftBiplexCoreSourceOutput

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- Original nonempty wrapper guards, and success of its two real children.
No behavior is prescribed for either child. -/
structure FftBiplexCoreSourceRunDomain (p : FftBiplexP)
    (core : Except String (Netlist BiplexNode)) : Prop where
  fft_pos : 0<p.FFTSize
  inputs_pos : 0<p.nInputs
  streams_pos : 0<p.nStreams
  names_unique : fftBiplexDataNamesUnique p=true
  core_ok : ∃ nl, core=.ok nl
  unscr_ok : ∃ nl, biplexCplxUnscrambler (fftBiplexUnscramblerParams p)=.ok nl

/-- Successful actual initializers yield the original cleaned source graph. -/
theorem fftBiplexCoreSource_generate_raw (p : FftBiplexP)
    (core : Except String (Netlist BiplexNode)) (d : FftBiplexCoreSourceRunDomain p core) :
    fftBiplexCoreSource p core=.ok (fftBiplexCoreSourceRaw p core) := by
  rw [fftBiplexCoreSource_generate p core d.fft_pos d.inputs_pos d.names_unique
    d.core_ok.choose d.core_ok.choose_spec d.unscr_ok.choose d.unscr_ok.choose_spec,
    fftBiplexCoreSourceRaw_clean]

/-- All optional samples and changing types are retained, including startup. -/
theorem fftBiplexCoreSource_sem_run (p : FftBiplexP)
    (core : Except String (Netlist BiplexNode)) (d : FftBiplexCoreSourceRunDomain p core)
    (fuel : ℕ) (ins : Array FbrStream) (T : ℕ) :
    Netlist.sem fuel (fftBiplexCoreSource p core) ins T=(fftBiplexCoreSourceRaw p core).run ins T := by
  rw [fftBiplexCoreSource_generate_raw p core d]
  rfl

/-- Complete original collector following the actual three source-order scans. -/
theorem fftBiplexCoreSource_sem_schedule (p : FftBiplexP)
    (core : Except String (Netlist BiplexNode)) (d : FftBiplexCoreSourceRunDomain p core)
    (fuel : ℕ) (ins : Array FbrStream) (T : ℕ) :
    Netlist.sem fuel (fftBiplexCoreSource p core) ins T=
      runCollect (fftBiplexRaw p) T ((fbsValues p core ins T).map some) := by
  rw [fftBiplexCoreSource_sem_run p core d,
    fftBiplexCoreSourceRaw_run p core ins T (Nat.mul_pos d.inputs_pos d.streams_pos),fbsCollect_eq]

theorem fftBiplexCoreSource_sem_sync (p : FftBiplexP)
    (core : Except String (Netlist BiplexNode)) (d : FftBiplexCoreSourceRunDomain p core)
    (fuel : ℕ) (ins : Array FbrStream) (T : ℕ) :
    (Netlist.sem fuel (fftBiplexCoreSource p core) ins T)[0]?=
      some (fbrAt (fbsUnscrambler p core ins T) T 2) := by
  rw [fftBiplexCoreSource_sem_run p core d]
  exact fftBiplexCoreSourceRaw_run_sync p core ins T (Nat.mul_pos d.inputs_pos d.streams_pos)

theorem fftBiplexCoreSource_sem_overflow (p : FftBiplexP)
    (core : Except String (Netlist BiplexNode)) (d : FftBiplexCoreSourceRunDomain p core)
    (fuel : ℕ) (ins : Array FbrStream) (T : ℕ) :
    (Netlist.sem fuel (fftBiplexCoreSource p core) ins T)[1+2*fftBiplexBusNum p]?=
      some (fbrAt (fbsCore p core ins T) T 3) := by
  rw [fftBiplexCoreSource_sem_run p core d]
  exact fftBiplexCoreSourceRaw_run_overflow p core ins T (Nat.mul_pos d.inputs_pos d.streams_pos)

theorem fftBiplexCoreSource_sem_valid (p : FftBiplexP)
    (core : Except String (Netlist BiplexNode)) (d : FftBiplexCoreSourceRunDomain p core)
    (ha : p.async=true) (fuel : ℕ) (ins : Array FbrStream) (T : ℕ) :
    (Netlist.sem fuel (fftBiplexCoreSource p core) ins T)[2+2*fftBiplexBusNum p]?=
      some (fbrAt (fbsUnscrambler p core ins T) T 3) := by
  rw [fftBiplexCoreSource_sem_run p core d]
  exact fftBiplexCoreSourceRaw_run_valid p core ins T (Nat.mul_pos d.inputs_pos d.streams_pos) ha

theorem fftBiplexCoreSource_sem_data (p : FftBiplexP)
    (core : Except String (Netlist BiplexNode)) (d : FftBiplexCoreSourceRunDomain p core)
    (fuel : ℕ) (ins : Array FbrStream) (T s n : ℕ)
    (hs : s<p.nStreams) (hn : n<2*p.nInputs) :
    (Netlist.sem fuel (fftBiplexCoreSource p core) ins T)[1+s*(2*p.nInputs)+n]?=
      some (fbrAt (fbsSplit p core ins T ((s*(2*p.nInputs)+n)%2≠0)) T ((s*(2*p.nInputs)+n)/2)) := by
  rw [fftBiplexCoreSource_sem_run p core d]
  exact fftBiplexCoreSourceRaw_run_data p core ins T s n hs hn

/-- The actual source-loop plan discharges core success, with no assumed
behavior of the initialized child. -/
theorem fftBiplexInitSource_runDomain (p : FftBiplexP) (dr : FftBiplexRunDomain p)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (plan : BiplexCoreInitSourcePlan (fftBiplexCoreParams p))
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o) :
    FftBiplexCoreSourceRunDomain p (biplexCoreInitSource (fftBiplexCoreParams p) plan) where
  fft_pos := dr.fft_pos
  inputs_pos := dr.inputs_pos
  streams_pos := dr.streams_pos
  names_unique := dr.names_unique
  core_ok := ⟨_,biplexCoreInitSource_generate _ d plan q o hq ho⟩
  unscr_ok := dr.unscr_ok

/-- Exact physical data port of the source-bound initialized FFT, with its
actual source-plan core, unchanged unscrambler and unchanged splitter. -/
theorem fftBiplexInitSource_sem_data (p : FftBiplexP) (dr : FftBiplexRunDomain p)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (plan : BiplexCoreInitSourcePlan (fftBiplexCoreParams p))
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel : ℕ) (ins : Array FbrStream) (T s n : ℕ)
    (hs : s<p.nStreams) (hn : n<2*p.nInputs) :
    (Netlist.sem fuel (fftBiplexInitSource p plan) ins T)[1+s*(2*p.nInputs)+n]?=
      some (fbrAt (fbsSplit p (biplexCoreInitSource (fftBiplexCoreParams p) plan)
        ins T ((s*(2*p.nInputs)+n)%2≠0)) T ((s*(2*p.nInputs)+n)/2)) :=
  fftBiplexCoreSource_sem_data p _ (fftBiplexInitSource_runDomain p dr d plan q o hq ho)
    fuel ins T s n hs hn

theorem fftBiplexInitSource_sem_sync (p : FftBiplexP) (dr : FftBiplexRunDomain p)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (plan : BiplexCoreInitSourcePlan (fftBiplexCoreParams p))
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel : ℕ) (ins : Array FbrStream) (T : ℕ) :
    (Netlist.sem fuel (fftBiplexInitSource p plan) ins T)[0]?=
      some (fbrAt (fbsUnscrambler p (biplexCoreInitSource (fftBiplexCoreParams p) plan) ins T) T 2) :=
  fftBiplexCoreSource_sem_sync p _ (fftBiplexInitSource_runDomain p dr d plan q o hq ho) fuel ins T

end Casper.Blocks
