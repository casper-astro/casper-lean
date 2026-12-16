/- Exact physical sync of the synchronous FFT wrapper. -/
import CasperLean.Blocks.FftBiplexCoreFrame
import CasperLean.FFT.FftBiplexNaturalFrame

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.FFT

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The generated unscrambler's real sync output, from the wrapper's physical
input prefix. The core domain includes its source BRAM and tree hypotheses;
no child output or memory value is assumed here. -/
theorem fbrUnscrambler_sync_impulse (p : FftBiplexP)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (he : p.syncEnableDefault=true)
    (hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q)
    (ho : p.overflow=twiddleGeneralOverflowString o)
    (ins : Array FbrStream) (T : ℕ) (tyShift : Ty) (v : Bool → ℕ → ℕ → TV)
    (shift : ℕ → ℕ) (t0 : ℕ)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift (syncImpulse t0))
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift) (t : ℕ) (ht : t≤T) :
    ((fbrAt (fbrUnscrambler p ins T) T 2)[t]?).getD none =
      some (syncTV (decide (t=t0+biplexCoreSyncLatency (fftBiplexCoreParams p)
        (fftBiplexCoreParams p).FFTSize+2^p.FFTSize+
          bcuReorderValidDelay (fftBiplexUnscramblerParams p) false+2))) := by
  have hn : 0<p.FFTSize := by
    have h := d.fft_min
    simp only [fftBiplexCoreParams] at h
    omega
  have ha : p.async=false := by simpa [fftBiplexCoreParams] using d.synchronous
  have hs (s : ℕ) (hS : s≤T) :
      ((fbrUnscrInputs p ins T)[2]?.bind (·[s]?)).getD none =
        some (syncTV (decide (s=t0+biplexCoreSyncLatency (fftBiplexCoreParams p)
          (fftBiplexCoreParams p).FFTSize))) := by
    rw [fbrUnscrInputs_sample p ins T 2 s (by omega)]
    simpa using fbrCore_impulse p d hc q o hq ho ins T tyShift v shift t0 H G s hS
  have h := biplexCplxUnscrambler_sem_sync_impulse (fftBiplexUnscramblerParams p)
    (by simpa [fftBiplexUnscramblerParams] using hn)
    (by simpa [fftBiplexUnscramblerParams] using ha)
    (by simpa [fftBiplexUnscramblerParams] using he)
    64 (fbrUnscrInputs p ins T) T
    (t0+biplexCoreSyncLatency (fftBiplexCoreParams p) (fftBiplexCoreParams p).FFTSize)
    hs t ht
  rw [fbrUnscrambler_child_sample p hn ins T 2 t (by omega)]
  exact h

/-- The actual source wrapper's physical sync output is exactly one isolated
pulse, with core, reorder, and barrel latencies all accounted for. -/
theorem fftBiplex_sem_sync_impulse (p : FftBiplexP)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (hname : fftBiplexDataNamesUnique p=true) (he : p.syncEnableDefault=true)
    (hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q)
    (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel : ℕ) (ins : Array FbrStream) (T : ℕ) (tyShift : Ty)
    (v : Bool → ℕ → ℕ → TV) (shift : ℕ → ℕ) (t0 : ℕ)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift (syncImpulse t0))
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift) (t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (fftBiplex p) ins T)[0]?.bind (·[t]?)).getD none =
      some (syncTV (decide (t=t0+biplexCoreSyncLatency (fftBiplexCoreParams p)
        (fftBiplexCoreParams p).FFTSize+2^p.FFTSize+
          bcuReorderValidDelay (fftBiplexUnscramblerParams p) false+2))) := by
  rw [fftBiplex_sem_sync p (fftBiplexRunDomain_sync p d hname q o hq ho) fuel ins T]
  exact fbrUnscrambler_sync_impulse p d he hc q o hq ho ins T tyShift v shift t0 H G t ht

/-- The sync pulse occurs exactly one clock before the first designated output
frame. This holds throughout the entire finite observed prefix, so the port is
also low on every other clock in that prefix. -/
theorem fftBiplex_sem_sync_frame_marker (p : FftBiplexP)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (hname : fftBiplexDataNamesUnique p=true) (he : p.syncEnableDefault=true)
    (hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q)
    (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel : ℕ) (ins : Array FbrStream) (T : ℕ) (tyShift : Ty)
    (v : Bool → ℕ → ℕ → TV) (shift : ℕ → ℕ) (t0 : ℕ)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift (syncImpulse t0))
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift) (t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (fftBiplex p) ins T)[0]?.bind (·[t]?)).getD none =
      some (syncTV (decide (t=fbrOutputFrameStart p t0-1))) := by
  have htime : fbrOutputFrameStart p t0-1 =
      t0+biplexCoreSyncLatency (fftBiplexCoreParams p) (fftBiplexCoreParams p).FFTSize+
        2^p.FFTSize+bcuReorderValidDelay (fftBiplexUnscramblerParams p) false+2 := by
    have haux (a b L : ℕ) : (a+1+b+L+2)-1=a+b+L+2 := by omega
    exact haux _ _ _
  rw [htime]
  exact fftBiplex_sem_sync_impulse p d hname he hc q o hq ho fuel ins T tyShift v shift t0 H G t ht

end Casper.Blocks
