/- The actual wrapper core trace enters the actual generated natural-bin unscrambler. -/
import CasperLean.Blocks.FftBiplexCoreFrame
import CasperLean.Blocks.BiplexCplxUnscramblerNatural

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.FFT

theorem fbrUnscrambler_child_sample (p : FftBiplexP) (hn : 0<p.FFTSize)
    (ins : Array FbrStream) (T port t : ℕ) (hport : port<3) :
    ((fbrAt (fbrUnscrambler p ins T) T port)[t]?).getD none =
      ((Netlist.sem 64 (biplexCplxUnscrambler (fftBiplexUnscramblerParams p))
        (fbrUnscrInputs p ins T) T)[port]?.bind (·[t]?)).getD none := by
  rw [fbrUnscrambler_child p hn ins T port (by cases hp : p.async <;> simp <;> omega)]
  rw [biplexCplxUnscrambler_sem_nonzero _ (by simpa [fftBiplexUnscramblerParams] using hn)]
  rw [fbrAt,run_sample_default]

/-- The source wrapper's nested generated unscrambler implements the natural
bin permutation of its actual generated core trace. Every child prefix,
including startup type and sync, is derived from the wrapper inputs. -/
theorem fbrUnscrambler_frame (p : FftBiplexP)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (hn : 3 ≤ p.FFTSize) (ha : p.async=false) (he : p.syncEnableDefault=true)
    (hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q)
    (ho : p.overflow=twiddleGeneralOverflowString o)
    (ins : Array FbrStream) (T t0 frame : ℕ) (j : Fin (2^p.FFTSize))
    (tyShift : Ty) (v : Bool → ℕ → ℕ → TV) (shift : ℕ → ℕ)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift (syncImpulse t0))
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift)
    (pol : Bool)
    (ht : bcuOutputFrameStart (fftBiplexUnscramblerParams p)
      (t0+biplexCoreSyncLatency (fftBiplexCoreParams p) (fftBiplexCoreParams p).FFTSize)+
        frame*2^p.FFTSize+j.val ≤ T) :
    let c := fftBiplexCoreParams p
    let tr := biplexCoreSyncTrace c q o (fbrPacked p v false) (fbrPacked p v true)
      shift (syncImpulse t0) c.FFTSize
    let u := bcuOutputFrameStart (fftBiplexUnscramblerParams p)
      (t0+biplexCoreSyncLatency c c.FFTSize)+frame*2^p.FFTSize+j.val
    ((fbrAt (fbrUnscrambler p ins T) T (if pol then 1 else 0))[u]?).getD none =
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams c (c.FFTSize+1))},
        biplexUnscramblePure (p.FFTSize-1)
          (bcuInputFrame (fftBiplexUnscramblerParams p)
            (t0+biplexCoreSyncLatency c c.FFTSize) frame tr.a tr.b) j.val pol⟩ := by
  let c := fftBiplexCoreParams p
  let tr := biplexCoreSyncTrace c q o (fbrPacked p v false) (fbrPacked p v true)
    shift (syncImpulse t0) c.FFTSize
  let ty : Ty := {w:=fsdPackedWidth (biplexCoreStageParams c (c.FFTSize+1))}
  let t1 := t0+biplexCoreSyncLatency c c.FFTSize
  have hA (s : ℕ) (hs : s≤T) :
      ((fbrUnscrInputs p ins T)[0]?.bind (·[s]?)).getD none=some ⟨ty,tr.a s⟩ := by
    rw [fbrUnscrInputs_sample p ins T 0 s (by omega)]
    simpa only [ty,tr,c,↓reduceIte] using
      (fbrCore_values p d hc q o hq ho ins T tyShift v shift (syncImpulse t0) H G s hs).1
  have hB (s : ℕ) (hs : s≤T) :
      ((fbrUnscrInputs p ins T)[1]?.bind (·[s]?)).getD none=some ⟨ty,tr.b s⟩ := by
    rw [fbrUnscrInputs_sample p ins T 1 s (by omega)]
    simpa [ty,tr,c] using
      (fbrCore_values p d hc q o hq ho ins T tyShift v shift (syncImpulse t0) H G s hs).2.1
  have hS (s : ℕ) (hs : s≤T) :
      ((fbrUnscrInputs p ins T)[2]?.bind (·[s]?)).getD none=
        some (syncTV (syncImpulse t1 s)) := by
    rw [fbrUnscrInputs_sample p ins T 2 s (by omega)]
    simpa [t1,c,syncImpulse] using
      fbrCore_impulse p d hc q o hq ho ins T tyShift v shift t0 H G s hs
  have hNat := biplexCplxUnscrambler_sem_frame (fftBiplexUnscramblerParams p)
    (by simpa [fftBiplexUnscramblerParams] using hn)
    (by simpa [fftBiplexUnscramblerParams] using ha)
    (by simpa [fftBiplexUnscramblerParams] using he)
    64 (fbrUnscrInputs p ins T) T t1 frame
    (by simpa [fftBiplexUnscramblerParams] using j : Fin (2^(fftBiplexUnscramblerParams p).FFTSize))
    ty tr.a tr.b hS hA hB pol (by simpa [t1,c,fftBiplexUnscramblerParams] using ht)
  dsimp only
  rw [fbrUnscrambler_child_sample p (by omega) ins T (if pol then 1 else 0)
    (bcuOutputFrameStart (fftBiplexUnscramblerParams p) t1+frame*2^p.FFTSize+j.val)
    (by cases pol <;> simp)]
  simpa [ty,tr,c,t1,fftBiplexUnscramblerParams] using hNat

/-- The actual nested unscrambler selects the proved natural-bin source index
from the real core trace. Every child prefix, including startup, follows from
the original physical wrapper inputs. -/
theorem fbrUnscrambler_index (p : FftBiplexP)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p)) (hn : 3 ≤ p.FFTSize)
    (he : p.syncEnableDefault=true) (hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (ins : Array FbrStream) (T : ℕ) (tyShift : Ty) (v : Bool → ℕ → ℕ → TV)
    (shift : ℕ → ℕ) (t0 frame : ℕ) (j : Fin (2^p.FFTSize))
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift (syncImpulse t0))
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift) (out : Bool)
    (ht : bcuOutputFrameStart (fftBiplexUnscramblerParams p)
      (t0+biplexCoreSyncLatency (fftBiplexCoreParams p) p.FFTSize)+frame*2^p.FFTSize+j.val ≤ T) :
    let c := fftBiplexCoreParams p
    let u := fftBiplexUnscramblerParams p
    let marker := t0+biplexCoreSyncLatency c c.FFTSize
    let trace := biplexCoreSyncTrace c q o (fbrPacked p v false) (fbrPacked p v true)
      shift (syncImpulse t0) c.FFTSize
    ((fbrAt (fbrUnscrambler p ins T) T (if out then 1 else 0))[
      bcuOutputFrameStart u marker+frame*2^p.FFTSize+j.val]?).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams c (c.FFTSize+1))},
        bcuInputFrame u marker frame trace.a trace.b
          (2^(p.FFTSize-1)*(if out then 1 else 0)+reverseBits (p.FFTSize-1) (j.val%2^(p.FFTSize-1)))
          (j.val/2^(p.FFTSize-1))⟩ := by
  let c := fftBiplexCoreParams p
  let u := fftBiplexUnscramblerParams p
  let marker := t0+biplexCoreSyncLatency c c.FFTSize
  let trace := biplexCoreSyncTrace c q o (fbrPacked p v false) (fbrPacked p v true)
    shift (syncImpulse t0) c.FFTSize
  have ha : p.async=false := d.synchronous
  dsimp only
  rw [fbrUnscrambler_child_sample p (by omega) ins T _ _ (by cases out <;> decide)]
  apply biplexCplxUnscrambler_sem_index u hn ha he 64 (fbrUnscrInputs p ins T)
    T marker frame j {w:=fsdPackedWidth (biplexCoreStageParams c (c.FFTSize+1))}
    trace.a trace.b _ _ _ out ht
  · intro s hs
    rw [fbrUnscrInputs_sample p ins T 2 s (by decide)]
    exact fbrCore_impulse p d hc q o hq ho ins T tyShift v shift t0 H G s hs
  · intro s hs
    rw [fbrUnscrInputs_sample p ins T 0 s (by decide)]
    exact (fbrCore_values p d hc q o hq ho ins T tyShift v shift (syncImpulse t0) H G s hs).1
  · intro s hs
    rw [fbrUnscrInputs_sample p ins T 1 s (by decide)]
    exact (fbrCore_values p d hc q o hq ho ins T tyShift v shift (syncImpulse t0) H G s hs).2.1

end Casper.Blocks
