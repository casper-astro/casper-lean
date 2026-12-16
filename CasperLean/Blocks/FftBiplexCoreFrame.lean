/- Actual core-to-unscrambler frame boundary in the source wrapper. -/
import CasperLean.Blocks.FftBiplexCoreValues

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.FFT

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The three source data/sync inputs of the unscrambler are the corresponding
real core outputs, before the unscrambler's own scheduling and reorder. -/
theorem fbrUnscrInputs_sample (p : FftBiplexP) (ins : Array FbrStream) (T q t : ℕ)
    (hq : q<3) :
    ((fbrUnscrInputs p ins T)[q]?.bind (·[t]?)).getD none=
      ((fbrAt (fbrCore p ins T) T (if q=0 then 1 else if q=1 then 2 else 0))[t]?).getD none := by
  interval_cases q <;> cases hp : p.async <;> simp [fbrUnscrInputs,hp]

/-- The true unscrambler receives the exact finite-width local core recurrence
at the source frame clock. Its sync is a one-cycle-leading marker. -/
theorem fbrUnscrInputs_local_frame (p : FftBiplexP)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (hd : ∀ j<(fftBiplexCoreParams p).FFTSize,
      fftStageNUsesBram (biplexCoreStageParams (fftBiplexCoreParams p) (j+1))=false)
    (hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (ins : Array FbrStream) (T : ℕ) (tyShift : Ty) (v : Bool → ℕ → ℕ → TV)
    (shift : ℕ → ℕ) (t0 index : ℕ)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift (syncImpulse t0))
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift)
    (ht : biplexMachineFrameStart (fftBiplexCoreParams p) t0 (fftBiplexCoreParams p).FFTSize+index≤T) :
    let c := fftBiplexCoreParams p
    let t := biplexMachineFrameStart c t0 c.FFTSize+index
    let width := fsdPackedWidth (biplexCoreStageParams c (c.FFTSize+1))
    ((fbrUnscrInputs p ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=width},biplexLocalTrace c q o (fbrPacked p v false) (fbrPacked p v true) shift t0 c.FFTSize index 0⟩ ∧
    ((fbrUnscrInputs p ins T)[1]?.bind (·[t]?)).getD none=
      some ⟨{w:=width},biplexLocalTrace c q o (fbrPacked p v false) (fbrPacked p v true) shift t0 c.FFTSize index 1⟩ ∧
    ((fbrUnscrInputs p ins T)[2]?.bind (·[t]?)).getD none=some (syncTV false) ∧
    ((fbrUnscrInputs p ins T)[2]?.bind (·[t0+biplexCoreSyncLatency c c.FFTSize]?)).getD none=some (syncTV true) := by
  have h := fbrCore_local_frame p d hd hc q o hq ho ins T tyShift v shift t0 index H G ht
  have ht0 : t0+biplexCoreSyncLatency (fftBiplexCoreParams p) (fftBiplexCoreParams p).FFTSize≤T := by
    unfold biplexMachineFrameStart at ht
    omega
  have hs := fbrCore_impulse p d hc q o hq ho ins T tyShift v shift t0 H G _ ht
  have hs0 := fbrCore_impulse p d hc q o hq ho ins T tyShift v shift t0 H G _ ht0
  dsimp only at h hs hs0 ⊢
  rw [fbrUnscrInputs_sample p ins T 0 _ (by omega),
    fbrUnscrInputs_sample p ins T 1 _ (by omega),
    fbrUnscrInputs_sample p ins T 2 _ (by omega),
    fbrUnscrInputs_sample p ins T 2 _ (by omega)]
  simp only [↓reduceIte] at *
  refine ⟨h.1,h.2,?_,?_⟩
  · have hn : biplexMachineFrameStart (fftBiplexCoreParams p) t0
      (fftBiplexCoreParams p).FFTSize+index ≠
        t0+biplexCoreSyncLatency (fftBiplexCoreParams p) (fftBiplexCoreParams p).FFTSize := by
        unfold biplexMachineFrameStart; omega
    simpa [hn] using hs
  · simpa using hs0

end Casper.Blocks
