/- Actual generated mixed-memory core and wrapper input frame. -/
import CasperLean.FFT.BiplexMixedTrace
import CasperLean.Blocks.FftBiplexCoreFrame

namespace Casper.FFT
open Casper.Blocks Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The actual generated synchronous core emits the selected-memory local
recurrence. The original source domain retains the BRAM zero-word/capacity
and replication-tree conditions; no numeric zero-initializer correspondence is
asserted here. -/
theorem biplexMixed_sem_frame (p : BiplexCoreP) (d : BiplexCoreSyncDomain p)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel : ℕ) (ins : Array BcsStream) (T : ℕ) (tyShift : Ty)
    (x y shift : ℕ → ℕ) (t0 index : ℕ)
    (H : BiplexCoreSyncInputPrefix p ins T tyShift x y shift (syncImpulse t0))
    (G : BiplexCoreSyncShiftDomain p tyShift)
    (ht : biplexMachineFrameStart p t0 p.FFTSize+index≤T) :
    let t := biplexMachineFrameStart p t0 p.FFTSize+index
    ((Netlist.sem fuel (biplexCore p) ins T)[1]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams p (p.FFTSize+1))},
        biplexMixedLocalTrace p q o x y shift t0 p.FFTSize index 0⟩ ∧
    ((Netlist.sem fuel (biplexCore p) ins T)[2]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams p (p.FFTSize+1))},
        biplexMixedLocalTrace p q o x y shift t0 p.FFTSize index 1⟩ := by
  have h := biplexCore_sync_sem_values p d q o hq ho fuel ins T tyShift x y shift (syncImpulse t0) H G _ ht
  have h0 := biplexMixedCoreRetimed_eq_local p d q o x y shift t0 p.FFTSize index 0 (by omega) (by omega)
  have h1 := biplexMixedCoreRetimed_eq_local p d q o x y shift t0 p.FFTSize index 1 (by omega) (by omega)
  dsimp only [biplexMixedCoreRetimed] at h0 h1
  simp only [↓reduceIte,Nat.one_ne_zero] at h0 h1
  dsimp only at h ⊢
  rw [h0,h1] at h
  exact ⟨h.1,h.2.1⟩

/-- At the actual enclosing wrapper, the real unscrambler receives both
mixed-memory core outputs at the selected frame clock. Sync is the same
one-cycle-leading source marker. This does not assume a reorder result. -/
theorem fbrUnscrInputs_mixed_frame (p : FftBiplexP)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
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
      some ⟨{w:=width},biplexMixedLocalTrace c q o (fbrPacked p v false) (fbrPacked p v true) shift t0 c.FFTSize index 0⟩ ∧
    ((fbrUnscrInputs p ins T)[1]?.bind (·[t]?)).getD none=
      some ⟨{w:=width},biplexMixedLocalTrace c q o (fbrPacked p v false) (fbrPacked p v true) shift t0 c.FFTSize index 1⟩ ∧
    ((fbrUnscrInputs p ins T)[2]?.bind (·[t]?)).getD none=some (syncTV false) ∧
    ((fbrUnscrInputs p ins T)[2]?.bind (·[t0+biplexCoreSyncLatency c c.FFTSize]?)).getD none=some (syncTV true) := by
  let c := fftBiplexCoreParams p
  let t := biplexMachineFrameStart c t0 c.FFTSize+index
  have h := fbrCore_values p d hc q o hq ho ins T tyShift v shift (syncImpulse t0) H G t ht
  have h0 := biplexMixedCoreRetimed_eq_local c d q o (fbrPacked p v false) (fbrPacked p v true)
    shift t0 c.FFTSize index 0 (by omega) (by omega)
  have h1 := biplexMixedCoreRetimed_eq_local c d q o (fbrPacked p v false) (fbrPacked p v true)
    shift t0 c.FFTSize index 1 (by omega) (by omega)
  dsimp only [biplexMixedCoreRetimed] at h0 h1
  simp only [↓reduceIte,Nat.one_ne_zero] at h0 h1
  dsimp only at h
  rw [h0,h1] at h
  have ht0 : t0+biplexCoreSyncLatency c c.FFTSize≤T := by
    dsimp only [c]
    unfold biplexMachineFrameStart at ht
    omega
  have hs := fbrCore_impulse p d hc q o hq ho ins T tyShift v shift t0 H G t ht
  have hs0 := fbrCore_impulse p d hc q o hq ho ins T tyShift v shift t0 H G _ ht0
  dsimp only at hs hs0 ⊢
  rw [fbrUnscrInputs_sample p ins T 0 _ (by omega),
    fbrUnscrInputs_sample p ins T 1 _ (by omega),
    fbrUnscrInputs_sample p ins T 2 _ (by omega),
    fbrUnscrInputs_sample p ins T 2 _ (by omega)]
  simp only [↓reduceIte]
  refine ⟨h.1,h.2.1,?_,?_⟩
  · have hn : biplexMachineFrameStart (fftBiplexCoreParams p) t0
        (fftBiplexCoreParams p).FFTSize+index ≠
          t0+biplexCoreSyncLatency (fftBiplexCoreParams p) (fftBiplexCoreParams p).FFTSize := by
      unfold biplexMachineFrameStart
      omega
    simpa [t,c,hn] using hs
  · simpa [c] using hs0

end Casper.FFT
