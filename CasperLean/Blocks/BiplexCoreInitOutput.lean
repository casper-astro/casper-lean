/- Physical outputs of the actual initialized core after a late marker. -/
import CasperLean.Blocks.BiplexCoreInitWarm
import CasperLean.Blocks.BiplexCoreInitStageValues
import CasperLean.FFT.BiplexMixedTrace

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.FFT

/-- After all source stages have seen the later marker, both real core data
ports equal the original bit-accurate source trace. Earlier data, memory and
reset histories need not coincide. -/
theorem biplexCoreInit_sem_data_after (p : BiplexCoreP) (words : ℕ → ℕ) (inits : ℕ → ℕ → Ty → List ℕ)
    (d : BiplexCoreInitDomain p words) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel : ℕ) (ins : Array BcsStream) (T : ℕ) (tyShift : Ty) (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : BiplexCoreSyncInputPrefix p ins T tyShift x y shift rst) (G : BiplexCoreSyncShiftDomain p tyShift)
    (t0 : ℕ) (W : BiplexCoreInitWarm p t0)
    (hr : ∀ t, t0 ≤ t → t≤T → rst t=syncImpulse t0 t)
    (t : ℕ) (ht : t≤T) (hm : t0+biplexCoreSyncLatency p p.FFTSize+1≤t) :
    let ref := biplexCoreSyncTrace p q o x y shift (syncImpulse t0) p.FFTSize
    ((Netlist.sem fuel (.ok (biplexCoreInitRaw p words inits).clean) ins T)[1]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams p (p.FFTSize+1))},ref.a t⟩ ∧
    ((Netlist.sem fuel (.ok (biplexCoreInitRaw p words inits).clean) ins T)[2]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams p (p.FFTSize+1))},ref.b t⟩ := by
  have hn : 1≤p.FFTSize := by have := d.source.fft_min; omega
  have hv := bciStageOutputs_data_values p words inits d q o hq ho ins T tyShift x y shift rst H G
    p.FFTSize t hn (Nat.le_refl _) ht
  have he := (bciSignals_reference_after p words inits d q o hq ho ins T tyShift x y shift rst H G
    t0 W hr p.FFTSize (Nat.le_refl _)).1 t hm ht
  dsimp only at hv he ⊢
  rw [he.1,he.2] at hv
  rw [biplexCoreInitRaw_sem p words inits d q o hq ho fuel ins T]
  constructor
  · simpa [fsdAt_sample] using hv.1
  · simpa [fsdAt_sample] using hv.2

/-- The actual core sync output equals the isolated delayed marker from that
marker onward. Earlier spurious outputs are not constrained. -/
theorem biplexCoreInit_sem_sync_after (p : BiplexCoreP) (words : ℕ → ℕ) (inits : ℕ → ℕ → Ty → List ℕ)
    (d : BiplexCoreInitDomain p words) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel : ℕ) (ins : Array BcsStream) (T : ℕ) (tyShift : Ty) (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : BiplexCoreSyncInputPrefix p ins T tyShift x y shift rst) (G : BiplexCoreSyncShiftDomain p tyShift)
    (t0 : ℕ) (W : BiplexCoreInitWarm p t0)
    (hr : ∀ t, t0 ≤ t → t≤T → rst t=syncImpulse t0 t)
    (t : ℕ) (ht : t≤T) (hm : t0+biplexCoreSyncLatency p p.FFTSize≤t) :
    ((Netlist.sem fuel (.ok (biplexCoreInitRaw p words inits).clean) ins T)[0]?.bind (·[t]?)).getD none=
      some (syncTV (syncImpulse (t0+biplexCoreSyncLatency p p.FFTSize) t)) := by
  have hn : 1≤p.FFTSize := by have := d.source.fft_min; omega
  have hv := bciStageOutputs_sync_value p words inits d q o hq ho ins T tyShift x y shift rst H G
    p.FFTSize t hn (Nat.le_refl _) ht
  have he := (bciSignals_reference_after p words inits d q o hq ho ins T tyShift x y shift rst H G
    t0 W hr p.FFTSize (Nat.le_refl _)).2 t hm ht
  dsimp only at hv
  rw [he] at hv
  rw [biplexCoreInitRaw_sem p words inits d q o hq ho fuel ins T]
  simpa [fsdAt_sample] using hv

/-- Actual initialized core data at the source frame clock equal the existing
mixed-memory local machine recurrence. The result remains a core-port
contract: no unscrambler or ideal-DFT equivalence is assumed. -/
theorem biplexCoreInit_sem_frame (p : BiplexCoreP) (words : ℕ → ℕ) (inits : ℕ → ℕ → Ty → List ℕ)
    (d : BiplexCoreInitDomain p words) (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel : ℕ) (ins : Array BcsStream) (T : ℕ) (tyShift : Ty) (x y shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : BiplexCoreSyncInputPrefix p ins T tyShift x y shift rst) (G : BiplexCoreSyncShiftDomain p tyShift)
    (t0 : ℕ) (W : BiplexCoreInitWarm p t0)
    (hr : ∀ t, t0 ≤ t → t≤T → rst t=syncImpulse t0 t)
    (index : ℕ) (ht : biplexMachineFrameStart p t0 p.FFTSize+index≤T) :
    let t := biplexMachineFrameStart p t0 p.FFTSize+index
    ((Netlist.sem fuel (.ok (biplexCoreInitRaw p words inits).clean) ins T)[1]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams p (p.FFTSize+1))},
        biplexMixedLocalTrace p q o x y shift t0 p.FFTSize index 0⟩ ∧
    ((Netlist.sem fuel (.ok (biplexCoreInitRaw p words inits).clean) ins T)[2]?.bind (·[t]?)).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams p (p.FFTSize+1))},
        biplexMixedLocalTrace p q o x y shift t0 p.FFTSize index 1⟩ := by
  have h := biplexCoreInit_sem_data_after p words inits d q o hq ho fuel ins T tyShift x y shift rst H G
    t0 W hr (biplexMachineFrameStart p t0 p.FFTSize+index) ht (by simp [biplexMachineFrameStart])
  have h0 := biplexMixedCoreRetimed_eq_local p d.source q o x y shift t0 p.FFTSize index 0 (by omega) (by omega)
  have h1 := biplexMixedCoreRetimed_eq_local p d.source q o x y shift t0 p.FFTSize index 1 (by omega) (by omega)
  dsimp only [biplexMixedCoreRetimed] at h0 h1
  simp only [↓reduceIte,Nat.one_ne_zero] at h0 h1
  dsimp only at h ⊢
  rw [h0,h1] at h
  exact h

end Casper.Blocks
