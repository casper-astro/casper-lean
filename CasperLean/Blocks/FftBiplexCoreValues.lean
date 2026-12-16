/- Actual source core outputs from physical wrapper inputs. -/
import CasperLean.Blocks.FftBiplexCoreInputs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.FFT

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Sampling the parent library wrapper is sampling the actual bound core. -/
theorem fbrCore_child_sample (p : FftBiplexP) (ins : Array FbrStream) (T q t : ℕ)
    (hq : q<(if p.async then 5 else 4)) :
    ((fbrAt (fbrCore p ins T) T q)[t]?).getD none=
      ((Netlist.sem 64 (biplexCore (fftBiplexCoreParams p)) (fbrCoreInputs p ins T) T)[q]?.bind (·[t]?)).getD none := by
  change ((fbrCore p ins T)[q]?.getD (Array.replicate (T+1) none))[t]?.getD none=_
  rw [run_sample_default]
  unfold fbrCore fftBiplexCorePrim
  rw [run_lib_sample _ _ _ _ _ _ _ _ _ _ hq]
  rfl

/-- The original wrapper's core emits the established actual synchronous
trace, with no fit assumption on its physical packed data inputs. -/
theorem fbrCore_values (p : FftBiplexP) (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (ins : Array FbrStream) (T : ℕ) (tyShift : Ty) (v : Bool → ℕ → ℕ → TV)
    (shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift rst)
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift)
    (t : ℕ) (ht : t≤T) :
    let c := fftBiplexCoreParams p
    let trace := biplexCoreSyncTrace c q o (fbrPacked p v false) (fbrPacked p v true) shift rst c.FFTSize
    ((fbrAt (fbrCore p ins T) T 1)[t]?).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams c (c.FFTSize+1))},trace.a t⟩ ∧
    ((fbrAt (fbrCore p ins T) T 2)[t]?).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams c (c.FFTSize+1))},trace.b t⟩ ∧
    ((fbrAt (fbrCore p ins T) T 3)[t]?).getD none=some ⟨{w:=c.nInputs},trace.flags t⟩ ∧
    ((fbrAt (fbrCore p ins T) T 0)[t]?).getD none=some (syncTV (trace.sync t)) := by
  have hb : 0<fftBiplexBusNum p := by simpa [fftBiplexCoreParams] using d.inputs_pos
  have hp := fbrCore_input_prefix p ins T hb hc tyShift v shift rst H
  have hq' : (fftBiplexCoreParams p).quantization=twiddleGeneralQuantString q := by
    simpa [fftBiplexCoreParams] using hq
  have ho' : (fftBiplexCoreParams p).overflow=twiddleGeneralOverflowString o := by
    simpa [fftBiplexCoreParams] using ho
  have h := biplexCore_sync_sem_values (fftBiplexCoreParams p) d q o hq' ho' 64
    (fbrCoreInputs p ins T) T tyShift (fbrPacked p v false) (fbrPacked p v true) shift rst hp G t ht
  simpa only [fbrCore_child_sample p ins T 1 t (by cases p.async <;> simp),
    fbrCore_child_sample p ins T 2 t (by cases p.async <;> simp),
    fbrCore_child_sample p ins T 3 t (by cases p.async <;> simp),
    fbrCore_child_sample p ins T 0 t (by cases p.async <;> simp)] using h

/-- For a distributed synchronous cascade and an isolated sync, the actual
nested core data are exactly the sample-local finite-width machine recurrence. -/
theorem fbrCore_local_frame (p : FftBiplexP) (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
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
    ((fbrAt (fbrCore p ins T) T 1)[t]?).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams c (c.FFTSize+1))},
        biplexLocalTrace c q o (fbrPacked p v false) (fbrPacked p v true) shift t0 c.FFTSize index 0⟩ ∧
    ((fbrAt (fbrCore p ins T) T 2)[t]?).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams c (c.FFTSize+1))},
        biplexLocalTrace c q o (fbrPacked p v false) (fbrPacked p v true) shift t0 c.FFTSize index 1⟩ := by
  have hb : 0<fftBiplexBusNum p := by simpa [fftBiplexCoreParams] using d.inputs_pos
  have hp := fbrCore_input_prefix p ins T hb hc tyShift v shift (syncImpulse t0) H
  have hq' : (fftBiplexCoreParams p).quantization=twiddleGeneralQuantString q := by
    simpa [fftBiplexCoreParams] using hq
  have ho' : (fftBiplexCoreParams p).overflow=twiddleGeneralOverflowString o := by
    simpa [fftBiplexCoreParams] using ho
  have h := biplexLocal_sem_frame (fftBiplexCoreParams p) d hd q o hq' ho' 64
    (fbrCoreInputs p ins T) T tyShift (fbrPacked p v false) (fbrPacked p v true) shift t0 index hp G ht
  simpa only [fbrCore_child_sample p ins T 1 _ (by cases p.async <;> simp),
    fbrCore_child_sample p ins T 2 _ (by cases p.async <;> simp)] using h

/-- The actual core sync at the source boundary retains the isolated-pulse
latency through the entire generated synchronous stage cascade. -/
theorem fbrCore_impulse (p : FftBiplexP) (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (ins : Array FbrStream) (T : ℕ) (tyShift : Ty) (v : Bool → ℕ → ℕ → TV)
    (shift : ℕ → ℕ) (t0 : ℕ)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift (syncImpulse t0))
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift) (t : ℕ) (ht : t≤T) :
    ((fbrAt (fbrCore p ins T) T 0)[t]?).getD none=
      some (syncTV (decide (t=t0+biplexCoreSyncLatency (fftBiplexCoreParams p)
        (fftBiplexCoreParams p).FFTSize))) := by
  have h := (fbrCore_values p d hc q o hq ho ins T tyShift v shift (syncImpulse t0) H G t ht).2.2.2
  simpa [biplexCore_sync_trace_impulse,syncImpulse] using h

/-- The enclosing wrapper's real overflow port is the proved core flag trace. -/
theorem fftBiplex_sem_overflow_value (p : FftBiplexP) (dr : FftBiplexRunDomain p)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel : ℕ) (ins : Array FbrStream) (T : ℕ) (tyShift : Ty) (v : Bool → ℕ → ℕ → TV)
    (shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift rst)
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift) (t : ℕ) (ht : t≤T) :
    ((Netlist.sem fuel (fftBiplex p) ins T)[1+2*fftBiplexBusNum p]?.bind (·[t]?)).getD none=
      some ⟨{w:=(fftBiplexCoreParams p).nInputs},
        (biplexCoreSyncTrace (fftBiplexCoreParams p) q o (fbrPacked p v false)
          (fbrPacked p v true) shift rst (fftBiplexCoreParams p).FFTSize).flags t⟩ := by
  rw [fftBiplex_sem_overflow p dr fuel ins T]
  exact (fbrCore_values p d hc q o hq ho ins T tyShift v shift rst H G t ht).2.2.1

end Casper.Blocks
