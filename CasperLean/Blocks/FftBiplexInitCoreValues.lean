/- The source-resolved initialized core at the literal FFT wrapper ports. -/
import CasperLean.Blocks.BiplexCoreInitPresent
import CasperLean.Blocks.FftBiplexCoreInputs
import CasperLean.Blocks.FftBiplexCoreSourceStreams

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.FFT

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The parameterized wrapper's actual core call consumes exactly the original
physical bus-creator, sync and shift inputs. -/
theorem fbsCore_child_sample (p : FftBiplexP) (core : Except String (Netlist BiplexNode))
    (ins : Array FbrStream) (T q t : ℕ) (hq : q<(if p.async then 5 else 4)) :
    ((fbrAt (fbsCore p core ins T) T q)[t]?).getD none=
      ((Netlist.sem 64 core (fbrCoreInputs p ins T) T)[q]?.bind (·[t]?)).getD none := by
  change ((fbsCore p core ins T)[q]?.getD (Array.replicate (T+1) none))[t]?.getD none=_
  rw [run_sample_default]
  unfold fbsCore fftBiplexCoreSourcePrim
  rw [run_lib_sample _ _ _ _ _ _ _ _ _ _ hq]
  rfl

/-- Source-selected initializer execution binds the exact initialized core
child in the literal wrapper, with its real source bus inputs. -/
theorem fbsCore_init_child_sample (p : FftBiplexP)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (plan : BiplexCoreInitSourcePlan (fftBiplexCoreParams p))
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (ins : Array FbrStream) (T port t : ℕ) (hp : port<(if p.async then 5 else 4)) :
    let c := fftBiplexCoreParams p
    let words := bciSourceWords c plan
    let inits := bciSourceInits c plan
    ((fbrAt (fbsCore p (biplexCoreInitSource c plan) ins T) T port)[t]?).getD none=
      ((Netlist.sem 64 (.ok (biplexCoreInitRaw c words inits).clean)
        (fbrCoreInputs p ins T) T)[port]?.bind (·[t]?)).getD none := by
  have hq' : (fftBiplexCoreParams p).quantization=twiddleGeneralQuantString q := by
    simpa [fftBiplexCoreParams] using hq
  have ho' : (fftBiplexCoreParams p).overflow=twiddleGeneralOverflowString o := by
    simpa [fftBiplexCoreParams] using ho
  dsimp only
  rw [fbsCore_child_sample p _ ins T port t hp,
    biplexCoreInitSource_generate (fftBiplexCoreParams p) d plan q o hq' ho',
    biplexCoreInitRaw_clean _ _ _ d.synchronous]

/-- At every finite-prefix cycle the real initialized core has present,
source-typed data and Boolean sync. Their actual extracted values retain all
arbitrary early initializer and sync histories. -/
theorem fbsCore_init_present (p : FftBiplexP)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (plan : BiplexCoreInitSourcePlan (fftBiplexCoreParams p))
    (hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (ins : Array FbrStream) (T : ℕ) (tyShift : Ty) (v : Bool → ℕ → ℕ → TV)
    (shift : ℕ → ℕ) (rst : ℕ → Bool)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift rst)
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift)
    (t : ℕ) (ht : t≤T) :
    let c := fftBiplexCoreParams p
    let sig := bciSignals c (bciSourceWords c plan) (bciSourceInits c plan)
      (fbrCoreInputs p ins T) T (fbrPacked p v false) (fbrPacked p v true) rst c.FFTSize
    ((fbrAt (fbsCore p (biplexCoreInitSource c plan) ins T) T 0)[t]?).getD none=
      some (syncTV (sig.sync t)) ∧
    ((fbrAt (fbsCore p (biplexCoreInitSource c plan) ins T) T 1)[t]?).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams c (c.FFTSize+1))},sig.a t⟩ ∧
    ((fbrAt (fbsCore p (biplexCoreInitSource c plan) ins T) T 2)[t]?).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams c (c.FFTSize+1))},sig.b t⟩ := by
  have hb : 0<fftBiplexBusNum p := by simpa [fftBiplexCoreParams] using d.inputs_pos
  have hp := fbrCore_input_prefix p ins T hb hc tyShift v shift rst H
  have hq' : (fftBiplexCoreParams p).quantization=twiddleGeneralQuantString q := by
    simpa [fftBiplexCoreParams] using hq
  have ho' : (fftBiplexCoreParams p).overflow=twiddleGeneralOverflowString o := by
    simpa [fftBiplexCoreParams] using ho
  have h := biplexCoreInit_sem_present (fftBiplexCoreParams p)
    (bciSourceWords (fftBiplexCoreParams p) plan) (bciSourceInits (fftBiplexCoreParams p) plan)
    (biplexCoreInitSource_domain _ d plan) q o hq' ho' 64 (fbrCoreInputs p ins T) T tyShift
    (fbrPacked p v false) (fbrPacked p v true) shift rst hp G t ht
  simpa only [fbsCore_init_child_sample p d plan q o hq ho ins T 0 t (by cases p.async <;> simp),
    fbsCore_init_child_sample p d plan q o hq ho ins T 1 t (by cases p.async <;> simp),
    fbsCore_init_child_sample p d plan q o hq ho ins T 2 t (by cases p.async <;> simp)] using h

/-- After a genuine marker beyond the explicit finite stage warmup, the real
core outputs the mixed-memory local machine frame. Earlier source-initializer
and reset histories remain arbitrary. -/
theorem fbsCore_init_frame (p : FftBiplexP)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (plan : BiplexCoreInitSourcePlan (fftBiplexCoreParams p))
    (hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (ins : Array FbrStream) (T : ℕ) (tyShift : Ty) (v : Bool → ℕ → ℕ → TV)
    (shift : ℕ → ℕ) (rst : ℕ → Bool) (marker index : ℕ)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift rst)
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift)
    (warm : biplexCoreInitWarmup (fftBiplexCoreParams p) ≤ marker)
    (hr : ∀ t, marker ≤ t → t≤T → rst t=syncImpulse marker t)
    (ht : biplexMachineFrameStart (fftBiplexCoreParams p) marker (fftBiplexCoreParams p).FFTSize+index≤T) :
    let c := fftBiplexCoreParams p
    let t := biplexMachineFrameStart c marker c.FFTSize+index
    ((fbrAt (fbsCore p (biplexCoreInitSource c plan) ins T) T 1)[t]?).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams c (c.FFTSize+1))},
        biplexMixedLocalTrace c q o (fbrPacked p v false) (fbrPacked p v true) shift marker c.FFTSize index 0⟩ ∧
    ((fbrAt (fbsCore p (biplexCoreInitSource c plan) ins T) T 2)[t]?).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams c (c.FFTSize+1))},
        biplexMixedLocalTrace c q o (fbrPacked p v false) (fbrPacked p v true) shift marker c.FFTSize index 1⟩ := by
  have hb : 0<fftBiplexBusNum p := by simpa [fftBiplexCoreParams] using d.inputs_pos
  have hp := fbrCore_input_prefix p ins T hb hc tyShift v shift rst H
  have hq' : (fftBiplexCoreParams p).quantization=twiddleGeneralQuantString q := by
    simpa [fftBiplexCoreParams] using hq
  have ho' : (fftBiplexCoreParams p).overflow=twiddleGeneralOverflowString o := by
    simpa [fftBiplexCoreParams] using ho
  have h := biplexCoreInit_sem_frame (fftBiplexCoreParams p)
    (bciSourceWords (fftBiplexCoreParams p) plan) (bciSourceInits (fftBiplexCoreParams p) plan)
    (biplexCoreInitSource_domain _ d plan) q o hq' ho' 64 (fbrCoreInputs p ins T) T tyShift
    (fbrPacked p v false) (fbrPacked p v true) shift rst hp G marker
    (biplexCoreInitWarmup_valid _ marker warm) hr index ht
  simpa only [fbsCore_init_child_sample p d plan q o hq ho ins T 1 _ (by cases p.async <;> simp),
    fbsCore_init_child_sample p d plan q o hq ho ins T 2 _ (by cases p.async <;> simp)] using h

/-- From the later core marker onward, the real parent sync is precisely that
marker delayed by the actual mixed stage latencies. -/
theorem fbsCore_init_sync (p : FftBiplexP)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (plan : BiplexCoreInitSourcePlan (fftBiplexCoreParams p))
    (hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (ins : Array FbrStream) (T : ℕ) (tyShift : Ty) (v : Bool → ℕ → ℕ → TV)
    (shift : ℕ → ℕ) (rst : ℕ → Bool) (marker : ℕ)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift rst)
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift)
    (warm : biplexCoreInitWarmup (fftBiplexCoreParams p) ≤ marker)
    (hr : ∀ t, marker ≤ t → t≤T → rst t=syncImpulse marker t)
    (t : ℕ) (hm : marker+biplexCoreSyncLatency (fftBiplexCoreParams p)
      (fftBiplexCoreParams p).FFTSize≤t) (ht : t≤T) :
    ((fbrAt (fbsCore p (biplexCoreInitSource (fftBiplexCoreParams p) plan) ins T) T 0)[t]?).getD none=
      some (syncTV (syncImpulse (marker+biplexCoreSyncLatency (fftBiplexCoreParams p)
        (fftBiplexCoreParams p).FFTSize) t)) := by
  have hb : 0<fftBiplexBusNum p := by simpa [fftBiplexCoreParams] using d.inputs_pos
  have hp := fbrCore_input_prefix p ins T hb hc tyShift v shift rst H
  have hq' : (fftBiplexCoreParams p).quantization=twiddleGeneralQuantString q := by
    simpa [fftBiplexCoreParams] using hq
  have ho' : (fftBiplexCoreParams p).overflow=twiddleGeneralOverflowString o := by
    simpa [fftBiplexCoreParams] using ho
  have h := biplexCoreInit_sem_sync_after (fftBiplexCoreParams p)
    (bciSourceWords (fftBiplexCoreParams p) plan) (bciSourceInits (fftBiplexCoreParams p) plan)
    (biplexCoreInitSource_domain _ d plan) q o hq' ho' 64 (fbrCoreInputs p ins T) T tyShift
    (fbrPacked p v false) (fbrPacked p v true) shift rst hp G marker
    (biplexCoreInitWarmup_valid _ marker warm) hr t ht hm
  simpa only [fbsCore_init_child_sample p d plan q o hq ho ins T 0 t (by cases p.async <;> simp)] using h

/-- The actual extracted core streams carry the mixed local frame at the
late marker. This is the form used by the real downstream unscrambler. -/
theorem fbsCore_init_signals_frame (p : FftBiplexP)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (plan : BiplexCoreInitSourcePlan (fftBiplexCoreParams p))
    (hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (ins : Array FbrStream) (T : ℕ) (tyShift : Ty) (v : Bool → ℕ → ℕ → TV)
    (shift : ℕ → ℕ) (rst : ℕ → Bool) (marker index : ℕ)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift rst)
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift)
    (warm : biplexCoreInitWarmup (fftBiplexCoreParams p) ≤ marker)
    (hr : ∀ t, marker ≤ t → t≤T → rst t=syncImpulse marker t)
    (ht : biplexMachineFrameStart (fftBiplexCoreParams p) marker (fftBiplexCoreParams p).FFTSize+index≤T) :
    let c := fftBiplexCoreParams p
    let sig := bciSignals c (bciSourceWords c plan) (bciSourceInits c plan)
      (fbrCoreInputs p ins T) T (fbrPacked p v false) (fbrPacked p v true) rst c.FFTSize
    let t := biplexMachineFrameStart c marker c.FFTSize+index
    sig.a t=biplexMixedLocalTrace c q o (fbrPacked p v false) (fbrPacked p v true) shift marker c.FFTSize index 0 ∧
    sig.b t=biplexMixedLocalTrace c q o (fbrPacked p v false) (fbrPacked p v true) shift marker c.FFTSize index 1 := by
  have hp := fbsCore_init_present p d plan hc q o hq ho ins T tyShift v shift rst H G _ ht
  have hf := fbsCore_init_frame p d plan hc q o hq ho ins T tyShift v shift rst marker index H G warm hr ht
  dsimp only at hp hf ⊢
  constructor
  · exact congrArg TV.bits (Option.some.inj (hp.2.1.symm.trans hf.1))
  · exact congrArg TV.bits (Option.some.inj (hp.2.2.symm.trans hf.2))

/-- The extracted real sync stream agrees with the late core marker from that
marker onward; its earlier Boolean values are unconstrained. -/
theorem fbsCore_init_signals_sync (p : FftBiplexP)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (plan : BiplexCoreInitSourcePlan (fftBiplexCoreParams p))
    (hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (ins : Array FbrStream) (T : ℕ) (tyShift : Ty) (v : Bool → ℕ → ℕ → TV)
    (shift : ℕ → ℕ) (rst : ℕ → Bool) (marker : ℕ)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift rst)
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift)
    (warm : biplexCoreInitWarmup (fftBiplexCoreParams p) ≤ marker)
    (hr : ∀ t, marker ≤ t → t≤T → rst t=syncImpulse marker t)
    (t : ℕ) (hm : marker+biplexCoreSyncLatency (fftBiplexCoreParams p)
      (fftBiplexCoreParams p).FFTSize≤t) (ht : t≤T) :
    let c := fftBiplexCoreParams p
    let sig := bciSignals c (bciSourceWords c plan) (bciSourceInits c plan)
      (fbrCoreInputs p ins T) T (fbrPacked p v false) (fbrPacked p v true) rst c.FFTSize
    sig.sync t=syncImpulse (marker+biplexCoreSyncLatency c c.FFTSize) t := by
  have hp := fbsCore_init_present p d plan hc q o hq ho ins T tyShift v shift rst H G t ht
  have hf := fbsCore_init_sync p d plan hc q o hq ho ins T tyShift v shift rst marker H G warm hr t hm ht
  dsimp only at hp ⊢
  have heq := Option.some.inj (hp.1.symm.trans hf)
  cases hh : (bciSignals (fftBiplexCoreParams p) (bciSourceWords (fftBiplexCoreParams p) plan)
      (bciSourceInits (fftBiplexCoreParams p) plan) (fbrCoreInputs p ins T) T
      (fbrPacked p v false) (fbrPacked p v true) rst (fftBiplexCoreParams p).FFTSize).sync t <;>
    cases hi : syncImpulse (marker+biplexCoreSyncLatency (fftBiplexCoreParams p)
      (fftBiplexCoreParams p).FFTSize) t <;> simp_all [syncTV]

end Casper.Blocks
