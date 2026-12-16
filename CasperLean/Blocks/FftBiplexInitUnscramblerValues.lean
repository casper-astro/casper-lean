/- Late initialized-core outputs through the original actual unscrambler. -/
import CasperLean.Blocks.FftBiplexInitCoreValues
import CasperLean.Blocks.FftBiplexCoreSourceUnscrambler
import CasperLean.FFT.FftBiplexNaturalFrame

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.FFT

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The actual source-initialized core and actual two-reorder unscrambler emit
its mixed-memory local frame in natural-bin order. The real source callbacks
may resolve arbitrary bank words; earlier data and sync histories may differ
from the isolated reference before the explicit warmup marker. -/
theorem fbsUnscrambler_init_mixed_frame (p : FftBiplexP)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (plan : BiplexCoreInitSourcePlan (fftBiplexCoreParams p))
    (hn : 3≤p.FFTSize) (he : p.syncEnableDefault=true)
    (hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (ins : Array FbrStream) (T : ℕ) (tyShift : Ty) (v : Bool → ℕ → ℕ → TV)
    (shift : ℕ → ℕ) (rst : ℕ → Bool) (marker frame : ℕ) (j : Fin (2^p.FFTSize))
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift rst)
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift)
    (warm : biplexCoreInitWarmup (fftBiplexCoreParams p) ≤ marker)
    (hr : ∀ t, marker ≤ t → t≤T → rst t=syncImpulse marker t)
    (out : Bool) (ht : fbrOutputFrameStart p marker+frame*2^p.FFTSize+j.val≤T) :
    let c := fftBiplexCoreParams p
    ((fbrAt (fbsUnscrambler p (biplexCoreInitSource c plan) ins T) T (if out then 1 else 0))[
      fbrOutputFrameStart p marker+frame*2^p.FFTSize+j.val]?).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams c (c.FFTSize+1))},
        biplexUnscrambleFrame (p.FFTSize-1)
          (biplexMixedLocalTrace c q o (fbrPacked p v false) (fbrPacked p v true) shift marker)
            frame j.val out⟩ := by
  let c := fftBiplexCoreParams p
  let u := fftBiplexUnscramblerParams p
  let words := bciSourceWords c plan
  let inits := bciSourceInits c plan
  let sig := bciSignals c words inits (fbrCoreInputs p ins T) T
    (fbrPacked p v false) (fbrPacked p v true) rst c.FFTSize
  let tr := biplexCoreSyncTrace c q o (fbrPacked p v false) (fbrPacked p v true)
    shift (syncImpulse marker) c.FFTSize
  let marker' := marker+biplexCoreSyncLatency c c.FFTSize
  have ha : p.async=false := by simpa [c,fftBiplexCoreParams] using d.synchronous
  have hA : ∀ s≤T, ((fbrAt (fbsCore p (biplexCoreInitSource c plan) ins T) T 1)[s]?).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams c (p.FFTSize+1))},sig.a s⟩ := by
    intro s hs
    simpa [c,words,inits,sig,fftBiplexCoreParams] using
      (fbsCore_init_present p d plan hc q o hq ho ins T tyShift v shift rst H G s hs).2.1
  have hB : ∀ s≤T, ((fbrAt (fbsCore p (biplexCoreInitSource c plan) ins T) T 2)[s]?).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams c (p.FFTSize+1))},sig.b s⟩ := by
    intro s hs
    simpa [c,words,inits,sig,fftBiplexCoreParams] using
      (fbsCore_init_present p d plan hc q o hq ho ins T tyShift v shift rst H G s hs).2.2
  have hS : ∀ s≤T, ((fbrAt (fbsCore p (biplexCoreInitSource c plan) ins T) T 0)[s]?).getD none=
      some (syncTV (sig.sync s)) := by
    intro s hs
    simpa [c,words,inits,sig] using
      (fbsCore_init_present p d plan hc q o hq ho ins T tyShift v shift rst H G s hs).1
  have hrs : ∀ s, marker' ≤ s → s≤T → sig.sync s=syncImpulse marker' s := by
    intro s hm hs
    simpa [c,words,inits,sig,marker'] using
      fbsCore_init_signals_sync p d plan hc q o hq ho ins T tyShift v shift rst marker H G warm hr s hm hs
  have hv := fbsUnscrambler_index_history p (biplexCoreInitSource c plan) hn ha he ins T marker' frame j
    sig.sync sig.a sig.b hA hB hS hrs out (by simpa [fbrOutputFrameStart,c,u,marker'] using ht)
  let idx := 2^(p.FFTSize-1)*(if out then 1 else 0)+
    reverseBits (p.FFTSize-1) (j.val%2^(p.FFTSize-1))
  have hsize : p.FFTSize-1+1=p.FFTSize := by omega
  have hidx : idx<2^p.FFTSize := by
    have h := biplexOutputBin_lt (p.FFTSize-1) (j.val%2^(p.FFTSize-1))
      (if out then 1 else 0) (by cases out <;> decide)
    simpa [idx,biplexOutputBin,hsize,Nat.mul_comm,Nat.add_comm] using h
  let ti := marker'+1+frame*2^p.FFTSize+idx
  have hti : ti≤T := by
    have hh := ht
    dsimp only [fbrOutputFrameStart,bcuOutputFrameStart,bcuReorderMarker,u,
      fftBiplexUnscramblerParams,c,fftBiplexCoreParams] at hh
    dsimp only [ti,marker',c,fftBiplexCoreParams]
    omega
  have hb : 0<fftBiplexBusNum p := by simpa [fftBiplexCoreParams] using d.inputs_pos
  have hp := fbrCore_input_prefix p ins T hb hc tyShift v shift rst H
  have hq' : c.quantization=twiddleGeneralQuantString q := by simpa [c,fftBiplexCoreParams] using hq
  have ho' : c.overflow=twiddleGeneralOverflowString o := by simpa [c,fftBiplexCoreParams] using ho
  have hhist := bciSignals_reference_after c words inits (biplexCoreInitSource_domain c d plan)
    q o hq' ho' (fbrCoreInputs p ins T) T tyShift (fbrPacked p v false) (fbrPacked p v true)
    shift rst hp G marker (biplexCoreInitWarmup_valid c marker warm) hr c.FFTSize (Nat.le_refl _)
  have hvals := hhist.1 ti (by dsimp [ti,marker']; omega) hti
  have heq : bcuInputFrame u marker' frame sig.a sig.b idx (j.val/2^(p.FFTSize-1))=
      bcuInputFrame u marker' frame tr.a tr.b idx (j.val/2^(p.FFTSize-1)) := by
    dsimp only [bcuInputFrame,u,fftBiplexUnscramblerParams]
    by_cases hz : j.val/2^(p.FFTSize-1)=0
    · simpa only [hz,↓reduceIte,ti] using hvals.1
    · simpa only [hz,↓reduceIte,ti] using hvals.2
  have href := fbrCore_unscr_source_index p d (by omega) q o v shift marker frame j out
  dsimp only at hv href ⊢
  change ((fbrAt (fbsUnscrambler p (biplexCoreInitSource c plan) ins T) T (if out then 1 else 0))[
    fbrOutputFrameStart p marker+frame*2^p.FFTSize+j.val]?).getD none=_
  rw [show fbrOutputFrameStart p marker=bcuOutputFrameStart u marker' by rfl]
  rw [show 2^(p.FFTSize-1)*(if out then 1 else 0)+
    reverseBits (p.FFTSize-1) (j.val%2^(p.FFTSize-1))=idx by rfl] at hv
  rw [heq] at hv
  rw [←show 2^(p.FFTSize-1)*(if out then 1 else 0)+
    reverseBits (p.FFTSize-1) (j.val%2^(p.FFTSize-1))=idx by rfl] at hv
  rw [href] at hv
  exact hv

/-- The actual source-initialized core and real unscrambler sync paths emit
one genuine late marker. Earlier output pulses are unrestricted. -/
theorem fbsUnscrambler_init_sync (p : FftBiplexP)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (plan : BiplexCoreInitSourcePlan (fftBiplexCoreParams p))
    (hn : 3≤p.FFTSize) (he : p.syncEnableDefault=true)
    (hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (ins : Array FbrStream) (T : ℕ) (tyShift : Ty) (v : Bool → ℕ → ℕ → TV)
    (shift : ℕ → ℕ) (rst : ℕ → Bool) (marker : ℕ)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift rst)
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift)
    (warm : biplexCoreInitWarmup (fftBiplexCoreParams p) ≤ marker)
    (hr : ∀ t, marker ≤ t → t≤T → rst t=syncImpulse marker t)
    (t : ℕ) (hm : fbrOutputFrameStart p marker≤t+1) (ht : t≤T) :
    ((fbrAt (fbsUnscrambler p (biplexCoreInitSource (fftBiplexCoreParams p) plan) ins T) T 2)[t]?).getD none=
      some (syncTV (syncImpulse (fbrOutputFrameStart p marker-1) t)) := by
  let c := fftBiplexCoreParams p
  let sig := bciSignals c (bciSourceWords c plan) (bciSourceInits c plan)
    (fbrCoreInputs p ins T) T (fbrPacked p v false) (fbrPacked p v true) rst c.FFTSize
  let marker' := marker+biplexCoreSyncLatency c c.FFTSize
  have ha : p.async=false := by simpa [c,fftBiplexCoreParams] using d.synchronous
  have hA : ∀ s≤T, ((fbrAt (fbsCore p (biplexCoreInitSource c plan) ins T) T 1)[s]?).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams c (p.FFTSize+1))},sig.a s⟩ := by
    intro s hs
    simpa [sig,c,fftBiplexCoreParams] using
      (fbsCore_init_present p d plan hc q o hq ho ins T tyShift v shift rst H G s hs).2.1
  have hB : ∀ s≤T, ((fbrAt (fbsCore p (biplexCoreInitSource c plan) ins T) T 2)[s]?).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams c (p.FFTSize+1))},sig.b s⟩ := by
    intro s hs
    simpa [sig,c,fftBiplexCoreParams] using
      (fbsCore_init_present p d plan hc q o hq ho ins T tyShift v shift rst H G s hs).2.2
  have hS : ∀ s≤T, ((fbrAt (fbsCore p (biplexCoreInitSource c plan) ins T) T 0)[s]?).getD none=
      some (syncTV (sig.sync s)) := by
    intro s hs
    exact (fbsCore_init_present p d plan hc q o hq ho ins T tyShift v shift rst H G s hs).1
  have hrs : ∀ s, marker' ≤ s → s≤T → sig.sync s=syncImpulse marker' s := by
    intro s hs hs'
    exact fbsCore_init_signals_sync p d plan hc q o hq ho ins T tyShift v shift rst marker
      H G warm hr s hs hs'
  have hv := fbsUnscrambler_sync_history p (biplexCoreInitSource c plan) hn ha he ins T marker' t
    sig.sync sig.a sig.b hA hB hS hrs (by
      dsimp [fbrOutputFrameStart,bcuOutputFrameStart] at hm
      dsimp [marker',c]
      omega) ht
  have htime : bcuReorderMarker (fftBiplexUnscramblerParams p) marker'+1=
      fbrOutputFrameStart p marker-1 := by
    simp [fbrOutputFrameStart,bcuOutputFrameStart,marker',c]
  simpa [c,htime] using hv

end Casper.Blocks
