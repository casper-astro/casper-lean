/- Exact size-two source-model physical sync after a genuine late marker. -/
import CasperLean.Blocks.FftBiplexInitSmallValues
import CasperLean.Blocks.FftBiplexCoreSourceRun

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.FFT

/-- The actual size-two unscrambler emits the recovered marker at its real
physical sync port. Earlier sync pulses are unrestricted. -/
theorem biplexCplxUnscrambler_sem_small_sync_history (p : BiplexCplxUnscramblerP)
    (hsz : p.FFTSize=2) (ha : p.async=false) (he : p.syncEnableDefault=true)
    (fuel : ℕ) (ins : Array BcuStream) (T marker t : ℕ) (rst : ℕ → Bool)
    (hs : ∀ s≤T, (ins[2]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
    (hr : ∀ s, marker ≤ s → s≤T → rst s=syncImpulse marker s)
    (hm : bcuReorderMarker p marker+1≤t) (ht : t≤T) :
    ((Netlist.sem fuel (biplexCplxUnscrambler p) ins T)[2]?.bind (·[t]?)).getD none=
      some (syncTV (syncImpulse (bcuReorderMarker p marker+1) t)) := by
  let r := bcuHistorySmallSync p (by omega) rst
  have hsync : ∀ s≤T, (bcurAt (bcurReorder p ins T false) T 0)[s]?.getD none=
      some ⟨{w:=1,bool:=true},if r s then 1 else 0⟩ := by
    intro s hs'
    simpa [r,syncTV] using bcurReorder0_small_sync_value p (by omega) (by omega) ha he ins T s rst hs hs'
  have hv : (bcurAt (bcurBarrel1 p ins T) T 0)[t]?.getD none=
      some ⟨{w:=1,bool:=true},delayed 1 0 (fun s => if r s then 1 else 0) t⟩ :=
    bcuBarrel_run_sync p ins T _ _ _ _ _ {w:=1,bool:=true} _ hsync t ht
  have hr1 := bcuHistorySmallSync_after p (by omega) (by omega) rst marker T (t-1) hr (by omega) (by omega)
  change r (t-1)=syncImpulse (bcuReorderMarker p marker) (t-1) at hr1
  have heq : (t-1=bcuReorderMarker p marker) ↔ (t=bcuReorderMarker p marker+1) := by omega
  have hv' : (bcurAt (bcurBarrel1 p ins T) T 0)[t]?.getD none=
      some (syncTV (syncImpulse (bcuReorderMarker p marker+1) t)) := by
    simpa [delayed,show 1≤t by omega,hr1,syncTV,syncImpulse,heq] using hv
  rw [biplexCplxUnscrambler_sem_nonzero p (by omega)]
  simpa [bcurOutputs,bcurPort,runBlockStreams,bcurAt,ha] using hv'

/-- The actual size-two source-initialized FFT's physical sync follows the
true late marker through the O1 reorder and both barrel registers. Its early
sync pulses and source-resolved bank words are unrestricted. -/
theorem fftBiplexInitSource_sem_small_sync_history (p : FftBiplexP) (dr : FftBiplexRunDomain p)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (plan : BiplexCoreInitSourcePlan (fftBiplexCoreParams p))
    (hsz : p.FFTSize=2) (he : p.syncEnableDefault=true)
    (hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (fuel : ℕ) (ins : Array FbrStream) (T : ℕ) (tyShift : Ty) (v : Bool → ℕ → ℕ → TV)
    (shift : ℕ → ℕ) (rst : ℕ → Bool) (marker : ℕ)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift rst)
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift)
    (warm : biplexCoreInitWarmup (fftBiplexCoreParams p) ≤ marker)
    (hr : ∀ t, marker ≤ t → t≤T → rst t=syncImpulse marker t)
    (t : ℕ) (hm : fbrOutputFrameStart p marker≤t+1) (ht : t≤T) :
    ((Netlist.sem fuel (fftBiplexInitSource p plan) ins T)[0]?.bind (·[t]?)).getD none=
      some (syncTV (syncImpulse (fbrOutputFrameStart p marker-1) t)) := by
  let c := fftBiplexCoreParams p
  let u := fftBiplexUnscramblerParams p
  let sig := bciSignals c (bciSourceWords c plan) (bciSourceInits c plan)
    (fbrCoreInputs p ins T) T (fbrPacked p v false) (fbrPacked p v true) rst c.FFTSize
  let marker' := marker+biplexCoreSyncLatency c c.FFTSize
  let ci := biplexCoreInitSource c plan
  have ha : p.async=false := by simpa [c,fftBiplexCoreParams] using d.synchronous
  have hs : ∀ s≤T, ((fbsUnscrInputs p ci ins T)[2]?.bind (·[s]?)).getD none=some (syncTV (sig.sync s)) := by
    intro s hs'
    rw [fbsUnscrInputs_sample p ci ins T 2 s (by decide)]
    exact (fbsCore_init_present p d plan hc q o hq ho ins T tyShift v shift rst H G s hs').1
  have hrs : ∀ s, marker' ≤ s → s≤T → sig.sync s=syncImpulse marker' s := by
    intro s hs' hs''
    exact fbsCore_init_signals_sync p d plan hc q o hq ho ins T tyShift v shift rst marker
      H G warm hr s hs' hs''
  have hmarker : bcuReorderMarker u marker'+1≤t := by
    dsimp [fbrOutputFrameStart,bcuOutputFrameStart] at hm
    dsimp [u,marker',c]
    omega
  have hv := biplexCplxUnscrambler_sem_small_sync_history u
    (by simpa [u,fftBiplexUnscramblerParams] using hsz)
    (by simpa [u,fftBiplexUnscramblerParams] using ha)
    (by simpa [u,fftBiplexUnscramblerParams] using he) 64 (fbsUnscrInputs p ci ins T)
    T marker' t sig.sync hs hrs hmarker ht
  rw [fftBiplexInitSource_sem_sync p dr d plan q o hq ho fuel ins T]
  change ((fbrAt (fbsUnscrambler p ci ins T) T 2)[t]?).getD none=_
  rw [fbsUnscrambler_child_sample p ci ins T 2 t (by omega)]
  have htime : bcuReorderMarker u marker'+1=fbrOutputFrameStart p marker-1 := by
    simp [fbrOutputFrameStart,bcuOutputFrameStart,u,marker',c]
  simpa [u,htime] using hv

end Casper.Blocks
