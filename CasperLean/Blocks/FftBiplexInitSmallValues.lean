/- Exact size-two initialized source core and its real skewed unscrambler. -/
import CasperLean.Blocks.FftBiplexInitCoreValues
import CasperLean.Blocks.FftBiplexCoreSourceUnscrambler
import CasperLean.Blocks.BiplexCplxUnscramblerSmallFinalHistory
import CasperLean.FFT.FftBiplexNaturalFrame

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed Casper.FFT

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The actual size-two source switches use an O1 path and a one-cycle-earlier
O2 path. The latter can access the following input frame. This pure expression
records that precise source-model skew; it is not a natural-DFT assertion. -/
def fbsSmallSkewFrame (source : ℕ → ℕ → ℕ) (frame j : ℕ) (out : Bool) : ℕ :=
  let n := frame*4+j+1
  let inp := fun f i port => source (4*f+i) (if port=0 then 0 else 1)
  let a := biplexUnscrambleFirst 1 (inp frame) j false
  let b := biplexUnscrambleFirst 1 (inp (n/4)) (biplexReorderIndex 1 true (n%4)) true
  if j/2=0 then (if out then b else a) else (if out then a else b)

/-- Each sampled input of the actual late core frame is its mixed local trace;
earlier initialized contents and sync pulses are not constrained. -/
private theorem fbsSmall_input_frame (p : FftBiplexP)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (plan : BiplexCoreInitSourcePlan (fftBiplexCoreParams p)) (hsz : p.FFTSize=2)
    (hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (ins : Array FbrStream) (T : ℕ) (tyShift : Ty) (v : Bool → ℕ → ℕ → TV)
    (shift : ℕ → ℕ) (rst : ℕ → Bool) (marker frame index port : ℕ)
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift rst)
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift)
    (warm : biplexCoreInitWarmup (fftBiplexCoreParams p) ≤ marker)
    (hr : ∀ t, marker ≤ t → t≤T → rst t=syncImpulse marker t)
    (ht : biplexMachineFrameStart (fftBiplexCoreParams p) marker (fftBiplexCoreParams p).FFTSize+
      (4*frame+index)≤T) :
    let c := fftBiplexCoreParams p
    let u := fftBiplexUnscramblerParams p
    let sig := bciSignals c (bciSourceWords c plan) (bciSourceInits c plan)
      (fbrCoreInputs p ins T) T (fbrPacked p v false) (fbrPacked p v true) rst c.FFTSize
    bcuInputFrame u (marker+biplexCoreSyncLatency c c.FFTSize) frame sig.a sig.b index port=
      biplexMixedLocalTrace c q o (fbrPacked p v false) (fbrPacked p v true) shift marker c.FFTSize
        (4*frame+index) (if port=0 then 0 else 1) := by
  have h := fbsCore_init_signals_frame p d plan hc q o hq ho ins T tyShift v shift rst marker
    (4*frame+index) H G warm hr ht
  dsimp only at h ⊢
  by_cases hp : port=0
  · simpa [bcuInputFrame,fftBiplexUnscramblerParams,fftBiplexCoreParams,
      biplexMachineFrameStart,hsz,hp,Nat.mul_comm,Nat.add_assoc] using h.1
  · simpa [bcuInputFrame,fftBiplexUnscramblerParams,fftBiplexCoreParams,
      biplexMachineFrameStart,hsz,hp,Nat.mul_comm,Nat.add_assoc] using h.2

/-- The actual initialized core and original size-two unscrambler emit the
precise source-model skew frame. Its crossed end-of-frame sample is preserved,
as are all arbitrary earlier resets and source-resolved initial RAM words. -/
theorem fbsUnscrambler_init_small_frame (p : FftBiplexP)
    (d : BiplexCoreSyncDomain (fftBiplexCoreParams p))
    (plan : BiplexCoreInitSourcePlan (fftBiplexCoreParams p))
    (hsz : p.FFTSize=2) (he : p.syncEnableDefault=true)
    (hc : p.bitgrowth=true → p.inputBitWidth≤p.maxBits)
    (q : BusConvertQuant) (o : Ovf)
    (hq : p.quantization=twiddleGeneralQuantString q) (ho : p.overflow=twiddleGeneralOverflowString o)
    (ins : Array FbrStream) (T : ℕ) (tyShift : Ty) (v : Bool → ℕ → ℕ → TV)
    (shift : ℕ → ℕ) (rst : ℕ → Bool) (marker frame : ℕ) (j : Fin (2^p.FFTSize))
    (H : FftBiplexPhysicalPrefix p ins T tyShift v shift rst)
    (G : BiplexCoreSyncShiftDomain (fftBiplexCoreParams p) tyShift)
    (warm : biplexCoreInitWarmup (fftBiplexCoreParams p) ≤ marker)
    (hr : ∀ t, marker ≤ t → t≤T → rst t=syncImpulse marker t)
    (out : Bool) (ht : fbrOutputFrameStart p marker+frame*4+j.val≤T) :
    let c := fftBiplexCoreParams p
    ((fbrAt (fbsUnscrambler p (biplexCoreInitSource c plan) ins T) T (if out then 1 else 0))[
      fbrOutputFrameStart p marker+frame*4+j.val]?).getD none=
      some ⟨{w:=fsdPackedWidth (biplexCoreStageParams c (c.FFTSize+1))},
        fbsSmallSkewFrame
          (biplexMixedLocalTrace c q o (fbrPacked p v false) (fbrPacked p v true) shift marker c.FFTSize)
          frame j.val out⟩ := by
  let c := fftBiplexCoreParams p
  let u := fftBiplexUnscramblerParams p
  let sig := bciSignals c (bciSourceWords c plan) (bciSourceInits c plan)
    (fbrCoreInputs p ins T) T (fbrPacked p v false) (fbrPacked p v true) rst c.FFTSize
  let marker' := marker+biplexCoreSyncLatency c c.FFTSize
  let ty : Ty := {w:=fsdPackedWidth (biplexCoreStageParams c (c.FFTSize+1))}
  let ci := biplexCoreInitSource c plan
  have ha : p.async=false := by simpa [c,fftBiplexCoreParams] using d.synchronous
  have hA : ∀ s≤T, ((fbsUnscrInputs p ci ins T)[0]?.bind (·[s]?)).getD none=some ⟨ty,sig.a s⟩ := by
    intro s hs
    rw [fbsUnscrInputs_sample p ci ins T 0 s (by decide)]
    exact (fbsCore_init_present p d plan hc q o hq ho ins T tyShift v shift rst H G s hs).2.1
  have hB : ∀ s≤T, ((fbsUnscrInputs p ci ins T)[1]?.bind (·[s]?)).getD none=some ⟨ty,sig.b s⟩ := by
    intro s hs
    rw [fbsUnscrInputs_sample p ci ins T 1 s (by decide)]
    exact (fbsCore_init_present p d plan hc q o hq ho ins T tyShift v shift rst H G s hs).2.2
  have hS : ∀ s≤T, ((fbsUnscrInputs p ci ins T)[2]?.bind (·[s]?)).getD none=some (syncTV (sig.sync s)) := by
    intro s hs
    rw [fbsUnscrInputs_sample p ci ins T 2 s (by decide)]
    exact (fbsCore_init_present p d plan hc q o hq ho ins T tyShift v shift rst H G s hs).1
  have hrs : ∀ s, marker' ≤ s → s≤T → sig.sync s=syncImpulse marker' s := by
    intro s hs hs'
    exact fbsCore_init_signals_sync p d plan hc q o hq ho ins T tyShift v shift rst marker
      H G warm hr s hs hs'
  let j' : Fin (2^u.FFTSize) := ⟨j.val,by simp [u,fftBiplexUnscramblerParams]⟩
  have hv := biplexCplxUnscrambler_sem_small_frame_history u (by simpa [u,fftBiplexUnscramblerParams] using hsz)
    (by simpa [u,fftBiplexUnscramblerParams] using ha)
    (by simpa [u,fftBiplexUnscramblerParams] using he) 64 (fbsUnscrInputs p ci ins T) T marker' frame
    j'
    ty sig.sync sig.a sig.b hS hA hB hrs out (by simpa [u,fbrOutputFrameStart,marker',c] using ht)
  let n := frame*4+j.val+1
  let idx := biplexReorderIndex 1 true (n%4)
  have hi : idx<4 := by simpa [idx] using biplexReorderIndex_lt 1 true (n%4)
  have hn : n/4*4≤n := Nat.div_mul_le_self n 4
  have hboundA : biplexMachineFrameStart c marker c.FFTSize+(4*frame+j.val)≤T := by
    have h := ht
    dsimp only [fbrOutputFrameStart,bcuOutputFrameStart,bcuReorderMarker,fftBiplexUnscramblerParams,
      biplexMachineFrameStart,c,fftBiplexCoreParams,hsz] at h ⊢
    omega
  have hboundB : biplexMachineFrameStart c marker c.FFTSize+(4*(n/4)+idx)≤T := by
    have h := ht
    dsimp only [fbrOutputFrameStart,bcuOutputFrameStart,bcuReorderMarker,fftBiplexUnscramblerParams,
      biplexMachineFrameStart,c,fftBiplexCoreParams,hsz] at h ⊢
    dsimp [n] at hn
    omega
  let src := biplexMixedLocalTrace c q o (fbrPacked p v false) (fbrPacked p v true) shift marker c.FFTSize
  have hfa : ∀ port, bcuInputFrame u marker' frame sig.a sig.b j.val port=
      src (4*frame+j.val) (if port=0 then 0 else 1) := by
    intro port
    exact fbsSmall_input_frame p d plan hsz hc q o hq ho ins T tyShift v shift rst marker frame j.val port
      H G warm hr hboundA
  have hfb : ∀ port, bcuInputFrame u marker' (n/4) sig.a sig.b idx port=
      src (4*(n/4)+idx) (if port=0 then 0 else 1) := by
    intro port
    exact fbsSmall_input_frame p d plan hsz hc q o hq ho ins T tyShift v shift rst marker (n/4) idx port
      H G warm hr hboundB
  have hFirstA : biplexUnscrambleFirst 1 (bcuInputFrame u marker' frame sig.a sig.b) j.val false=
      biplexUnscrambleFirst 1 (fun i port => src (4*frame+i) (if port=0 then 0 else 1)) j.val false := by
    simp only [biplexUnscrambleFirst,Bool.false_eq_true,↓reduceIte]
    rw [hfa 0,hfa 1]
    rfl
  have hFirstB : biplexUnscrambleFirst 1 (bcuInputFrame u marker' (n/4) sig.a sig.b) idx true=
      biplexUnscrambleFirst 1 (fun i port => src (4*(n/4)+i) (if port=0 then 0 else 1)) idx true := by
    simp only [biplexUnscrambleFirst,↓reduceIte]
    rw [hfb 1,hfb 0]
    rfl
  dsimp only at hv ⊢
  rw [fbsUnscrambler_child_sample p ci ins T (if out then 1 else 0) _ (by cases out <;> decide)]
  have htime : fbrOutputFrameStart p marker = bcuOutputFrameStart u marker' := rfl
  rw [htime]
  change _ = some (⟨ty,fbsSmallSkewFrame src frame j.val out⟩ : TV)
  unfold fbsSmallSkewFrame
  change _ = some (⟨ty,if j.val/2=0 then
      (if out then biplexUnscrambleFirst 1 (fun i port => src (4*(n/4)+i) (if port=0 then 0 else 1)) idx true
       else biplexUnscrambleFirst 1 (fun i port => src (4*frame+i) (if port=0 then 0 else 1)) j.val false)
      else (if out then biplexUnscrambleFirst 1 (fun i port => src (4*frame+i) (if port=0 then 0 else 1)) j.val false
       else biplexUnscrambleFirst 1 (fun i port => src (4*(n/4)+i) (if port=0 then 0 else 1)) idx true)⟩ : TV)
  rw [←hFirstA,←hFirstB]
  exact hv

/-- At bin zero, the real size-two model's second output uses sample three
of the selected input frame, preserving the source-model one-cycle skew. -/
theorem fbsSmallSkewFrame_bin0 (source : ℕ → ℕ → ℕ) (frame : ℕ) :
    fbsSmallSkewFrame source frame 0 true=source (4*frame+3) 0 := by
  have hd : (frame*4+1)/4=frame := by omega
  simp [hd,fbsSmallSkewFrame,biplexUnscrambleFirst,biplexReorderIndex,biplexOutputBin,
    reverseBits,Nat.add_mod,Nat.mul_comm]

end Casper.Blocks
