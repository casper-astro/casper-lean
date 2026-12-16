/- Typed primitive paths in the original synchronous BRAM FFT-stage graph. -/
import CasperLean.Blocks.FftStageNSyncBramOutput
import CasperLean.Blocks.FftStageNSyncDistPrimitives
import CasperLean.Blocks.SyncDelayRunValue

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- The BRAM branch registers sync through fanout and BRAM-alignment stages
before its resettable commutator counter. -/
def fsbReset (p : FftStageNP) (rst : ℕ → Bool) : ℕ → Bool :=
  delayed (fftStageNFanLatency p+p.bramLatency) false rst

def fsbPhase (p : FftStageNP) (rst : ℕ → Bool) : ℕ → ℕ :=
  twiddleStageTwoPhase (fftStageNDistance p+1) false (fsbReset p rst) (fun _ => false)

def fsbSelect (p : FftStageNP) (rst : ℕ → Bool) (t : ℕ) : ℕ :=
  fsbPhase p rst t / 2^(fftStageNDistance p) % 2

@[simp] theorem fsbInput_sample (ins : Array FSBStream) (T k t : ℕ) (ht : t≤T) :
    (fsbInput ins T k)[t]?.getD none=(ins[k]?.bind (·[t]?)).getD none := by
  simp [fsbInput,show t<T+1 by omega]

@[simp] theorem fsbAt_sample (outs : FSBOutputs) (T q t : ℕ) :
    (fsbAt outs T q)[t]?.getD none=(outs[q]?.bind (·[t]?)).getD none :=
  run_sample_default outs q T t

theorem fsbDin0_value (c : FftStageNSyncBramContext) (ins : Array FSBStream) (T : ℕ)
    (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩) (t : ℕ) (ht : t≤T) :
    ((fsbDin0 c ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨ty,delayed (fftStageNFanLatency c.p) 0 x t⟩ := by
  exact cosinRunDelay_value ins T _ true _ ty x
    (fun s hs => by simpa only [fsbInput_sample _ _ _ _ hs] using hx s hs) t ht

/-- The A input has an additional BRAM-latency register in this branch. -/
theorem fsbDin1_value (c : FftStageNSyncBramContext) (ins : Array FSBStream) (T : ℕ)
    (ty : Ty) (x : ℕ → ℕ)
    (hx : ∀ s≤T, (ins[0]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩) (t : ℕ) (ht : t≤T) :
    ((fsbDin1 c ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨ty,delayed (fftStageNFanLatency c.p+c.p.bramLatency) 0 x t⟩ := by
  have h := cosinRunDelay_value ins T c.p.bramLatency true (fsbAt (fsbDin0 c ins T) T 0)
    ty (delayed (fftStageNFanLatency c.p) 0 x)
    (fun s hs => by simpa only [fsbAt_sample] using fsbDin0_value c ins T ty x hx s hs) t ht
  change ((fsbDin1 c ins T)[0]?.bind (·[t]?)).getD none=_ at h
  simpa only [delayed_delayed,Nat.add_comm] using h

theorem fsbDsync0_value (c : FftStageNSyncBramContext) (ins : Array FSBStream) (T : ℕ)
    (rst : ℕ → Bool) (hx : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
    (t : ℕ) (ht : t≤T) :
    ((fsbDsync0 c ins T)[0]?.bind (·[t]?)).getD none=
      some (syncTV (delayed (fftStageNFanLatency c.p) false rst t)) := by
  have h := cosinRunDelay_value ins T (fftStageNFanLatency c.p) true (fsbInput ins T 3)
    {w:=1,bool:=true} (fun s => if rst s then 1 else 0)
    (fun s hs => by simpa only [fsbInput_sample _ _ _ _ hs,syncTV] using hx s hs) t ht
  change ((fsbDsync0 c ins T)[0]?.bind (·[t]?)).getD none=_ at h
  by_cases hl : fftStageNFanLatency c.p≤t <;> simpa [syncTV,delayed,hl] using h

theorem fsbDsync2_value (c : FftStageNSyncBramContext) (ins : Array FSBStream) (T : ℕ)
    (rst : ℕ → Bool) (hx : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
    (t : ℕ) (ht : t≤T) :
    ((fsbDsync2 c ins T)[0]?.bind (·[t]?)).getD none=some (syncTV (fsbReset c.p rst t)) := by
  have h := cosinRunDelay_value ins T c.p.bramLatency true (fsbAt (fsbDsync0 c ins T) T 0)
    {w:=1,bool:=true} (fun s => if delayed (fftStageNFanLatency c.p) false rst s then 1 else 0)
    (fun s hs => by simpa only [fsbAt_sample,syncTV] using fsbDsync0_value c ins T rst hx s hs) t ht
  change ((fsbDsync2 c ins T)[0]?.bind (·[t]?)).getD none=_ at h
  have he : delayed c.p.bramLatency false (delayed (fftStageNFanLatency c.p) false rst)=fsbReset c.p rst := by
    simp [fsbReset,delayed_delayed,Nat.add_comm]
  rw [← he]
  by_cases hl : c.p.bramLatency≤t <;> simpa [syncTV,delayed,hl] using h

/-- Original resettable pre-update counter and its actual physical MSB selector. -/
theorem fsbCounter_value (c : FftStageNSyncBramContext) (ins : Array FSBStream) (T : ℕ)
    (rst : ℕ → Bool) (hx : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
    (t : ℕ) (ht : t≤T) :
    ((fsbCounter c ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=fftStageNDistance c.p+1},fsbPhase c.p rst t⟩ := by
  unfold fsbCounter fsbStep
  rw [show fsbPrim c .counter=.counter {w:=fftStageNDistance c.p+1,rst:=true,en:=false} from rfl,
    twiddleStageTwoCounter_sample _ _ _ _ ht]
  apply fsdCounter_trace_value _ {w:=1,bool:=true} (fsbReset c.p rst)
  intro s hs
  simp only [List.map_cons,List.map_nil,fsbAt_sample]
  rw [fsbDsync2_value c ins T rst hx s (by omega)]
  rfl

theorem fsbSlice1_value (c : FftStageNSyncBramContext) (ins : Array FSBStream) (T : ℕ)
    (rst : ℕ → Bool) (hx : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
    (t : ℕ) (ht : t≤T) :
    ((fsbSlice1 c ins T)[0]?.bind (·[t]?)).getD none=some ⟨{w:=1},fsbSelect c.p rst t⟩ := by
  have h := fsbCounter_value c ins T rst hx t ht
  unfold fsbSlice1 fsbStep
  simp [fsbPrim,runBlockStreams,Prim.stateful,Prim.latency,show t<T+1 by omega,
    fsbAt_sample,h,Prim.evalComb,Prim.sliceTy,fsbSelect]

theorem fsbSelect_lt (p : FftStageNP) (rst : ℕ → Bool) (t : ℕ) : fsbSelect p rst t<2 :=
  Nat.mod_lt _ (by omega)

/-- Both BRAM address counters are free-running modulo the physical depth. -/
theorem fsbAddress_trace (w t : ℕ) :
    twiddleStageTwoCounterTrace {w:=w,en:=false} (fun _ => []) t=some ⟨{w:=w},t%2^w⟩ := by
  induction t with
  | zero => simp [twiddleStageTwoCounterTrace,Prim.initState]
  | succ t ih => simp [twiddleStageTwoCounterTrace,ih,Prim.stepState,Nat.add_mod]

theorem fsbAddr0_value (c : FftStageNSyncBramContext) (ins : Array FSBStream) (T t : ℕ) (ht : t≤T) :
    ((fsbAddr0 c ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=fftStageNDistance c.p},t%fftStageNDepth c.p⟩ := by
  unfold fsbAddr0 fsbStep
  rw [show fsbPrim c .addr0=.counter {w:=fftStageNDistance c.p,en:=false} from rfl,
    twiddleStageTwoCounter_sample _ _ _ _ ht]
  simpa [fftStageNDepth] using fsbAddress_trace (fftStageNDistance c.p) t

theorem fsbAddr1_value (c : FftStageNSyncBramContext) (ins : Array FSBStream) (T t : ℕ) (ht : t≤T) :
    ((fsbAddr1 c ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=fftStageNDistance c.p},t%fftStageNDepth c.p⟩ := by
  simpa [fsbAddr0,fsbAddr1,fsbStep,fsbPrim] using fsbAddr0_value c ins T t ht

theorem fsbWe0_value (c : FftStageNSyncBramContext) (ins : Array FSBStream) (T t : ℕ) (ht : t≤T) :
    ((fsbWe0 c ins T)[0]?.bind (·[t]?)).getD none=some (syncTV true) := by
  simp [fsbWe0,fsbStep,fsbPrim,runBlockStreams,Prim.stateful,Prim.latency,
    Prim.evalComb,fit,lo,hi,toBits,syncTV,show t<T+1 by omega]

theorem fsbWe1_value (c : FftStageNSyncBramContext) (ins : Array FSBStream) (T t : ℕ) (ht : t≤T) :
    ((fsbWe1 c ins T)[0]?.bind (·[t]?)).getD none=some (syncTV true) := by
  simpa [fsbWe0,fsbWe1,fsbStep,fsbPrim] using fsbWe0_value c ins T t ht

end Casper.Blocks
