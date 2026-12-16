/- Actual Boolean sync and shift paths in the synchronous BRAM stage. -/
import CasperLean.Blocks.FftStageNSyncBramPrimitives

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Source sync registers add mux latency and two copies of each fanout and
BRAM alignment latency before the cyclic sync-delay child. -/
def fsbSyncInput (p : FftStageNP) (rst : ℕ → Bool) : ℕ → Bool :=
  delayed (fftStageNMuxLatency p+2*fftStageNFanLatency p+2*p.bramLatency) false rst

def fsbSync (p : FftStageNP) (rst : ℕ → Bool) : ℕ → Bool :=
  syncOutput (fftStageNDepth p) (fsbSyncInput p rst)

theorem fsbDsync1_value (c : FftStageNSyncBramContext) (ins : Array FSBStream) (T : ℕ)
    (rst : ℕ → Bool) (hx : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
    (t : ℕ) (ht : t≤T) :
    ((fsbDsync1 c ins T)[0]?.bind (·[t]?)).getD none=some (syncTV (fsbSyncInput c.p rst t)) := by
  have h := cosinRunDelay_value ins T (fftStageNMuxLatency c.p+fftStageNFanLatency c.p+c.p.bramLatency) true
    (fsbAt (fsbDsync2 c ins T) T 0) {w:=1,bool:=true}
    (fun s => if fsbReset c.p rst s then 1 else 0)
    (fun s hs => by simpa only [fsbAt_sample,syncTV] using fsbDsync2_value c ins T rst hx s hs) t ht
  change ((fsbDsync1 c ins T)[0]?.bind (·[t]?)).getD none=_ at h
  have he : delayed (fftStageNMuxLatency c.p+fftStageNFanLatency c.p+c.p.bramLatency) false
      (fsbReset c.p rst)=fsbSyncInput c.p rst := by
    rw [fsbReset,delayed_delayed]
    simp only [fsbSyncInput,show fftStageNMuxLatency c.p+fftStageNFanLatency c.p+c.p.bramLatency+
      (fftStageNFanLatency c.p+c.p.bramLatency)=
      fftStageNMuxLatency c.p+2*fftStageNFanLatency c.p+2*c.p.bramLatency by omega]
  rw [← he]
  by_cases hl : fftStageNMuxLatency c.p+fftStageNFanLatency c.p+c.p.bramLatency≤t <;>
    simpa [syncTV,delayed,hl] using h

/-- The real feedback runner preserves the source countdown, including reloads. -/
theorem fsbSyncDelay_value (p : FftStageNP) (ins : Array FSBStream) (T : ℕ)
    (rst : ℕ → Bool) (hx : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
    (t : ℕ) (ht : t≤T) :
    ((fsbSyncDelay (fftStageNSyncBramResolved p) ins T)[0]?.bind (·[t]?)).getD none=
      some (syncTV (fsbSync p rst t)) := by
  have h := syncDelay_sem_value (fftStageNDepth p) 64 T t
    #[fsbAt (fsbDsync1 (fftStageNSyncBramResolved p) ins T) T 0] (fsbSyncInput p rst) ht
    (fun s hs => by simpa [fftStageNSyncBramResolved] using
      fsbDsync1_value (fftStageNSyncBramResolved p) ins T rst hx s hs)
  unfold fsbSyncDelay fsbStep
  simp only [fsbPrim,fftStageNSyncBramResolved]
  rw [run_lib_sample _ _ _ _ _ _ _ _ 0 t (by omega)]
  exact h

/-- The source shift slice is Boolean, independently of the input arithmetic type. -/
theorem fsbSlice0_value (c : FftStageNSyncBramContext) (ins : Array FSBStream) (T : ℕ)
    (ty : Ty) (x : ℕ → ℕ) (hs : 0<c.p.FFTStage) (hw : c.p.FFTStage≤ty.w)
    (hx : ∀ s≤T, (ins[4]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩) (t : ℕ) (ht : t≤T) :
    ((fsbSlice0 c ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=1,bool:=true},x t / 2^(c.p.FFTStage-1)%2⟩ := by
  simp [fsbSlice0,fsbStep,fsbPrim,runBlockStreams,Prim.stateful,Prim.latency,
    show t<T+1 by omega,fsbInput_sample _ _ _ _ ht,hx t ht,Prim.evalComb,Prim.sliceTy]
  exact ⟨hs,hw⟩

/-- The exact four input streams consumed by the original butterfly library. -/
def fsbButterflyInputs (p : FftStageNP) (ins : Array FSBStream) (T : ℕ) : Array FSBStream :=
  let c := fftStageNSyncBramResolved p
  #[fsbAt (fsbDelay1 c ins T) T 0,fsbAt (fsbDmux0 c ins T) T 0,
    fsbAt (fsbSyncDelay c ins T) T 0,fsbAt (fsbSlice0 c ins T) T 0]

theorem fsbButterfly_sample (p : FftStageNP) (ins : Array FSBStream) (T q t : ℕ) (hq : q<4) :
    ((fsbButterfly (fftStageNSyncBramResolved p) ins T)[q]?.bind (·[t]?)).getD none=
      ((Netlist.sem 64 (butterfly (fftStageNButterfly p)) (fsbButterflyInputs p ins T) T)[q]?.bind
        (·[t]?)).getD none := by
  unfold fsbButterfly fsbStep
  simp only [fsbPrim,fftStageNSyncBramResolved]
  exact run_lib_sample ins T "casper_library_ffts/butterfly_direct" (fftStageNButterflyMask p) 4 4 _ _ q t hq

theorem fsbButterflyInputs_sync (p : FftStageNP) (ins : Array FSBStream) (T : ℕ)
    (rst : ℕ → Bool) (hx : ∀ s≤T, (ins[3]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
    (t : ℕ) (ht : t≤T) :
    ((fsbButterflyInputs p ins T)[2]?.bind (·[t]?)).getD none=some (syncTV (fsbSync p rst t)) := by
  simpa [fsbButterflyInputs] using fsbSyncDelay_value p ins T rst hx t ht

theorem fsbButterflyInputs_shift (p : FftStageNP) (ins : Array FSBStream) (T : ℕ)
    (ty : Ty) (x : ℕ → ℕ) (hs : 0<p.FFTStage) (hw : p.FFTStage≤ty.w)
    (hx : ∀ s≤T, (ins[4]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩) (t : ℕ) (ht : t≤T) :
    ((fsbButterflyInputs p ins T)[3]?.bind (·[t]?)).getD none=
      some ⟨{w:=1,bool:=true},x t / 2^(p.FFTStage-1)%2⟩ := by
  simpa [fsbButterflyInputs,fftStageNSyncBramResolved] using
    fsbSlice0_value (fftStageNSyncBramResolved p) ins T ty x hs hw hx t ht

end Casper.Blocks
