/- Actual Boolean sync registers and the physical shift-word slice. -/
import CasperLean.Blocks.FftStageNSyncDistPrimitives

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def fsdSyncInput (p : FftStageNP) (rst : ℕ → Bool) : ℕ → Bool :=
  delayed (fftStageNMuxLatency p+2*fftStageNFanLatency p) false rst

/-- Both ordinary sync register paths retain the Boolean control tag. -/
theorem fsdDsync1_value (c : FftStageNSyncDistContext) (ins : Array FSDStream) (T : ℕ)
    (rst : ℕ → Bool) (hx : ∀ s ≤ T, (ins[3]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
    (t : ℕ) (ht : t ≤ T) :
    ((fsdDsync1 c ins T)[0]?.bind (·[t]?)).getD none=some (syncTV (fsdSyncInput c.p rst t)) := by
  have h := cosinRunDelay_value ins T (fftStageNMuxLatency c.p+fftStageNFanLatency c.p) true
    (fsdAt (fsdDsync0 c ins T) T 0) {w:=1,bool:=true}
    (fun s => if fsdReset c.p rst s then 1 else 0)
    (fun s hs => by simpa only [fsdAt_sample,syncTV] using fsdDsync0_value c ins T rst hx s hs) t ht
  change ((fsdDsync1 c ins T)[0]?.bind (·[t]?)).getD none=_ at h
  have he : delayed (fftStageNMuxLatency c.p+fftStageNFanLatency c.p) false (fsdReset c.p rst)=
      fsdSyncInput c.p rst := by
    rw [fsdReset,delayed_delayed]
    simp only [fsdSyncInput,show fftStageNMuxLatency c.p+fftStageNFanLatency c.p+fftStageNFanLatency c.p=
      fftStageNMuxLatency c.p+2*fftStageNFanLatency c.p by omega]
  rw [← he]
  by_cases hl : fftStageNMuxLatency c.p+fftStageNFanLatency c.p ≤ t <;>
    simpa [syncTV,delayed,hl] using h

/-- The source shift control is a Boolean one-bit slice at stage minus one,
without assumptions about the other bits or the input arithmetic tag. -/
theorem fsdSlice0_value (c : FftStageNSyncDistContext) (ins : Array FSDStream) (T : ℕ)
    (ty : Ty) (x : ℕ → ℕ) (hs : 0<c.p.FFTStage) (hw : c.p.FFTStage ≤ ty.w)
    (hx : ∀ s ≤ T, (ins[4]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩) (t : ℕ) (ht : t ≤ T) :
    ((fsdSlice0 c ins T)[0]?.bind (·[t]?)).getD none=
      some ⟨{w:=1,bool:=true},x t / 2^(c.p.FFTStage-1)%2⟩ := by
  simp [fsdSlice0,fsdStep,fsdPrim,runBlockStreams,Prim.stateful,Prim.latency,
    show t<T+1 by omega,fsdInput_sample _ _ _ _ ht,hx t ht,Prim.evalComb,Prim.sliceTy]
  exact ⟨hs,hw⟩

/-- Exact actual child boundary, before making any assumptions about butterfly data or sync. -/
def fsdButterflyInputs (p : FftStageNP) (ins : Array FSDStream) (T : ℕ) : Array FSDStream :=
  let c := fftStageNSyncDistResolved p
  #[fsdAt (fsdDelay1 c ins T) T 0,fsdAt (fsdDmux0 c ins T) T 0,
    fsdAt (fsdSyncDelay c ins T) T 0,fsdAt (fsdSlice0 c ins T) T 0]

theorem fsdButterfly_sample (p : FftStageNP) (ins : Array FSDStream) (T q t : ℕ) (hq : q<4) :
    ((fsdButterfly (fftStageNSyncDistResolved p) ins T)[q]?.bind (·[t]?)).getD none=
      ((Netlist.sem 64 (butterfly (fftStageNButterfly p)) (fsdButterflyInputs p ins T) T)[q]?.bind (·[t]?)).getD none := by
  unfold fsdButterfly fsdStep
  simp only [fsdPrim,fftStageNSyncDistResolved]
  exact run_lib_sample ins T "casper_library_ffts/butterfly_direct" (fftStageNButterflyMask p) 4 4 _ _ q t hq

end Casper.Blocks
