/- Distributed-stage control after arbitrary earlier reset history. -/
import CasperLean.Blocks.FftStageNSyncBramInitSharpPhysical

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- After its finite countdown flush, the actual distributed sync child
forgets any earlier reset differences. -/
theorem fsdInit_sync_suffix (p : FftStageNP) (x y : ℕ → Bool) (C T t : ℕ)
    (h : ∀ s, C ≤ s → s≤T → x s=y s) (ht : t≤T)
    (hc : C+(fftStageNMuxLatency p+2*fftStageNFanLatency p)+fftStageNDepth p≤t) :
    fsdSync p x t=fsdSync p y t := by
  let L := fftStageNMuxLatency p+2*fftStageNFanLatency p
  have he : ∀ s, C+L ≤ s → s≤T → fsdSyncInput p x s=fsdSyncInput p y s := by
    intro s hs hst
    exact fsbInit_delayed_suffix L C T s false x y h hst hs
  exact fsbInit_syncOutput_suffix (fftStageNDepth p) (C+L) T t
    (fsdSyncInput p x) (fsdSyncInput p y) he ht hc

/-- The real distributed counter is synchronized after the common reset
passes its physical fanout register. -/
theorem fsdInit_phase_after_reset (p : FftStageNP) (x y : ℕ → Bool) (C T t0 t : ℕ)
    (h : ∀ s, C ≤ s → s≤T → x s=y s) (hp : x t0=true) (h0 : C≤t0)
    (ht : t≤T) (hc : t0+fftStageNFanLatency p+1≤t) :
    fsdPhase p x t=fsdPhase p y t := by
  let L := fftStageNFanLatency p
  let R := t0+L
  have he : ∀ s, R ≤ s → s≤T → fsdReset p x s=fsdReset p y s := by
    intro s hs hst
    exact fsbInit_delayed_suffix L C T s false x y h hst (by dsimp [R] at hs; omega)
  have hr : fsdReset p x R=true := by simp [fsdReset,R,L,delayed,hp]
  exact fsbInit_phase_common_reset (fftStageNDistance p+1) (fsdReset p x) (fsdReset p y)
    R T t he hr ht (by dsimp [R,L]; omega)

theorem fsdInit_select_after_reset (p : FftStageNP) (x y : ℕ → Bool) (C T t0 t : ℕ)
    (h : ∀ s, C ≤ s → s≤T → x s=y s) (hp : x t0=true) (h0 : C≤t0)
    (ht : t≤T) (hc : t0+fftStageNFanLatency p+1≤t) :
    fsdSelect p x t=fsdSelect p y t := by
  simp [fsdSelect,fsdInit_phase_after_reset p x y C T t0 t h hp h0 ht hc]

def fsdInitMarker (p : FftStageNP) (t0 : ℕ) : ℕ :=
  t0+fftStageNMuxLatency p+2*fftStageNFanLatency p+fftStageNDepth p

/-- At and after the later marker, the source cyclic sync has the same actual
isolated pulse as its reference despite any prior history. -/
theorem fsdInit_sync_history (p : FftStageNP) (rst : ℕ → Bool) (C T t0 : ℕ)
    (hr : ∀ s, C ≤ s → s≤T → rst s=syncImpulse t0 s) (hC : C≤t0) :
    (∀ s, fsdInitMarker p t0 ≤ s → s≤T → fsdSync p rst s=fsdSync p (syncImpulse t0) s) ∧
    (fsdInitMarker p t0≤T → fsdSync p rst (fsdInitMarker p t0)=true) := by
  have he : ∀ s, fsdInitMarker p t0 ≤ s → s≤T → fsdSync p rst s=fsdSync p (syncImpulse t0) s := by
    intro s hs hst
    exact fsdInit_sync_suffix p rst (syncImpulse t0) C T s hr hst (by dsimp [fsdInitMarker] at hs; omega)
  refine ⟨he,?_⟩
  intro ht
  rw [he _ (by omega) ht,fsdSync_impulse]
  simp [fsdInitMarker]

end Casper.Blocks
