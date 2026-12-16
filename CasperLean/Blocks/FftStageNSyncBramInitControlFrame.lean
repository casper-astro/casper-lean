/- Stage counter and sync histories after a later common physical reset. -/
import CasperLean.Blocks.FftStageNSyncBramInitControlCausality

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

/-- A fixed register delay preserves equality once the entire selected sample
lies in the common suffix. -/
theorem fsbInit_delayed_suffix {α : Type} (L C T t : ℕ) (zero : α)
    (x y : ℕ → α) (h : ∀ s, C ≤ s → s≤T → x s=y s) (ht : t≤T) (hc : C+L≤t) :
    delayed L zero x t=delayed L zero y t := by
  have hl : L≤t := by omega
  simp [delayed,hl,h (t-L) (by omega) (by omega)]

/-- Once all old countdown state has drained, the real BRAM sync-delay output
for two reset histories is equal, without constraining their earlier pulses. -/
theorem fsbInit_bram_sync_suffix (p : FftStageNP) (x y : ℕ → Bool) (C T t : ℕ)
    (h : ∀ s, C ≤ s → s≤T → x s=y s) (ht : t≤T)
    (hc : C+(fftStageNMuxLatency p+2*fftStageNFanLatency p+2*p.bramLatency)+fftStageNDepth p≤t) :
    fsbSync p x t=fsbSync p y t := by
  let L := fftStageNMuxLatency p+2*fftStageNFanLatency p+2*p.bramLatency
  have he : ∀ s, C+L ≤ s → s≤T → fsbSyncInput p x s=fsbSyncInput p y s := by
    intro s hs hst
    exact fsbInit_delayed_suffix L C T s false x y h hst hs
  exact fsbInit_syncOutput_suffix (fftStageNDepth p) (C+L) T t
    (fsbSyncInput p x) (fsbSyncInput p y) he ht hc

/-- An isolated source marker following an arbitrary prior reset history
re-establishes the actual BRAM sync pulse after the bounded countdown flush. -/
theorem fsbInit_bram_sync_isolated (p : FftStageNP) (rst : ℕ → Bool) (C T t0 t : ℕ)
    (h : ∀ s, C ≤ s → s≤T → rst s=syncImpulse t0 s) (ht : t≤T)
    (hc : C+(fftStageNMuxLatency p+2*fftStageNFanLatency p+2*p.bramLatency)+fftStageNDepth p≤t) :
    fsbSync p rst t=decide (t=t0+fftStageNMuxLatency p+2*fftStageNFanLatency p+
      2*p.bramLatency+fftStageNDepth p) := by
  rw [fsbInit_bram_sync_suffix p rst (syncImpulse t0) C T t h ht hc,fsbSync_impulse]

/-- A common real input reset forces the commutator phase counters to agree
from their next cycle onward, even when old histories differ. -/
theorem fsbInit_bram_phase_after_reset (p : FftStageNP) (x y : ℕ → Bool) (C T t0 t : ℕ)
    (h : ∀ s, C ≤ s → s≤T → x s=y s) (hp : x t0=true) (h0 : C≤t0)
    (ht : t≤T) (hc : t0+fftStageNFanLatency p+p.bramLatency+1≤t) :
    fsbPhase p x t=fsbPhase p y t := by
  let L := fftStageNFanLatency p+p.bramLatency
  let R := t0+L
  have he : ∀ s, R ≤ s → s≤T → fsbReset p x s=fsbReset p y s := by
    intro s hs hst
    exact fsbInit_delayed_suffix L C T s false x y h hst (by dsimp [R] at hs; omega)
  have hr : fsbReset p x R=true := by
    simp [fsbReset,R,L,delayed,hp]
  exact fsbInit_phase_common_reset (fftStageNDistance p+1) (fsbReset p x) (fsbReset p y)
    R T t he hr ht (by dsimp [R,L]; omega)

/-- The actual high counter bit, and therefore the two source muxes, are
synchronized after the shared physical reset. -/
theorem fsbInit_bram_select_after_reset (p : FftStageNP) (x y : ℕ → Bool) (C T t0 t : ℕ)
    (h : ∀ s, C ≤ s → s≤T → x s=y s) (hp : x t0=true) (h0 : C≤t0)
    (ht : t≤T) (hc : t0+fftStageNFanLatency p+p.bramLatency+1≤t) :
    fsbSelect p x t=fsbSelect p y t := by
  simp [fsbSelect,fsbInit_bram_phase_after_reset p x y C T t0 t h hp h0 ht hc]

end Casper.Blocks
