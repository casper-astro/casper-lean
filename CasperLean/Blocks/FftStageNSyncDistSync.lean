/- Actual cyclic sync_delay child at the distributed FFT-stage boundary. -/
import CasperLean.Blocks.FftStageNSyncDistFits
import CasperLean.Blocks.SyncDelayRunValue

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- The stage's real sync pulse sequence. Reloads retain the source countdown
behavior; this is not replaced by an unconditional ordinary input delay. -/
def fsdSync (p : FftStageNP) (rst : ℕ → Bool) : ℕ → Bool :=
  syncOutput (fftStageNDepth p) (fsdSyncInput p rst)

/-- The actual feedback scheduler of the nested child produces Boolean sync. -/
theorem fsdSyncDelay_value (p : FftStageNP) (ins : Array FSDStream) (T : ℕ)
    (rst : ℕ → Bool) (hx : ∀ s ≤ T, (ins[3]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
    (t : ℕ) (ht : t ≤ T) :
    ((fsdSyncDelay (fftStageNSyncDistResolved p) ins T)[0]?.bind (·[t]?)).getD none=
      some (syncTV (fsdSync p rst t)) := by
  have h := syncDelay_sem_value (fftStageNDepth p) 64 T t
    #[fsdAt (fsdDsync1 (fftStageNSyncDistResolved p) ins T) T 0] (fsdSyncInput p rst) ht
    (fun s hs => by simpa [fftStageNSyncDistResolved] using
      fsdDsync1_value (fftStageNSyncDistResolved p) ins T rst hx s hs)
  unfold fsdSyncDelay fsdStep
  simp only [fsdPrim,fftStageNSyncDistResolved]
  rw [run_lib_sample _ _ _ _ _ _ _ _ 0 t (by omega)]
  exact h

/-- The actual butterfly reset port, including its Boolean metadata. -/
theorem fsdButterflyInputs_sync (p : FftStageNP) (ins : Array FSDStream) (T : ℕ)
    (rst : ℕ → Bool) (hx : ∀ s ≤ T, (ins[3]?.bind (·[s]?)).getD none=some (syncTV (rst s)))
    (t : ℕ) (ht : t ≤ T) :
    ((fsdButterflyInputs p ins T)[2]?.bind (·[t]?)).getD none=some (syncTV (fsdSync p rst t)) := by
  simpa [fsdButterflyInputs] using fsdSyncDelay_value p ins T rst hx t ht

/-- The physical stage shift word is sliced to the one Boolean shift control. -/
theorem fsdButterflyInputs_shift (p : FftStageNP) (ins : Array FSDStream) (T : ℕ)
    (ty : Ty) (x : ℕ → ℕ) (hs : 0<p.FFTStage) (hw : p.FFTStage ≤ ty.w)
    (hx : ∀ s ≤ T, (ins[4]?.bind (·[s]?)).getD none=some ⟨ty,x s⟩) (t : ℕ) (ht : t ≤ T) :
    ((fsdButterflyInputs p ins T)[3]?.bind (·[t]?)).getD none=
      some ⟨{w:=1,bool:=true},x t / 2^(p.FFTStage-1)%2⟩ := by
  simpa [fsdButterflyInputs,fftStageNSyncDistResolved] using
    fsdSlice0_value (fftStageNSyncDistResolved p) ins T ty x hs hw hx t ht

end Casper.Blocks
