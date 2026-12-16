/- The original feedback replay advances the optional trace one cycle at a time. -/
import CasperLean.Blocks.SyncDelayEnCompletePass
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def sdeTick (D : ℕ) (ins : Array SDRStream) (T t : ℕ) (v : SDRTrace) : Id SDRTrace :=
  forIn (List.range 18) v fun _ v => do
    let (next,changed) ← sdrPass 17 (runPrim (SyncEn.syncDelayEnDrawing D)) (runDrivers (SyncEn.syncDelayEnDrawing D)) T
      (sdeStart D ins T) sdeActive t v
    if !changed then pure (.done next) else pure (.yield next)

/-- The scheduler executes two productive scans and stops on its third. -/
theorem sdeTick_value (D : ℕ) (ins : Array SDRStream) (T t : ℕ) (ht : t≤T) :
    sdeTick D ins T t (sdeExpected D (sdeStageInput ins T) T t)=
      sdeExpected D (sdeStageInput ins T) T (t+1) := by
  have hr : List.range 18 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] := by decide
  simp [sdeTick,hr,List.forIn_cons,sdePass_first D ins T t ht,
    sdePass_second D ins T t ht,sdePass_third D ins T t ht,pure,bind]

private theorem sdr_forIn_sequence {β : Type} (xs : List ℕ) (states : ℕ → β)
    (f : ℕ → β → Id (ForInStep β))
    (h : ∀ i (hi : i<xs.length), f xs[i] (states i) = .yield (states (i+1))) :
    forIn xs (states 0) f = (pure (states xs.length) : Id β) := by
  induction xs generalizing states with
  | nil => rfl
  | cons a xs ih =>
    have h0 := h 0 (by simp)
    change f a (states 0) = .yield (states 1) at h0
    rw [List.forIn_cons,h0]
    change forIn xs ((fun i => states (i+1)) 0) f =
      (pure ((fun i => states (i+1)) xs.length) : Id β)
    apply ih (fun i => states (i+1))
    intro i hi
    have hnext := h (i+1) (by simp; omega)
    change f xs[i] (states (i+1)) = .yield (states (i+1+1)) at hnext
    exact hnext

/-- Exact full residual replay, including absent samples and changing input types. -/
theorem sdeReplay_trace (D : ℕ) (ins : Array SDRStream) (T : ℕ) :
    sdrReplay 17 (runPrim (SyncEn.syncDelayEnDrawing D)) (runDrivers (SyncEn.syncDelayEnDrawing D)) T
      (sdeStart D ins T) sdeActive = sdeExpected D (sdeStageInput ins T) T (T+1) := by
  rw [sdrReplayFactor_eq]
  unfold sdrReplayFactor
  change (forIn (List.range (T+1)) (sdrInitialTrace 17 (runPrim (SyncEn.syncDelayEnDrawing D)) T)
    (fun t v => (pure (.yield (sdeTick D ins T t v)) : Id (ForInStep SDRTrace))) : Id SDRTrace) = _
  rw [sdeExpected_initial D (sdeStageInput ins T) T]
  have hseq := sdr_forIn_sequence (List.range (T+1)) (sdeExpected D (sdeStageInput ins T) T)
    (fun t v => (pure (.yield (sdeTick D ins T t v)) : Id (ForInStep SDRTrace))) (by
      intro i hi
      have hiT : i≤T := by simpa using hi
      simp only [List.getElem_range]
      change ForInStep.yield (sdeTick D ins T i (sdeExpected D (sdeStageInput ins T) T i)) = _
      rw [sdeTick_value D ins T i hiT])
  change (forIn (List.range (T+1)) (sdeExpected D (sdeStageInput ins T) T 0)
    (fun t v => (pure (.yield (sdeTick D ins T t v)) : Id (ForInStep SDRTrace))) : Id SDRTrace) =
      (pure (sdeExpected D (sdeStageInput ins T) T (T+1)) : Id SDRTrace)
  simpa only [List.length_range] using hseq

end Casper.Blocks
