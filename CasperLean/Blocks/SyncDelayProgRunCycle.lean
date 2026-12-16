/- The original feedback replay advances the optional trace one cycle at a time. -/
import CasperLean.Blocks.SyncDelayProgRunPass
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def sdpTick (D : ℕ) (ins : Array SDRStream) (T t : ℕ) (v : SDRTrace) : Id SDRTrace :=
  forIn (List.range 10) v fun _ v => do
    let (next,changed) ← sdrPass 9 (runPrim (syncDelayProgDrawing D)) (runDrivers (syncDelayProgDrawing D)) T
      (sdpStart D ins T) sdpActive t v
    if !changed then pure (.done next) else pure (.yield next)

/-- The scheduler executes two productive scans and stops on its third. -/
theorem sdpTick_value (D : ℕ) (ins : Array SDRStream) (T t : ℕ) (ht : t≤T) :
    sdpTick D ins T t (sdpExpected D (sdpStageSync ins T) (sdpStageDelay ins T) T t)=
      sdpExpected D (sdpStageSync ins T) (sdpStageDelay ins T) T (t+1) := by
  have hr : List.range 10 = [0,1,2,3,4,5,6,7,8,9] := by decide
  simp [sdpTick,hr,List.forIn_cons,sdpPass_first D ins T t ht,
    sdpPass_second D ins T t ht,sdpPass_third D ins T t ht,pure,bind]

private theorem sdp_forIn_sequence {β : Type} (xs : List ℕ) (states : ℕ → β)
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
theorem sdpReplay_trace (D : ℕ) (ins : Array SDRStream) (T : ℕ) :
    sdrReplay 9 (runPrim (syncDelayProgDrawing D)) (runDrivers (syncDelayProgDrawing D)) T
      (sdpStart D ins T) sdpActive = sdpExpected D (sdpStageSync ins T) (sdpStageDelay ins T) T (T+1) := by
  rw [sdrReplayFactor_eq]
  unfold sdrReplayFactor
  change (forIn (List.range (T+1)) (sdrInitialTrace 9 (runPrim (syncDelayProgDrawing D)) T)
    (fun t v => (pure (.yield (sdpTick D ins T t v)) : Id (ForInStep SDRTrace))) : Id SDRTrace) = _
  rw [sdpExpected_initial D (sdpStageSync ins T) (sdpStageDelay ins T) T]
  have hseq := sdp_forIn_sequence (List.range (T+1)) (sdpExpected D (sdpStageSync ins T) (sdpStageDelay ins T) T)
    (fun t v => (pure (.yield (sdpTick D ins T t v)) : Id (ForInStep SDRTrace))) (by
      intro i hi
      have hiT : i≤T := by simpa using hi
      simp only [List.getElem_range]
      change ForInStep.yield (sdpTick D ins T i (sdpExpected D (sdpStageSync ins T) (sdpStageDelay ins T) T i)) = _
      rw [sdpTick_value D ins T i hiT])
  change (forIn (List.range (T+1)) (sdpExpected D (sdpStageSync ins T) (sdpStageDelay ins T) T 0)
    (fun t v => (pure (.yield (sdpTick D ins T t v)) : Id (ForInStep SDRTrace))) : Id SDRTrace) =
      (pure (sdpExpected D (sdpStageSync ins T) (sdpStageDelay ins T) T (T+1)) : Id SDRTrace)
  simpa only [List.length_range] using hseq

end Casper.Blocks
