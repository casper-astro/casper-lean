/- Every finite prefix of the actual residual replay follows the primitive trace. -/
import CasperLean.Blocks.PulseExtRunPass

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def perTick (w L : ℕ) (ins : Array SDRStream) (T t : ℕ) (v : SDRTrace) : Id SDRTrace :=
  forIn (List.range 10) v fun _ v => do
    let (next,changed) ← sdrPass 9 (runPrim (pulseExtDrawing w L))
      (runDrivers (pulseExtDrawing w L)) T (perStart w L ins T) perActive t v
    if !changed then pure (.done next) else pure (.yield next)

/-- One productive scan followed by its checked fixed point. -/
theorem perTick_value (w L : ℕ) (ins : Array SDRStream) (T t : ℕ) (ht : t ≤ T) :
    perTick w L ins T t (perExpected w L (perStageEdge ins T) (perStageActive ins T) T t) =
      perExpected w L (perStageEdge ins T) (perStageActive ins T) T (t+1) := by
  have hr : List.range 10 = [0,1,2,3,4,5,6,7,8,9] := by decide
  simp [perTick, hr, List.forIn_cons, perPass_first w L ins T t ht,
    perPass_second w L ins T t ht, pure, bind]

theorem per_forIn_sequence {β : Type} (xs : List ℕ) (states : ℕ → β)
    (f : ℕ → β → Id (ForInStep β))
    (h : ∀ i (hi : i < xs.length), f xs[i] (states i) = .yield (states (i+1))) :
    forIn xs (states 0) f = (pure (states xs.length) : Id β) := by
  induction xs generalizing states with
  | nil => rfl
  | cons a xs ih =>
    have h0 := h 0 (by simp)
    change f a (states 0) = .yield (states 1) at h0
    rw [List.forIn_cons, h0]
    change forIn xs ((fun i => states (i+1)) 0) f =
      (pure ((fun i => states (i+1)) xs.length) : Id β)
    apply ih (fun i => states (i+1))
    intro i hi
    have hnext := h (i+1) (by simp; omega)
    change f xs[i] (states (i+1)) = .yield (states (i+1+1)) at hnext
    exact hnext

/-- All horizon lengths, including horizon zero, and arbitrary optional words. -/
theorem perReplay_trace (w L : ℕ) (ins : Array SDRStream) (T : ℕ) :
    sdrReplay 9 (runPrim (pulseExtDrawing w L)) (runDrivers (pulseExtDrawing w L)) T
      (perStart w L ins T) perActive =
      perExpected w L (perStageEdge ins T) (perStageActive ins T) T (T+1) := by
  rw [sdrReplayFactor_eq]
  unfold sdrReplayFactor
  change (forIn (List.range (T+1)) (sdrInitialTrace 9 (runPrim (pulseExtDrawing w L)) T)
    (fun t v => (pure (.yield (perTick w L ins T t v)) : Id (ForInStep SDRTrace))) : Id SDRTrace) = _
  rw [perExpected_initial w L (perStageEdge ins T) (perStageActive ins T) T]
  have hseq := per_forIn_sequence (List.range (T+1))
    (perExpected w L (perStageEdge ins T) (perStageActive ins T) T)
    (fun t v => (pure (.yield (perTick w L ins T t v)) : Id (ForInStep SDRTrace))) (by
      intro i hi
      have hiT : i ≤ T := by
        simp only [List.length_range] at hi
        omega
      simp only [List.getElem_range]
      change ForInStep.yield (perTick w L ins T i
        (perExpected w L (perStageEdge ins T) (perStageActive ins T) T i)) = _
      rw [perTick_value w L ins T i hiT])
  change (forIn (List.range (T+1)) (perExpected w L (perStageEdge ins T) (perStageActive ins T) T 0)
    (fun t v => (pure (.yield (perTick w L ins T t v)) : Id (ForInStep SDRTrace))) : Id SDRTrace) =
      (pure (perExpected w L (perStageEdge ins T) (perStageActive ins T) T (T+1)) : Id SDRTrace)
  simpa only [List.length_range] using hseq

end Casper.Blocks
