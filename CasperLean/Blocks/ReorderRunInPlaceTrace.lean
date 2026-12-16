import CasperLean.Blocks.ReorderRunInPlaceStart
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Only these nine vertices are visited by the residual replay, in original source order. -/
def reorderInPlaceActiveNodes (bramMap : Bool) : List ℕ :=
  [16,17,18,19,26,28,29,32+reorderInPlaceExtra bramMap,33+reorderInPlaceExtra bramMap]

def reorderInPlacePass (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ) (v : SDRTrace) : Id (SDRTrace × Bool) :=
  forIn (reorderInPlaceActiveNodes bramMap) (v,false) fun i acc =>
    sdrVisit (runPrim (reorderSyncInPlaceRaw map ml bl fl bramMap))
      (reorderInPlaceDrivers bramMap) T (reorderInPlaceStart map ml bl fl bramMap ins T)
      (reorderInPlaceActive bramMap) t acc i

private theorem ripVisit_inactive (prim : ℕ → Prim) (drv : SDRDrivers) (T : ℕ) (st : RunState)
    (R : Array Bool) (t : ℕ) (acc : SDRTrace × Bool) (i : ℕ) (hi : R[i]! = false) :
    sdrVisit prim drv T st R t acc i = .yield acc := by
  rcases acc with ⟨v,ch⟩
  simp [sdrVisit,hi]

theorem reorderInPlacePass_eq (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ) (v : SDRTrace) :
    sdrPass (34+reorderInPlaceExtra bramMap)
      (runPrim (reorderSyncInPlaceRaw map ml bl fl bramMap))
      (runDrivers (reorderSyncInPlaceRaw map ml bl fl bramMap)) T
      (reorderInPlaceStart map ml bl fl bramMap ins T) (reorderInPlaceActive bramMap) t v =
      reorderInPlacePass map ml bl fl bramMap ins T t v := by
  rw [reorderSyncInPlaceRaw_drivers]
  cases bramMap <;>
    simp [sdrPass,reorderInPlacePass,reorderInPlaceActiveNodes,reorderInPlaceExtra,
      List.range_succ,List.forIn_cons,List.forIn_nil,ripVisit_inactive,
      reorderInPlaceActive,pure,bind]



/-- One source cycle uses the unchanged n+1 pass budget and stops on the first
inert pass. Each pass visits exactly the residual nodes in source order. -/
def reorderInPlaceTick (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ) (v : SDRTrace) : Id SDRTrace :=
  forIn (List.range (34+reorderInPlaceExtra bramMap+1)) v fun _ v => do
    let (next,changed) ← reorderInPlacePass map ml bl fl bramMap ins T t v
    if !changed then pure (.done next) else pure (.yield next)

/-- Exact clock-by-clock residual trace. The outer option distinguishes not yet
computed from a computed missing sample; no productivity assumption is made. -/
def reorderInPlaceTrace (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) : ℕ → SDRTrace
  | 0 => sdrInitialTrace (34+reorderInPlaceExtra bramMap)
      (runPrim (reorderSyncInPlaceRaw map ml bl fl bramMap)) T
  | t+1 => reorderInPlaceTick map ml bl fl bramMap ins T t
      (reorderInPlaceTrace map ml bl fl bramMap ins T t)

private theorem rip_forIn_sequence {β : Type} (xs : List ℕ) (states : ℕ → β)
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

/-- The independent per-cycle recursion is the original residual replay for
both source layouts, all latencies and arbitrary optional/type-varying inputs. -/
theorem reorderInPlaceReplay_trace (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    sdrReplay (34+reorderInPlaceExtra bramMap)
      (runPrim (reorderSyncInPlaceRaw map ml bl fl bramMap))
      (runDrivers (reorderSyncInPlaceRaw map ml bl fl bramMap)) T
      (reorderInPlaceStart map ml bl fl bramMap ins T) (reorderInPlaceActive bramMap) =
      reorderInPlaceTrace map ml bl fl bramMap ins T (T+1) := by
  rw [sdrReplayFactor_eq]
  unfold sdrReplayFactor
  simp only [reorderInPlacePass_eq]
  change (forIn (List.range (T+1)) (reorderInPlaceTrace map ml bl fl bramMap ins T 0)
    (fun t v => (pure (.yield (reorderInPlaceTick map ml bl fl bramMap ins T t v)) :
      Id (ForInStep SDRTrace))) : Id SDRTrace) = _
  have h := rip_forIn_sequence (List.range (T+1))
    (reorderInPlaceTrace map ml bl fl bramMap ins T)
    (fun t v => (pure (.yield (reorderInPlaceTick map ml bl fl bramMap ins T t v)) :
      Id (ForInStep SDRTrace))) (by
        intro i hi
        simp only [List.getElem_range,reorderInPlaceTrace]
        rfl)
  simpa only [List.length_range,pure] using h

end Casper.Blocks
