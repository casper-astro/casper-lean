/- Reset metadata independence for the original synchronous coefficient-table runner. -/
import CasperLean.Blocks.CoeffGenTableRunProofs
import CasperLean.Blocks.TwiddleStageTwoCounter

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

private theorem cgt_reset_step (w : ℕ) (state x y : Option TV)
    (h : x.map (fun v => v.bits % 2) = y.map (fun v => v.bits % 2)) :
    (Prim.counter {w:=w,rst:=true}).stepState state [x] =
      (Prim.counter {w:=w,rst:=true}).stepState state [y] := by
  cases state <;> cases x <;> cases y <;> simp_all [Prim.stepState]

private theorem cgt_reset_trace (w : ℕ) (xs ys : ℕ → Option TV) (t : ℕ)
    (h : ∀ s<t, (xs s).map (fun v => v.bits % 2) = (ys s).map (fun v => v.bits % 2)) :
    twiddleStageTwoCounterTrace {w:=w,rst:=true} (fun s => [xs s]) t =
      twiddleStageTwoCounterTrace {w:=w,rst:=true} (fun s => [ys s]) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [twiddleStageTwoCounterTrace,twiddleStageTwoCounterTrace,
      ih (fun s hs => h s (by omega))]
    exact cgt_reset_step w _ _ _ (h t (by omega))

/-- Only reset presence and its low bit affect the real synchronous counter. Neither
the reset type metadata nor its unused high bits affect any counter sample. -/
theorem cgtCounter_sync_reset_congr (c : CGTableContext) (ha : c.p.async=false)
    (ins ins' : Array CGTableStream) (T : ℕ)
    (hr : ∀ s≤T,
      ((ins[0]?.bind (·[s]?)).getD none).map (fun v => v.bits % 2) =
        ((ins'[0]?.bind (·[s]?)).getD none).map (fun v => v.bits % 2)) :
    cgtCounter c ins T = cgtCounter c ins' T := by
  unfold cgtCounter
  simp only [ha,Bool.false_eq_true,↓reduceIte,List.append_nil]
  rw [twiddleStageTwoCounter_run,twiddleStageTwoCounter_run]
  apply congrArg (fun a : CGTableStream => #[a])
  apply Array.ext
  · simp
  · intro i hi hj
    have hit : i≤T := by
      simpa only [Array.size_map,List.size_toArray,List.length_range,Nat.lt_succ_iff] using hi
    simp only [Array.getElem_map,List.getElem_toArray,List.getElem_range,List.map_cons,List.map_nil]
    apply cgt_reset_trace
    intro s hs
    simpa [cgtInput,show s<T+1 by omega] using hr s (by omega)

/-- Changing only the reset's metadata or unused high bits preserves every physical
output stream of the synchronous table drawing, including the optional misc port.
Absent reset samples are allowed, and their absence must be preserved. -/
theorem coeffGenTableRunStreams_sync_reset_congr (c : CGTableContext) (ha : c.p.async=false)
    (ins ins' : Array CGTableStream) (T : ℕ)
    (hr : ∀ s≤T,
      ((ins[0]?.bind (·[s]?)).getD none).map (fun v => v.bits % 2) =
        ((ins'[0]?.bind (·[s]?)).getD none).map (fun v => v.bits % 2))
    (hm : c.p.misc=true → cgtInput ins T 1 = cgtInput ins' T 1) :
    coeffGenTableRunStreams c ins T = coeffGenTableRunStreams c ins' T := by
  have hc := cgtCounter_sync_reset_congr c ha ins ins' T hr
  have hs : cgtSlice c ins T = cgtSlice c ins' T := by
    unfold cgtSlice
    rw [hc]
    rfl
  have hv : cgtReverse c ins T = cgtReverse c ins' T := by
    unfold cgtReverse
    rw [hs]
    rfl
  have haddr : cgtAddress c ins T = cgtAddress c ins' T := by
    simp only [cgtAddress,hv,hs]
  have hcos : cgtCosin c ins T = cgtCosin c ins' T := by
    unfold cgtCosin
    simp only [ha,Bool.false_eq_true,false_and,false_or,↓reduceIte,haddr]
    cases hmis : c.p.misc
    · rfl
    · rw [hm hmis]
      rfl
  have hp : cgtPack c ins T = cgtPack c ins' T := by
    unfold cgtPack
    rw [hcos]
    rfl
  simp only [coeffGenTableRunStreams,cgtMisc,ha,Bool.false_eq_true,↓reduceIte,hp,hcos]

/-- The reset congruence is a theorem about the original scheduler, with actual
nested lookup semantics, for any source table context. -/
theorem coeffGenTableDrawing_sync_reset_congr (c : CGTableContext) (ha : c.p.async=false)
    (ins ins' : Array CGTableStream) (T : ℕ)
    (hr : ∀ s≤T,
      ((ins[0]?.bind (·[s]?)).getD none).map (fun v => v.bits % 2) =
        ((ins'[0]?.bind (·[s]?)).getD none).map (fun v => v.bits % 2))
    (hm : c.p.misc=true → cgtInput ins T 1 = cgtInput ins' T 1) :
    c.graph.run ins T = c.graph.run ins' T := by
  rw [coeffGenTableDrawing_run,coeffGenTableDrawing_run]
  exact coeffGenTableRunStreams_sync_reset_congr c ha ins ins' T hr hm

end Casper.Blocks
