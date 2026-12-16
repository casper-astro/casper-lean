/- Reset-bit congruence through the actual stage-two reset register and counter. -/
import CasperLean.Blocks.TwiddleStageTwoOutput

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- Control observation made by the actual counter: absence or the low raw bit. -/
def twiddleStageTwoResetBit (v : Option TV) : Option ℕ := v.map (fun x => x.bits % 2)

private theorem ts2_reset_step_congr (w : ℕ) (state x y : Option TV)
    (h : twiddleStageTwoResetBit x = twiddleStageTwoResetBit y) :
    (Prim.counter {w:=w,rst:=true}).stepState state [x] =
      (Prim.counter {w:=w,rst:=true}).stepState state [y] := by
  cases state <;> cases x <;> cases y <;> simp_all [Prim.stepState,twiddleStageTwoResetBit]

/-- The actual synchronous state fold ignores reset tags and unused high bits,
but retains missing-control behavior. -/
theorem twiddleStageTwoCounter_sync_reset_congr (w : ℕ) (xs ys : ℕ → Option TV) (t : ℕ)
    (h : ∀ s<t, twiddleStageTwoResetBit (xs s) = twiddleStageTwoResetBit (ys s)) :
    twiddleStageTwoCounterTrace {w:=w,rst:=true} (fun s => [xs s]) t =
      twiddleStageTwoCounterTrace {w:=w,rst:=true} (fun s => [ys s]) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [twiddleStageTwoCounterTrace,twiddleStageTwoCounterTrace,
      ih (fun s hs => h s (by omega))]
    exact ts2_reset_step_congr w _ _ _ (h t (by omega))

private theorem ts2_reset_delay_congr (L t : ℕ) (x y u v : Option TV)
    (hxy : twiddleStageTwoResetBit x = twiddleStageTwoResetBit y)
    (huv : twiddleStageTwoResetBit u = twiddleStageTwoResetBit v) :
    twiddleStageTwoResetBit (do let now ← x; if L≤t then u else pure {now with bits:=0}) =
      twiddleStageTwoResetBit (do let now ← y; if L≤t then v else pure {now with bits:=0}) := by
  by_cases hl : L≤t
  · simp only [hl,↓reduceIte]
    cases x <;> cases y <;> simp_all [twiddleStageTwoResetBit]
  · simp only [hl,↓reduceIte]
    cases x <;> cases y <;> simp_all [twiddleStageTwoResetBit]

/-- The real reset register retains current-sample gating and zero startup under
reset-bit congruence; no fixed input type or presence assumption is needed. -/
theorem twiddleStageTwoResetDelay_congr (ins ins' : Array (Array (Option TV)))
    (T L : ℕ) (src src' : Array (Option TV))
    (hr : ∀ s≤T, twiddleStageTwoResetBit (src[s]?.getD none) =
      twiddleStageTwoResetBit (src'[s]?.getD none))
    (t : ℕ) (ht : t≤T) :
    twiddleStageTwoResetBit (((runBlockStreams ins T (.delay L true) [src])[0]?.bind (·[t]?)).getD none) =
      twiddleStageTwoResetBit (((runBlockStreams ins' T (.delay L true) [src'])[0]?.bind (·[t]?)).getD none) := by
  simpa [runBlockStreams,show t<T+1 by omega] using
    ts2_reset_delay_congr L t _ _ _ _ (hr t ht) (hr (t-L) (by omega))

/-- The delayed reset port of the source stage-two counter observes only presence
and parity of the physical reset input. -/
theorem twiddleStageTwoRunResetDelay_congr (p : TwiddleP)
    (ins ins' : Array (Array (Option TV))) (T : ℕ)
    (hr : ∀ s≤T,
      twiddleStageTwoResetBit ((ins[2]?.bind (·[s]?)).getD none) =
        twiddleStageTwoResetBit ((ins'[2]?.bind (·[s]?)).getD none))
    (t : ℕ) (ht : t≤T) :
    twiddleStageTwoResetBit ((twiddleStageTwoRunAt (twiddleStageTwoRunPreDelay p ins T 7) T 0)[t]?.getD none) =
      twiddleStageTwoResetBit ((twiddleStageTwoRunAt (twiddleStageTwoRunPreDelay p ins' T 7) T 0)[t]?.getD none) := by
  simp only [twiddleStageTwoRunAt,run_sample_default]
  apply twiddleStageTwoResetDelay_congr
  · intro s hs
    simpa [twiddleStageTwoRunInput,show s<T+1 by omega] using hr s hs
  · exact ht

/-- Complete actual counter output arrays coincide under synchronous reset-bit
congruence, after the source's BRAM-latency reset register. -/
theorem twiddleStageTwoRunCounter_sync_reset_congr (p : TwiddleP) (ha : p.async=false)
    (ins ins' : Array (Array (Option TV))) (T : ℕ)
    (hr : ∀ s≤T,
      twiddleStageTwoResetBit ((ins[2]?.bind (·[s]?)).getD none) =
        twiddleStageTwoResetBit ((ins'[2]?.bind (·[s]?)).getD none)) :
    twiddleStageTwoRunCounter p ins T = twiddleStageTwoRunCounter p ins' T := by
  unfold twiddleStageTwoRunCounter
  simp only [twiddleStageTwoPrims,ha,Bool.false_eq_true,↓reduceIte,List.append_nil]
  rw [twiddleStageTwoCounter_run,twiddleStageTwoCounter_run]
  apply congrArg (fun a : Array (Option TV) => #[a])
  apply Array.ext
  · simp
  · intro i hi hj
    have hit : i≤T := by
      simpa only [Array.size_map,List.size_toArray,List.length_range,Nat.lt_succ_iff] using hi
    simp only [Array.getElem_map,List.getElem_toArray,List.getElem_range,List.map_cons,List.map_nil]
    apply twiddleStageTwoCounter_sync_reset_congr
    intro s hs
    exact twiddleStageTwoRunResetDelay_congr p ins ins' T hr s (by omega)

end Casper.Blocks
