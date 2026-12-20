/- Dependency-ordered execution bridge for the actual optimized Netlist.run. -/
import CasperLean.Blocks.FrameLenChecker
import CasperLean.Core.RunScheduleLemmas

namespace Casper.Blocks.FrameLenChecker
open Casper.HW Casper.HW.Netlist

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def stream (T : Nat) (f : Nat → Option TV) : Array (Option TV) :=
  (List.range (T+1)).toArray.map f

@[simp] theorem stream_size (T : Nat) (f : Nat → Option TV) : (stream T f).size = T+1 := by
  simp [stream]

@[simp] theorem stream_sample (T t : Nat) (f : Nat → Option TV) (h : t ≤ T) :
    (stream T f)[t]?.getD none = f t := by
  simp [stream, show t < T+1 by omega]

private def counterHistory (w : Nat) (xs : Nat → List (Option TV)) : Nat → Option TV
  | 0 => (counter w).initState []
  | t+1 => (counter w).stepState (counterHistory w xs t) (xs t)

private theorem counter_fold (w : Nat) (xs : Nat → List (Option TV)) (n : Nat) :
    (List.range n).foldl (fun acc t =>
      ((counter w).stepState acc.1 (xs t), acc.2.push acc.1))
      ((counter w).initState [], (#[] : Array (Option TV))) =
    (counterHistory w xs n, (List.range n).toArray.map (counterHistory w xs)) := by
  induction n with
  | zero => simp [counterHistory]
  | succ n ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      counterHistory, List.map_toArray, List.map_append, List.map_cons, List.map_nil,
      List.push_toArray]

private theorem counter_streams (w : Nat) (ins : Array (Array (Option TV)))
    (T : Nat) (srcs : List (Array (Option TV))) :
    runBlockStreams ins T (counter w) srcs =
      #[stream T (counterHistory w (fun t => srcs.map fun x => x[t]?.getD none))] := by
  unfold runBlockStreams counter
  simp only [Prim.stateful, ite_true, List.forIn_pure_yield_eq_foldl]
  exact congrArg (fun a => #[a.2])
    (counter_fold w (fun t => srcs.map fun x => x[t]?.getD none) (T+1))

private theorem counterHistory_eq (w : Nat) (inp : Nat → Nat → Option TV)
    (xs : Nat → List (Option TV)) (t : Nat)
    (h : ∀ u < t, xs u = [terminalTrace inp u, inp 1 u]) :
    counterHistory w xs t = countTrace w inp t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [counterHistory, countTrace, ih (fun u hu => h u (by omega)), h t (by omega)]

private theorem block_counter (w : Nat) (ins : Array (Array (Option TV))) (T : Nat) :
    runBlockStreams ins T (counter w)
      [stream T (terminalTrace (readInput ins)), stream T (readInput ins 1)] =
      #[stream T (countTrace w (readInput ins))] := by
  rw [counter_streams]
  apply congrArg (fun s : Array (Option TV) => #[s])
  apply Array.ext
  · simp
  · intro t ht ht'
    have hlt : t < T+1 := by simpa using ht'
    simp only [stream, Array.getElem_map, List.getElem_toArray, List.getElem_range]
    apply counterHistory_eq
    intro u hu
    simp [show u < T+1 by omega]

private theorem block_inport (ins : Array (Array (Option TV))) (T p : Nat) :
    runBlockStreams ins T (.inport p) [] = #[stream T (readInput ins p)] := rfl

private theorem block_outport (ins : Array (Array (Option TV))) (T p : Nat)
    (src : Array (Option TV)) :
    runBlockStreams ins T (.outport p) [src] = #[src] := rfl

private theorem block_constant (w : Nat) (threshold : Int)
    (ins : Array (Array (Option TV))) (T : Nat) :
    runBlockStreams ins T (constant w threshold) [] =
      #[stream T (fun _ => (constant w threshold).evalComb [])] := by
  simp [runBlockStreams, constant, Prim.stateful, Prim.latency, stream]

private theorem block_gate (fn : LogicFn) (a b : Nat → Option TV)
    (ins : Array (Array (Option TV))) (T : Nat) :
    runBlockStreams ins T (.logical fn 2 0) [stream T a, stream T b] =
      #[stream T (fun t => gate fn (a t) (b t))] := by
  simp only [runBlockStreams, Prim.stateful, Bool.false_eq_true, ↓reduceIte,
    Prim.latency, List.map_cons, List.map_nil]
  apply congrArg (fun s : Array (Option TV) => #[s])
  apply Array.ext
  · simp [stream]
  · intro t ht ht'
    have hlt : t < T+1 := by simpa [stream] using ht'
    simp only [stream, Array.getElem_map, List.getElem_toArray, List.getElem_range]
    rw [show ((List.range (T+1)).toArray.map a)[t]?.getD none = a t by
      simp [hlt], show ((List.range (T+1)).toArray.map b)[t]?.getD none = b t by simp [hlt]]
    cases a t <;> cases b t <;> simp [gate]

private theorem block_mismatch (w : Nat) (threshold : Int)
    (ins : Array (Array (Option TV))) (T : Nat) :
    runBlockStreams ins T (.relational "a!=b" 0)
      [stream T (countTrace w (readInput ins)),
       stream T (fun _ => (constant w threshold).evalComb [])] =
      #[stream T (mismatchTrace w threshold (readInput ins))] := by
  simp only [runBlockStreams, Prim.stateful, Bool.false_eq_true, ↓reduceIte,
    Prim.latency, List.map_cons, List.map_nil]
  apply congrArg (fun s : Array (Option TV) => #[s])
  apply Array.ext
  · simp [stream]
  · intro t ht ht'
    have hlt : t < T+1 := by simpa [stream] using ht'
    simp only [stream, Array.getElem_map, List.getElem_toArray, List.getElem_range]
    simp only [List.getElem?_toArray, Array.getElem?_map, List.getElem?_range hlt,
      Option.map_some, Option.getD_some]
    cases hq : countTrace w (readInput ins) t <;>
      cases hk : (constant w threshold).evalComb [] <;>
        simp [mismatchTrace, hq, hk, Option.bind_eq_bind]

private theorem block_marker (ins : Array (Array (Option TV))) (T : Nat) :
    runBlockStreams ins T (.logical .or 2 0)
      [stream T (readInput ins 3), stream T (readInput ins 2)] =
      #[stream T (markerTrace (readInput ins))] := by
  exact block_gate .or (readInput ins 3) (readInput ins 2) ins T

private theorem block_terminal (ins : Array (Array (Option TV))) (T : Nat) :
    runBlockStreams ins T (.logical .and 2 0)
      [stream T (markerTrace (readInput ins)), stream T (readInput ins 1)] =
      #[stream T (terminalTrace (readInput ins))] := by
  exact block_gate .and (markerTrace (readInput ins)) (readInput ins 1) ins T

private theorem block_equal (w : Nat) (threshold : Int)
    (ins : Array (Array (Option TV))) (T : Nat) :
    runBlockStreams ins T (.relational "a=b" 0)
      [stream T (countTrace w (readInput ins)),
       stream T (fun _ => (constant w threshold).evalComb [])] =
      #[stream T (equalTrace w threshold (readInput ins))] := by
  simp only [runBlockStreams, Prim.stateful, Bool.false_eq_true, ↓reduceIte,
    Prim.latency, List.map_cons, List.map_nil]
  apply congrArg (fun s : Array (Option TV) => #[s])
  apply Array.ext
  · simp [stream]
  · intro t ht ht'
    have hlt : t < T+1 := by simpa [stream] using ht'
    simp only [stream, Array.getElem_map, List.getElem_toArray, List.getElem_range]
    simp only [List.getElem?_toArray, Array.getElem?_map, List.getElem?_range hlt,
      Option.map_some, Option.getD_some]
    cases hq : countTrace w (readInput ins) t <;>
      cases hk : (constant w threshold).evalComb [] <;>
        simp [equalTrace, hq, hk, Option.bind_eq_bind]

private def stickyHistory (xs : Nat → List (Option TV)) : Nat → Option TV
  | 0 => sticky.initState (xs 0)
  | t+1 => sticky.stepState (stickyHistory xs t) (xs t)

private theorem sticky_fold (xs : Nat → List (Option TV)) (n : Nat) :
    (List.range n).foldl (fun acc t =>
      (sticky.stepState acc.1 (xs t), acc.2.push acc.1))
      (sticky.initState (xs 0), (#[] : Array (Option TV))) =
    (stickyHistory xs n, (List.range n).toArray.map (stickyHistory xs)) := by
  induction n with
  | zero => simp [stickyHistory]
  | succ n ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      stickyHistory, List.map_toArray, List.map_append, List.map_cons, List.map_nil,
      List.push_toArray]

private theorem sticky_streams (ins : Array (Array (Option TV)))
    (T : Nat) (srcs : List (Array (Option TV))) :
    runBlockStreams ins T sticky srcs =
      #[stream T (stickyHistory (fun t => srcs.map fun x => x[t]?.getD none))] := by
  unfold runBlockStreams sticky
  simp only [Prim.stateful, ite_true, List.forIn_pure_yield_eq_foldl]
  exact congrArg (fun a => #[a.2])
    (sticky_fold (fun t => srcs.map fun x => x[t]?.getD none) (T+1))

private theorem stickyHistory_eq (w : Nat) (k : Int) (inp : Nat → Nat → Option TV)
    (xs : Nat → List (Option TV)) (t : Nat)
    (h : ∀ u ≤ t, xs u = [equalTrace w k inp u, terminalTrace inp u, enableTrace w k inp u]) :
    stickyHistory xs t = stickyTrace w k inp t := by
  induction t with
  | zero => rw [stickyHistory, h 0 le_rfl]; rfl
  | succ t ih =>
    rw [stickyHistory, stickyTrace, ih (fun u hu => h u (by omega)), h t (by omega)]

private theorem block_sticky (w : Nat) (k : Int) (ins : Array (Array (Option TV))) (T : Nat) :
    runBlockStreams ins T sticky
      [stream T (equalTrace w k (readInput ins)), stream T (terminalTrace (readInput ins)),
        stream T (enableTrace w k (readInput ins))] =
      #[stream T (stickyTrace w k (readInput ins))] := by
  rw [sticky_streams]
  apply congrArg (fun s : Array (Option TV) => #[s])
  apply Array.ext
  · simp
  · intro t ht ht'
    have hlt : t < T+1 := by simpa using ht'
    simp only [stream, Array.getElem_map, List.getElem_toArray, List.getElem_range]
    apply stickyHistory_eq
    intro u hu
    simp [show u < T+1 by omega]

private theorem block_hit (w : Nat) (threshold : Int)
    (ins : Array (Array (Option TV))) (T : Nat) :
    runBlockStreams ins T (.logical .and 2 0)
      [stream T (readInput ins 1), stream T (equalTrace w threshold (readInput ins))] =
      #[stream T (hitTrace w threshold (readInput ins))] := by
  exact block_gate .and (readInput ins 1) (equalTrace w threshold (readInput ins)) ins T

private theorem block_enable (w : Nat) (threshold : Int)
    (ins : Array (Array (Option TV))) (T : Nat) :
    runBlockStreams ins T (.logical .or 2 0)
      [stream T (hitTrace w threshold (readInput ins)), stream T (terminalTrace (readInput ins))] =
      #[stream T (enableTrace w threshold (readInput ins))] := by
  exact block_gate .or (hitTrace w threshold (readInput ins)) (terminalTrace (readInput ins)) ins T

private theorem block_reject (w : Nat) (threshold : Int)
    (ins : Array (Array (Option TV))) (T : Nat) :
    runBlockStreams ins T (.logical .or 2 0)
      [stream T (mismatchTrace w threshold (readInput ins)), stream T (stickyTrace w threshold (readInput ins))] =
      #[stream T (rejectTrace w threshold (readInput ins))] := by
  exact block_gate .or (mismatchTrace w threshold (readInput ins)) (stickyTrace w threshold (readInput ins)) ins T

private theorem block_error (w : Nat) (threshold : Int)
    (ins : Array (Array (Option TV))) (T : Nat) :
    runBlockStreams ins T (.logical .and 2 0)
      [stream T (terminalTrace (readInput ins)),
       stream T (rejectTrace w threshold (readInput ins))] =
      #[stream T (outputTrace w threshold (readInput ins))] := by
  exact block_gate .and (terminalTrace (readInput ins))
    (rejectTrace w threshold (readInput ins)) ins T

private def table (w : Nat) (threshold : Int) (ins : Array (Array (Option TV))) (T : Nat) : RunState :=
  #[some #[stream T (readInput ins 1)], some #[stream T (readInput ins 2)],
    some #[stream T (readInput ins 3)],
    some #[stream T (fun _ => (constant w threshold).evalComb [])],
    some #[stream T (markerTrace (readInput ins))],
    some #[stream T (terminalTrace (readInput ins))],
    some #[stream T (countTrace w (readInput ins))],
    some #[stream T (mismatchTrace w threshold (readInput ins))],
    some #[stream T (equalTrace w threshold (readInput ins))],
    some #[stream T (hitTrace w threshold (readInput ins))],
    some #[stream T (enableTrace w threshold (readInput ins))],
    some #[stream T (stickyTrace w threshold (readInput ins))],
    some #[stream T (rejectTrace w threshold (readInput ins))],
    some #[stream T (outputTrace w threshold (readInput ins))],
    some #[stream T (outputTrace w threshold (readInput ins))]]

private theorem scan (w : Nat) (threshold : Int)
    (ins : Array (Array (Option TV))) (T : Nat) :
    runScan (drawing w threshold) ins T (Array.replicate 15 none) =
      (table w threshold ins T, true) := by
  rw [runScan_eq_foldl]
  have hc := block_constant w threshold ins T
  have hq := block_counter w ins T
  have hm := block_mismatch w threshold ins T
  have he := block_equal w threshold ins T
  have hs := block_sticky w threshold ins T
  unfold sticky at hs
  dsimp only [constant, counter] at hc hq hm he
  simp [drawing, runStep, runInputs, runPrim, runDrivers, Netlist.driver,
    Prim.arity, counter, constant, sticky, List.findIdx?_cons, List.range_succ,
    block_inport, block_outport, hc, hq, hm, he, block_hit, block_enable, hs, block_reject, block_marker, block_terminal, block_error, table,
    show (Array.replicate 15 none : RunState) =
      #[none,none,none,none,none,none,none,none,none,none,none,none,none,none,none] from rfl]

/-- The original optimized scheduler finishes the source graph in one scan.
No schedule hypothesis, assumed child contract or feedback oracle is required. -/
theorem schedule (w : Nat) (threshold : Int)
    (ins : Array (Array (Option TV))) (T : Nat) :
    runSchedule (drawing w threshold) ins T = table w threshold ins T := by
  let states := fun k => if k = 0 then Array.replicate 15 none else table w threshold ins T
  have h := runSchedule_of_scans (drawing w threshold) ins T 1 states
    (by simp [drawing]) (by simp [states, drawing]) (by
      intro i hi
      have hz : i = 0 := by omega
      subst i
      simpa [states] using scan w threshold ins T)
    (by simp [states, table, drawing]) (by
      intro i hi
      change i < 15 at hi
      interval_cases i <;> simp [states, table])
  simpa [states] using h

/-- Exact execution for arbitrary optional/type-varying input arrays, at every
finite horizon, including empty/short inputs. This is an implementation bridge;
the independent event specification is proved in the complete contract. -/
theorem run_trace (w : Nat) (threshold : Int)
    (ins : Array (Array (Option TV))) (T : Nat) :
    (drawing w threshold).run ins T = #[stream T (outputTrace w threshold (readInput ins))] := by
  rw [run_eq_schedule, schedule]
  simp [runCollect, drawing, sticky, counter, constant, table, List.findIdx?_cons, List.range_succ]

theorem run_sample (w : Nat) (threshold : Int)
    (ins : Array (Array (Option TV))) (T t : Nat) (ht : t ≤ T) :
    (((drawing w threshold).run ins T)[0]?.bind (·[t]?)).getD none =
      outputTrace w threshold (readInput ins) t := by
  rw [run_trace]
  simpa using stream_sample T t (outputTrace w threshold (readInput ins)) ht

theorem run_state (w : Nat) (threshold : Int)
    (ins : Array (Array (Option TV))) (T t : Nat) (ht : t ≤ T) :
    (((runSchedule (drawing w threshold) ins T)[6]!).bind
      (fun ports => ports[0]?.bind (·[t]?))).getD none = countTrace w (readInput ins) t := by
  rw [schedule]
  simpa [table] using stream_sample T t (countTrace w (readInput ins)) ht

theorem run_shape (w : Nat) (threshold : Int) (ins : Array (Array (Option TV))) (T : Nat) :
    ((drawing w threshold).run ins T).size = 1 ∧
      (((drawing w threshold).run ins T)[0]?.getD #[]).size = T+1 := by
  simp [run_trace]

theorem run_outside (w : Nat) (threshold : Int)
    (ins : Array (Array (Option TV))) (T t : Nat) (ht : T < t) :
    (((drawing w threshold).run ins T)[0]?.bind (·[t]?)).getD none = none := by
  simp [run_trace, stream, show ¬t<T+1 by omega]

end Casper.Blocks.FrameLenChecker
