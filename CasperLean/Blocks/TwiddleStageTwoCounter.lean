/- Exact counter state fold underlying the stage-two phase selection. -/
import CasperLean.Blocks.TwiddleStageTwoStructure

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- This recurrence uses the actual primitive state update, including absent controls. -/
def twiddleStageTwoCounterTrace (c : CounterCfg) (xs : ℕ → List (Option TV)) : ℕ → Option TV
  | 0 => (Prim.counter c).initState (xs 0)
  | t+1 => (Prim.counter c).stepState (twiddleStageTwoCounterTrace c xs t) (xs t)

private theorem ts2_counter_fold (c : CounterCfg) (xs : ℕ → List (Option TV)) (n : ℕ) :
    (List.range n).foldl (fun acc t =>
      ((Prim.counter c).stepState acc.1 (xs t),acc.2.push acc.1))
      ((Prim.counter c).initState (xs 0), (#[] : Array (Option TV))) =
    (twiddleStageTwoCounterTrace c xs n,
      (List.range n).toArray.map (twiddleStageTwoCounterTrace c xs)) := by
  induction n with
  | zero => simp [twiddleStageTwoCounterTrace]
  | succ n ih =>
    simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,ih,
      twiddleStageTwoCounterTrace,List.map_toArray,List.map_append,List.map_cons,List.map_nil,
      List.push_toArray]

/-- Equality to the actual imperative runner, not a substituted event-time counter. -/
theorem twiddleStageTwoCounter_run (c : CounterCfg) (ins : Array (Array (Option TV)))
    (T : ℕ) (srcs : List (Array (Option TV))) :
    runBlockStreams ins T (.counter c) srcs =
      #[(List.range (T+1)).toArray.map (twiddleStageTwoCounterTrace c
        (fun t => srcs.map fun x => x[t]?.getD none))] := by
  unfold runBlockStreams
  simp only [Prim.stateful,ite_true]
  simp only [List.forIn_pure_yield_eq_foldl]
  exact congrArg (fun a => #[a.2]) (ts2_counter_fold c (fun t => srcs.map fun x => x[t]?.getD none) (T+1))

/-- The output at cycle t is the state before processing that cycle's controls. -/
theorem twiddleStageTwoCounter_sample (c : CounterCfg) (ins : Array (Array (Option TV)))
    (T t : ℕ) (ht : t≤T) (srcs : List (Array (Option TV))) :
    (((runBlockStreams ins T (.counter c) srcs)[0]?.bind (·[t]?)).getD none) =
      twiddleStageTwoCounterTrace c (fun s => srcs.map fun x => x[s]?.getD none) t := by
  rw [twiddleStageTwoCounter_run]
  simp [show t<T+1 by omega]

/-- Missing controls destroy the actual primitive state, even on a reset cycle. -/
theorem twiddleStageTwoCounter_missing (c : CounterCfg) (xs : ℕ → List (Option TV))
    (t : ℕ) (hx : none ∈ xs t) : twiddleStageTwoCounterTrace c xs (t+1) = none := by
  have hm (ys : List (Option TV)) (hy : none ∈ ys) : ys.mapM id = none := by
    induction ys with
    | nil => simp at hy
    | cons a as ih =>
      rcases List.mem_cons.mp hy with h | h
      · subst a; simp
      · simp [ih h]
  have hmap := hm (xs t) hx
  cases hstate : twiddleStageTwoCounterTrace c xs t <;>
    simp [twiddleStageTwoCounterTrace,Prim.stepState,hmap,hstate]

/-- An absent state remains absent in all following cycles. -/
theorem twiddleStageTwoCounter_none_step (c : CounterCfg) (xs : ℕ → List (Option TV))
    (t : ℕ) (h : twiddleStageTwoCounterTrace c xs t = none) :
    twiddleStageTwoCounterTrace c xs (t+1) = none := by
  simp [twiddleStageTwoCounterTrace,Prim.stepState,h]

/-- Concrete phase recurrence: reset has priority over asynchronous enable. -/
def twiddleStageTwoPhase (w : ℕ) (async : Bool) (rst en : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t+1 => if rst t then 0 else if async && !en t then twiddleStageTwoPhase w async rst en t
      else (twiddleStageTwoPhase w async rst en t+1) % 2^w

def twiddleStageTwoControl (b : Bool) : TV := ⟨{w:=1},if b then 1 else 0⟩

/-- Finite-prefix controls suffice; the current cycle's control is not needed yet. -/
theorem twiddleStageTwoCounter_value (w : ℕ) (async : Bool) (rst en : ℕ → Bool)
    (xs : ℕ → List (Option TV)) (t : ℕ)
    (hx : ∀ s<t, xs s = [some (twiddleStageTwoControl (rst s))] ++
      if async then [some (twiddleStageTwoControl (en s))] else []) :
    twiddleStageTwoCounterTrace {w:=w,rst:=true,en:=async} xs t =
      some ⟨{w:=w},twiddleStageTwoPhase w async rst en t⟩ := by
  induction t with
  | zero => simp [twiddleStageTwoCounterTrace,Prim.initState,twiddleStageTwoPhase]
  | succ t ih =>
    have hprev := ih (fun s hs => hx s (by omega))
    rw [twiddleStageTwoCounterTrace,hprev,hx t (by omega)]
    cases async <;> cases hr : rst t <;> cases he : en t <;>
      simp [Prim.stepState,twiddleStageTwoControl,twiddleStageTwoPhase,hr,he]

/-- Free running, without resets or disabled cycles, has the expected modulo period. -/
theorem twiddleStageTwoPhase_free (w : ℕ) (async : Bool) (t : ℕ) :
    twiddleStageTwoPhase w async (fun _ => false) (fun _ => true) t = t % 2^w := by
  induction t with
  | zero => simp [twiddleStageTwoPhase]
  | succ t ih => simp [twiddleStageTwoPhase,ih,Nat.add_mod]

end Casper.Blocks
