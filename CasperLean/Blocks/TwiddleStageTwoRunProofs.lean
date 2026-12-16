/- Actual enclosing stage-two twiddle runner, including asynchronous counter gating. -/
import CasperLean.Blocks.TwiddleStageTwoRunCore

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

set_option maxHeartbeats 1000000 in
private theorem ts2_collect (p : TwiddleP) (T : ℕ) (st : RunState) :
    runCollect (twiddleStageTwoRaw p) T st =
      #[(st[20]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
        (st[21]!.bind (·[0]?)).getD (Array.replicate (T+1) none),
        (st[22]!.bind (·[0]?)).getD (Array.replicate (T+1) none)] ++
        if p.async then #[(st[26]!.bind (·[0]?)).getD (Array.replicate (T+1) none)] else #[] := by
  cases ha : p.async <;>
    simp [runCollect,twiddleStageTwoRaw,twiddleStageTwoNodes,twiddleStageTwoPrims,
      twiddleStageTwoNeg,twHalves,twMungeIn,twMungeOut,twBusCreate2,ha,
      List.findIdx?_cons,List.range_succ]

/-- Both source layouts, with arbitrary missing samples and varying types. Every nested
library uses its actual `Netlist.sem` and the counter uses the actual state fold. -/
theorem twiddleStageTwoRaw_run (p : TwiddleP) (ins : Array (Array (Option TV))) (T : ℕ) :
    (twiddleStageTwoRaw p).run ins T = twiddleStageTwoRunStreams p ins T := by
  rw [run_eq_schedule,twiddleStageTwoRunSchedule,ts2_collect]
  cases ha : p.async <;>
    simp [twiddleStageTwoRunTable,
      twiddleStageTwoNodes,twiddleStageTwoRunValue,twiddleStageTwoRunStreams,ha]

/-- Semantics of the actual successful initializer, without assumptions about any child. -/
theorem twiddleStageTwo_sem (p : TwiddleP) (hn : p.nInputs≠0) (hf : p.floatingPoint=false)
    (hm : 0<twiddleStageTwoMca p) (hl : 2≤p.bramLatency+p.multLatency+p.addLatency)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (twiddleStage2 p) ins T = twiddleStageTwoRunStreams p ins T := by
  rw [twiddleStageTwo_eq p hn hf hm hl]
  exact twiddleStageTwoRaw_run p ins T

def twiddleStageTwoRunOutInputs (p : TwiddleP) (inp : ℕ → ℕ → Option TV) (T : ℕ) :
    Array (Array (Option TV)) :=
  (List.range (if p.async then 4 else 3)).toArray.map fun k =>
    (List.range (T+1)).toArray.map fun t => inp (k+1) t

set_option maxHeartbeats 1000000 in
private theorem ts2_input_ports (p : TwiddleP) :
    (twiddleStageTwoRaw p).blocks.filterMap (fun x => match x.2 with
      | .inport n => some n | _ => none) = [1,2,3] ++ if p.async then [4] else [] := by
  cases ha : p.async <;> simp [twiddleStageTwoRaw,twiddleStageTwoNodes,
    twiddleStageTwoPrims,twiddleStageTwoNeg,twHalves,twMungeIn,twMungeOut,twBusCreate2,ha]

/-- Physical port sampling uses the same actual runner and source input-port count. -/
theorem twiddleStageTwoRaw_out (p : TwiddleP) (inp : ℕ → ℕ → Option TV) (fuel n t : ℕ) :
    (twiddleStageTwoRaw p).out inp fuel n t =
      ((twiddleStageTwoRunStreams p (twiddleStageTwoRunOutInputs p inp t) t)[n-1]?.bind
        (·[t]?)).getD none := by
  have h : (twiddleStageTwoRaw p).out inp fuel n t =
      (((twiddleStageTwoRaw p).run (twiddleStageTwoRunOutInputs p inp t) t)[n-1]?.bind (·[t]?)).getD none := by
    unfold Netlist.out
    apply congrArg (fun source => (((twiddleStageTwoRaw p).run source t)[n-1]?.bind (·[t]?)).getD none)
    change (List.range (((twiddleStageTwoRaw p).blocks.filterMap (fun x => match x.2 with
      | .inport k => some k | _ => none)).foldl max 0)).toArray.map
        (fun k => (List.range (t+1)).toArray.map (fun s => inp (k+1) s)) = _
    rw [ts2_input_ports]
    cases ha : p.async <;> simp [twiddleStageTwoRunOutInputs,ha]
  rw [h,twiddleStageTwoRaw_run]

end Casper.Blocks
