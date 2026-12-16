import CasperLean.Candidates

namespace Casper.Rcmult.Client
open Casper.HW

example (L : Nat) (rc ic : ChildConfig) (ins : Array (Array (Option TV))) (T : Nat) :
    (machine L rc ic).run ins T = spec L rc ic ins T :=
  machine_run L rc ic ins T

example (c : ChildConfig) (x y : TV) :
    (product c x y).bits < 2 ^ (product c x y).ty.w :=
  product_bits_lt c x y

example (rc ic : ChildConfig) (ins : Array (Array (Option TV))) (T : Nat) :
    (generate true 0 rc ic).run ins T = combSpec rc ic ins T :=
  combinational_run rc ic ins T

example (v : Value) : latencyArg (callback v) = v :=
  (callback_exact true v .nil).2.1

example (h : Hash) (a : Values) :
    sameState h (save h false (stateArgs false a)) (stateArgs true a) = false := by
  simp [Bool.eq_false_iff,ownership_cache]

example (rc ic : ChildConfig) (ins : Array (Array (Option TV))) (T : Nat) :
    Netlist.sem 64 (compileCallback "block" "mixer" (callback (scalar .double 2)) rc ic) ins T =
      #[(List.range (T+1)).toArray.map (laneSpec 2 rc ins 2),
        (List.range (T+1)).toArray.map (laneSpec 2 ic ins 1)] :=
  (regression_mult_latency "block" "mixer" rc ic ins T 64).2.1

example (o : Bool) (v : Value) :
    snapshot (stateArgs o (callback v)) = .cell [1,6] (stateArgs o (callback v)) :=
  callback_snapshot o v

example : latencyArg .nil = .array .double [1,1] [(.nan,.finite 0)] :=
  missing_double.2

example (rest : Values) :
    precheck .unresolved (pair "latency" (.array .double [0,2] []) rest) =
      precheck .unresolved rest :=
  precheck_skip_other _ (text "latency") _ rest (by decide)

end Casper.Rcmult.Client
