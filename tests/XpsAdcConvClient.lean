import CasperLean.Candidates

namespace CasperLean.XpsAdcConvClient
open CasperLean.XpsAdcConv

example (c : Config) (u : Input c) : run c u = publicSpec c u :=
  run_eq_publicSpec c u

example (c : Config) (u : Input c) : signedNumerator (run c u) = publicNumerator c u :=
  numerical_contract c u

example (c : Config) (u : Input c) (h : c.inputPred = c.outputPred) :
    signedNumerator (run c u) = Int.ofNat u.val - Int.ofNat (outputHalf c) :=
  matching_width_contract c u h

example (c : Config) (inputs : Nat → Option (TraceInput c)) :
    runTrace c inputs = publicTrace c inputs :=
  arbitrary_trace_contract c inputs

example (c : Config) (inputs : Nat → Option (TraceInput c)) (t : Nat) :
    runTrace c inputs t = none ↔ inputs t = none :=
  trace_absent_iff c inputs t

example : sourceWireRows = modelWireRows := source_wiring_correspondence

end CasperLean.XpsAdcConvClient
