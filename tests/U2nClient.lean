import CasperLean.Candidates

namespace Casper.U2n.Client

example (c : Config) (images : Images) (input : Signal) (t : Nat) :
    output c images input t = specification c images input t :=
  complete_contract c images input t

example (c : Config) (images : Images) (input : Signal)
    (h : ∀ t, ∃ w, input t = some w) (t : Nat) :
    ∃ a b, output c images input t = (some a, some b) :=
  output_progress c images input h t

example (width r s : Nat) (bp : Int) :
    fixedValue (bp+7) (signedDecode (width+8) (fullProduct width r s)) =
      fixedValue bp ((r % 2^width : Nat) : Int) * fixedValue 7 (signed8 s) :=
  fullProduct_value width r s bp

example (t : Nat) : origins n1 (t+10) = [t,t+4] ∧
    origins n2 (t+10) = [t,t+4,t+4,t+4,t+5] := event_identity t

example (w : SourceWire) (hw : w ∈ sourceWires) :
    outputExpr w.1.1 w.1.2 = inputExpr w.2.1 w.2.2 := source_wiring w hw

#check configuration_coverage
#check run_contract
#check register_history
#check sourceRamRun_readOnly
#check negative_productive_history
#check positive_productive_history
#check public_words_fit
#check cosine_payload_counterexample
#check radial_phase_payload_counterexample

end Casper.U2n.Client
