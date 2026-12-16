import CasperLean.Candidates

namespace Casper.OneGbe.Client

example (c : Config) (history : Nat → Input) :
    PublicSpec history (run c history) := (full_contract c history).1

example (c : Config) (history : Nat → Input) (t : Nat) :
    (run c history t).outputs .rxVal = some 0 := (values_state c history).1 t .rxVal

example (c : Config) (t : Nat) :
    (run c (fun _ => productiveInput) t).gateways .txData = some ⟨t, .txData, 42⟩ :=
  (productive_witness c t).1

example (c : Config) (cursys : String) (ins outs : List Gateway) :
    InitContract c cursys ins outs (initializeWrapper c cursys ins outs) :=
  initialization_contract c cursys ins outs

example (c : Config) : ¬ ∃ t, (run c (fun _ => productiveInput) t).outputs .rxVal = some 1 :=
  no_receive_delivery c _

end Casper.OneGbe.Client
