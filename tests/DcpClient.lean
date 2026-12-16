import CasperLean.Candidates

namespace DcpPublicClient

open Casper.Blocks.Dcp

example (cfg : RootConfig) (input : CheckpointInput) : FamilyContract cfg input (initializeDcp cfg input) :=
  family_contract cfg input

example (root : Text) (request : Nat) (inputs : List Input) (before : State) :
    runHistory root request inputs before = specifiedHistory root request inputs before :=
  history_correct root request inputs before

example (root : Text) (request : Nat) (inputs : List SuccessfulInput) (before : State) :
    (runHistory root request (inputs.map SuccessfulInput.toInput) before).failure = none ∧
    (runHistory root request (inputs.map SuccessfulInput.toInput) before).state.sources =
      before.sources ++ historyEvents request inputs :=
  productive_history root request inputs before

example (request position index : Nat) (paths : List Text) :
    (recorded request position paths)[index]? =
      paths[index]?.map (fun path => Occurrence.mk request (position + index) path) :=
  occurrence_identity request position paths index

example : interface.ports = [] ∧ interface.children = [] ∧ interface.wires = [] := interface_no_ports

end DcpPublicClient
