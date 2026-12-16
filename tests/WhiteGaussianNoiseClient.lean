import CasperLean.Candidates

namespace WhiteGaussianNoiseClient

open Casper.WhiteGaussianNoise

example (c : Config) (images : Images) (input : Nat → Input) (horizon : Nat) :
    execute c images input horizon = (List.range horizon).map (specification c images input) :=
  (complete_contract c images input horizon).1

example (c : Config) (images : Images) (input : Nat → Input) (t : Nat) :
    state c images input t = referenceState c images input t :=
  state_refinement c images input t

example (c : Config) (images : Images) (input : Nat → Input) (t : Nat) :
    ∃ a b, output c images input t = (some a, some b) :=
  output_progress c images input t

example (t n : Nat) : radialOrigin t = some n ↔ t = n + 36 :=
  (role_occurrence t n).1

example : sourceNodes.length = 6 ∧ sourceWires.length = 5 :=
  ⟨source_inventory.2.1, source_inventory.2.2.1⟩

example : seedCallback 0 = .error .zeroSeed :=
  resolved_boundary_witnesses.1

example (c : Config) (hc : 0 < c.logWidth) (input : Nat → Input) (t : Nat) :
    Casper.U2n.signedDecode (c.logWidth + 8) (Casper.U2n.fullProduct c.logWidth 1 255) = -1 :=
  (negative_productive_history c hc input t).2.1

end WhiteGaussianNoiseClient
