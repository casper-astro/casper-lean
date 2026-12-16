import CasperLean.Candidates

namespace Casper.Cmac.Client

example (c : Casper.Cmac.Config) (initial : Casper.Cmac.Startup c)
    (input : Nat → Casper.Cmac.Input c) : Casper.Cmac.FamilyContract c initial input :=
  Casper.Cmac.family_contract c initial input

example (c : Casper.Cmac.Config) (initial : Casper.Cmac.Startup c)
    (input : Nat → Casper.Cmac.Input c) (t : Nat) :
    Casper.Cmac.execute c initial input (t + 2) = Casper.Cmac.specification c initial input t :=
  Casper.Cmac.public_output_contract c initial input t

example (n a b m d : Nat) (i : Casper.Cmac.MultiplierImplementation)
    (hn : 0 < n) (hl : 0 < m + d) : Casper.Cmac.Legal (Casper.Cmac.witnessConfig n a b m d i) :=
  Casper.Cmac.legal_witness n a b m d i hn hl

example : Casper.Cmac.multiplyNetwork (1, 2) (3, 4) = (11, 2) :=
  (Casper.Cmac.conjugation_sign_witness (1, 2) (3, 4)).2

example (c : Casper.Cmac.Config) (initial : Casper.Cmac.Startup c)
    (input : Nat → Casper.Cmac.Input c) (hn : 0 < c.accLen) (deadline : Nat) :
    ∃ t, deadline < t ∧ t ≤ deadline + c.accLen ∧
      (Casper.Cmac.execute c initial input (t + 2)).validOut = true :=
  Casper.Cmac.all_sync_local_progress c initial input hn deadline

example (c : Casper.Cmac.Config) (initial : Casper.Cmac.Startup c)
    (initialFour : Nat → (Int × Int) × (Int × Int))
    (initialAdd : Nat → Int × Int) (input : Nat → Casper.Cmac.Input c) (t : Nat) :
    (Casper.Cmac.runStaged c initial initialFour initialAdd input (t + 2)).mux.stage1 =
      Casper.Cmac.specification c (Casper.Cmac.stagedStartup c initial initialFour initialAdd) input t :=
  Casper.Cmac.staged_public_contract c initial initialFour initialAdd input t

end Casper.Cmac.Client
