import CasperLean.Candidates

namespace Casper.Blocks.Tt800Uprng.Client

example (seed : Word) (input : Nat → Input) (horizon : Nat) :
    execute seed input horizon = (List.range horizon).map (outputSpec seed input) ∧
    (∀ t : Nat, run seed input t = referenceState seed input t) ∧
    (∀ t : Nat, (originRun t).u = outputOrigin t) ∧
    (execute seed input horizon).length = horizon :=
  complete_contract seed input horizon

example (seed : Word) (input : Nat → Input) (t : Nat) :
    (run seed input (t + 26)).u = temper (injectionSpec seed input t) :=
  output_latency seed input t

example (seed : Word) (input : Nat → Input) (t : Nat)
    (load : (input t).ld = true) :
    (run seed input (t + 28)).u = temper (input t).seed :=
  reload_delivery seed input t load

example (n : Nat) : (run 0 noLoad n).u = 0 := zero_seed_output n

example (seed : Word) (a b : Nat → Input) (t : Nat)
    (hprefix : ∀ k : Nat, k < t → a k = b k) :
    run seed a t = run seed b t := prefix_consistent seed a b t hprefix

example : temper defaultSeed = 0x81377278 := default_temper_witness

example : (run defaultSeed noLoad 29).u = 0x4E8C109E := default_bootstrap_witness

end Casper.Blocks.Tt800Uprng.Client
