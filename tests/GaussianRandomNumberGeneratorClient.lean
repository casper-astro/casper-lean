import CasperLean.Candidates

namespace GaussianRandomNumberGeneratorClient
open Casper.GaussianRandomNumberGenerator

example (reset : Nat → Bool) (lane : Lane) (t : Nat) :
    execute reset lane t =
      if pipelineLatency lane ≤ t then
        some (specifiedOutput reset lane (t - pipelineLatency lane)) else none :=
  complete_contract reset lane t

example (reset : Nat → Bool) (lane : Lane) (event : Nat) :
    ∃ output, execute reset lane (event + pipelineLatency lane) = some output :=
  productive reset lane event

example (reset : Nat → Bool) (lane : Lane) (event : Nat) :
    -105 ≤ decode8 (specifiedOutput reset lane event).word ∧
      decode8 (specifiedOutput reset lane event).word ≤ 105 :=
  specified_value_range reset lane event

example (reset : Nat → Bool) (t : Nat) :
    componentInput reset (3 : Lane) (3 : Component) t =
      componentInput reset (3 : Lane) (4 : Component) t :=
  duplicate_component_streams reset t

example (reset : Nat → Bool) (lane : Lane) (component : Component) (t : Nat)
    (i : Fin (registerLength lane)) :
    lfsrRun (sourceConfig lane component) reset t i =
      serialBit (sourceConfig lane component) (4 * resetAge reset t + i.val) :=
  complete_state_contract reset lane component t i

end GaussianRandomNumberGeneratorClient
