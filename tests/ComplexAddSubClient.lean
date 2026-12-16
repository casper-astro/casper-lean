import CasperLean.Candidates

namespace Casper.ComplexAddSub.Client
open Casper.ComplexAddSub

variable (c : Config) (input : Nat → Sample c) (t : Nat)
  (a : Word c.inputWidthA) (b : Word c.inputWidthB)

#check (run_contract c input t : run c input t = specification c input t)
#check (typedRun_contract c input t :
  typedRun c input t = ((specification c input t).map Tagged.value).map
    (fun value => (⟨⟨2 * c.width, false, 0⟩, value⟩ : PublicFrame)))
#check (circuit_value c a b :
  evalPacking (generate c) (evalConversion (generate c)
    (evalArithmetic (generate c) (decodeInputs c a b))) = contractValue c a b)
#check (graph_evaluation c a b :
  graphValue c a b = some (evalPacking (generate c) (evalConversion (generate c)
    (evalArithmetic (generate c) (decodeInputs c a b)))))
#check (documented_outputs c input t a b :
  (input t).a = some a → (input t).b = some b →
  let w := c.width
  let x := decodeInputs c a b
  ∃ o : Output, graphValue c a b = some o ∧
    typedRun c input (t + 2 * c.latency) = some ⟨⟨2 * w, false, 0⟩, o⟩ ∧
    o.plus < 2 ^ (2 * w) ∧ o.minus < 2 ^ (2 * w) ∧
    RoundedHalf w (x.ar + x.br) (Casper.Fixed.ofBits true w (unpackHi w o.plus)) ∧
    RoundedHalf w (x.ai - x.bi) (Casper.Fixed.ofBits true w (unpackLo w o.plus)) ∧
    RoundedHalf w (x.ai + x.bi) (Casper.Fixed.ofBits true w (unpackHi w o.minus)) ∧
    RoundedHalf w (x.br - x.ar) (Casper.Fixed.ofBits true w (unpackLo w o.minus)))
#check (output_width c a b :
  (contractValue c a b).plus < 2 ^ (2 * c.width) ∧
  (contractValue c a b).minus < 2 ^ (2 * c.width))
#check (constant_productive c a b t :
  run c (fun _ => ⟨some a, some b⟩) (t + 2 * c.latency) =
    some ⟨t, contractValue c a b⟩)
#check (run_startup c input t : t < 2 * c.latency → run c input t = none)
#check (run_present_iff c input t :
  run c input t ≠ none ↔ 2 * c.latency ≤ t ∧
    (input (t - 2 * c.latency)).a ≠ none ∧
    (input (t - 2 * c.latency)).b ≠ none)
#check (round_nearest_even (-3) :
  |2 * Casper.Fixed.round .roundEven (-3) 1 - (-3)| ≤ 1 ∧
    ((-3 : Int) % 2 = 1 → Casper.Fixed.round .roundEven (-3) 1 % 2 = 0))
#check graph_nodes
#check graph_wires
#check arithmetic_lanes
#check roundedHalf_iff
#check subtraction_sign_witness c.latency
#check positive_endpoint_wrap
#check wrap_witness
#check configuration_coverage
#check output_decoded
#check arithmetic_state_history
#check conversion_state_history
#check no_duplicate_origins
#check runPrefix_ext
end Casper.ComplexAddSub.Client
