/- Public-client checks use only the submitted public import surface. -/
import CasperLean.Candidates

namespace Casper.Blocks.Cmult4BitHdl.Client

open Casper.Fixed Casper.HW

#check Casper.Blocks.Cmult4BitHdl.configuration_coverage
#check Casper.Blocks.Cmult4BitHdl.complete_contract
#check Casper.Blocks.Cmult4BitHdl.prefix_contract
#check Casper.Blocks.Cmult4BitHdl.arithmetic_complete
#check Casper.Blocks.Cmult4BitHdl.signed_complex_exact
#check Casper.Blocks.Cmult4BitHdl.unsigned_complex_exact
#check Casper.Blocks.Cmult4BitHdl.sum_exact
#check Casper.Blocks.Cmult4BitHdl.sum_exact_unsigned_sub
#check Casper.Blocks.Cmult4BitHdl.sum_xsg_width_rules
#check Casper.Blocks.Cmult4BitHdl.circuit_addsub_pipelined_off
#check Casper.Blocks.Cmult4BitHdl.circuit_mult_params
#check Casper.Blocks.Cmult4BitHdl.register_finite_state_contract
#check Casper.Blocks.Cmult4BitHdl.product_state_step
#check Casper.Blocks.Cmult4BitHdl.sum_state_step
#check Casper.Blocks.Cmult4BitHdl.execute_state
#check Casper.Blocks.Cmult4BitHdl.delivery
#check Casper.Blocks.Cmult4BitHdl.unsigned_delivery_exact
#check Casper.Blocks.Cmult4BitHdl.event_contract

example (c : Config) (inp : Inputs) (t : Nat) :
    execute c inp t = specification c inp t :=
  complete_contract c inp t

example (multLatency addLatency : Nat) :
    resolve ⟨multLatency, addLatency⟩ = .ok ⟨multLatency, addLatency⟩ :=
  every_latency_pair multLatency addLatency

example : resolve ({} : Parameters) = .ok ⟨1, 0⟩ := defaults

example : resolve ⟨-1, -1⟩ = .error .negativeMultiplierLatency := by decide

example (x y : TV) (hx : Fitted x) (hy : Fitted y) :
    (productWord x y).val = x.val * y.val :=
  product_exact x y hx hy

example (sub : Bool) (x y : TV) (hx : Fitted x) (hy : Fitted y) :
    (sumWord sub x y).val = sumCode sub x y :=
  sum_exact sub x y hx hy

#check Casper.Blocks.Cmult4BitHdl.circuit_inventory
#check Casper.Blocks.Cmult4BitHdl.circuit_routing
#check Casper.Blocks.Cmult4BitHdl.recursive_inventory
#check Casper.Blocks.Cmult4BitHdl.ordinary_delivery_exact

example (a b c d : TV) (ha : Fitted a) (hb : Fitted b) (hc : Fitted c) (hd : Fitted d) :
    fixedValue (realWord a b c d) = fixedValue a * fixedValue c - fixedValue b * fixedValue d ∧
    fixedValue (imagWord a b c d) = fixedValue a * fixedValue d + fixedValue b * fixedValue c :=
  ordinary_complex_exact a b c d ha hb hc hd

example :
    let r := realWord (unsignedWord 4 0 1) (unsignedWord 4 0 2)
               (unsignedWord 4 0 3) (unsignedWord 4 0 4)
    let i := imagWord (unsignedWord 4 0 1) (unsignedWord 4 0 2)
               (unsignedWord 4 0 3) (unsignedWord 4 0 4)
    r.ty = { w := 9, arith := .signed, bp := 0 } ∧ r.val = -5 ∧
    i.ty = { w := 9, arith := .unsigned, bp := 0 } ∧ i.val = 10 :=
  unsigned_subtraction_witness

example :
    let v := signedWord 4 3 (-8)
    (realWord v v v v).val = 0 ∧ (imagWord v v v v).val = 128 ∧
    (imagWord v v v v).ty.w = 9 ∧ (imagWord v v v v).ty.bp = 6 :=
  headroom_witness

example (c : Config) (inp : Inputs) (n : Nat) :
    (runPrefix c inp n).length = n := prefix_length c inp n

end Casper.Blocks.Cmult4BitHdl.Client
