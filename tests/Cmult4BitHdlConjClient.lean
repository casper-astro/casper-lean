/- Public client imports only the generated submitted-family API. -/
import CasperLean.Candidates

namespace Casper.Blocks.Cmult4BitHdlConj.Client

open Casper.Fixed Casper.HW Casper.Blocks.Cmult4BitHdl

#check Casper.Blocks.Cmult4BitHdlConj.build_contract
#check Casper.Blocks.Cmult4BitHdlConj.circuit_inventory
#check Casper.Blocks.Cmult4BitHdlConj.circuit_routing
#check Casper.Blocks.Cmult4BitHdlConj.circuit_lookup
#check Casper.Blocks.Cmult4BitHdlConj.port_parameters
#check Casper.Blocks.Cmult4BitHdlConj.mult_parameters
#check Casper.Blocks.Cmult4BitHdlConj.addsub_parameters
#check Casper.Blocks.Cmult4BitHdlConj.walk_unfold
#check Casper.Blocks.Cmult4BitHdlConj.recursive_inventory
#check Casper.Blocks.Cmult4BitHdlConj.read_port_contract
#check Casper.Blocks.Cmult4BitHdlConj.execution_ports
#check Casper.Blocks.Cmult4BitHdlConj.conjugating_value
#check Casper.Blocks.Cmult4BitHdlConj.conjugating_delivery
#check Casper.Blocks.Cmult4BitHdlConj.complete_contract
#check Casper.Blocks.Cmult4BitHdlConj.arithmetic_complete
#check Casper.Blocks.Cmult4BitHdlConj.arithmetic_raw_decoded
#check Casper.Blocks.Cmult4BitHdlConj.canonical_delivery_exact
#check Casper.Blocks.Cmult4BitHdlConj.signed_fourbit_bounds
#check Casper.Blocks.Cmult4BitHdlConj.circuit_stored_custom_precision
#check Casper.Blocks.Cmult4BitHdlConj.register_finite_state_contract
#check Casper.Blocks.Cmult4BitHdlConj.execute_state
#check Casper.Blocks.Cmult4BitHdlConj.repeated_payload_identity
#check Casper.Blocks.Cmult4BitHdlConj.latency_partition_witnesses
#check Casper.Blocks.Cmult4BitHdlConj.legacy_unsigned_subtraction_counterexample

example (c : Config) (inp : Inputs) (t : Nat) :
    execute c inp t = specification c inp t := complete_contract c inp t

example (c : Config) (x : Samples) (s : Nat)
    (ha : Fitted (x .a s)) (hb : Fitted (x .b s))
    (hc : Fitted (x .c s)) (hd : Fitted (x .d s)) :
    ∃ r i, execute c (totalInputs x) (s + (c.multLatency + c.addLatency)) = (some r, some i) ∧
      fixedValue r = fixedValue (x .a s) * fixedValue (x .c s) +
        fixedValue (x .b s) * fixedValue (x .d s) ∧
      fixedValue i = fixedValue (x .b s) * fixedValue (x .c s) -
        fixedValue (x .a s) * fixedValue (x .d s) :=
  conjugating_delivery c x s ha hb hc hd

example (m a : Nat) : resolve ⟨m, a⟩ = .ok ⟨m, a⟩ := every_latency_pair m a

example : resolve ({} : Parameters) = .ok ⟨1, 0⟩ := defaults

example : resolve ⟨-1, -1⟩ = .error .negativeMultiplierLatency := by decide

example (c : Config) (x : Samples) (s : Nat) :
    execute c (totalInputs x) (s + latency c) =
      (some (realWord (x .a s) (x .b s) (x .c s) (x .d s)),
       some (imagWord (x .a s) (x .b s) (x .c s) (x .d s))) := delivery c x s

example :
    (realWord (signedWord 4 0 1) (signedWord 4 0 2)
      (signedWord 4 0 3) (signedWord 4 0 4)).val = 11 ∧
    (imagWord (signedWord 4 0 1) (signedWord 4 0 2)
      (signedWord 4 0 3) (signedWord 4 0 4)).val = 2 := conjugating_witness

example :
    let r := realWord (unsignedWord 4 0 2) (unsignedWord 4 0 1)
               (unsignedWord 4 0 3) (unsignedWord 4 0 4)
    let i := imagWord (unsignedWord 4 0 2) (unsignedWord 4 0 1)
               (unsignedWord 4 0 3) (unsignedWord 4 0 4)
    r.ty = { w := 9, arith := .unsigned, bp := 0 } ∧ r.val = 10 ∧
    i.ty = { w := 9, arith := .signed, bp := 0 } ∧ i.val = -5 := unsigned_subtraction_witness

example :
    let v := signedWord 4 3 (-8)
    (realWord v v v v).val = 128 ∧ (imagWord v v v v).val = 0 ∧
    (realWord v v v v).ty.w = 9 ∧ (realWord v v v v).ty.bp = 6 := headroom_witness

example (c : Config) (inp : Inputs) (n : Nat) :
    (runPrefix c inp n).length = n := prefix_length c inp n

end Casper.Blocks.Cmult4BitHdlConj.Client
