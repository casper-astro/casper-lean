/- Public-client checks use only the submitted public import surface. -/
import CasperLean.Candidates

namespace Casper.Blocks.Cmult4BitEm.Client

open Casper.Fixed Casper.HW

#check Casper.Blocks.Cmult4BitEm.productive_formats
#check Casper.Blocks.Cmult4BitEm.resource_estimator_inert
#check Casper.Blocks.Cmult4BitEm.build_graph_exact
#check Casper.Blocks.Cmult4BitEm.embedded_product_delivery
#check Casper.Blocks.Cmult4BitEm.ordinary_product_formula
#check Casper.Blocks.Cmult4BitEm.ordinary_delivery_exact
#check Casper.Blocks.Cmult4BitEm.blockdoc_delivery
#check Casper.Blocks.Cmult4BitEm.signed_execution_witness
#check Casper.Blocks.Cmult4BitEm.configuration_coverage
#check Casper.Blocks.Cmult4BitEm.complete_contract
#check Casper.Blocks.Cmult4BitEm.prefix_contract
#check Casper.Blocks.Cmult4BitEm.arithmetic_complete
#check Casper.Blocks.Cmult4BitEm.signed_complex_exact
#check Casper.Blocks.Cmult4BitEm.unsigned_complex_exact
#check Casper.Blocks.Cmult4BitEm.sum_exact
#check Casper.Blocks.Cmult4BitEm.sum_exact_unsigned_sub
#check Casper.Blocks.Cmult4BitEm.sum_xsg_width_rules
#check Casper.Blocks.Cmult4BitEm.circuit_addsub_pipelined_off
#check Casper.Blocks.Cmult4BitEm.circuit_mult_params
#check Casper.Blocks.Cmult4BitEm.register_finite_state_contract
#check Casper.Blocks.Cmult4BitEm.product_state_step
#check Casper.Blocks.Cmult4BitEm.sum_state_step
#check Casper.Blocks.Cmult4BitEm.execute_state
#check Casper.Blocks.Cmult4BitEm.delivery
#check Casper.Blocks.Cmult4BitEm.unsigned_delivery_exact
#check Casper.Blocks.Cmult4BitEm.event_contract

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

example (c : Config) (x : Samples) (p : Product) (s : Nat)
    (h : ∀ q, Fitted (x q s)) (hw : ∀ q, (x q s).ty.w = 4) :
    ∃ y, (circuit c).eval (totalInputs x) 2 (s + c.multLatency) (.product p) 1 = some y ∧
      y.ty.w = 8 ∧ y.val = (x p.left s).val * (x p.right s).val := by
  obtain ⟨_, _, _, y, hy, _, hv, width⟩ :=
    embedded_product_delivery c x p s (h p.left) (h p.right)
  exact ⟨y, hy, width (hw p.left) (hw p.right), hv⟩

example (c : Config) (x : Samples) (s : Nat) (h : ∀ p, Fitted (x p s))
    (hab : (x .a s).ty.bp = (x .b s).ty.bp) (hcd : (x .c s).ty.bp = (x .d s).ty.bp) :
    ∃ r i, execute c (totalInputs x) (s + c.multLatency + c.addLatency) = (some r, some i) ∧
      r.val = (x .a s).val * (x .c s).val - (x .b s).val * (x .d s).val ∧
      i.val = (x .a s).val * (x .d s).val + (x .b s).val * (x .c s).val :=
  blockdoc_delivery c x s h hab hcd

example (sub : Bool) (x y : TV) (hx : Fitted x) (hy : Fitted y) :
    (sumWord sub x y).val = sumCode sub x y :=
  sum_exact sub x y hx hy

example :
    (realWord (signedWord 4 0 1) (signedWord 4 0 2)
      (signedWord 4 0 3) (signedWord 4 0 4)).val = -5 ∧
    (imagWord (signedWord 4 0 1) (signedWord 4 0 2)
      (signedWord 4 0 3) (signedWord 4 0 4)).val = 10 :=
  nonconjugating_witness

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

end Casper.Blocks.Cmult4BitEm.Client
