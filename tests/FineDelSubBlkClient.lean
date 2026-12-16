import CasperLean.Candidates

namespace Casper.Blocks.FineDelSubBlk.Client
open Casper.Blocks.FineDelSubBlk

example (c : Config) (i : Nat → Input) : FullContract c i := full_contract c i
example (c : Config) (i : Nat → Input) (t : Nat) :
    run c i t = historyState c i t := run_refines_history c i t
example (c : Config) (i : Nat → Input) (t : Nat) :
    traceAt c i t = publicSpec c i t := output_refines_spec c i t
example (c : Config) (i : Nat → Input) (n : Nat) :
    (runTrace c i n).length = n := delivery_length c i n
example (c : Config) (i : Nat → Input) (k : Nat) :
    (traceAt c i (k + 6)).code =
      if lowValue c ≤ product1Spec c i k then
        wrap c.thetaBits (upperValue c + product2Spec c i (k + 3))
      else product1Spec c i k := settled_timing c i k
example : (traceAt witnessConfig capturedOne 12).code = 14 :=
  nonzero_useful_operation.2.2

example (lanes fft cycles stages : Int) :
    cordicGeometry lanes fft cycles stages = true ↔
      lanes = 2 ∧ 4 ≤ fft ∧ fft ≤ 2 ^ 53 ∧ 0 < cycles ∧ 0 < stages ∧
      ∃ k : Nat, fft.toNat = 2 ^ k := cordic_geometry_iff _ _ _ _

example (lanes cycles stages : Int) (r : RawMask) (f : InputFormat)
    (low upper : Nat) (c : Config)
    (h : resolveCordicChild lanes cycles stages r f low upper = some c)
    (i : Nat → Input) (t : Nat) :
    (run c i t).counter1 < r.fftLen.toNat ∧ (run c i t).counter2 < r.fftLen.toNat :=
  let result := cordic_counter_contract lanes cycles stages r f low upper c h i t
  ⟨result.2.2.2.2.2.1, result.2.2.2.2.2.2.1⟩

end Casper.Blocks.FineDelSubBlk.Client
