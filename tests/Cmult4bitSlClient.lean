import CasperLean.Candidates

namespace Casper.Cmult4bitSl.PublicClient
open Casper.Cmult4bitSl

example (c : Config) (input : Nat → Option Input) (t : Nat) :
    execute c input t = traceSpec c input t := execute_contract c input t

example (c : Config) (input : Nat → Option Input) (t k : Nat) (out : Output) :
    run c input t = some ⟨k, out⟩ ↔
      t = k + totalLatency c ∧ ∃ v, input k = some v ∧ out = multiplySpec v :=
  run_exact_event c input t k out

example (x : FixedInput) : fixedExecute x = fixedSpec x := fixed_point_contract x

example (c : Config) (input : Nat → Option FixedInput) (t : Nat) :
    executeFixed c input t = fixedTraceSpec c input t := execute_fixed_contract c input t

example (x : Input) :
    unpackSignedOutput (packOutput (outputWidth x) (multiplySpec x)) = multiplySpec x :=
  general_packed_output_exact x

example (x : Input) : sourceGraph x = multiplySpec x := source_graph_correct x

example : multiplySpec extremeInput = ⟨0, 128⟩ := extremeInput_value

example (m a : Int) : resolveLatencies m a = none ↔ m < 0 ∨ a < 0 :=
  resolveLatencies_rejected_iff m a

example (x : Input) : sourceGraph x = ⟨sourceEnvironment x 259, sourceEnvironment x 260⟩ := by
  rw [sourceGraph, source_readout]

example (x : Input) : sourceGraph x = ordinaryProduct (x.a, x.b) (x.c, x.d) :=
  (documented_product x).1

example (c : Config) (input : Nat → Option Input) (t k : Nat) (y : Output) :
    execute c input t = some ⟨k, y⟩ ↔
      t = k + (c.multLatency + c.addLatency) ∧ ∃ x, input k = some x ∧
        y = sourceGraph x ∧ y = ordinaryProduct (x.a, x.b) (x.c, x.d) :=
  documented_event_iff c input t k y

example (x : Input) (h : FourBitInput x) : FitsSigned 9 (sourceEnvironment x 257) :=
  (source_four_bit_widths x h).2.2.2.2.1

end Casper.Cmult4bitSl.PublicClient
