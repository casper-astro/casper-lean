import CasperLean.Candidates

namespace Casper.DatatypeConvSine.Client

open Casper.DatatypeConvSine

example (r : RawConfig) (c : Config) :
    resolveModel r = some c ↔ RawAdmissible r ∧ r.toConfig = c :=
  resolve_success_iff r c

example (c : Config) (input : Nat → Option Int) (t : Nat) :
    run c input (t + 1) = (input t).map (fun x => ⟨t, publicSpec c x⟩) :=
  run_contract c input t

example (c : Config) (input : Nat → Option Int) (t : Nat) (x : Int)
    (h : input t = some x) :
    run c input (t + 1) = some ⟨t, publicSpec c x⟩ :=
  run_delivery c input t x h

example (c : Config) (input : Nat → Option Int) (t : Nat)
    (output : TaggedOutput) (h : run c input t = some output) :
    output.origin + 1 = t :=
  run_origin_unique c input t output h

example (c : Config) (s : State) (current : Option Int) :
    emit c s current = emitStaged c s :=
  netlist_staged c s current

example (theta fft : Nat) (ht : 0 < theta) (hf : 0 < fft) :
    Admissible (productiveConfig theta fft) ∧
    ∀ t, run (productiveConfig theta fft) (fun _ => some 0) (t + 1) =
      some ⟨t, ⟨0, fft, fft - 1, true⟩⟩ :=
  productive_family theta fft ht hf

example : (evalScalar ⟨17,19,20,17⟩ (-65536)).integer = 196608 :=
  widened_fft_sign_counterexample.2.2.1

example : (evalScalar ⟨17,18,21,17⟩ 131072).integer = 0 :=
  widened_mux_endpoint_counterexample.2.1

example (x : Int) :
    (evalScalar nominalConfig x).integer = max (-131072) (min x 131071) :=
  nominal_saturating_clamp x

example (c : Config) (x : Int) : evalScalar c x = publicSpec c x :=
  scalar_correct c x

end Casper.DatatypeConvSine.Client
