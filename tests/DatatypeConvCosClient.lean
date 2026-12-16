import CasperLean.Candidates

namespace Casper.DatatypeConvCos.Client
open Casper.DatatypeConvCos

example (c : Config) (input : Nat → Option Int) (t : Nat) :
    execute c input t = contractAt c input t := family_contract c input t

example (c : Config) (x : Int) : circuit c x = numericSpec c x := circuit_eq_spec c x

example (r : RawConfig) : resolve r = .ok (resolved r) ↔ RawLegal r := resolve_success_iff r

example (c : Config) (input : Nat → Option Int) (t : Nat) (x : Int)
    (h : input t = some x) :
    execute c input (t + 1) = some ⟨t, numericSpec c x⟩ := no_loss c input t x h

example (theta fft fractional : Nat) (ht : 0 < theta) (hf : 0 < fft) :
    Admissible (witnessConfig theta fft fractional) :=
  every_positive_width_pair_has_configuration theta fft fractional ht hf

example : (circuit ⟨17, 18, 21, 17⟩ 131072).integerNumerator = 0 :=
  extra_headroom_loses_positive_endpoint.1

example (x : Int) :
    (circuit defaultConfig x).integerNumerator = max (-131072) (min 131071 x) :=
  default_all_inputs x

example (c : Config) (f : InputFormat) (raw : Nat) (h : InputCompatible c f) :
    signedInteger c.commonWidth (commonCode c (promote c f raw)) = promote c f raw :=
  compatible_promote_roundtrip c f raw h

example (c : Config) (h : Admissible c) :
    InputCompatible c ⟨19, 17, false⟩ := unsigned_input_witness c h

example (src : Nat) (h : src ∈ diagnosticNodes) : ¬ SourcePath src 26 :=
  diagnostic_no_output_path src h

end Casper.DatatypeConvCos.Client
