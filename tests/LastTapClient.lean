import CasperLean.Candidates

/- A downstream client sees only the generated public candidate aggregate. -/
namespace CasperLean.LastTap.Client

example (c : Config) (input : Nat → Input c) (t : Nat) :
    Contract c input t (runCircuit c input t) :=
  full_contract c input t

example (raw : RawConfig) : (resolve raw).isSome = true ↔ raw.Legal :=
  resolve_isSome_iff raw

example (c : Config) (input : Nat → Input c) (event : Nat) :
    (runCircuit c input (event + c.latency)).freshEvent = some event :=
  (delivery c input event).1

example (c : Config) (input : Nat → Input c) (event : Nat) :
    (runCircuit c input (event + c.latency)).tapsEvent = some (event + c.m) :=
  (source_alignment c input event).2

example (din : BitVec wi) (coeff : BitVec wc) :
    (fullProduct din coeff).toInt = din.toInt * coeff.toInt :=
  fullProduct_toInt din coeff

end CasperLean.LastTap.Client

