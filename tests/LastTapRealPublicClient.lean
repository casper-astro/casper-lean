import CasperLean.Candidates

/- Public-client proof obligations. This file imports only the submitted public
API, not the implementation modules directly. -/
namespace CasperLean.LastTapReal.PublicClient

example (c : Config) (zero : σ) (input : Nat → Input c σ) (t : Nat) :
    PublicContract c zero input t (runCircuit c zero input t) :=
  stream_contract c zero input t

example (din : BitVec wd) (coeff : BitVec wc) :
    (fullProduct din coeff).toInt = din.toInt * coeff.toInt :=
  fullProduct_toInt din coeff

example (r : RawConfig) : (resolve r).isSome = true ↔ r.Legal :=
  resolve_isSome_iff r

example (c : Config) (zero : σ) (input : Nat → Input c σ) (n : Nat) :
    (runCircuit c zero input (n + c.latency)).dataEvent = some n := by
  rw [delivery_after_latency]

example (c : Config) (zero : σ) (input : Nat → Input c σ) (t : Nat) :
    (runCircuit c zero input t).dataEvent = (runCircuit c zero input t).syncEvent :=
  sideband_alignment c zero input t

example (c : Config) (zero : σ) (input : Nat → Input c σ) (count : Nat) :
    (run c zero input count).length = count := run_length c zero input count

example (c : Config) (n : Nat) :
    (runCircuit c false (productiveInput c (fun _ => false))
      (n + c.latency)).tapOut.bits.toInt = 1 :=
  (sync_not_enable c n).1

example : (fullProduct (128#8) (128#8)).toInt = 16384 := min_times_min_witness

end CasperLean.LastTapReal.PublicClient
