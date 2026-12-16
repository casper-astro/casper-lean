import CasperLean.Candidates

namespace Casper.FirstTapReal.Client

open Casper.FirstTapReal

example (c : Config) (input : Nat → Input c) (t : Nat) :
    PublicContract c input t (runCircuit c input t) := complete_contract c input t

example (c : Config) (input : Nat → Input c) (n : Nat) :
    (runCircuit c input (n + c.D)).dataOrigin = some n := (data_delivery c input n).2

example (c : Config) (input : Nat → Input c) (n : Nat) :
    (runCircuit c input (n + c.M)).productOrigin = some n := (product_delivery c input n).2

example (c : Config) (i : Input c) :
    (datapath c i).toInt = productInteger c i := datapath_exact c i

example (r : RawConfig) : (resolve r).isSome = true ↔ r.Legal := resolve_isSome_iff r

example : negativeExponentConfig.D = 128 := negative_exponent_witness.2.1

example (c : Config) (input : Nat → Input c) (t : Nat) :
    (runCircuit c input t).syncOut = true ↔ SyncSpec c input t := sync_contract c input t

example (c : Config) (input : Nat → Input c) (t : Nat) :
    Mask.validatePolBlocks (Mask.num c.raw.nPolBlocks) = .ok c.raw.nPolBlocks.toNat ∧
    Mask.validateDelay (Mask.num c.D) (Mask.num c.L) = .draw c.D c.L ∧
    (generatedGraph c).ram = bramNetwork c.D ∧
    (generatedGraph c).counterTerminal + 1 + c.L = c.D ∧
    PublicContract c input t (runCircuit c input t) :=
  Mask.first_tap_real_contract c input t

example (count : Nat) :
    Mask.coefficientCall (Mask.text "bohamwin") "bohamwin" count false .available =
      .matlab "bohmanwin" count := (Mask.bohman_dispatch count).1

example (r : RawConfig) (h : r.nPolBlocks ≤ 0) :
    classify r = .parentPolBlocksError ∧ resolve r = none :=
  nonpositive_polarizations_rejected r h

example (c : Mask.Child) (d l : Nat) (ok : c.host.maskOK = true) (idle : c.active = false)
    (hd : 0 < d) (bd : d ≤ 2 ^ 53) (hl : 0 < l) (bl : l ≤ 2 ^ 53) (short : d ≤ l + 1) :
    Mask.childInit c (Mask.num d) (Mask.num l) = .invalid (.geometry
      ("delay_bram_init: delay value (" ++ toString d ++ ") must exceed BRAM latency (" ++
        toString l ++ ") by at least two clocks.")) :=
  Mask.geometry_before_cache c d l ok idle hd bd hl bl short

end Casper.FirstTapReal.Client
