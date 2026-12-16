import CasperLean.Candidates

namespace Casper.TapReal.Client

open Casper.TapReal

example (c : Config) (input : Nat → Input c) (t : Nat) :
    PublicContract c input t (runCircuit c input t) := complete_contract c input t

example (c : Config) (input : Nat → Input c) (n : Nat) :
    (runCircuit c input (n + c.D)).dataOrigin = some n := (data_delivery c input n).2

example (c : Config) (input : Nat → Input c) (n : Nat) :
    (runCircuit c input (n + c.M)).productOrigin = some n := (product_delivery c input n).2

example (c : Config) (i : Input c) :
    (datapath c i).toInt = productInteger c i := datapath_exact c i

example (r : RawConfig) : (resolve r).isSome = true ↔ r.Legal := resolve_isSome_iff r

example : defaultConfig.D = 4 := by decide

example (c : Config) (input : Nat → Input c) (t : Nat) :
    (runCircuit c input t).syncOut = true ↔ SyncSpec c input t := sync_contract c input t

example (c : Config) (hz : c.D = 0) (input : Nat → Input c) (t : Nat) :
    (generatedGraph c).ram = bypassNetwork ∧
    (runCircuit c input t).dout = (input t).din ∧
    (runCircuit c input t).dataOrigin = some t ∧
    (runCircuit c input t).syncOut = (input t).sync :=
  zero_delay_bypass_contract c hz input t

example (c : Config) (i : Nat → Input c) (t : Nat) :
    Mask.validateDelay (Mask.num c.raw.delay) (Mask.num c.raw.bramLatency) =
      (if c.D = 0 then .bypass else .draw c.D c.L) ∧
    (generatedGraph c).ram = (if c.D = 0 then bypassNetwork else bramNetwork c.D) ∧
    (generatedGraph c).ringLength + (generatedGraph c).ramLatency = c.D ∧
    StateContract c i t (execState c i t) ∧
    PublicContract c i t (runCircuit c i t) :=
  Mask.tap_real_end_to_end_contract c i t

end Casper.TapReal.Client
