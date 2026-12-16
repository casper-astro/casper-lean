import CasperLean.Candidates

/-! Public-client use only: no direct imports of family proof modules. -/
namespace Casper.FirstTap.Client

#check Casper.FirstTap.complete_contract
#check Casper.FirstTap.state_initial
#check Casper.FirstTap.state_transition
#check Casper.FirstTap.graph_interface
#check Casper.FirstTap.graph_child_parameters
#check Casper.FirstTap.packed_numerical_contract
#check Casper.FirstTap.BramDelay.configured_closed
#check Casper.FirstTap.syncOutput_contract

example : resolve maskDefaults = some defaultConfig := defaults_resolve
example : defaultConfig.D = 16 := by decide
example (c : Config) : c.L + 1 < c.D := c.delay_gt_latency
example (c : Config) (i : Input c) : datapath c i = arithmeticSpec c i :=
  datapath_contract c i
example (c : Config) (i : Input c) :
    (realProduct c i).toInt = realInteger c i ∧
    (imagProduct c i).toInt = imagInteger c i := product_exact c i
example : ({ maskDefaults with totalTaps := -7, windowType := "triang",
                               fwidth := "2.5", useHDL := true, useEmbedded := true }).Legal :=
  metadata_unrestricted (-7) "triang" "2.5" true true

#check Casper.FirstTap.Mask.bohman_dispatch
#check Casper.FirstTap.Mask.validation_before_cache
#check Casper.FirstTap.Mask.geometry_before_cache
#check Casper.FirstTap.Mask.collision_miss
#check Casper.FirstTap.Mask.fresh_graph
#check Casper.FirstTap.countdown_inventory

open Mask

example (c : Config) : validateDelay (num c.D) (num c.L) = .draw c.D c.L :=
  validated_config c

example (n : Nat) :
    coefficientCall "bohamwin" n false .available = .matlab "bohmanwin" n :=
  (bohman_dispatch n).2.1

example (input : Nat → Input defaultConfig) (t : Nat) :
    PublicContract defaultConfig input t (runCircuit defaultConfig input t) :=
  (first_tap_contract defaultConfig input t).2.2.2

end Casper.FirstTap.Client
