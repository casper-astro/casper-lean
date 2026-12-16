import CasperLean.Candidates

namespace Casper.Blocks.BarrelSwitcher.Client
open Casper.Blocks.BarrelSwitcher

example : ValuesStateClause ∧ NumericalClause ∧ IdentityOrderClause ∧ TimingClause ∧
    ControlsRestartClause ∧ ProgressClause := full_contract
example (r : RawCall) (h : 0 < resolvedN r) :
    initializerOutcome false true r = .drawn := outcome_drawn r h

example (hash : HashCell) (old : Cache) (r : Retry) (args : List Value) (lib : Bool)
    (lines : List Nat) (s : Search) (miss : sameState hash old r (serialized args) = .miss)
    (bad : validatedN (getVar "n_inputs" (serialized args)) = none) :
    callback hash old r "barrel_switcher" args lib lines s = (.invalidInput, []) :=
  invalid_no_effects hash old r args lib lines s miss bad

example {α : Type} (c : Config) (hc : Legal c) (init : State α) (inputs : Nat → Input α)
    (k l : Nat) (hl : l < 2 ^ c.n) :
    (outputAt c init inputs (k + c.n)).data l =
      (inputs k).data ((l + selectorField c (inputs k).sel) % 2 ^ c.n) :=
  latency_data c hc init inputs k l hl
example {α : Type} (c : Config) (hc : Legal c) (init : State α) (inputs : Nat → Input α)
    (t : Nat) : (outputAt c init inputs t).syncOut = (spec c init inputs t).syncOut :=
  (outputAt_refines_spec c hc init inputs t).1
example : frame cfg2 blank (tagged sel2 en2) 3 =
    [some (1, 2), some (1, 3), some (1, 0), some (1, 1)] :=
  witness_four_lane_async_stall.2.2.1
example (i j k m : Nat) :
    muxIndex i j = muxIndex k m ↔ i = k ∧ j = m :=
  mux_names_collision_free i j k m

example : muxIndex 1 11 ≠ muxIndex 2 1 := by decide

example (a : Bool) : muxNode 1 11 ∈ generatedNodes 11 a :=
  (connected_stage 11 1 11 a (by decide) (by decide) (by decide) (by decide)).1

example (p n : String) (fs : List Found) :
    (handles p n fs).Pairwise (· < ·) := (handle_inventory p n fs).1

example : maskDefaults = [("n_inputs", "0"), ("async", "off")] :=
  mask_defaults_exact

example : initializerDefaults =
    [("n_inputs", "1"), ("async", "off"), ("reg_retiming", "on"), ("draw_version", "3")] :=
  initializer_defaults_exact

example (xs ys : List UInt16) :
    sameValues (.stringScalar xs) (.stringScalar ys) = (xs == ys) :=
  string_scalar_comparison true true xs ys

example (key : String) : getVar key [] = scalar .double .nan :=
  lookup_missing key [] rfl rfl

example : checkbox (.stringScalar [111,110]) = true :=
  (async_text [111,110]).1

example : checkbox (cellRow [textValue "on"]) = true :=
  async_scalar_cell (textValue "on")

example : checkbox (cellRow [.stringScalar [111,110]]) = true :=
  async_scalar_cell (.stringScalar [111,110])

example : checkbox (cellRow [textValue "on", textValue "on"]) = false :=
  async_nonscalar_cell [1,2] _ (by decide)

example : checkbox (cellRow [textValue "on", textValue "off"]) = false :=
  async_nonscalar_cell [1,2] _ (by decide)

example : checkbox (.cell [0,0] []) = false :=
  async_nonscalar_cell [0,0] _ (by decide)

example : initializeMask (fun _ => 0) {} .blank "barrel_switcher"
    [textValue "async", cellRow [.stringScalar [111,110]]] = .redraw 1 true :=
  async_redraw_examples.2.2.1

example : asDouble 9007199254740995 = 9007199254740996 :=
  rounding_examples.2.1

example (n : Nat) (tie : 2 * (n % (2 ^ (n.log2 - 52))) = 2 ^ (n.log2 - 52)) :
    let stepSize := 2 ^ (n.log2 - 52)
    let q := n / stepSize
    asDouble n = (if q % 2 = 1 then q + 1 else q) * stepSize :=
  rounding_halfway n tie

end Casper.Blocks.BarrelSwitcher.Client
