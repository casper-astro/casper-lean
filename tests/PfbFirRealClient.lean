import CasperLean.Candidates

namespace Casper.PfbFirReal.Client

open Casper.PfbFirReal

example (c : Config) (coeff : Coefficients c) (width : Pol c → Lane c → Nat)
    (x : Input c width) (t : Nat) :
    (runCircuit c coeff width x t).signed = true :=
  (complete_contract c coeff width x t).2.2.2.1

example (c : Config) (stage : Fin c.taps) (event : Nat) :
    originCircuit c stage.val (event + pathLatency c stage.val) = some event :=
  every_path_progress c stage event

example (c : Config) (h : c.raw.bitWidthOut = 0) : c.outputBits = c.adderBits :=
  c.automatic_output_width h

example (r : RawConfig) (g : Nat) :
    (resolve r g).isSome = true ↔ r.Legal g := resolve_isSome_iff r g

example : resolve fallbackDefaults 1 = some fallbackConfig :=
  fallback_defaults_resolve

example : (resolve { maskDefaults with taps := 1 } 1).isSome = true :=
  one_tap_singleton_topology.2.2.2

example (c : Config) (h1 : c.taps = 1) (coeff : Coefficients c)
    (width : Pol c → Lane c → Nat) (x : Input c width) (t : Nat) :
    (runCircuit c coeff width x t).syncOut =
      CasperLean.LastTap.Pipeline.delay
        (c.mult + c.conv + Clock.coefficientLatency c.bram c.fan) false x.sync t :=
  (complete_singleton_contract c h1 coeff width x t).2

example (c : Config) :
    (Source.numericOverrides c).convertLatencyAssignments = [c.raw.convLatency] ∧
    (Source.numericOverrides c).convertLatencyAssignments.length = 1 :=
  Source.single_convert_latency_assignment c

example (c : Config) (h : c.sharing = true) :
    Source.frontKind c 1 = .alignmentDelay ∧ coefficientOwner c 1 = 0 ∧
    Source.alignmentDelayLatency c = toString (c.bram + 1 + c.fan) :=
  Source.shared_second_polarization c h

example :
    Mask.isequaln (Mask.getVarRaw "k" [.cell [1, 1] [Mask.text "k"], Mask.num 5]) Mask.missing = true ∧
    Mask.matlabStrcmp (Mask.text "on") (.cell [1, 1] [Mask.text "on"]) = true :=
  ⟨Mask.get_var_nested_cell_key_not_unwrapped.1, Mask.get_var_nested_cell_key_not_unwrapped.2.2.2⟩

example : Mask.delayBramAddressCount 4 0 = 0 :=
  Mask.delay_bram_address_count_zero_latency.1

example :
    (match Mask.recoverNPolBlocks [Mask.text "dangling_key"]
        [Mask.text "n_pol_blocks", Mask.num 1] false [] .unresolvedError with
      | .ok _ v => Mask.isequal v (Mask.num 1)
      | _ => false) = true :=
  Mask.recover_n_pol_blocks_defaults_precedence_and_odd_varargin.2.1

example (w : ProductiveChoices) :
    (resolve (productiveRaw w) 0).isSome = true := by
  exact (resolve_isSome_iff _ _).2 (productive_raw_legal w)

example (c : Config) (coeff : Coefficients c) (width : Pol c → Lane c → Nat)
    (x : Input c width) (p : Pol c) (lane : Lane c) (t : Nat)
    (early : t < c.front + c.mult + c.tail) :
    (runCircuit c coeff width x t).data p lane = 0 :=
  output_before_first_path c coeff width x p lane t early

example (c : Config) :
    ∃ (width : Pol c → Lane c → Nat) (coeff : Coefficients c) (x : Input c width),
      WidthLegal c width ∧ ∀ p lane t, c.front + c.mult + c.tail ≤ t →
        (runCircuit c coeff width x t).data p lane ≠ 0 :=
  every_configuration_has_nonzero_input c

example (c : Config) (coeff : Coefficients c) (width : Pol c → Lane c → Nat)
    (x : Input c width) (p : Pol c) (lane : Lane c) (t : Nat) :
    -(2 : Int) ^ (c.outputBits - 1) ≤ ((runCircuit c coeff width x t).data p lane).toInt ∧
    ((runCircuit c coeff width x t).data p lane).toInt ≤ (2 : Int) ^ (c.outputBits - 1) - 1 :=
  outputData_saturation_bounds c coeff width x p lane t

example (c : Config) (p lane : Nat) :
    ("overflow", "Saturate") ∈ (Source.convertBlockNode c p lane).params :=
  Source.convert_block_saturate c p lane

example : (Numeric.component 12 2 0 0 8 .nearestAway 2
    (fun i _ => if i = 0 then 511 else 0) 0).toInt = 127 := by
  rw [Numeric.component_combinational 12 2 8 (by decide)]
  decide

end Casper.PfbFirReal.Client
