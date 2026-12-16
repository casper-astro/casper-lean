import CasperLean.Candidates

namespace Casper.Blocks.GenericAdc.Client

example (c : Config) (fill : Fill c) (input : Inputs c) (tick : Nat) :
    execute c fill input tick = specification c fill input tick :=
  family_contract c fill input tick

example (c : Config) (fill : Fill c) (input : Inputs c)
    (small large : Nat) (h : small ≤ large) (tick : Fin small) :
    finiteRun c fill input small tick =
      finiteRun c fill input large ⟨tick.val, Nat.lt_of_lt_of_le tick.isLt h⟩ :=
  family_prefix_consistency c fill input small large h tick

example (n d : Int) (hd : 0 < d) :
    -d ≤ 2 * (d * Numeric.roundQuotient .nearestEven n d - n) ∧
      2 * (d * Numeric.roundQuotient .nearestEven n d - n) ≤ d :=
  Numeric.nearest_quantization_error_bound .nearestEven n d hd (Or.inr (Or.inl rfl))

example (c : Config) (fill : Fill c) (input : Inputs c)
    (channel : Fin c.inputs) (lane : Fin c.factor) (tick : Nat) (code : Int)
    (h : (dataWord c fill input channel lane tick).code = some code) :
    -(Numeric.halfRange c.lowBits : Int) ≤ code ∧ code < Numeric.halfRange c.lowBits :=
  data_signed_range c fill input channel lane tick code h

example (ctx : Source.CacheContext) (maskTypeMatches : Bool) :
    Source.initializationDecision Plan.oddInterleavedConfiguration ctx maskTypeMatches =
      .invalidInterleaving :=
  Plan.odd_interleave_rejected ctx maskTypeMatches

example (c : RawConfig) (legal : Source.Legal c) :
    ∃ port : Int, 2 * port = Plan.validOutputPortTwice c :=
  Plan.legal_valid_port_integral c legal

example (c : RawConfig) (oldName newName : String) (args : List (String × String))
    (eligible : Bool) (legal : Source.Legal c) (renamed : oldName ≠ newName) :
    Source.initializationDecision c
      ⟨newName, args, some (Source.drawingKey c oldName args), eligible⟩ true = .rebuild :=
  Source.cache_prefix_change_rebuild c oldName newName args eligible legal renamed

example (c : RawConfig) :
    Plan.generatedNodes c = Plan.graphNodesSpec c ∧
    Plan.generatedWires c = Plan.graphWiresSpec c := Plan.full_graph_contract c

example (c : Config) (fill : Fill c) (input : Inputs c)
    (channel : Fin c.inputs) (lane : Fin c.factor) (event : Nat) :
    (dataWord c fill input channel lane (event + Trace.delay lane.val)).code =
      Numeric.output c.lowBits c.rounding c.overflow
        (input.data channel (c.factor * event + lane.val)) ∧
    (dataWord c fill input channel lane (event + Trace.delay lane.val)).sourceClock =
      some (c.factor * event + lane.val) :=
  data_delivery c fill input channel lane event

example (c : Config) (fill : Fill c) (input : Inputs c)
    (channel : Fin c.inputs) (leftLane rightLane : Fin c.factor) (left right : Nat)
    (hl : Trace.delay leftLane.val ≤ left) (hr : Trace.delay rightLane.val ≤ right)
    (he : (dataWord c fill input channel leftLane left).sourceClock =
      (dataWord c fill input channel rightLane right).sourceClock) :
    leftLane.val = rightLane.val ∧ left = right :=
  data_event_unique c fill input channel leftLane rightLane left right hl hr he

example (c : Config) (fill : Fill c) (input : Inputs c)
    (channel : Fin c.inputs) (tick : Nat) :
    overRangeOutput c fill input channel tick = some true ↔
      c.overRange = true ∧ 0 < c.factor ∧ ∃ lane, lane < c.factor ∧
        (let x := (dataCellSpec c fill input channel lane tick).value
         x.numerator < 0 ∨ Numeric.maximumCode c.lowBits * (x.denominator : Int) < x.numerator) :=
  overrange_detected_iff c fill input channel tick

example (c : Config) (hi : 0 < c.inputs) (hf : 0 < c.factor) :
    ∃ channel : Fin c.inputs, ∃ lane : Fin c.factor, ∀ event,
      (dataWord c (zeroFill c) (constantInputs c (Numeric.fraction (-1))) channel lane
        (event + Trace.delay lane.val)).code = some (-(Numeric.halfRange c.lowBits : Int)) ∧
      (dataWord c (zeroFill c) (constantInputs c (Numeric.fraction (-1))) channel lane
        (event + Trace.delay lane.val)).sourceClock = some (c.factor * event) :=
  all_policy_productive_witness c hi hf

end Casper.Blocks.GenericAdc.Client
