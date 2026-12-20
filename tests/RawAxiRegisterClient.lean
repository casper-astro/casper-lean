import CasperLean.Candidates

namespace Casper.Blocks.RawAxiRegister.Client

example (cfg : ToState) (input : Nat → List Lane) :
    (∀ time, toGateway cfg input time = toSpec cfg input time) ∧
    (∀ time, toSimulation cfg input time = simulationSpec cfg input time) :=
  full_to_contract cfg input

example (delay : Nat) (fields : List Format) (input : Nat → Nat) (origin : Nat) :
    fromGateway delay fields input (origin + delay) =
      some ⟨origin, decodeSpec (input origin % modulus 32) fields⟩ :=
  from_delivery delay fields input origin

example (r : Config.Raw) (q : Config.Resolved) :
    Config.validate r = .ok q ↔ Config.Accepted r q := Config.validate_contract r q


example (r : Config.Raw) (q : Config.Resolved) (accepted : Config.Accepted r q) :
    (∀ width ∈ q.widths, 0 < width) ∧
      (∀ (index : Nat), q.types[index]? = some 2 → q.widths[index]? = some 1) :=
  Config.accepted_width_contract accepted

example : Config.validate Config.negativeWidth = .error .nonpositiveWidth :=
  Config.negative_width_mask_rejected

example : Config.validate { Config.defaults with widths := [2], types := [2] } =
    .error .booleanWidth := Config.boolean_width_mask_rejected

example (typeCode : Int) :
    Config.fromSimulationSigned typeCode = true ↔ typeCode = 1 :=
  Config.signed_simulation_source_fixed typeCode

example (block : String) (controls : Config.Controls) (fields : List Structure.SourceField) :
    Structure.GeneratedGraphContract block controls fields
      (Structure.generatedGraph block controls fields) :=
  Structure.generated_graph_contract block controls fields

example (block : String) (fields : List Structure.SourceField)
    (controls : Config.Controls) (fits : Structure.totalWidth fields ≤ 32)
    (legal : Structure.LegalFields fields) :
    Config.validate (Structure.rawOfFields fields controls) =
      .ok (Structure.resolvedOfFields fields controls) ∧
    Structure.GeneratedGraphContract block controls fields
      (Structure.generatedGraph block controls fields) ∧
    Structure.ControlContract controls fields.length
      (Structure.controlPlan controls fields.length) ∧
    Config.initEvaluationCount controls.ioDir = 0 :=
  fixed_source_contract block fields controls fits legal

example (n index : Nat) (fields : List Structure.SourceField)
    (a b : Nat) (pa pb : Structure.ToLanePlan)
    (ha : (Structure.buildToLanes n true index fields)[a]? = some pa)
    (hb : (Structure.buildToLanes n true index fields)[b]? = some pb)
    (same : pa.simOutputPort = pb.simOutputPort) : a = b :=
  Structure.simulation_ports_distinct n index fields a b pa pb ha hb same

example (index : Nat) (sim : Bool) (remaining binPt : Int) (width bits : Nat)
    (name : String) (positive : 0 < width) :
    (Structure.makeFromLane index sim remaining
      ⟨name, Int.ofNat width, binPt, .signed⟩).simulationConversionSigned = true ∧
    (Structure.makeFromLane index sim remaining
      ⟨name, Int.ofNat width, binPt, .signed⟩).simulationOverflow = some "off" ∧
    signedInteger width bits % Int.ofNat (modulus width) =
      Int.ofNat bits % Int.ofNat (modulus width) :=
  signed_simulation_wrap_contract index sim remaining binPt width bits name positive

example (xs : List Lane) : simulationWord false xs 42 = 42 := rfl

end Casper.Blocks.RawAxiRegister.Client
