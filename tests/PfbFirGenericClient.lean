import CasperLean.Candidates

namespace Casper.PfbFirGeneric.PublicClient

example (raw : RawConfig) (growth : GrowthResolution) :
    SourceContract raw growth (plan raw growth) := Casper.PfbFirGeneric.configuration_coverage raw growth

example (policy : ResetPolicy) (c : Resolved) (coefficients : Coefficients)
    (x : History) (t : Nat) (hv : c.Valid)
    (hfold : c.coefficientFolded = (bindCoefficientFolding c coefficients).coefficientFolded) :
    execute policy c coefficients x t = specification policy c coefficients x t :=
  (Casper.PfbFirGeneric.complete_contract policy c coefficients x t hv hfold).1

example (raw : RawConfig) (growth : GrowthResolution) (h : SourceAdmissible raw growth) :
    (fixedOutputRequests (resolve raw growth)).convertPoint ≤
      ((fixedOutputRequests (resolve raw growth)).sumWidth : Int) :=
  Casper.PfbFirGeneric.source_converter_input_format raw growth h

example (complexData asyncMode : Bool) (q : Quantization) :
    (smallWitness complexData asyncMode q).Valid := Casper.PfbFirGeneric.small_witness_valid _ _ _

example : scalarBits (smallWitness false false .nearestEven) (-20) = 14 :=
  Casper.PfbFirGeneric.rounding_and_sign_witness.2.2.2.2.2

example (policy : ResetPolicy) (c : Resolved) (coefficients : Coefficients)
    (x : History) (hv : c.Valid) (ha : c.asyncMode = true)
    (service : ∀ n, ∃ t, n ≤ t ∧ (x t).en = true) :
    ∀ n, ∃ t, n ≤ t ∧ (execute policy c coefficients x t).valid = some true :=
  Casper.PfbFirGeneric.valid_unbounded_progress policy c coefficients x hv ha service

/-- The same endpoint and driver obligations cover both arithmetic modes. -/
example (c : Resolved) (floating : Bool) (w : SourceWire)
    (hw : w ∈ generatedWires c floating) : WireEndpointsExist c floating w :=
  generated_wire_endpoints c floating w hw

example (c : Resolved) (floating : Bool) (output : SourceNode)
    (ho : PublicOutput c output) : ConcreteDriver c floating output :=
  generated_public_outputs_driven c floating output ho

example (c : Resolved) (floating : Bool) (stream phase : Nat)
    (hs : stream < c.streams) (hp : phase < phaseLanes c) :
    BoundaryPath c floating (.inputData stream phase) (.outputData stream phase) :=
  generated_data_path c floating stream phase hs hp

example (c : Resolved) (floating : Bool) :
    BoundaryPath c floating .sync .syncOut := generated_sync_path c floating

example (c : Resolved) (floating : Bool) (ha : c.asyncMode = true) :
    BoundaryPath c floating .enable .validOut := generated_async_path c floating ha

example (c : Resolved) (floating : Bool) :
    BoundaryPath c floating .coefficients .coefficientMunge ∧
    BoundaryPath c floating .coefficientMunge .taps :=
  generated_coefficient_path c floating

example (c : Resolved) (floating : Bool) :
    generatedNodes c floating ≠ [] ∧ generatedWires c floating ≠ [] ∧
    PublicOutput c .syncOut ∧ ConcreteDriver c floating .syncOut :=
  generated_graph_nonempty c floating

example (c : Resolved) : generatedWires c false = fixedSourceWires c :=
  generated_fixed_wires_agree c

example (c : Resolved) (floating : Bool) :
    (∀ w ∈ generatedWires c floating, WireEndpointsExist c floating w) ∧
    (∀ output, PublicOutput c output → ConcreteDriver c floating output) :=
  ⟨(structural_complete_contract c floating).1,
   (structural_complete_contract c floating).2.1⟩

example (policy : ResetPolicy) (c : Resolved) (coefficients : Coefficients)
    (x : History) (t : Nat) (oracle : Casper.PfbFirTaps.CollisionOracle)
    (ht : 0 < c.taps) :
    Casper.PfbFirTaps.executeFrameWithOracle (tapsConfig c)
      (executableHistory policy c coefficients x) oracle t =
    Casper.PfbFirTaps.referenceFrame (tapsConfig c)
      (referenceHistory policy c coefficients x) t :=
  repaired_tap_history policy c coefficients x t oracle ht

example (policy : ResetPolicy) (c : Resolved) (coefficients : Coefficients)
    (hv : c.Valid) (ha : c.asyncMode = true) :
    (execute policy c coefficients idleSyncInput
      (coefficientLatency c + Casper.PfbFirTaps.syncLength (tapsConfig c) +
        tapLatency c + c.convLatency)).syncOut = some true :=
  Casper.PfbFirGeneric.idle_sync_productive_family policy c coefficients hv ha

example (policy : ResetPolicy) (c : Resolved) (coefficients : Coefficients)
    (x : History) (t : Nat)
    (hs : ∀ j, (x j).sync = decide (j % PfbFirTaps.depth (tapsConfig c) = 0))
    (he : ∀ j, (x j).en = true) :
    (execute policy c coefficients x
      (coefficientLatency c + t + tapLatency c + c.convLatency)).syncOut =
      some (decide (PfbFirTaps.syncLength (tapsConfig c) ≤ t ∧
        t % PfbFirTaps.depth (tapsConfig c) = 0)) :=
  periodic_sync policy c coefficients x hs he t

example (c : Resolved) (coefficients : Coefficients) (x : History) (n t : Nat)
    (hs : (x n).sync = true) (hn : n < t) :
    PfbFirTaps.phaseExec (tapsConfig c) (referenceHistory .resetFirst c coefficients x)
      (coefficientLatency c + t) =
    PfbFirCoeffGen.counter .resetFirst (coefficientConfig c)
      (fun j => (x j).sync) (fun j => (x j).en) t :=
  phase_alignment_after_reset c coefficients x n t hs hn

example (c : Resolved) (x : Int) (hw : 0 < c.outputWidth) :
    let y := ComplexConvert.signedDecode c.outputWidth (scalarBits c x)
    (-(2 : Int) ^ (c.outputWidth - 1)) ≤ y ∧ y ≤ (2 : Int) ^ (c.outputWidth - 1) - 1 :=
  scalar_saturation_bounds c x hw

-- A Q1.9 input of 511/512 rounds to +1.0 in Q1.7.
example : scalarBits { smallWitness false false .nearestEven with
    dataWidth := 10, coeffWidth := 8, outputWidth := 8 } (511 * 128) = 127 := by decide

end Casper.PfbFirGeneric.PublicClient
