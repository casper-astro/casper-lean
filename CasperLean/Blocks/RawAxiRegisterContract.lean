import CasperLean.Core.Ports
import CasperLean.Blocks.RawAxiRegisterConfig
import CasperLean.Blocks.RawAxiRegisterModel
import CasperLean.Blocks.RawAxiRegisterStructure
import CasperLean.Blocks.RawAxiRegisterPacking

namespace Casper.Blocks.RawAxiRegister

/- Public contracts mention input clock identities explicitly. Equal payloads
   therefore cannot conceal a duplicated, reordered, or wrongly delayed event. -/
def toSpec (cfg : ToState) (input : Nat → List Lane) (time : Nat) : Option (Event Nat) :=
  if cfg.ioDelay + cfg.castLatency ≤ time then
    some ⟨time - (cfg.ioDelay + cfg.castLatency),
      cast32 (packedSpec (input (time - (cfg.ioDelay + cfg.castLatency))))⟩
  else none

def simulationSpec (cfg : ToState) (input : Nat → List Lane) (time : Nat) :
    Option (Event (List Lane)) :=
  if cfg.simPort ∧ cfg.ioDelay + 1 ≤ time then
    some ⟨time - (cfg.ioDelay + 1), input (time - (cfg.ioDelay + 1))⟩
  else none

def fromSpec (ioDelay : Nat) (fields : List Format) (input : Nat → Nat) (time : Nat) :
    Option (Event (List Dyadic)) :=
  if ioDelay ≤ time then
    some ⟨time - ioDelay, decodeSpec (input (time - ioDelay) % modulus 32) fields⟩
  else none

theorem to_contract (cfg : ToState) (input : Nat → List Lane) (time : Nat) :
    toGateway cfg input time = toSpec cfg input time := by
  rw [toGateway, ← delay_map, delay_compose]
  simp only [delay_at, mapTrace, tagInput, toSpec]
  by_cases h : cfg.ioDelay + cfg.castLatency ≤ time
  · simp [Nat.add_comm cfg.castLatency cfg.ioDelay, h, concat_correct]
  · simp [Nat.add_comm cfg.castLatency cfg.ioDelay, h]

theorem simulation_contract (cfg : ToState) (input : Nat → List Lane) (time : Nat) :
    toSimulation cfg input time = simulationSpec cfg input time := by
  cases hs : cfg.simPort <;>
    simp [toSimulation, simulationSpec, hs, delay_at, tagInput]

theorem from_contract (ioDelay : Nat) (fields : List Format) (input : Nat → Nat) (time : Nat) :
    fromGateway ioDelay fields input time = fromSpec ioDelay fields input time := by
  simp only [fromGateway, mapTrace, delay_at, tagInput, fromSpec]
  split <;> simp_all [decode_correct, cast32]

theorem full_to_contract (cfg : ToState) (input : Nat → List Lane) :
    (∀ time, toGateway cfg input time = toSpec cfg input time) ∧
    (∀ time, toSimulation cfg input time = simulationSpec cfg input time) := by
  exact ⟨to_contract cfg input, simulation_contract cfg input⟩

theorem full_from_contract (ioDelay : Nat) (fields : List Format) (input : Nat → Nat) :
    ∀ time, fromGateway ioDelay fields input time = fromSpec ioDelay fields input time :=
  from_contract ioDelay fields input

theorem to_legal_value (cfg : ToState) (input : Nat → List Lane)
    (hlegal : ∀ time, legalFrame (input time)) (time : Nat)
    (hready : cfg.ioDelay + cfg.castLatency ≤ time) :
    toGateway cfg input time = some ⟨time - (cfg.ioDelay + cfg.castLatency),
      packedSpec (input (time - (cfg.ioDelay + cfg.castLatency)))⟩ := by
  rw [to_contract]
  simp only [toSpec, if_pos hready]
  have h := cast32_exact (input (time - (cfg.ioDelay + cfg.castLatency)))
    (hlegal (time - (cfg.ioDelay + cfg.castLatency)))
  simpa [concat_correct] using congrArg
    (fun word => some (Event.mk (time - (cfg.ioDelay + cfg.castLatency)) word)) h

theorem to_startup (cfg : ToState) (input : Nat → List Lane) (time : Nat)
    (h : time < cfg.ioDelay + cfg.castLatency) : toGateway cfg input time = none := by
  rw [to_contract]; simp [toSpec, Nat.not_le.mpr h]

theorem from_startup (ioDelay : Nat) (fields : List Format) (input : Nat → Nat) (time : Nat)
    (h : time < ioDelay) : fromGateway ioDelay fields input time = none := by
  rw [from_contract]; simp [fromSpec, Nat.not_le.mpr h]

theorem to_delivery (cfg : ToState) (input : Nat → List Lane) (origin : Nat) :
    toGateway cfg input (origin + (cfg.ioDelay + cfg.castLatency)) =
      some ⟨origin, cast32 (packedSpec (input origin))⟩ := by
  rw [to_contract]; simp [toSpec]

theorem from_delivery (ioDelay : Nat) (fields : List Format) (input : Nat → Nat) (origin : Nat) :
    fromGateway ioDelay fields input (origin + ioDelay) =
      some ⟨origin, decodeSpec (input origin % modulus 32) fields⟩ := by
  rw [from_contract]; simp [fromSpec]

theorem simulation_delivery (cfg : ToState) (input : Nat → List Lane) (origin : Nat)
    (h : cfg.simPort = true) :
    toSimulation cfg input (origin + (cfg.ioDelay + 1)) = some ⟨origin, input origin⟩ := by
  rw [simulation_contract]; simp [simulationSpec, h]

theorem simulation_absent (cfg : ToState) (input : Nat → List Lane) (time : Nat)
    (h : cfg.simPort = false) : toSimulation cfg input time = none := by
  simp [toSimulation, h]

theorem to_event_identity (cfg : ToState) (input : Nat → List Lane) (time : Nat) (event : Event Nat)
    (h : toGateway cfg input time = some event) :
    event.origin + (cfg.ioDelay + cfg.castLatency) = time := by
  rw [to_contract] at h
  unfold toSpec at h
  split at h
  · rename_i hr
    have he := Option.some.inj h
    have ho := congrArg Event.origin he
    simp only at ho
    omega
  · contradiction

theorem to_no_duplication (cfg : ToState) (input : Nat → List Lane)
    (a b : Nat) (ea eb : Event Nat)
    (ha : toGateway cfg input a = some ea) (hb : toGateway cfg input b = some eb)
    (sameOrigin : ea.origin = eb.origin) : a = b := by
  have h1 := to_event_identity cfg input a ea ha
  have h2 := to_event_identity cfg input b eb hb
  omega

theorem to_preserves_order (cfg : ToState) (input : Nat → List Lane)
    (a b : Nat) (ea eb : Event Nat)
    (ha : toGateway cfg input a = some ea) (hb : toGateway cfg input b = some eb)
    (hab : a < b) : ea.origin < eb.origin := by
  have h1 := to_event_identity cfg input a ea ha
  have h2 := to_event_identity cfg input b eb hb
  omega

theorem from_event_identity (ioDelay : Nat) (fields : List Format) (input : Nat → Nat)
    (time : Nat) (event : Event (List Dyadic))
    (h : fromGateway ioDelay fields input time = some event) : event.origin + ioDelay = time := by
  rw [from_contract] at h
  unfold fromSpec at h
  split at h
  · rename_i hr
    have he := Option.some.inj h
    have ho := congrArg Event.origin he
    simp only at ho
    omega
  · contradiction

theorem from_no_duplication (ioDelay : Nat) (fields : List Format) (input : Nat → Nat)
    (a b : Nat) (ea eb : Event (List Dyadic))
    (ha : fromGateway ioDelay fields input a = some ea)
    (hb : fromGateway ioDelay fields input b = some eb)
    (sameOrigin : ea.origin = eb.origin) : a = b := by
  have h1 := from_event_identity ioDelay fields input a ea ha
  have h2 := from_event_identity ioDelay fields input b eb hb
  omega

theorem from_shape (ioDelay : Nat) (fields : List Format) (input : Nat → Nat) (origin : Nat) :
    (fromGateway ioDelay fields input (origin + ioDelay)).map (fun e => e.value.length) =
      some fields.length := by
  rw [from_delivery]
  simp only [Option.map_some]
  rw [← decode_correct]
  simp [decode_length]

theorem to_prefix (cfg : ToState) (a b : Nat → List Lane) (bound time : Nat)
    (same : ∀ i, i < bound → a i = b i) (ht : time < bound) :
    toGateway cfg a time = toGateway cfg b time := by
  rw [to_contract, to_contract]
  unfold toSpec
  split
  · have hlt : time - (cfg.ioDelay + cfg.castLatency) < bound := by omega
    rw [same _ hlt]
  · rfl

theorem from_prefix (delay : Nat) (fields : List Format) (a b : Nat → Nat) (bound time : Nat)
    (same : ∀ i, i < bound → a i = b i) (ht : time < bound) :
    fromGateway delay fields a time = fromGateway delay fields b time := by
  rw [from_contract, from_contract]
  unfold fromSpec
  split
  · have hlt : time - delay < bound := by omega
    rw [same _ hlt]
  · rfl

theorem simulation_alignment (cfg : ToState) (input : Nat → List Lane) (time : Nat)
    (enabled : cfg.simPort = true) (castOne : cfg.castLatency = 1) :
    (toGateway cfg input time).map Event.origin =
      (toSimulation cfg input time).map Event.origin := by
  rw [to_contract, simulation_contract]
  simp only [toSpec, simulationSpec, enabled, castOne, Bool.true_eq, true_and]
  split <;> simp

def witnessLane (width : Nat) (value : Nat := 0) : Lane :=
  ⟨⟨"reg", width, 0, .unsigned⟩, value⟩

theorem productive_single_field (width delay castLatency : Nat)
    (positive : 0 < width) (fits : width ≤ 32) :
    legalFrame [witnessLane width] ∧
    ∀ origin, toGateway ⟨delay, castLatency, true⟩ (fun _ => [witnessLane width])
      (origin + (delay + castLatency)) = some ⟨origin, 0⟩ := by
  constructor
  · simp [legalFrame, legalLane, witnessLane, widthSum, positive, fits, modulus_pos]
  · intro origin
    rw [to_delivery]
    simp [packedSpec, witnessLane, cast32]

theorem multi_field_order_witness :
    concatEval [witnessLane 8 18, witnessLane 8 52] = 4660 ∧
    slicedSpec 4660 [(witnessLane 8 18).format, (witnessLane 8 52).format] = [18, 52] := by decide

theorem cast_latency_mismatch_witness :
    (toGateway ⟨0, 0, true⟩ (fun _ => [witnessLane 8]) 0).map Event.origin = some 0 ∧
    (toSimulation ⟨0, 0, true⟩ (fun _ => [witnessLane 8]) 0).map Event.origin = none := by decide

theorem initial_word_supplies_disabled_simulation (delay : Nat) (fields : List Format)
    (converted : Nat → List Lane) (initWord : Nat) :
    fromSimulation delay false fields converted initWord =
      fromGateway delay fields (fun _ => cast32 initWord) := rfl

def fromSimulationSpec (delay : Nat) (enabled : Bool) (fields : List Format)
    (converted : Nat → List Lane) (initWord time : Nat) : Option (Event (List Dyadic)) :=
  if delay ≤ time then
    some ⟨time - delay, decodeSpec
      ((if enabled then packedSpec (converted (time - delay)) else initWord) % modulus 32) fields⟩
  else none

theorem from_simulation_contract (delay : Nat) (enabled : Bool) (fields : List Format)
    (converted : Nat → List Lane) (initWord time : Nat) :
    fromSimulation delay enabled fields converted initWord time =
      fromSimulationSpec delay enabled fields converted initWord time := by
  unfold fromSimulation
  rw [from_contract]
  simp [fromSpec, fromSimulationSpec, simulationWord, gain_add_correct, cast32]

theorem from_simulation_roundtrip (delay : Nat) (converted : Nat → List Lane)
    (fields : List Format) (origin : Nat)
    (legal : legalFrame (converted origin))
    (fixedFormats : (converted origin).map Lane.format = fields) :
    fromSimulation delay true fields converted 0 (origin + delay) =
      some ⟨origin, (converted origin).map (fun lane => interpret lane.format lane.bits)⟩ := by
  rw [from_simulation_contract]
  simp only [fromSimulationSpec, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel,
    Bool.true_eq]
  have h := Packing.register_roundtrip (converted origin) legal
  rw [fixedFormats, decode_correct, concat_correct] at h
  simpa [cast32] using congrArg (fun values => some (Event.mk origin values)) h

theorem from_preserves_order (delay : Nat) (fields : List Format) (input : Nat → Nat)
    (a b : Nat) (ea eb : Event (List Dyadic))
    (ha : fromGateway delay fields input a = some ea)
    (hb : fromGateway delay fields input b = some eb) (hab : a < b) :
    ea.origin < eb.origin := by
  have h1 := from_event_identity delay fields input a ea ha
  have h2 := from_event_identity delay fields input b eb hb
  omega

/- Fixed-format execution prevents changing the elaborated source configuration
   along a history. Only input stored integers vary from clock to clock. -/
def frameFor (fields : List Format) (values : List Nat) : List Lane :=
  List.zipWith (fun field bits => Lane.mk field bits) fields values

theorem frameFor_formats (fields : List Format) (values : List Nat)
    (h : values.length = fields.length) : (frameFor fields values).map Lane.format = fields := by
  induction fields generalizing values with
  | nil => cases values <;> simp_all [frameFor]
  | cons field fields ih =>
      cases values with
      | nil => simp at h
      | cons value values =>
          have ht : values.length = fields.length := by simpa using h
          change field :: (frameFor fields values).map Lane.format = field :: fields
          rw [ih values ht]

def toConfigured (controls : Config.Controls) (delay castLatency : Nat)
    (fields : List Format) (values : Nat → List Nat) : Trace (Event Nat) :=
  toGateway ⟨delay, castLatency, Config.simEnabled controls.simPort⟩
    (fun time => frameFor fields (values time))

def configuredSimulation (controls : Config.Controls) (delay castLatency : Nat)
    (fields : List Format) (values : Nat → List Nat) : Trace (Event (List Lane)) :=
  toSimulation ⟨delay, castLatency, Config.simEnabled controls.simPort⟩
    (fun time => frameFor fields (values time))

theorem source_runtime_width (fields : List Format) :
    Structure.totalWidth (fields.map Structure.ofFormat) = Int.ofNat (formatWidth fields) := by
  induction fields with
  | nil => rfl
  | cons field fields ih =>
      simp [Structure.totalWidth, Structure.ofFormat, formatWidth, List.map_map] at *
      exact ih

/-- A concrete source configuration, its pre-cleanup construction relations and
    both fixed-format runtime views share the same field metadata. Resolved
    primitive latency is explicit; this does not evaluate the raw MATLAB delay. -/
theorem configured_family_contract (fields : List Format) (controls : Config.Controls)
    (delay castLatency : Nat) (values : Nat → List Nat) (gateway : Nat → Nat)
    (fits : formatWidth fields ≤ 32)
    (legal : ∀ f ∈ fields, 0 < f.width ∧ (f.kind = .boolean → f.width = 1))
    (shape : ∀ time, (values time).length = fields.length) :
    Config.validate (Structure.rawOfFields (fields.map Structure.ofFormat) controls) =
      .ok (Structure.resolvedOfFields (fields.map Structure.ofFormat) controls) ∧
    Structure.ControlContract controls fields.length (Structure.controlPlan controls fields.length) ∧
    Structure.ToStructure fields.length (Config.simEnabled controls.simPort) 1
      (fields.map Structure.ofFormat)
      (Structure.buildToLanes fields.length (Config.simEnabled controls.simPort) 1
        (fields.map Structure.ofFormat)) ∧
    Structure.FromStructure (Config.simEnabled controls.simPort) 1
      (fields.map Structure.ofFormat)
      (Structure.buildFromLanes (Config.simEnabled controls.simPort) 1
        (Structure.totalWidth (fields.map Structure.ofFormat)) (fields.map Structure.ofFormat)) ∧
    (∀ time, (frameFor fields (values time)).map Lane.format = fields) ∧
    (∀ time, toConfigured controls delay castLatency fields values time =
      toSpec ⟨delay, castLatency, Config.simEnabled controls.simPort⟩
        (fun t => frameFor fields (values t)) time) ∧
    (∀ time, configuredSimulation controls delay castLatency fields values time =
      simulationSpec ⟨delay, castLatency, Config.simEnabled controls.simPort⟩
        (fun t => frameFor fields (values t)) time) ∧
    (∀ time, fromGateway delay fields gateway time = fromSpec delay fields gateway time) := by
  have fitInt : Structure.totalWidth (fields.map Structure.ofFormat) ≤ 32 := by
    rw [source_runtime_width]
    exact Int.ofNat_le.mpr fits
  have legalSource : Structure.LegalFields (fields.map Structure.ofFormat) := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    have h := legal g hg
    constructor
    · change 0 < Int.ofNat g.width
      exact Int.ofNat_lt.mpr h.1
    · intro hb
      have hw := h.2 hb
      simp [Structure.ofFormat, hw]
  exact ⟨Structure.fields_validate _ _ fitInt legalSource, Structure.control_plan_contract _ _,
    Structure.to_structure_contract _ _ _ _, Structure.from_structure_contract _ _ _,
    fun time => frameFor_formats fields (values time) (shape time),
    fun time => to_contract _ _ time,
    fun time => simulation_contract _ _ time,
    from_contract _ _ _⟩


/-- All resolved legal field configurations share one validated metadata list,
    complete requested graph, and repaired control parameters. This proves source
    construction requests; it does not identify requests with Simulink handles. -/
theorem fixed_source_contract (block : String) (fields : List Structure.SourceField)
    (controls : Config.Controls) (fits : Structure.totalWidth fields ≤ 32)
    (legal : Structure.LegalFields fields) :
    Config.validate (Structure.rawOfFields fields controls) =
      .ok (Structure.resolvedOfFields fields controls) ∧
    Structure.GeneratedGraphContract block controls fields
      (Structure.generatedGraph block controls fields) ∧
    Structure.ControlContract controls fields.length
      (Structure.controlPlan controls fields.length) ∧
    Config.initEvaluationCount controls.ioDir = 0 := by
  exact ⟨Structure.fields_validate fields controls fits legal,
    Structure.generated_graph_contract block controls fields,
    Structure.control_plan_contract controls fields.length,
    Config.initial_value_never_evaluated controls.ioDir⟩

/-- Correct signed RWV selection and explicit SI wrapping agree with the exact
    two's-complement residue law. Actual vendor conversion of real inputs is
    still a separate bridge; this law applies to resolved stored-integer words. -/
theorem signed_simulation_wrap_contract (index : Nat) (sim : Bool)
    (remaining binPt : Int) (width bits : Nat) (name : String) (positive : 0 < width) :
    (Structure.makeFromLane index sim remaining
      ⟨name, Int.ofNat width, binPt, .signed⟩).simulationConversionSigned = true ∧
    (Structure.makeFromLane index sim remaining
      ⟨name, Int.ofNat width, binPt, .signed⟩).simulationOverflow = some "off" ∧
    signedInteger width bits % Int.ofNat (modulus width) =
      Int.ofNat bits % Int.ofNat (modulus width) := by
  exact ⟨rfl, rfl, Packing.signed_integer_congr width bits positive⟩

/-- The delay children bind to the already evaluated mask variable for every
    raw control expression; no numeric string parser occurs in this request. -/
theorem child_delays_reference_mask_value (controls : Config.Controls) (n index : Nat)
    (field : Structure.SourceField) :
    (Structure.controlPlan controls n).ioDelayExpression = "io_delay" ∧
    (Structure.makeToLane n index true field).simulationDelayExpression =
      some "1+double(io_delay)" := by
  constructor
  · by_cases hd : controls.ioDir = "To Processor" <;>
      simp [Structure.controlPlan, hd]
  · rfl

end Casper.Blocks.RawAxiRegister

namespace Casper.Blocks.RawAxiRegister
namespace Simulink
open Casper.Simulink

def fieldType (f : Format) : Casper.HW.Ty :=
  match f.kind with
  | .boolean => flagTy
  | .signed => signedTy f.width f.binPt
  | .unsigned => unsignedTy f.width f.binPt

def fields (fs : List Format) : Ports := ⟨Fin fs.length, fun i => fieldType (fs.get i), true⟩
def gateway : Ports := single (unsignedTy 32)

def inputs (fs : List Format) : Config.Direction → Ports
  | .toProcessor => fields fs
  | .fromProcessor => gateway

def outputs (fs : List Format) : Config.Direction → Ports
  | .toProcessor => gateway
  | .fromProcessor => fields fs

def lanes (fs : List Format) (x : PortFrame (fields fs)) : List Lane :=
  frameFor fs (List.ofFn fun i : Fin fs.length => (x.data i).toNat)

def packFrame (pulse : Nat → Bool) : Option (Event Nat) → PortFrame gateway
  | some e => ⟨fun _ => BitVec.ofNat _ e.value, pulse e.origin⟩
  | none => ⟨fun _ => 0, false⟩

def unpackFrame (fs : List Format) (pulse : Nat → Bool) :
    Option (Event (List Dyadic)) → PortFrame (fields fs)
  | some e => ⟨fun i => BitVec.ofInt _ ((e.value[i.val]?).map Dyadic.storedInteger |>.getD 0),
      pulse e.origin⟩
  | none => ⟨fun _ => 0, false⟩

/-- The gateway path uses the event origin from the register interpreter. -/
def block (fs : List Format) (cfg : ToState) :
    (d : Config.Direction) → SimulinkBlock (inputs fs d) (outputs fs d)
  | .toProcessor => ⟨fun x t => packFrame (pulses x) (toGateway cfg (lanes fs ∘ x) t)⟩
  | .fromProcessor => ⟨fun x t => unpackFrame fs (pulses x)
      (fromGateway cfg.ioDelay fs (fun k => ((x k).data ()).toNat) t)⟩

theorem spec (fs : List Format) (cfg : ToState) :
    Spec (block fs cfg .toProcessor) (fun x t =>
      packFrame (pulses x) (toSpec cfg (lanes fs ∘ x) t)) ∧
    Spec (block fs cfg .fromProcessor) (fun x t => unpackFrame fs (pulses x)
      (fromSpec cfg.ioDelay fs (fun k => ((x k).data ()).toNat) t)) := by
  constructor
  · intro x
    funext t
    exact congrArg (packFrame (pulses x)) (to_contract cfg (lanes fs ∘ x) t)
  · intro x
    funext t
    exact congrArg (unpackFrame fs (pulses x))
      (from_contract cfg.ioDelay fs (fun k => ((x k).data ()).toNat) t)

theorem sync (fs : List Format) (cfg : ToState) (d : Config.Direction) :
    SyncContract (block fs cfg d)
      (if d = .toProcessor then cfg.ioDelay + cfg.castLatency else cfg.ioDelay) := by
  cases d
  · refine ⟨rfl, rfl, fun x => ?_⟩
    rw [(spec fs cfg).1 x]
    funext t
    simp only [pulses, toSpec, shift, ite_true]
    split <;> rfl
  · refine ⟨rfl, rfl, fun x => ?_⟩
    rw [(spec fs cfg).2 x]
    funext t
    simp only [pulses, fromSpec, shift, reduceCtorEq, ite_false]
    split <;> rfl

end Simulink
end Casper.Blocks.RawAxiRegister
