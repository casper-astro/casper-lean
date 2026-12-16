import CasperLean.Core.Ports
import CasperLean.Blocks.GpioBidirModel

namespace Casper.GpioBidir

/- Independent public contract: these are closed history-indexing formulas.
   They never invoke evalNode, circuitStep or run.  Only the explicit digital
   primitive truth tables and representation conversion are shared. -/
def txAt {w : Nat} (initial : Initial w) (inputs : Nat → Input) : Nat → Bus w
  | 0 => initial.tx
  | edge + 1 => convertBus w (inputs edge).din

def directionAt {w : Nat} (initial : Initial w) (inputs : Nat → Input) : Nat → Logic
  | 0 => initial.direction
  | edge + 1 => logicOfBool (inputs edge).inNotOut

def eventAt : Nat → Option Nat
  | 0 => none
  | edge + 1 => some edge

def sampledEventAt : Nat → Option Nat
  | 0 => none
  | edge + 1 => eventAt edge

def sampledTxEventAt {w : Nat} (initial : Initial w) (inputs : Nat → Input) :
    Nat → Option Nat
  | 0 => none
  | edge + 1 => activeDataEvent (directionAt initial inputs edge) (eventAt edge)

def rxAt {w : Nat} (initial : Initial w) (inputs : Nat → Input)
    (external : Nat → Bus w) : Nat → Bus w
  | 0 => initial.rx
  | edge + 1 => resolveBus
      (driveBus (directionAt initial inputs edge) (txAt initial inputs edge))
      (external edge)

def historySpec {w : Nat} (initial : Initial w) (inputs : Nat → Input)
    (external : Nat → Bus w) (edge : Nat) : State w :=
  ⟨txAt initial inputs edge, directionAt initial inputs edge,
    rxAt initial inputs external edge, eventAt edge, eventAt edge, eventAt edge,
    sampledTxEventAt initial inputs edge, sampledEventAt edge⟩

def publicSpec {w : Nat} (initial : Initial w) (inputs : Nat → Input)
    (external : Nat → Bus w) (edge : Nat) : Output w :=
  ⟨rxAt initial inputs external edge,
    driveBus (directionAt initial inputs edge) (txAt initial inputs edge),
    resolveBus (driveBus (directionAt initial inputs edge) (txAt initial inputs edge))
      (external edge),
    txAt initial inputs edge, directionAt initial inputs edge,
    eventAt edge, eventAt edge, eventAt edge,
    sampledTxEventAt initial inputs edge, sampledEventAt edge⟩

theorem run_eq_history {w : Nat} (initial : Initial w) (inputs : Nat → Input)
    (external : Nat → Bus w) (edge : Nat) :
    run initial inputs external edge = historySpec initial inputs external edge := by
  induction edge with
  | zero => rfl
  | succ edge ih =>
    exact (congrArg (fun s : State w =>
      circuitStep (sourceCircuit w) s (inputs edge) (external edge) edge) ih).trans
        (source_step w (historySpec initial inputs external edge)
          (inputs edge) (external edge) edge)

theorem run_contract {w : Nat} (initial : Initial w) (inputs : Nat → Input)
    (external : Nat → Bus w) (edge : Nat) :
    run initial inputs external edge = historySpec initial inputs external edge ∧
    observe (run initial inputs external edge) (external edge) =
      publicSpec initial inputs external edge := by
  constructor
  · exact run_eq_history initial inputs external edge
  · rw [run_eq_history]
    rfl

def configuredSpec (c : Config) (initial : Initial c.bitwidth.toNat)
    (inputs : Nat → Input) (external : Nat → Bus c.bitwidth.toNat) (edge : Nat) :
    ConfiguredResult c.bitwidth.toNat :=
  if c.bitwidth ≤ 0 then .rejected .invalidBitwidth
  else if c.bitIndices.length = c.bitwidth.toNat then
    .executed (historySpec initial inputs external edge)
  else .rejected .pinCountMismatch

theorem configured_contract (c : Config) (initial : Initial c.bitwidth.toNat)
    (inputs : Nat → Input) (external : Nat → Bus c.bitwidth.toNat) (edge : Nat) :
    runConfigured c initial inputs external edge =
      configuredSpec c initial inputs external edge := by
  by_cases hp : 0 < c.bitwidth
  · have hn : ¬ c.bitwidth ≤ 0 := by omega
    by_cases hl : c.bitIndices.length = c.bitwidth.toNat
    · have hb := usable_backend_success c ⟨hp, hl⟩
      simp [runConfigured, configuredSpec, hb, hn, hl, run_eq_history]
    · have hb := (backend_rejection_exact c).2 ⟨hp, hl⟩
      simp [runConfigured, configuredSpec, hb, hn, hl]
  · have hn : c.bitwidth ≤ 0 := by omega
    have hb := (backend_nonpositive_rejection_exact c).2 hn
    simp [runConfigured, configuredSpec, hb, hn]

theorem usable_configuration_contract (c : Config) (usable : Usable c)
    (initial : Initial c.bitwidth.toNat) (inputs : Nat → Input)
    (external : Nat → Bus c.bitwidth.toNat) (edge : Nat) :
    runConfigured c initial inputs external edge =
      .executed (historySpec initial inputs external edge) := by
  rw [configured_contract]
  have hn : ¬ c.bitwidth ≤ 0 := by
    have hp := usable.1
    omega
  simp [configuredSpec, hn, usable.2]

/-- The mask's normalized spelling is the independent fallback specification;
a successful callback binding is passed through unchanged. -/
def gatewayReferenceSpec (sourcePath : String) (bindings : GatewayBindings)
    (port : GatewayPort) : String :=
  match gatewayBinding bindings port with
  | some signal => signal
  | none => maskGatewayName sourcePath port

/-- Expected module, generic, constraints, and all five boundary ports. -/
def hdlArtifactSpec (c : Config) (fullname sourcePath : String)
    (bindings : GatewayBindings) : HdlArtifact :=
  ⟨"gpio_bidir", fullname, c.bitwidth,
    ⟨c.bitwidth, c.ioGroup, List.range c.bitwidth.toNat, c.bitIndices⟩,
    [⟨"clk", "user_clk", .input, 1, false⟩,
     ⟨"dio_buf", fullname ++ "_ext", .inout, c.bitwidth.toNat, true⟩,
     ⟨"din_i", gatewayReferenceSpec sourcePath bindings .data,
       .input, c.bitwidth.toNat, false⟩,
     ⟨"dout_o", gatewayReferenceSpec sourcePath bindings .receive,
       .output, c.bitwidth.toNat, false⟩,
     ⟨"in_not_out_i", gatewayReferenceSpec sourcePath bindings .direction,
       .input, 1, false⟩]⟩

theorem gateway_reference_contract (sourcePath : String) (bindings : GatewayBindings)
    (port : GatewayPort) :
    gatewaySignal sourcePath bindings port = gatewayReferenceSpec sourcePath bindings port := by
  unfold gatewaySignal gatewayReferenceSpec
  cases gatewayBinding bindings port with
  | none => exact gateway_naming_contract sourcePath port
  | some signal => rfl

theorem backend_hdl_contract (c : Config) (h : Usable c) (fullname sourcePath : String)
    (bindings : GatewayBindings) :
    backendHdl c fullname sourcePath bindings = .ok (hdlArtifactSpec c fullname sourcePath bindings) := by
  rw [(backend_hdl_acceptance_exact c fullname sourcePath bindings).2 h]
  unfold sourceHdlArtifact hdlArtifactSpec hdlBindings backendMetadata portIndices
  simp only [gateway_reference_contract]

def RepairedBackendContract (c : Config) (fullname sourcePath : String)
    (bindings : GatewayBindings) : Prop :=
  backendHdl c fullname sourcePath bindings = .ok (hdlArtifactSpec c fullname sourcePath bindings) ∧
  0 < c.bitwidth ∧
  (List.range c.bitwidth.toNat).length = c.bitIndices.length ∧
  (∀ outs ins, maskActions c outs ins = .ok
    ([.disableLink, .discoverOutgoing, .discoverIncoming, .setConvertWidth c.bitwidth] ++
      (outs.flatMap outgoingActions ++ ins.flatMap (incomingActions c.bitwidth)))) ∧
  (∀ port, gatewayCandidate sourcePath port = maskGatewayName sourcePath port)

/-- Every resolved legal configuration emits the specified width, ordered pins,
role-specific names or callback references, and complete guarded mask traversal. -/
theorem repaired_backend_contract (c : Config) (h : Usable c) (fullname sourcePath : String)
    (bindings : GatewayBindings) : RepairedBackendContract c fullname sourcePath bindings := by
  refine ⟨backend_hdl_contract c h fullname sourcePath bindings, h.1, ?_, ?_, ?_⟩
  · simpa using h.2.symm
  · intro outs ins
    exact valid_mask_visits_gateways c h outs ins
  · exact gateway_naming_contract sourcePath

theorem configured_executed_exact (c : Config) (initial : Initial c.bitwidth.toNat)
    (inputs : Nat → Input) (external : Nat → Bus c.bitwidth.toNat) (edge : Nat) :
    runConfigured c initial inputs external edge =
      .executed (historySpec initial inputs external edge) ↔ Usable c := by
  rw [configured_contract]
  by_cases hn : c.bitwidth ≤ 0
  · have hp : ¬ 0 < c.bitwidth := by omega
    simp [configuredSpec, hn, Usable, hp]
  · have hp : 0 < c.bitwidth := by omega
    by_cases hl : c.bitIndices.length = c.bitwidth.toNat <;>
      simp [configuredSpec, hn, Usable, hp, hl]

theorem nonpositive_configuration_rejected (c : Config) (h : c.bitwidth ≤ 0)
    (initial : Initial c.bitwidth.toNat) (inputs : Nat → Input)
    (external : Nat → Bus c.bitwidth.toNat) (edge : Nat) :
    runConfigured c initial inputs external edge = .rejected .invalidBitwidth := by
  rw [configured_contract]
  simp [configuredSpec, h]

/-- A rejected resolved configuration performs neither modeled mask mutations,
HDL construction, nor simulation execution. Raw host-local assignments are
outside these represented actions. -/
theorem rejected_configuration_no_artifact (c : Config) (h : ¬ Usable c)
    (fullname sourcePath : String) (bindings : GatewayBindings) (outs ins : List GatewayRole)
    (initial : Initial c.bitwidth.toNat) (inputs : Nat → Input)
    (external : Nat → Bus c.bitwidth.toNat) (edge : Nat) :
    ∃ error, maskActions c outs ins = .error error ∧
      backendHdl c fullname sourcePath bindings = .error error ∧
      runConfigured c initial inputs external edge = .rejected error := by
  obtain ⟨error, hm, hb⟩ := mask_hard_error_before_mutation c h outs ins
  refine ⟨error, hm, backend_hdl_rejected c fullname sourcePath bindings error hb, ?_⟩
  simp [runConfigured, hb]

theorem transmit_one_edge {w : Nat} (initial : Initial w) (inputs : Nat → Input)
    (external : Nat → Bus w) (edge : Nat) :
    (run initial inputs external (edge + 1)).tx = convertBus w (inputs edge).din ∧
    (run initial inputs external (edge + 1)).direction =
      logicOfBool (inputs edge).inNotOut := by
  rw [run_eq_history]
  exact ⟨rfl, rfl⟩

theorem receive_two_edge_formula {w : Nat} (initial : Initial w) (inputs : Nat → Input)
    (external : Nat → Bus w) (edge : Nat) :
    (run initial inputs external (edge + 2)).rx =
      resolveBus (driveBus (logicOfBool (inputs edge).inNotOut)
        (convertBus w (inputs edge).din)) (external (edge + 1)) := by
  rw [run_eq_history]
  rfl

theorem receive_startup {w : Nat} (initial : Initial w) (inputs : Nat → Input)
    (external : Nat → Bus w) :
    (run initial inputs external 0).rx = initial.rx ∧
    (run initial inputs external 1).rx =
      resolveBus (driveBus initial.direction initial.tx) (external 0) := by
  constructor
  · rfl
  · rw [run_eq_history]
    rfl

theorem drive_event_identity {w : Nat} (initial : Initial w) (inputs : Nat → Input)
    (external : Nat → Bus w) (edge : Nat) :
    (run initial inputs external (edge + 1)).txEvent = some edge ∧
    (run initial inputs external (edge + 1)).directionEvent = some edge := by
  rw [run_eq_history]
  exact ⟨rfl, rfl⟩

theorem receive_event_identity {w : Nat} (initial : Initial w) (inputs : Nat → Input)
    (external : Nat → Bus w) (edge : Nat) :
    (run initial inputs external (edge + 1)).rxEvent = some edge ∧
    (run initial inputs external (edge + 2)).rxTxEvent =
      activeDataEvent (logicOfBool (inputs edge).inNotOut) (some edge) ∧
    (run initial inputs external (edge + 2)).rxDirectionEvent = some edge := by
  simp only [run_eq_history]
  exact ⟨rfl, rfl, rfl⟩

theorem data_direction_alignment {w : Nat} (initial : Initial w) (inputs : Nat → Input)
    (external : Nat → Bus w) (edge : Nat) :
    (run initial inputs external edge).txEvent =
      (run initial inputs external edge).directionEvent ∧
    (run initial inputs external (edge + 2)).rxTxEvent =
      activeDataEvent (logicOfBool (inputs edge).inNotOut)
        (run initial inputs external (edge + 2)).rxDirectionEvent := by
  simp only [run_eq_history]
  exact ⟨rfl, rfl⟩

theorem internal_origin_exact {w : Nat} (initial : Initial w) (inputs : Nat → Input)
    (external : Nat → Bus w) (edge source : Nat) :
    (run initial inputs external (edge + 2)).rxTxEvent = some source ↔
      (inputs edge).inNotOut = false ∧ edge = source := by
  rw [(receive_event_identity initial inputs external edge).2.1]
  cases (inputs edge).inNotOut <;> simp [activeDataEvent, logicOfBool]

theorem released_has_no_internal_origin {w : Nat} (initial : Initial w)
    (inputs : Nat → Input) (external : Nat → Bus w) (edge : Nat)
    (released : (inputs edge).inNotOut = true) :
    (run initial inputs external (edge + 2)).rxTxEvent = none := by
  rw [(receive_event_identity initial inputs external edge).2.1, released]
  rfl

theorem sampling_no_loss {w : Nat} (initial : Initial w) (inputs : Nat → Input)
    (external : Nat → Bus w) (edge : Nat) :
    ∃ delivery, delivery = edge + 1 ∧
      (run initial inputs external delivery).rxEvent = some edge := by
  exact ⟨edge + 1, rfl, (receive_event_identity initial inputs external edge).1⟩

theorem sampling_no_duplication {w : Nat} (initial : Initial w) (inputs : Nat → Input)
    (external : Nat → Bus w) (a b : Nat)
    (h : (run initial inputs external a).rxEvent =
      (run initial inputs external b).rxEvent) : a = b := by
  simp only [run_eq_history, historySpec] at h
  cases a <;> cases b <;> simp_all [eventAt]

theorem sample_delivery_exact_iff {w : Nat} (initial : Initial w) (inputs : Nat → Input)
    (external : Nat → Bus w) (source delivery : Nat) :
    (run initial inputs external delivery).rxEvent = some source ↔
      delivery = source + 1 := by
  rw [run_eq_history]
  cases delivery with
  | zero => simp [historySpec, eventAt]
  | succ delivery => simp [historySpec, eventAt]

theorem sampling_order (a b : Nat) (h : a < b) : a + 1 < b + 1 := by omega

theorem equal_payloads_distinct_origins {w : Nat} (initial : Initial w) (input : Input)
    (external : Nat → Bus w) (a b : Nat) (h : a ≠ b) :
    (run initial (fun _ => input) external (a + 1)).tx =
      (run initial (fun _ => input) external (b + 1)).tx ∧
    (run initial (fun _ => input) external (a + 1)).txEvent ≠
      (run initial (fun _ => input) external (b + 1)).txEvent := by
  simp only [run_eq_history, historySpec, txAt, eventAt]
  exact ⟨True.intro, fun e => h (Option.some.inj e)⟩

theorem loopback_two_edges {w : Nat} (initial : Initial w) (inputs : Nat → Input)
    (external : Nat → Bus w) (edge : Nat)
    (outputMode : (inputs edge).inNotOut = false)
    (released : external (edge + 1) = constantBus w .floating) :
    (run initial inputs external (edge + 2)).rx = convertBus w (inputs edge).din := by
  rw [receive_two_edge_formula, outputMode, released]
  exact uncontended_drive _

theorem input_delivery {w : Nat} (initial : Initial w) (inputs : Nat → Input)
    (external : Nat → Bus w) (edge : Nat)
    (inputMode : (inputs edge).inNotOut = true) :
    (run initial inputs external (edge + 1)).direction = .one ∧
    (observe (run initial inputs external (edge + 1)) (external (edge + 1))).drive =
      constantBus w .floating ∧
    (run initial inputs external (edge + 2)).rx = external (edge + 1) := by
  constructor
  · rw [(transmit_one_edge initial inputs external edge).2, inputMode]
    rfl
  constructor
  · rw [run_eq_history]
    change driveBus (logicOfBool (inputs edge).inNotOut)
      (convertBus w (inputs edge).din) = constantBus w .floating
    rw [inputMode]
    rfl
  · rw [receive_two_edge_formula, inputMode]
    exact release_receives_external _ _

theorem output_productive {w : Nat} (initial : Initial w) (data : Nat → RawSample)
    (edge : Nat) :
    (run initial (fun t => ⟨data t, false⟩)
      (fun _ => constantBus w .floating) (edge + 2)).rx = convertBus w (data edge) := by
  exact loopback_two_edges initial _ _ edge rfl rfl

theorem input_productive {w : Nat} (initial : Initial w) (data : Nat → RawSample)
    (external : Nat → Bus w) (edge : Nat) :
    (run initial (fun t => ⟨data t, true⟩) external (edge + 2)).rx =
      external (edge + 1) := by
  exact (input_delivery initial _ external edge rfl).2.2

theorem prefix_causality {w : Nat} (initial : Initial w)
    (left right : Nat → Input) (externalLeft externalRight : Nat → Bus w) (edge : Nat)
    (sameInput : ∀ t, t < edge → left t = right t)
    (sameExternal : ∀ t, t < edge → externalLeft t = externalRight t) :
    run initial left externalLeft edge = run initial right externalRight edge := by
  rw [run_eq_history, run_eq_history]
  cases edge with
  | zero => rfl
  | succ edge =>
    cases edge with
    | zero =>
      have inputZero := sameInput 0 (by omega)
      have externalZero := sameExternal 0 (by omega)
      simp only [historySpec, txAt, directionAt, rxAt, eventAt,
        sampledTxEventAt, sampledEventAt]
      rw [inputZero, externalZero]
    | succ edge =>
      have inputCurrent := sameInput (edge + 1) (by omega)
      have inputPrevious := sameInput edge (by omega)
      have externalCurrent := sameExternal (edge + 1) (by omega)
      simp only [historySpec, txAt, directionAt, rxAt, eventAt,
        sampledTxEventAt, sampledEventAt]
      rw [inputCurrent, inputPrevious, externalCurrent]

def finiteOutput {w : Nat} (initial : Initial w) (inputs : Nat → Input)
    (external : Nat → Bus w) (horizon : Nat) : Fin horizon → Output w :=
  fun t => observe (run initial inputs external t.val) (external t.val)

theorem finite_output_contract {w horizon : Nat} (initial : Initial w)
    (inputs : Nat → Input) (external : Nat → Bus w) (t : Fin horizon) :
    finiteOutput initial inputs external horizon t =
      publicSpec initial inputs external t.val := by
  exact (run_contract initial inputs external t.val).2

theorem finite_prefix_consistency {w small large : Nat} (initial : Initial w)
    (inputs : Nat → Input) (external : Nat → Bus w) (h : small ≤ large) (t : Fin small) :
    finiteOutput initial inputs external small t =
      finiteOutput initial inputs external large ⟨t.val, Nat.lt_of_lt_of_le t.isLt h⟩ := rfl

theorem zero_width_unique (a b : Bus 0) : a = b := by
  funext i
  exact Fin.elim0 i

def sample (width value : Nat) (signed : Bool := false) (point : Int := 0) : RawSample :=
  ⟨width, BitVec.ofNat width value, signed, point⟩

def uniformInitial (w : Nat) (tx direction rx : Logic) : Initial w :=
  ⟨constantBus w tx, direction, constantBus w rx⟩

theorem signed_reinterpret_witness :
    (convertWord 16 (sample 8 255 true 0)).toNat = 255 ∧
    (convertWord 16 (sample 8 255 true 0)).toNat ≠ 65535 := by decide

theorem fractional_reinterpret_witness :
    (convertWord 8 (sample 8 3 false 2)).toNat = 3 ∧
    (reinterpretSample (sample 8 3 false 2)).binaryPoint = 0 := by decide

theorem narrowing_witness : (convertWord 4 (sample 8 255)).toNat = 15 := by decide

theorem one_vs_two_edges_witness :
    (run (uniformInitial 1 .zero .zero .unknown)
      (fun _ => ⟨sample 1 1, false⟩) (fun _ => constantBus 1 .floating) 1).rx ⟨0, by decide⟩ =
        .zero ∧
    (run (uniformInitial 1 .zero .zero .unknown)
      (fun _ => ⟨sample 1 1, false⟩) (fun _ => constantBus 1 .floating) 2).rx ⟨0, by decide⟩ =
        .one := by decide

theorem simultaneous_direction_witness :
    (run (uniformInitial 1 .one .zero .unknown)
      (fun _ => ⟨sample 1 0, true⟩) (fun _ => constantBus 1 .zero) 1).rx ⟨0, by decide⟩ =
        .unknown ∧
    (run (uniformInitial 1 .one .zero .unknown)
      (fun _ => ⟨sample 1 0, true⟩) (fun _ => constantBus 1 .zero) 1).direction = .one ∧
    (run (uniformInitial 1 .one .zero .unknown)
      (fun _ => ⟨sample 1 0, true⟩) (fun _ => constantBus 1 .zero) 2).rx ⟨0, by decide⟩ =
        .zero := by decide

theorem output_contention_witness :
    (run (uniformInitial 1 .unknown .unknown .unknown)
      (fun _ => ⟨sample 1 1, false⟩) (fun _ => constantBus 1 .zero) 2).rx ⟨0, by decide⟩ =
        .unknown := by decide

theorem floating_is_not_absence_witness :
    (run (uniformInitial 1 .unknown .unknown .unknown)
      (fun _ => ⟨sample 1 0, true⟩) (fun _ => constantBus 1 .floating) 2).rx ⟨0, by decide⟩ =
        .floating ∧
    (run (uniformInitial 1 .unknown .unknown .unknown)
      (fun _ => ⟨sample 1 0, true⟩) (fun _ => constantBus 1 .floating) 2).rxEvent = some 1 := by decide

theorem startup_unknown_witness :
    (run (uniformInitial 1 .unknown .unknown .unknown)
      (fun _ => ⟨sample 1 0, true⟩) (fun _ => constantBus 1 .zero) 0).rx ⟨0, by decide⟩ =
        .unknown := rfl

theorem parameterized_useful_output (w : Nat) (positive : 0 < w) :
    ∃ initial : Initial w, ∃ data : Nat → RawSample,
      ∀ edge, (run initial (fun t => ⟨data t, false⟩)
        (fun _ => constantBus w .floating) (edge + 2)).rx = convertBus w (data edge) ∧
      ∃ lane : Fin w, lane.val = 0 := by
  refine ⟨uniformInitial w .unknown .unknown .unknown, fun _ => sample w 1, ?_⟩
  intro edge
  exact ⟨output_productive _ _ edge, ⟨⟨0, positive⟩, rfl⟩⟩

theorem parameterized_useful_input (w : Nat) (positive : 0 < w) (external : Nat → Bus w) :
    ∃ initial : Initial w, ∃ data : Nat → RawSample,
      ∀ edge, (run initial (fun t => ⟨data t, true⟩) external (edge + 2)).rx =
        external (edge + 1) ∧ ∃ lane : Fin w, lane.val = 0 := by
  refine ⟨uniformInitial w .unknown .unknown .unknown, fun _ => sample w 0, ?_⟩
  intro edge
  exact ⟨input_productive _ _ external edge, ⟨⟨0, positive⟩, rfl⟩⟩

end Casper.GpioBidir

namespace Casper.GpioBidir
namespace Simulink
open Casper.Simulink

def inputs (w : Nat) : Ports := join (single (packed w)) (single flagTy)

/-- Two bits per received pad preserve all four logic levels. -/
def outputs (w : Nat) : Ports := bus (Fin w) (packed 2)

def encode : Logic → BitVec 2
  | .zero => 0
  | .one => 1
  | .floating => 2
  | .unknown => 3

def readPins {w : Nat} (x : PortFrame (inputs w)) : Input :=
  ⟨⟨w, x.data (.inl ()), false, 0⟩, (x.data (.inr ())).getLsbD 0⟩

/-- Sync tracks the direction decision used for this pad sample. The
transmit value itself may have been disconnected by that decision. -/
def frame {w : Nat} (pulse : Nat → Bool) (o : Output w) : PortFrame (outputs w) :=
  ⟨fun i => encode (o.dout i), (o.sampledDirectionEvent.map pulse).getD false⟩

def block {w : Nat} (initial : Initial w) (external : Nat → Bus w) :
    SimulinkBlock (inputs w) (outputs w) :=
  ⟨fun x t => frame (pulses x) (observe (run initial (readPins ∘ x) external t) (external t))⟩

theorem spec {w : Nat} (initial : Initial w) (external : Nat → Bus w) :
    Spec (block initial external)
      (fun x t => frame (pulses x) (publicSpec initial (readPins ∘ x) external t)) := by
  intro x
  funext t
  exact congrArg (frame (pulses x)) (run_contract initial (readPins ∘ x) external t).2

theorem sync {w : Nat} (initial : Initial w) (external : Nat → Bus w) :
    SyncContract (block initial external) 2 := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  rw [spec initial external x]
  funext t
  cases t with
  | zero => rfl
  | succ t => cases t <;> rfl

end Simulink
end Casper.GpioBidir
