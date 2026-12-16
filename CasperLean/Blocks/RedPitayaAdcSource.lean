import CasperLean.Blocks.RedPitayaAdcModel

/-!
Pinned SLX graph and resolved MATLAB callback model for red_pitaya_adc.
Native Constant Value/type/sample-time attributes are absent. ResolvedConstants
therefore supplies already resolved Boolean/word values; no vendor default or
raw floating-point-to-gateway conversion is asserted. This module's interpreter
models the saved combinational simulation graph, separately from the HDL.
-/
namespace Casper.RedPitayaAdc.Source

def maskChoices : List Nat := [10, 14]
def maskDefault : Width := .bits14
def initializerName : String := "red_pitaya_adc_mask(gcb);"

theorem mask_configuration (w : Width) : width w ∈ maskChoices := by
  cases w <;> decide

theorem mask_default_width : width maskDefault = 14 := rfl

inductive Node where
  | resetIn | constQ | constValid | constI | convertReset
  | gatewayI | gatewayQ | gatewayValid | gatewayReset
  | validOut | iOut | qOut
  deriving DecidableEq

inductive Kind where
  | inport | constant | convert | gatewayIn | gatewayOut | outport
  deriving DecidableEq

def nodes : List Node :=
  [.resetIn, .constQ, .constValid, .constI, .convertReset,
   .gatewayI, .gatewayQ, .gatewayValid, .gatewayReset, .validOut, .iOut, .qOut]

def nodeSid : Node → Nat
  | .resetIn => 2617
  | .constQ => 2938
  | .constValid => 2638
  | .constI => 2650
  | .convertReset => 2619
  | .gatewayI => 2660
  | .gatewayQ => 2940
  | .gatewayValid => 2644
  | .gatewayReset => 2620
  | .validOut => 2646
  | .iOut => 2666
  | .qOut => 2710

def nodeKind : Node → Kind
  | .resetIn => .inport
  | .constQ | .constValid | .constI => .constant
  | .convertReset => .convert
  | .gatewayI | .gatewayQ | .gatewayValid => .gatewayIn
  | .gatewayReset => .gatewayOut
  | .validOut | .iOut | .qOut => .outport

def nodeName : Node → String
  | .resetIn => "adc_reset_in"
  | .constQ => "Constant3"
  | .constValid => "Constant4"
  | .constI => "Constant6"
  | .convertReset => "convert_adc_reset_in"
  | .gatewayI => "xps_library_ADCs_red_pitaya_adc_adc0_data_i_out"
  | .gatewayQ => "xps_library_ADCs_red_pitaya_adc_adc1_data_q_out"
  | .gatewayValid => "xps_library_ADCs_red_pitaya_adc_adc_data_val_out"
  | .gatewayReset => "xps_library_ADCs_red_pitaya_adc_adc_reset_in"
  | .validOut => "adc_data_val_out"
  | .iOut => "adc0_data_i_out"
  | .qOut => "adc1_data_q_out"

/-- Source order, with each edge's only input/output port equal to one. -/
def wires : List (Node × Node) :=
  [(.gatewayQ, .qOut), (.gatewayI, .iOut), (.gatewayValid, .validOut),
   (.constQ, .gatewayQ), (.constI, .gatewayI), (.constValid, .gatewayValid),
   (.convertReset, .gatewayReset), (.resetIn, .convertReset)]

def driver : Node → Option Node
  | .qOut => some .gatewayQ
  | .iOut => some .gatewayI
  | .validOut => some .gatewayValid
  | .gatewayQ => some .constQ
  | .gatewayI => some .constI
  | .gatewayValid => some .constValid
  | .gatewayReset => some .convertReset
  | .convertReset => some .resetIn
  | _ => none

theorem graph_shape : nodes.length = 12 ∧ wires.length = 8 ∧ nodes.Nodup := by decide

theorem node_inventory_complete (n : Node) : n ∈ nodes := by cases n <;> decide

theorem graph_wiring :
    wires.map (fun e => driver e.2) = wires.map (fun e => some e.1) := by decide

/-- Every driver has exactly its source edge in the complete saved graph.
This reverse direction detects a dropped or duplicated internal connection. -/
theorem graph_connections_complete (src dst : Node) :
    driver dst = some src ↔ (src, dst) ∈ wires := by
  cases src <;> cases dst <;> decide

theorem graph_wires_unique : wires.Nodup := by decide

def sourcePorts : List (String × Bool × Option Nat) :=
  [("adc_reset_in", true, none), ("adc_data_val_out", false, none),
   ("adc0_data_i_out", false, some 2), ("adc1_data_q_out", false, some 3)]

theorem public_interface :
    sourcePorts.length = 4 ∧ sourcePorts.filter (fun p => p.2.1) =
      [("adc_reset_in", true, none)] := by decide

/-- The missing first-port numbering is an external Simulink default boundary. -/
def constantValueAttributes : List (Node × Option String) :=
  [(.constQ, none), (.constValid, none), (.constI, none)]

theorem constant_values_unset :
    constantValueAttributes.map Prod.snd = [none, none, none] := rfl

def dataGatewayParameters : List (String × String) :=
  [("arith_type", "Signed  (2's comp)"), ("n_bits", "14"), ("bin_pt", "0"),
   ("rows", "1"), ("columns", "1"), ("quantization", "Truncate"),
   ("overflow", "Wrap"), ("period", "1"), ("UseAsADC", "off"),
   ("default_value", "0"), ("inherit_from_input", "off"), ("hdl_port", "on")]

def validGatewayParameters : List (String × String) :=
  [("arith_type", "Boolean"), ("n_bits", "16"), ("bin_pt", "14"),
   ("rows", "1"), ("columns", "1"), ("quantization", "Round  (unbiased: +/- Inf)"),
   ("overflow", "Saturate"), ("period", "1"), ("UseAsADC", "off"),
   ("default_value", "0"), ("inherit_from_input", "off"), ("hdl_port", "on")]

def resetConvertParameters : List (String × String) :=
  [("arith_type", "Boolean"), ("n_bits", "16"), ("bin_pt", "14"),
   ("quantization", "Truncate"), ("overflow", "Wrap"),
   ("en", "off"), ("latency", "0"), ("pipeline", "off")]

theorem primitive_metadata :
    ("arith_type", "Boolean") ∈ validGatewayParameters ∧
    ("latency", "0") ∈ resetConvertParameters ∧
    ("bin_pt", "0") ∈ dataGatewayParameters := by decide

/-- ASCII alphanumerics; underscores and all other characters become separators. -/
def asciiAlnum (c : Char) : Bool :=
  let n := c.toNat
  decide ((48 ≤ n ∧ n ≤ 57) ∨ (65 ≤ n ∧ n ≤ 90) ∨ (97 ≤ n ∧ n ≤ 122))

/-- Resolved one-pass normalizer for replacement, underscore collapse and trimming.
Its structural properties are proved below; execution of MATLAB's string library
is an external correspondence boundary, including standalone empty helper inputs. -/
def sanitizeAux (started pending : Bool) : List Char → List Char
  | [] => []
  | c :: cs =>
      if asciiAlnum c then
        (if started && pending then ['_', c] else [c]) ++ sanitizeAux true false cs
      else sanitizeAux started true cs

def cleanName (name : List Char) : List Char := sanitizeAux false false name

def nameCharAllowed (c : Char) : Bool := asciiAlnum c || c == '_'

theorem sanitation_safe (name : List Char) (started pending : Bool) :
    (sanitizeAux started pending name).all nameCharAllowed = true := by
  induction name generalizing started pending with
  | nil => rfl
  | cons c cs ih =>
      simp only [sanitizeAux]
      split
      · rename_i hc
        cases started <;> cases pending <;> simp [nameCharAllowed, hc, ih]
      · exact ih _ _

theorem sanitation_witness :
    cleanName "__board/a--b___".toList = "board_a_b".toList ∧
    cleanName "[x]\\y^z`".toList = "x_y_z".toList := by decide

def renamedChars (root suffix : String) : List Char :=
  cleanName (root.toList ++ ['_'] ++ suffix.toList)

/-- Canonical model-facing name supplied to YellowBlock.register_gateway.
The argument is the saved gateway_source_path, before toolflow shortens
fullpath. Registry tokens and collision-safe internal wires are a later
toolflow resolution boundary, not this canonical exported-port name. -/
def gatewayName (root suffix : String) : String :=
  String.ofList (cleanName (root.toList ++ ['_'] ++ suffix.toList))

theorem gateway_callback_agreement (root suffix : String) :
    (gatewayName root suffix).toList = renamedChars root suffix := by
  simp [gatewayName, renamedChars]

theorem repeated_separator_gateway :
    gatewayName "__model/a__b///" "adc0_data_i_out" = "model_a_b_adc0_data_i_out" ∧
    (gatewayName "__model/a__b///" "adc0_data_i_out").toList =
      renamedChars "__model/a__b///" "adc0_data_i_out" := by decide

theorem callback_names_safe (root suffix : String) :
    (renamedChars root suffix).all nameCharAllowed = true :=
  sanitation_safe _ false false

theorem sanitation_nonempty_last (beforeChars : List Char) (last : Char)
    (h : asciiAlnum last = true) (started pending : Bool) :
    sanitizeAux started pending (beforeChars ++ [last]) ≠ [] := by
  induction beforeChars generalizing started pending with
  | nil => cases started <;> cases pending <;> simp [sanitizeAux, h]
  | cons c cs ih =>
      simp only [List.cons_append, sanitizeAux]
      split
      · cases started <;> cases pending <;> simp
      · exact ih _ _

theorem renamed_nonempty (root suffix : String) (beforeChars : List Char) (last : Char)
    (hs : suffix.toList = beforeChars ++ [last]) (h : asciiAlnum last = true) :
    renamedChars root suffix ≠ [] := by
  unfold renamedChars cleanName
  rw [hs]
  simpa only [List.append_assoc] using
    sanitation_nonempty_last (root.toList ++ ['_'] ++ beforeChars) last h false false

theorem callback_names_nonempty (root : String) :
    renamedChars root "adc_reset_in" ≠ [] ∧
    renamedChars root "adc_data_val_out" ≠ [] ∧
    renamedChars root "adc0_data_i_out" ≠ [] ∧
    renamedChars root "adc1_data_q_out" ≠ [] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact renamed_nonempty root _ "adc_reset_i".toList 'n' (by decide) (by decide)
  · exact renamed_nonempty root _ "adc_data_val_ou".toList 't' (by decide) (by decide)
  · exact renamed_nonempty root _ "adc0_data_i_ou".toList 't' (by decide) (by decide)
  · exact renamed_nonempty root _ "adc1_data_q_ou".toList 't' (by decide) (by decide)

inductive Phase where
  | outputs | inputs
  deriving DecidableEq

structure Gateway where
  path : String
  name : String
  deriving DecidableEq

inductive Assignment where
  | binaryPoint (value : Int)
  | bits (value : Nat)
  | name (value : List Char)
  deriving DecidableEq

structure Mutation where
  target : String
  assignments : List Assignment
  deriving DecidableEq

structure CallbackResult where
  mutations : List Mutation
  error : Option (Phase × String)
  deriving DecidableEq

def renameOnly (root suffix : String) (g : Gateway) : Mutation :=
  ⟨g.path, [.name (renamedChars root suffix)]⟩

def configureData (w : Width) (root suffix : String) (g : Gateway) : Mutation :=
  ⟨g.path, [.binaryPoint 0, .bits (width w), .name (renamedChars root suffix)]⟩

def outputMutation (root : String) (g : Gateway) : Option Mutation :=
  if g.name.endsWith "adc_reset_in" then some (renameOnly root "adc_reset_in" g)
  else none

def inputMutation (w : Width) (root : String) (g : Gateway) : Option Mutation :=
  if g.name.endsWith "adc_data_val_out" then some (renameOnly root "adc_data_val_out" g)
  else if g.name.endsWith "adc0_data_i_out" then some (configureData w root "adc0_data_i_out" g)
  else if g.name.endsWith "adc1_data_q_out" then some (configureData w root "adc1_data_q_out" g)
  else none

/-- Preserve successful mutations before the first unknown gateway, just as the loops do. -/
def gatewayLoop (phase : Phase) (resolve : Gateway → Option Mutation) :
    List Gateway → CallbackResult
  | [] => ⟨[], none⟩
  | g :: gs =>
      match resolve g with
      | none => ⟨[], some (phase, g.path)⟩
      | some m =>
          let tail := gatewayLoop phase resolve gs
          ⟨m :: tail.mutations, tail.error⟩

def callback (w : Width) (root : String) (outs ins : List Gateway) : CallbackResult :=
  let first := gatewayLoop .outputs (outputMutation root) outs
  match first.error with
  | some _ => first
  | none =>
      let second := gatewayLoop .inputs (inputMutation w root) ins
      ⟨first.mutations ++ second.mutations, second.error⟩

/-- Independent list contract: update exactly the recognized initial segment,
and report the first unrecognized gateway. It does not call gatewayLoop. -/
def loopSpecification (phase : Phase) (resolve : Gateway → Option Mutation)
    (gateways : List Gateway) : CallbackResult :=
  ⟨(gateways.takeWhile (fun g => (resolve g).isSome)).filterMap resolve,
   (gateways.find? (fun g => (resolve g).isNone)).map (fun g => (phase, g.path))⟩

theorem gateway_loop_contract (phase : Phase) (resolve : Gateway → Option Mutation)
    (gateways : List Gateway) :
    gatewayLoop phase resolve gateways = loopSpecification phase resolve gateways := by
  induction gateways with
  | nil => rfl
  | cons g gs ih =>
      cases h : resolve g with
      | none => simp [gatewayLoop, loopSpecification, h]
      | some m =>
          simp only [gatewayLoop, h]
          rw [ih]
          simp [loopSpecification, h]

/-- Public callback specification expressed through list prefixes and first
failure search; the source's output phase has priority over its input phase. -/
def callbackSpecification (w : Width) (root : String) (outs ins : List Gateway) :
    CallbackResult :=
  let outSpec := loopSpecification .outputs (outputMutation root) outs
  let inSpec := loopSpecification .inputs (inputMutation w root) ins
  match outSpec.error with
  | some _ => outSpec
  | none => ⟨outSpec.mutations ++ inSpec.mutations, inSpec.error⟩

theorem callback_contract (w : Width) (root : String) (outs ins : List Gateway) :
    callback w root outs ins = callbackSpecification w root outs ins := by
  simp [callback, callbackSpecification, gateway_loop_contract]

def errorMessage (error : Phase × String) : String := "Unknown gateway name: " ++ error.2

def callbackErrorString (result : CallbackResult) : Option String := result.error.map errorMessage

theorem error_message_exact (phase : Phase) (path : String) :
    errorMessage (phase, path) = "Unknown gateway name: " ++ path := rfl

theorem unknown_output_message (w : Width) (root path : String) (ins : List Gateway) :
    callbackErrorString (callback w root [⟨path, "wrong"⟩] ins) =
      some ("Unknown gateway name: " ++ path) := rfl

theorem callback_empty (w : Width) (root : String) :
    callback w root [] [] = ⟨[], none⟩ := rfl

theorem output_error_before_inputs (w : Width) (root : String) (outs ins : List Gateway)
    (e : Phase × String)
    (h : (gatewayLoop .outputs (outputMutation root) outs).error = some e) :
    callback w root outs ins = gatewayLoop .outputs (outputMutation root) outs := by
  simp [callback, h]

theorem gateway_unknown_first (phase : Phase) (resolve : Gateway → Option Mutation)
    (g : Gateway) (rest : List Gateway) (h : resolve g = none) :
    gatewayLoop phase resolve (g :: rest) = ⟨[], some (phase, g.path)⟩ := by
  simp [gatewayLoop, h]

theorem gateway_success_prefix (phase : Phase) (resolve : Gateway → Option Mutation)
    (g : Gateway) (m : Mutation) (rest : List Gateway) (h : resolve g = some m) :
    (gatewayLoop phase resolve (g :: rest)).mutations =
      m :: (gatewayLoop phase resolve rest).mutations ∧
    (gatewayLoop phase resolve (g :: rest)).error = (gatewayLoop phase resolve rest).error := by
  simp [gatewayLoop, h]

theorem gateway_loop_productive (phase : Phase) (resolve : Gateway → Option Mutation)
    (gs : List Gateway) (h : ∀ g ∈ gs, ∃ m, resolve g = some m) :
    (gatewayLoop phase resolve gs).error = none ∧
    (gatewayLoop phase resolve gs).mutations.length = gs.length := by
  induction gs with
  | nil => simp [gatewayLoop]
  | cons g gs ih =>
      obtain ⟨m, hm⟩ := h g (by simp)
      have ht : ∀ x ∈ gs, ∃ m, resolve x = some m := by
        intro x hx
        exact h x (by simp [hx])
      have hi := ih ht
      simp [gatewayLoop, hm, hi.1, hi.2]

def savedRoot : String := "xps_library/ADCs/red_pitaya_adc"
def savedGateway (n : Node) : Gateway := ⟨savedRoot ++ "/" ++ nodeName n, nodeName n⟩
def savedOutputs : List Gateway := [savedGateway .gatewayReset]
def savedInputs : List Gateway :=
  [savedGateway .gatewayI, savedGateway .gatewayQ, savedGateway .gatewayValid]

theorem saved_callback_productive (w : Width) :
    (callback w "xps_library/ADCs/red_pitaya_adc" savedOutputs savedInputs).error = none ∧
    (callback w "xps_library/ADCs/red_pitaya_adc" savedOutputs savedInputs).mutations.length = 4 := by
  cases w <;> decide +kernel

theorem duplicate_suffix_not_rejected :
    (callback .bits10 "board" []
      [⟨"first", "adc0_data_i_out"⟩, ⟨"second", "adc0_data_i_out"⟩]).error = none := by decide +kernel

theorem unknown_output_witness :
    callback .bits14 "board" [⟨"bad-out", "wrong"⟩] [⟨"bad-in", "wrong"⟩] =
      ⟨[], some (.outputs, "bad-out")⟩ := by decide

theorem data_assignment_order (w : Width) (root suffix : String) (g : Gateway) :
    (configureData w root suffix g).assignments =
      [.binaryPoint 0, .bits (width w), .name (renamedChars root suffix)] := rfl

/-- Explicit add_port arguments. none records an omitted Python argument,
rather than asserting a yellow-block framework default. -/
structure JasperPort where
  port : String
  signal : String
  input : Bool
  bits : Option Nat
  parentPort : Option Bool
  parentSignal : Option Bool
  deriving DecidableEq

def jasperSources : List String :=
  ["red_pitaya_adc/*.v", "red_pitaya_adc/adc_data_fifo/*.xci"]

def jasperPorts (w : Width) (fullname : String) : List JasperPort :=
  [⟨"ADC_DATA_IN1", "ADC_DATA_IN1", true, some (width w), some true, none⟩,
   ⟨"ADC_DATA_IN2", "ADC_DATA_IN2", true, some (width w), some true, none⟩,
   ⟨"ADC_CLK_STB_OUT", "ADC_CLK_STB_OUT", false, none, some true, none⟩,
   ⟨"DSP_CLK_IN", "user_clk", true, none, none, some false⟩,
   ⟨"DSP_RST_IN", "user_rst", true, none, none, some false⟩,
   ⟨"ADC_RST_IN2", "adc_rst", true, none, none, some false⟩,
   ⟨"ADC_CLK_IN", "adc_clk", true, none, none, some false⟩,
   ⟨"ADC_RST_IN", gatewayName fullname "adc_reset_in", true, none, none, none⟩,
   ⟨"ADC_DATA_VAL_OUT", gatewayName fullname "adc_data_val_out", false, none, none, none⟩,
   ⟨"ADC0_DATA_I_OUT", gatewayName fullname "adc0_data_i_out", false, some (width w), none, none⟩,
   ⟨"ADC1_DATA_Q_OUT", gatewayName fullname "adc1_data_q_out", false, some (width w), none, none⟩]

def jasperParameter (w : Width) : String × Nat := ("NUM_OF_BITS", width w)
def pinIndices (w : Width) : List Nat := List.range (width w)

/-- Clock name, min/max selection, decimal nanoseconds, add-delay flag, port. -/
def inputDelayConstraints : List (String × String × String × Bool × String) :=
  [("ADC_CLK_IN_P", "min", "3.4", true, "ADC_DATA_IN1[*]"),
   ("ADC_CLK_IN_P", "max", "3.4", true, "ADC_DATA_IN1[*]"),
   ("ADC_CLK_IN_P", "min", "3.4", true, "ADC_DATA_IN2[*]"),
   ("ADC_CLK_IN_P", "max", "3.4", true, "ADC_DATA_IN2[*]")]

def pinConstraintNames : List String := ["ADC_DATA_IN1", "ADC_DATA_IN2", "ADC_CLK_STB_OUT"]
def preSynthesisCommands : List String := []

theorem jasper_structure (w : Width) (fullname : String) :
    (jasperPorts w fullname).length = 11 ∧
    (jasperPorts w fullname).filterMap JasperPort.bits = [width w, width w, width w, width w] ∧
    jasperParameter w = ("NUM_OF_BITS", width w) ∧
    inputDelayConstraints.length = 4 ∧ pinConstraintNames.length = 3 ∧
    preSynthesisCommands = [] := by
  simp [jasperPorts, jasperParameter, inputDelayConstraints, pinConstraintNames, preSynthesisCommands]

theorem pin_indices_exact (w : Width) (i : Nat) : i ∈ pinIndices w ↔ i < width w := by
  simp [pinIndices]

/-- Physical board reset output bindings: separate synchronous-release
pipelines are driven by the same loss-of-lock disjunction. -/
def infrastructureResetBindings : List (String × String × String) :=
  [("dsp_rst", "dsp_clk", "clocks_unlocked"),
   ("adc_rst", "adc_clk_125", "clocks_unlocked"),
   ("dac_rst", "adc_clk_125", "adc_rst")]

structure InfrastructureResetSync where
  first : Bool := true
  second : Bool := true
  deriving DecidableEq

def infrastructureResetStep (s : InfrastructureResetSync) (edge async : Bool) :
    InfrastructureResetSync :=
  if async then ⟨true, true⟩
  else if edge then ⟨false, s.first⟩ else s

def clocksUnlocked (adcLocked dspLocked : Bool) : Bool := !(adcLocked && dspLocked)

def boardDspReset (s : InfrastructureResetSync) (edge adcLocked dspLocked : Bool) : Bool :=
  (infrastructureResetStep s edge (clocksUnlocked adcLocked dspLocked)).second

theorem infrastructure_reset_asserts (s : InfrastructureResetSync)
    (edge adcLocked dspLocked : Bool)
    (h : adcLocked = false ∨ dspLocked = false) :
    boardDspReset s edge adcLocked dspLocked = true := by
  rcases h with h | h <;> simp [boardDspReset, infrastructureResetStep, clocksUnlocked, h]

theorem infrastructure_reset_release (s : InfrastructureResetSync) :
    infrastructureResetStep (infrastructureResetStep s true false) true false =
      ⟨false, false⟩ ∧
    infrastructureResetStep s false false = s := by
  simp [infrastructureResetStep]

theorem infrastructure_reset_two_edges :
    (infrastructureResetStep ⟨true, true⟩ true false).second = true ∧
    (infrastructureResetStep (infrastructureResetStep ⟨true, true⟩ true false)
      true false).second = false := by decide

theorem jasper_reset_domains (w : Width) (fullname : String) :
    (jasperPorts w fullname).filterMap
      (fun p => if p.port == "DSP_RST_IN" || p.port == "ADC_RST_IN2" || p.port == "ADC_RST_IN"
        then some p.signal else none) =
      ["user_rst", "adc_rst", gatewayName fullname "adc_reset_in"] ∧
    infrastructureResetBindings.head? = some ("dsp_rst", "dsp_clk", "clocks_unlocked") ∧
    ∀ s edge adcLocked dspLocked, adcLocked = false ∨ dspLocked = false →
      boardDspReset s edge adcLocked dspLocked = true := by
  exact ⟨by simp [jasperPorts], rfl, infrastructure_reset_asserts⟩

/-- All four canonical gateway names agree with the callback for every root;
the saved full path, including repeated underscores, is normalized as a whole. -/
theorem jasper_gateway_names (w : Width) (root : String) :
    ((jasperPorts w root).drop 7).map (fun p => p.signal.toList) =
      [renamedChars root "adc_reset_in", renamedChars root "adc_data_val_out",
       renamedChars root "adc0_data_i_out", renamedChars root "adc1_data_q_out"] := by
  simp [jasperPorts, gateway_callback_agreement]

/- The following primitive interpreter is the saved simulation graph. Typed
constant values are fixed for a run; the only varying external input is reset.
The already resolved Boolean reset converter and gateway transfers are identity
operations. Analog quantization and omitted vendor defaults are not modeled. -/
structure ResolvedConstants (w : Width) where
  valid : Bool
  data : Channels (Word w)

inductive Value (w : Width) where
  | boolean (b : Bool)
  | word (x : Word w)
  deriving DecidableEq

def primitive (w : Width) (c : ResolvedConstants w) (reset : Bool)
    (n : Node) (input : Option (Value w)) : Option (Value w) :=
  match n with
  | .resetIn => some (.boolean reset)
  | .constQ => some (.word c.data.q)
  | .constValid => some (.boolean c.valid)
  | .constI => some (.word c.data.i)
  | _ => input

def eval (w : Width) (c : ResolvedConstants w) (reset : Bool) :
    Nat → Node → Option (Value w)
  | 0, _ => none
  | fuel + 1, n => primitive w c reset n ((driver n).bind (eval w c reset fuel))

def expectedValue (w : Width) (c : ResolvedConstants w) (reset : Bool) : Node → Value w
  | .resetIn | .convertReset | .gatewayReset => .boolean reset
  | .constQ | .gatewayQ | .qOut => .word c.data.q
  | .constValid | .gatewayValid | .validOut => .boolean c.valid
  | .constI | .gatewayI | .iOut => .word c.data.i

theorem graph_evaluation (w : Width) (c : ResolvedConstants w) (reset : Bool) (n : Node) :
    eval w c reset 3 n = some (expectedValue w c reset n) := by
  cases n <;> rfl

theorem graph_fuel_stable (w : Width) (c : ResolvedConstants w) (reset : Bool)
    (extra : Nat) (n : Node) : eval w c reset (extra + 3) n = eval w c reset 3 n := by
  cases n <;> rfl

def readBool {w : Width} : Option (Value w) → Option Bool
  | some (.boolean b) => some b
  | _ => none

def readWord {w : Width} : Option (Value w) → Option (Word w)
  | some (.word x) => some x
  | _ => none

structure SimulationOutput (w : Width) where
  valid : Option Bool
  i : Option (Word w)
  q : Option (Word w)
  resetToHardware : Option Bool
  deriving DecidableEq

def runGraph (w : Width) (c : ResolvedConstants w) (reset : Bool) : SimulationOutput w :=
  ⟨readBool (eval w c reset 3 .validOut), readWord (eval w c reset 3 .iOut),
   readWord (eval w c reset 3 .qOut), readBool (eval w c reset 3 .gatewayReset)⟩

/-- Direct public contract, with no calls to graph execution or its primitives. -/
def simulationSpec (w : Width) (c : ResolvedConstants w) (reset : Bool) : SimulationOutput w :=
  ⟨some c.valid, some c.data.i, some c.data.q, some reset⟩

theorem simulation_contract (w : Width) (c : ResolvedConstants w) (reset : Bool) :
    runGraph w c reset = simulationSpec w c reset := by
  simp [runGraph, graph_evaluation, expectedValue, readBool, readWord, simulationSpec]

def runStream (w : Width) (c : ResolvedConstants w) (reset : Nat → Bool) :
    Nat → SimulationOutput w := fun t => runGraph w c (reset t)

def runPrefix (w : Width) (c : ResolvedConstants w) (reset : Nat → Bool) (length : Nat) :
    List (SimulationOutput w) := (List.range length).map (runStream w c reset)

theorem simulation_stream_contract (w : Width) (c : ResolvedConstants w)
    (reset : Nat → Bool) (t : Nat) :
    runStream w c reset t = ⟨some c.valid, some c.data.i, some c.data.q, some (reset t)⟩ :=
  simulation_contract w c (reset t)

theorem simulation_public_reset_independent (w : Width) (c : ResolvedConstants w)
    (r s : Bool) :
    (runGraph w c r).valid = (runGraph w c s).valid ∧
    (runGraph w c r).i = (runGraph w c s).i ∧
    (runGraph w c r).q = (runGraph w c s).q := by
  simp [simulation_contract, simulationSpec]

theorem simulation_present (w : Width) (c : ResolvedConstants w) (reset : Bool) :
    (runGraph w c reset).valid = some c.valid ∧
    (runGraph w c reset).i = some c.data.i ∧
    (runGraph w c reset).q = some c.data.q ∧
    (runGraph w c reset).resetToHardware = some reset := by
  simp [simulation_contract, simulationSpec]

theorem simulation_numerical_identity (w : Width) (c : ResolvedConstants w) (reset : Bool) :
    (runGraph w c reset).i.map (signed w) = some (signed w c.data.i) ∧
    (runGraph w c reset).q.map (signed w) = some (signed w c.data.q) := by
  simp [simulation_contract, simulationSpec]

theorem simulation_progress (w : Width) (c : ResolvedConstants w)
    (reset : Nat → Bool) (t : Nat) :
    ∃ out, runStream w c reset t = out ∧ out.i = some c.data.i ∧ out.q = some c.data.q := by
  refine ⟨runStream w c reset t, rfl, ?_, ?_⟩ <;>
    simp [simulation_stream_contract]

theorem simulation_prefix_length (w : Width) (c : ResolvedConstants w)
    (reset : Nat → Bool) (n : Nat) : (runPrefix w c reset n).length = n := by
  simp [runPrefix]

theorem simulation_prefix_consistency (w : Width) (c : ResolvedConstants w)
    (reset : Nat → Bool) (m n : Nat) (h : m ≤ n) :
    (runPrefix w c reset n).take m = runPrefix w c reset m := by
  simp only [runPrefix, ← List.map_take, List.take_range, Nat.min_eq_left h]

/-- Ghost provenance traverses the same wiring without consulting any payload. -/
def originEval (t : Nat) : Nat → Node → Option (Nat × Node)
  | 0, _ => none
  | fuel + 1, n =>
      match driver n with
      | none => some (t, n)
      | some source => originEval t fuel source

structure TaggedSimulationOutput (w : Width) where
  output : SimulationOutput w
  validOrigin : Option (Nat × Node)
  iOrigin : Option (Nat × Node)
  qOrigin : Option (Nat × Node)
  resetOrigin : Option (Nat × Node)

def runTaggedGraph (w : Width) (c : ResolvedConstants w) (reset : Bool) (t : Nat) :
    TaggedSimulationOutput w :=
  ⟨runGraph w c reset, originEval t 3 .validOut, originEval t 3 .iOut,
   originEval t 3 .qOut, originEval t 3 .gatewayReset⟩

theorem simulation_origins (w : Width) (c : ResolvedConstants w) (reset : Bool) (t : Nat) :
    (runTaggedGraph w c reset t).validOrigin = some (t, .constValid) ∧
    (runTaggedGraph w c reset t).iOrigin = some (t, .constI) ∧
    (runTaggedGraph w c reset t).qOrigin = some (t, .constQ) ∧
    (runTaggedGraph w c reset t).resetOrigin = some (t, .resetIn) := by
  simp [runTaggedGraph, originEval, driver]

theorem simulation_no_event_duplication (w : Width) (c : ResolvedConstants w)
    (r s : Bool) (a b : Nat)
    (h : (runTaggedGraph w c r a).iOrigin = (runTaggedGraph w c s b).iOrigin) : a = b := by
  simpa [runTaggedGraph, originEval, driver] using h

theorem simulation_no_lane_exchange (w : Width) (c : ResolvedConstants w)
    (reset : Bool) (t : Nat) :
    (runTaggedGraph w c reset t).iOrigin ≠ (runTaggedGraph w c reset t).qOrigin := by
  simp [runTaggedGraph, originEval, driver]

theorem simulation_event_order (w : Width) (c : ResolvedConstants w)
    (r s : Bool) (a b : Nat) (h : a < b) :
    ∃ first last, (runTaggedGraph w c r a).iOrigin = some (first, .constI) ∧
      (runTaggedGraph w c s b).iOrigin = some (last, .constI) ∧ first < last := by
  exact ⟨a, b, (simulation_origins w c r a).2.1, (simulation_origins w c s b).2.1, h⟩

theorem simulation_two_width_witness (w : Width) :
    ∃ c : ResolvedConstants w, (runGraph w c false).valid = some true ∧
      (runGraph w c false).i = some (zeroWord w) ∧
      (runGraph w c false).q = some (topWord w) := by
  refine ⟨⟨true, ⟨zeroWord w, topWord w⟩⟩, ?_⟩
  simp [simulation_contract, simulationSpec]

end Casper.RedPitayaAdc.Source
