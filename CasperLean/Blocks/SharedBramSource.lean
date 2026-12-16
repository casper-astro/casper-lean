import Std

/-!
# Shared BRAM fixed-source request adapters

These pure adapters cover the changes in `bram.py`, `YellowBlock.gateway_name`,
`clear_name.m` and `eval_param.m` at upstream commit
399af2dbf3766648359443b6389f79f72bb1368b. They describe resolved requests;
they do not execute Python, MATLAB, regular expressions, vendor constructors,
the gateway-registration callback or workspace resolution. In particular they
are not an HDL or complete backend-graph interpreter.
-/

namespace Casper.SharedBram

/-- Standalone is a simulation profile with no Python bus-backend invocation. -/
inductive Bus where
  | standalone | wishbone | axi
  deriving DecidableEq, Repr

namespace FixedSource

def sourcePin : String := "399af2dbf3766648359443b6389f79f72bb1368b"

/-- The caller supplies the already selected first architecture string. The
source's `else` covers every string other than the exact AXI4-Lite spelling. -/
def backendBus (architecture : String) : Bus :=
  if architecture = "AXI4-Lite" then .axi else .wishbone

theorem backend_bus_partition (architecture : String) :
    (architecture = "AXI4-Lite" ∧ backendBus architecture = .axi) ∨
    (architecture ≠ "AXI4-Lite" ∧ backendBus architecture = .wishbone) := by
  by_cases h : architecture = "AXI4-Lite" <;> simp [backendBus, h]

def clockAdditions : Bus → List String
  | .standalone => []
  | .wishbone => ["wb_clk"]
  | .axi => ["axil_clk", "user_clk"]

/-- `extend` and `append` retain all existing requirements in their order,
including duplicates. No resource availability is assumed. -/
def initializeRequirements (bus : Bus) (previous : List String) : List String :=
  previous ++ clockAdditions bus

theorem requirements_contract (bus : Bus) (previous : List String) :
    (bus = .standalone → initializeRequirements bus previous = previous) ∧
    (bus = .wishbone → initializeRequirements bus previous = previous ++ ["wb_clk"]) ∧
    (bus = .axi → initializeRequirements bus previous = previous ++ ["axil_clk", "user_clk"]) := by
  cases bus <;> simp [initializeRequirements, clockAdditions]

theorem requirements_preserve_existing (bus : Bus) (previous : List String) :
    (initializeRequirements bus previous).take previous.length = previous ∧
    (∀ resource, resource ∈ previous → resource ∈ initializeRequirements bus previous) := by
  constructor
  · simp [initializeRequirements]
  · intro resource h
    exact List.mem_append_left _ h

theorem requirements_exact_suffix (bus : Bus) (previous : List String) :
    (initializeRequirements bus previous).drop previous.length = clockAdditions bus := by
  simp [initializeRequirements]

theorem axi_clock_requirements (previous : List String) :
    "axil_clk" ∈ initializeRequirements .axi previous ∧
    "user_clk" ∈ initializeRequirements .axi previous ∧
    (initializeRequirements .axi previous).length = previous.length + 2 := by
  simp [initializeRequirements, clockAdditions]

theorem wishbone_clock_requirements (previous : List String) :
    "wb_clk" ∈ initializeRequirements .wishbone previous ∧
    (initializeRequirements .wishbone previous).length = previous.length + 1 := by
  simp [initializeRequirements, clockAdditions]

/-- Numeric value from yellow_block_typecodes.py. `none` means no backend call. -/
def backendTypecode : Bus → Option Nat
  | .standalone => none
  | .wishbone | .axi => some 4

theorem backend_typecode_contract (architecture : String) :
    backendTypecode (backendBus architecture) = some 4 := by
  unfold backendBus
  split <;> rfl

theorem both_bus_typecodes :
    backendTypecode .wishbone = some 4 ∧ backendTypecode .axi = some 4 ∧
    backendTypecode .standalone = none := by decide

/-- Python's explicit ASCII character class, not Unicode alphanumeric. -/
def asciiAlphaNumeric (c : Char) : Bool :=
  decide ((48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨
    (65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 122))

theorem underscore_not_alphanumeric : asciiAlphaNumeric '_' = false := rfl

/-- Streaming interpretation of replacing each non-alphanumeric run by an
underscore and stripping edge underscores. Emission waits for the next letter,
so trailing separator runs do not emit anything. -/
def normalizeAux (started gap : Bool) : List Char → List Char
  | [] => []
  | c :: cs =>
      if asciiAlphaNumeric c then
        (if started && gap then ['_', c] else [c]) ++ normalizeAux true false cs
      else normalizeAux started true cs

def normalizeChars (input : List Char) : List Char := normalizeAux false false input

def normalizeName (input : String) : String := String.ofList (normalizeChars input.toList)

/-- The source mask first maps non-name characters to underscores. Leaving an
existing underscore unchanged has exactly the same result as this map. -/
def maskCharacter (c : Char) : Char := if asciiAlphaNumeric c then c else '_'

/-- Independent underscore-only collapse/trim pass over the mapped mask text.
The totalized empty result is used only as an intermediate mathematical value;
actual shared-BRAM suffixes below ensure the MATLAB final indexing is defined. -/
def collapseMaskAux (started gap : Bool) : List Char → List Char
  | [] => []
  | c :: cs =>
      if c = '_' then collapseMaskAux started true cs
      else (if started && gap then ['_', c] else [c]) ++ collapseMaskAux true false cs

def maskClearName (input : String) : String :=
  String.ofList (collapseMaskAux false false (input.toList.map maskCharacter))

theorem mask_collapse_matches_normalization (input : List Char) (started gap : Bool) :
    collapseMaskAux started gap (input.map maskCharacter) = normalizeAux started gap input := by
  induction input generalizing started gap with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : asciiAlphaNumeric c = true
    · have hc : c ≠ '_' := by
        intro he
        subst c
        simp [asciiAlphaNumeric] at h
      simp [collapseMaskAux, normalizeAux, maskCharacter, h, hc, ih]
    · simp [collapseMaskAux, normalizeAux, maskCharacter, h, ih]

/-- Grammar independent of the normalizer: letters/digits can continue a
name; each underscore must be followed immediately by a letter or digit. -/
inductive NameTail : List Char → Prop where
  | empty : NameTail []
  | character {c : Char} {rest : List Char} :
      asciiAlphaNumeric c = true → NameTail rest → NameTail (c :: rest)
  | separator {c : Char} {rest : List Char} :
      asciiAlphaNumeric c = true → NameTail rest → NameTail ('_' :: c :: rest)

def NormalizedName (output : List Char) : Prop :=
  output = [] ∨ ∃ c rest, output = c :: rest ∧ asciiAlphaNumeric c = true ∧ NameTail rest

theorem normalize_tail (input : List Char) (started gap : Bool) :
    NameTail (normalizeAux started gap input) := by
  induction input generalizing started gap with
  | nil => exact .empty
  | cons c cs ih =>
    by_cases h : asciiAlphaNumeric c = true
    · simp only [normalizeAux, h, ↓reduceIte]
      cases started <;> cases gap <;> simp only [Bool.false_and, Bool.true_and,
        Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
      · exact .character h (ih true false)
      · exact .character h (ih true false)
      · exact .character h (ih true false)
      · exact .separator h (ih true false)
    · simpa [normalizeAux, h] using ih started true

theorem normalization_grammar (input : List Char) (gap : Bool) :
    NormalizedName (normalizeAux false gap input) := by
  induction input generalizing gap with
  | nil => exact Or.inl rfl
  | cons c cs ih =>
    by_cases h : asciiAlphaNumeric c = true
    · refine Or.inr ⟨c, normalizeAux true false cs, ?_, h, normalize_tail cs true false⟩
      simp [normalizeAux, h]
    · simpa [normalizeAux, h] using ih true

theorem normalization_preserves_alphanumerics (input : List Char) (started gap : Bool) :
    (normalizeAux started gap input).filter asciiAlphaNumeric = input.filter asciiAlphaNumeric := by
  induction input generalizing started gap with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : asciiAlphaNumeric c = true
    · cases started <;> cases gap <;>
        simp [normalizeAux, h, underscore_not_alphanumeric, ih]
    · simp [normalizeAux, h, ih]

theorem normalization_empty_iff (input : List Char) (started gap : Bool) :
    normalizeAux started gap input = [] ↔ input.filter asciiAlphaNumeric = [] := by
  induction input generalizing started gap with
  | nil => simp [normalizeAux]
  | cons c cs ih =>
    by_cases h : asciiAlphaNumeric c = true
    · cases started <;> cases gap <;> simp [normalizeAux, h]
    · simpa [normalizeAux, h] using ih started true

theorem gateway_normalization_contract (input : String) :
    NormalizedName (normalizeName input).toList ∧
    (normalizeName input).toList.filter asciiAlphaNumeric = input.toList.filter asciiAlphaNumeric := by
  constructor
  · simpa [normalizeName, normalizeChars] using normalization_grammar input.toList false
  · simpa [normalizeName, normalizeChars] using
      normalization_preserves_alphanumerics input.toList false false

inductive GatewayPort where
  | addr | dataIn | dataOut | we
  deriving DecidableEq, Repr

def GatewayPort.suffix : GatewayPort → String
  | .addr => "addr"
  | .dataIn => "data_in"
  | .dataOut => "data_out"
  | .we => "we"

def gatewayPreferred (sourcePath : String) (port : GatewayPort) : String :=
  normalizeName (sourcePath ++ "_" ++ port.suffix)

theorem gateway_names_match_mask (sourcePath : String) (port : GatewayPort) :
    gatewayPreferred sourcePath port = maskClearName (sourcePath ++ "_" ++ port.suffix) := by
  unfold gatewayPreferred normalizeName normalizeChars maskClearName
  rw [mask_collapse_matches_normalization]

theorem gateway_name_nonempty (sourcePath : String) (port : GatewayPort) :
    gatewayPreferred sourcePath port ≠ "" := by
  intro h
  have hempty := congrArg String.toList h
  have hf : ((sourcePath ++ "_" ++ port.suffix).toList.filter asciiAlphaNumeric) = [] := by
    apply (normalization_empty_iff _ false false).mp
    simpa [gatewayPreferred, normalizeName, normalizeChars] using hempty
  cases port <;> simp [GatewayPort.suffix, List.filter_append, asciiAlphaNumeric] at hf

/-- Exactly the arguments supplied to the registration callback by the default
`gateway_name` call used at every bram.py gateway site. `sourcePath` is the saved
path, which may differ from a later shortened fullname. -/
structure GatewayClaim where
  sourcePath : String
  suffix : String
  preferred : String
  legacy : String
  optional : Bool
  deriving DecidableEq, Repr

def gatewayClaim (sourcePath fullname : String) (port : GatewayPort) : GatewayClaim :=
  ⟨sourcePath, port.suffix, gatewayPreferred sourcePath port,
    fullname ++ "_" ++ port.suffix, false⟩

/-- A callback's result or failure is an external input, not an assumed accepted
registration. Without the callback the helper returns the normalized name. -/
def gatewayName (registrar : Option (GatewayClaim → Except String String))
    (sourcePath fullname : String) (port : GatewayPort) : Except String String :=
  match registrar with
  | none => .ok (gatewayPreferred sourcePath port)
  | some register => register (gatewayClaim sourcePath fullname port)

theorem gateway_registration_contract (register : GatewayClaim → Except String String)
    (sourcePath fullname : String) (port : GatewayPort) :
    gatewayName (some register) sourcePath fullname port =
      register ⟨sourcePath, port.suffix, maskClearName (sourcePath ++ "_" ++ port.suffix),
        fullname ++ "_" ++ port.suffix, false⟩ := by
  simp [gatewayName, gatewayClaim, gateway_names_match_mask]

theorem gateway_unregistered_contract (sourcePath fullname : String) (port : GatewayPort) :
    gatewayName none sourcePath fullname port =
      .ok (maskClearName (sourcePath ++ "_" ++ port.suffix)) := by
  simp [gatewayName, gateway_names_match_mask]

theorem gateway_callback_result_preserved (register : GatewayClaim → Except String String)
    (sourcePath fullname : String) (port : GatewayPort) (result : Except String String)
    (h : register (gatewayClaim sourcePath fullname port) = result) :
    gatewayName (some register) sourcePath fullname port = result := h

theorem punctuation_gateway_witness :
    gatewayPreferred " /model//Shared BRAM (0)__ " .dataOut = "model_Shared_BRAM_0_data_out" := by
  decide

/-- Parsing MaskVariables and reading MaskStyles have already succeeded. The
flag records whether the parameter has a matching evaluated `@` entry; style
retains exact source spelling, so popup/checkbox/unknown styles pass through. -/
structure ParamInput where
  block : String
  parameter : String
  text : String
  evaluated : Bool
  style : String
  deriving DecidableEq, Repr

structure ResolveRequest where
  expression : String
  block : String
  mode : String
  deriving DecidableEq, Repr

inductive ParamPlan where
  | passthrough (text : String)
  | resolve (request : ResolveRequest)
  deriving DecidableEq, Repr

def evalParamPlan (input : ParamInput) : ParamPlan :=
  if input.text = "" then .passthrough input.text
  else if !input.evaluated then .passthrough input.text
  else if input.style ≠ "edit" then .passthrough input.text
  else .resolve ⟨input.text, input.block, "expression"⟩

/-- Independent partition of all resolved metadata cases. -/
def ParamPlanContract (input : ParamInput) (plan : ParamPlan) : Prop :=
  ((input.text = "" ∨ input.evaluated = false ∨ input.style ≠ "edit") ∧
      plan = .passthrough input.text) ∨
  (input.text ≠ "" ∧ input.evaluated = true ∧ input.style = "edit" ∧
      plan = .resolve ⟨input.text, input.block, "expression"⟩)

theorem eval_param_contract (input : ParamInput) : ParamPlanContract input (evalParamPlan input) := by
  by_cases he : input.text = ""
  · simp [ParamPlanContract, evalParamPlan, he]
  · cases hb : input.evaluated <;>
      by_cases hs : input.style = "edit" <;>
        simp [ParamPlanContract, evalParamPlan, he, hb, hs]

inductive ParamValue (α : Type) where
  | literal (text : String)
  | resolved (value : α)
  deriving DecidableEq, Repr

inductive ParamError where
  | unresolved (parameter expression block : String)
  | resolverFailure (message : String)
  deriving DecidableEq, Repr

/-- An abstract outcome supplied for the actual slResolve request: `none`
represents its false resolved flag, and an error represents a raised exception.
The model does not compute MATLAB values or workspace precedence. -/
def evalParam (input : ParamInput) (resolver : ResolveRequest → Except String (Option α)) :
    Except ParamError (ParamValue α) :=
  match evalParamPlan input with
  | .passthrough value => .ok (.literal value)
  | .resolve request =>
      match resolver request with
      | .ok (some value) => .ok (.resolved value)
      | .ok none => .error (.unresolved input.parameter input.text input.block)
      | .error message => .error (.resolverFailure message)

theorem eval_param_passthrough (input : ParamInput)
    (resolver : ResolveRequest → Except String (Option α))
    (h : input.text = "" ∨ input.evaluated = false ∨ input.style ≠ "edit") :
    evalParam input resolver = .ok (.literal input.text) := by
  rcases h with he | hb | hs
  · simp [evalParam, evalParamPlan, he]
  · by_cases he : input.text = "" <;> simp [evalParam, evalParamPlan, he, hb]
  · by_cases he : input.text = "" <;> cases hb : input.evaluated <;>
      simp [evalParam, evalParamPlan, he, hb, hs]

theorem eval_param_resolved (input : ParamInput)
    (resolver : ResolveRequest → Except String (Option α)) (value : α)
    (he : input.text ≠ "") (hb : input.evaluated = true) (hs : input.style = "edit")
    (hr : resolver ⟨input.text, input.block, "expression"⟩ = .ok (some value)) :
    evalParam input resolver = .ok (.resolved value) := by
  simp [evalParam, evalParamPlan, he, hb, hs, hr]

theorem eval_param_unresolved (input : ParamInput)
    (resolver : ResolveRequest → Except String (Option α))
    (he : input.text ≠ "") (hb : input.evaluated = true) (hs : input.style = "edit")
    (hr : resolver ⟨input.text, input.block, "expression"⟩ = .ok none) :
    evalParam input resolver = .error (.unresolved input.parameter input.text input.block) := by
  simp [evalParam, evalParamPlan, he, hb, hs, hr]

theorem eval_param_resolver_failure (input : ParamInput)
    (resolver : ResolveRequest → Except String (Option α)) (message : String)
    (he : input.text ≠ "") (hb : input.evaluated = true) (hs : input.style = "edit")
    (hr : resolver ⟨input.text, input.block, "expression"⟩ = .error message) :
    evalParam input resolver = .error (.resolverFailure message) := by
  simp [evalParam, evalParamPlan, he, hb, hs, hr]

end FixedSource
end Casper.SharedBram
