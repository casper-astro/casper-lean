import Std

/-!
Resolved configuration semantics for `xps_library/IO/gpio_bidir`.

The signed width is retained so that all resolved inputs have an explicit
success or hard-error outcome. Both source guards require positive width and an
exact pin count before graph mutations or HDL construction. The list represents
resolved pin elements, including MATLAB numel rather than its old length test.
Raw host conversion, numeric/logical class, scalar/real/finite/integral tests,
Python string parsing, gateway registration, and platform pin lookup end at the
documented correspondence boundary.
-/

namespace Casper.GpioBidir

inductive IOGroup where
  | led | gpio | syncIn | syncOut | zdok0 | zdok1
  deriving DecidableEq

def allGroups : List IOGroup :=
  [.led, .gpio, .syncIn, .syncOut, .zdok0, .zdok1]

def groupName : IOGroup → String
  | .led => "led"
  | .gpio => "gpio"
  | .syncIn => "sync_in"
  | .syncOut => "sync_out"
  | .zdok0 => "zdok0"
  | .zdok1 => "zdok1"

theorem groups_exhaustive (g : IOGroup) : g ∈ allGroups := by
  cases g <;> decide

structure Config where
  bitwidth : Int
  ioGroup : IOGroup
  bitIndices : List Int
  deriving DecidableEq

def defaultConfig : Config := ⟨4, .gpio, [0, 1, 2, 3]⟩

/-- Legacy public name for the resolved pin-count mismatch predicate only.
The repaired mask raises a hard error when it is true; it emits no warning. -/
def maskWarning (c : Config) : Bool :=
  decide ((c.bitIndices.length : Int) ≠ c.bitwidth)

inductive BackendError where
  | invalidBitwidth
  | pinCountMismatch
  deriving DecidableEq

inductive GatewayRole where
  | directionOut | dataOut | receiveIn | unknown
  deriving DecidableEq

inductive MaskAction where
  | disableLink
  | discoverOutgoing
  | discoverIncoming
  | setConvertWidth (width : Int)
  | renameDirection
  | renameData
  | setReceiveWidth (width : Int)
  | renameReceive
  | unknownGatewayDialog
  deriving DecidableEq

def outgoingActions : GatewayRole → List MaskAction
  | .directionOut => [.renameDirection]
  | .dataOut => [.renameData]
  | _ => [.unknownGatewayDialog]

def incomingActions (width : Int) (role : GatewayRole) : List MaskAction :=
  [.setReceiveWidth width] ++
    (if role = .receiveIn then [.renameReceive] else [.unknownGatewayDialog])

/-- Effects after the source's successful width and numel checks. The caller
supplies the actual find_system traversal order, including unknown children. -/
def maskActionBody (c : Config) (outs ins : List GatewayRole) : List MaskAction :=
  [.disableLink, .discoverOutgoing, .discoverIncoming, .setConvertWidth c.bitwidth] ++
    (outs.flatMap outgoingActions ++ ins.flatMap (incomingActions c.bitwidth))

/-- A hard error returns before the first action in maskActionBody. -/
def maskActions (c : Config) (outs ins : List GatewayRole) :
    Except BackendError (List MaskAction) :=
  if c.bitwidth ≤ 0 then .error .invalidBitwidth
  else if maskWarning c then .error .pinCountMismatch
  else .ok (maskActionBody c outs ins)

theorem mask_warning_exact (c : Config) :
    maskWarning c = true ↔ (c.bitIndices.length : Int) ≠ c.bitwidth := by
  simp [maskWarning]

theorem incoming_width_precedes_name_check (width : Int) (role : GatewayRole) :
    (incomingActions width role).head? = some (.setReceiveWidth width) := by
  simp [incomingActions]

theorem unknown_gateway_is_a_dialog :
    outgoingActions .unknown = [.unknownGatewayDialog] ∧
    incomingActions 4 .unknown = [.setReceiveWidth 4, .unknownGatewayDialog] := by
  decide

def portIndices (c : Config) : List Nat := List.range c.bitwidth.toNat

structure BackendMetadata where
  width : Int
  group : IOGroup
  portIndices : List Nat
  groupIndices : List Int
  deriving DecidableEq

def backendMetadata (c : Config) : BackendMetadata :=
  ⟨c.bitwidth, c.ioGroup, portIndices c, c.bitIndices⟩

/-- Resolved form of the explicit initialize guards, before add_source. -/
def backendPlan (c : Config) : Except BackendError BackendMetadata :=
  if c.bitwidth ≤ 0 then .error .invalidBitwidth
  else if c.bitIndices.length = c.bitwidth.toNat then .ok (backendMetadata c)
  else .error .pinCountMismatch

/-- Independent acceptance condition of the repaired metadata construction. -/
def BackendAccepts (c : Config) : Prop :=
  0 < c.bitwidth ∧ c.bitIndices.length = c.bitwidth.toNat

/-- Abstract positive-width operation. Board pin validity is separate. -/
def Usable (c : Config) : Prop :=
  0 < c.bitwidth ∧ c.bitIndices.length = c.bitwidth.toNat

theorem backend_plan_exact (c : Config) :
    backendPlan c = .ok (backendMetadata c) ↔ BackendAccepts c := by
  by_cases hn : c.bitwidth ≤ 0
  · have hp : ¬ 0 < c.bitwidth := by omega
    simp [backendPlan, BackendAccepts, hn, hp]
  · have hp : 0 < c.bitwidth := by omega
    by_cases hl : c.bitIndices.length = c.bitwidth.toNat <;>
      simp [backendPlan, BackendAccepts, hn, hp, hl]

theorem backend_nonpositive_rejection_exact (c : Config) :
    backendPlan c = .error .invalidBitwidth ↔ c.bitwidth ≤ 0 := by
  by_cases hn : c.bitwidth ≤ 0
  · simp [backendPlan, hn]
  · by_cases hl : c.bitIndices.length = c.bitwidth.toNat <;>
      simp [backendPlan, hn, hl]

theorem backend_rejection_exact (c : Config) :
    backendPlan c = .error .pinCountMismatch ↔
      0 < c.bitwidth ∧ c.bitIndices.length ≠ c.bitwidth.toNat := by
  by_cases hn : c.bitwidth ≤ 0
  · have hp : ¬ 0 < c.bitwidth := by omega
    simp [backendPlan, hn, hp]
  · have hp : 0 < c.bitwidth := by omega
    by_cases hl : c.bitIndices.length = c.bitwidth.toNat <;>
      simp [backendPlan, hn, hp, hl]

theorem configurations_exhaustive (c : Config) :
    c.bitwidth ≤ 0 ∨ Usable c ∨
      (0 < c.bitwidth ∧ c.bitIndices.length ≠ c.bitwidth.toNat) := by
  by_cases hp : 0 < c.bitwidth
  · by_cases hl : c.bitIndices.length = c.bitwidth.toNat
    · exact Or.inr (Or.inl ⟨hp, hl⟩)
    · exact Or.inr (Or.inr ⟨hp, hl⟩)
  · exact Or.inl (by omega)

theorem usable_backend_success (c : Config) (h : Usable c) :
    backendPlan c = .ok (backendMetadata c) :=
  (backend_plan_exact c).2 h

theorem nonpositive_backend_rejected (c : Config) (h : c.bitwidth ≤ 0) :
    backendPlan c = .error .invalidBitwidth ∧ ¬ Usable c := by
  constructor
  · exact (backend_nonpositive_rejection_exact c).2 h
  · intro hu
    have hp := hu.1
    omega

theorem mask_nonpositive_rejection_exact (c : Config) (outs ins : List GatewayRole) :
    maskActions c outs ins = .error .invalidBitwidth ↔ c.bitwidth ≤ 0 := by
  by_cases hn : c.bitwidth ≤ 0
  · simp [maskActions, hn]
  · by_cases hm : maskWarning c = true <;> simp [maskActions, hn, hm]

theorem mask_backend_guard_agreement (c : Config) (outs ins : List GatewayRole) :
    maskActions c outs ins =
      (backendPlan c).map (fun _ => maskActionBody c outs ins) := by
  by_cases hn : c.bitwidth ≤ 0
  · simp [maskActions, backendPlan, hn, Except.map]
  · have hp : 0 < c.bitwidth := by omega
    by_cases hl : c.bitIndices.length = c.bitwidth.toNat
    · have hm : (c.bitIndices.length : Int) = c.bitwidth := by omega
      have hw : maskWarning c = false := by simp [maskWarning, hm]
      simp [maskActions, backendPlan, hn, hl, hw, Except.map]
    · have hm : (c.bitIndices.length : Int) ≠ c.bitwidth := by omega
      have hw : maskWarning c = true := by simp [maskWarning, hm]
      simp [maskActions, backendPlan, hn, hl, hw, Except.map]

theorem mask_acceptance_exact (c : Config) (outs ins : List GatewayRole) :
    maskActions c outs ins = .ok (maskActionBody c outs ins) ↔ Usable c := by
  rw [mask_backend_guard_agreement]
  by_cases hn : c.bitwidth ≤ 0
  · have hp : ¬ 0 < c.bitwidth := by omega
    simp [backendPlan, hn, Usable, hp, Except.map]
  · have hp : 0 < c.bitwidth := by omega
    by_cases hl : c.bitIndices.length = c.bitwidth.toNat <;>
      simp [backendPlan, hn, Usable, hp, hl, Except.map]

theorem mask_dimension_rejection_exact (c : Config) (outs ins : List GatewayRole) :
    maskActions c outs ins = .error .pinCountMismatch ↔
      0 < c.bitwidth ∧ c.bitIndices.length ≠ c.bitwidth.toNat := by
  rw [mask_backend_guard_agreement]
  by_cases hn : c.bitwidth ≤ 0
  · have hp : ¬ 0 < c.bitwidth := by omega
    simp [backendPlan, hn, hp, Except.map]
  · have hp : 0 < c.bitwidth := by omega
    by_cases hl : c.bitIndices.length = c.bitwidth.toNat <;>
      simp [backendPlan, hn, hp, hl, Except.map]

/-- Failed initialization contains no mutation list, for any gateway traversal. -/
theorem mask_hard_error_before_mutation (c : Config) (h : ¬ Usable c)
    (outs ins : List GatewayRole) :
    ∃ error, maskActions c outs ins = .error error ∧ backendPlan c = .error error := by
  rcases configurations_exhaustive c with hn | hu | hm
  · exact ⟨.invalidBitwidth, (mask_nonpositive_rejection_exact c outs ins).2 hn,
      (backend_nonpositive_rejection_exact c).2 hn⟩
  · exact False.elim (h hu)
  · exact ⟨.pinCountMismatch, (mask_dimension_rejection_exact c outs ins).2 hm,
      (backend_rejection_exact c).2 hm⟩

theorem valid_mask_visits_gateways (c : Config) (h : Usable c)
    (outs ins : List GatewayRole) :
    maskActions c outs ins = .ok
      ([.disableLink, .discoverOutgoing, .discoverIncoming, .setConvertWidth c.bitwidth] ++
        (outs.flatMap outgoingActions ++ ins.flatMap (incomingActions c.bitwidth))) :=
  (mask_acceptance_exact c outs ins).2 h

theorem negative_width_always_warns (c : Config) (h : c.bitwidth < 0) :
    maskWarning c = true := by
  apply (mask_warning_exact c).2
  omega

theorem port_indices_length (c : Config) :
    (portIndices c).length = c.bitwidth.toNat := by
  simp [portIndices]

theorem backend_preserves_pin_order (c : Config) :
    (backendMetadata c).groupIndices = c.bitIndices ∧
    (backendMetadata c).portIndices = List.range c.bitwidth.toNat := by
  exact ⟨rfl, rfl⟩

/-- Lane indexing follows the original vector; no sorting or deduplication. -/
def pinAssignment (c : Config) (lane : Nat) : Option (Nat × Int) :=
  if lane < c.bitwidth.toNat then
    (c.bitIndices[lane]?).map (fun pin => (lane, pin))
  else none

theorem pin_assignment_exact (c : Config) (lane : Nat) (pin : Int) :
    pinAssignment c lane = some (lane, pin) ↔
      lane < c.bitwidth.toNat ∧ c.bitIndices[lane]? = some pin := by
  by_cases h : lane < c.bitwidth.toNat
  · cases hp : c.bitIndices[lane]? <;> simp [pinAssignment, h, hp]
  · simp [pinAssignment, h]

def productiveConfig (group : IOGroup) (n : Nat) : Config :=
  ⟨Int.ofNat (n + 1), group, (List.range (n + 1)).map Int.ofNat⟩

theorem productive_config_usable (group : IOGroup) (n : Nat) :
    Usable (productiveConfig group n) := by
  constructor
  · simp [productiveConfig]
  · simp [productiveConfig]

theorem productive_config_success (group : IOGroup) (n : Nat) :
    backendPlan (productiveConfig group n) =
      .ok (backendMetadata (productiveConfig group n)) :=
  usable_backend_success _ (productive_config_usable group n)

theorem default_configuration :
    defaultConfig.bitwidth = 4 ∧ defaultConfig.ioGroup = .gpio ∧
    defaultConfig.bitIndices = [0, 1, 2, 3] ∧
    maskWarning defaultConfig = false ∧ Usable defaultConfig := by
  simp [defaultConfig, maskWarning, Usable]

theorem zero_width_hard_error :
    backendPlan ⟨0, .gpio, []⟩ = .error .invalidBitwidth ∧
    maskActions ⟨0, .gpio, []⟩ [] [] = .error .invalidBitwidth := by
  exact ⟨rfl, rfl⟩

theorem negative_width_hard_error :
    backendPlan ⟨-1, .gpio, [3, 3]⟩ = .error .invalidBitwidth ∧
    maskActions ⟨-1, .gpio, [3, 3]⟩ [.dataOut] [.receiveIn] =
      .error .invalidBitwidth := by
  exact ⟨rfl, rfl⟩

theorem repeated_negative_pins_not_rejected :
    Usable ⟨2, .zdok1, [-1, -1]⟩ ∧
    backendPlan ⟨2, .zdok1, [-1, -1]⟩ =
      .ok (backendMetadata ⟨2, .zdok1, [-1, -1]⟩) := by
  constructor
  · constructor <;> decide
  · rfl

theorem positive_pin_count_rejected :
    backendPlan ⟨2, .gpio, [0]⟩ = .error .pinCountMismatch := by
  rfl

theorem pin_count_hard_error :
    maskActions ⟨2, .gpio, [0]⟩ [.dataOut, .directionOut] [.receiveIn] =
      .error .pinCountMismatch := rfl

/-- Exact ASCII substitution from clear_name.m, before collapse and trim. -/
def maskNameChar (c : Char) : Char :=
  if c.toNat < 48 ∨ (57 < c.toNat ∧ c.toNat < 65) ∨
      (90 < c.toNat ∧ c.toNat < 95) ∨ c.toNat = 96 ∨ 122 < c.toNat
    then '_' else c

def gatewayAlphanumeric (c : Char) : Bool :=
  decide ((48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨
    (65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 122))

def jasperNameChar (c : Char) : Char := if gatewayAlphanumeric c then c else '_'

/-- One underscore represents each maximal run in the substituted characters. -/
def collapseNameRuns : Bool → List Char → List Char
  | _, [] => []
  | previousUnderscore, c :: cs =>
    if c = '_' then
      if previousUnderscore then collapseNameRuns true cs
      else '_' :: collapseNameRuns true cs
    else c :: collapseNameRuns false cs

def trimNameUnderscores (chars : List Char) : List Char :=
  ((chars.dropWhile (fun c => c == '_')).reverse.dropWhile (fun c => c == '_')).reverse

def jasperCleanName (path : String) : String :=
  String.ofList (trimNameUnderscores (collapseNameRuns false (path.toList.map jasperNameChar)))

def maskClearName (path : String) : String :=
  String.ofList (trimNameUnderscores (collapseNameRuns false (path.toList.map maskNameChar)))

inductive GatewayPort where
  | data | receive | direction
  deriving DecidableEq

def gatewaySuffix : GatewayPort → String
  | .data => "din_i"
  | .receive => "dout_o"
  | .direction => "in_not_out_i"

/-- Bidir uses clean_stem=False: append the suffix before normalizing. -/
def gatewayCandidate (path : String) (port : GatewayPort) : String :=
  jasperCleanName (path ++ "_" ++ gatewaySuffix port)

def maskGatewayName (path : String) (port : GatewayPort) : String :=
  maskClearName (path ++ "_" ++ gatewaySuffix port)

/-- Successful registration callback results, possibly deferred global tokens.
Global claim matching, collision avoidance, and later binding are external. -/
structure GatewayBindings where
  data : Option String := none
  receive : Option String := none
  direction : Option String := none
  deriving DecidableEq

def noGatewayBindings : GatewayBindings := ⟨none, none, none⟩

def gatewayBinding (bindings : GatewayBindings) : GatewayPort → Option String
  | .data => bindings.data
  | .receive => bindings.receive
  | .direction => bindings.direction

def gatewaySignal (path : String) (bindings : GatewayBindings) (port : GatewayPort) : String :=
  (gatewayBinding bindings port).getD (gatewayCandidate path port)

theorem name_character_agreement (c : Char) : jasperNameChar c = maskNameChar c := by
  by_cases ha : (48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨
      (65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 122)
  · have hbad : ¬ (c.toNat < 48 ∨ (57 < c.toNat ∧ c.toNat < 65) ∨
        (90 < c.toNat ∧ c.toNat < 95) ∨ c.toNat = 96 ∨ 122 < c.toNat) := by omega
    simp [jasperNameChar, maskNameChar, gatewayAlphanumeric, ha, hbad]
  · by_cases hu : c = '_'
    · simp [jasperNameChar, maskNameChar, gatewayAlphanumeric, hu]
    · have hn : c.toNat ≠ 95 := by
        intro he
        exact hu (Char.toNat_inj.mp he)
      have hbad : c.toNat < 48 ∨ (57 < c.toNat ∧ c.toNat < 65) ∨
        (90 < c.toNat ∧ c.toNat < 95) ∨ c.toNat = 96 ∨ 122 < c.toNat := by omega
      simp [jasperNameChar, maskNameChar, gatewayAlphanumeric, ha, hbad]

theorem gateway_naming_contract (path : String) (port : GatewayPort) :
    gatewayCandidate path port = maskGatewayName path port := by
  have hm : (path ++ "_" ++ gatewaySuffix port).toList.map jasperNameChar =
      (path ++ "_" ++ gatewaySuffix port).toList.map maskNameChar :=
    List.map_congr_left (fun c _ => name_character_agreement c)
  unfold gatewayCandidate maskGatewayName jasperCleanName maskClearName
  rw [hm]

theorem unregistered_gateway_matches_mask (path : String) (port : GatewayPort) :
    gatewaySignal path noGatewayBindings port = maskGatewayName path port := by
  cases port <;> exact gateway_naming_contract path _

theorem registered_gateway_signal (path : String) (bindings : GatewayBindings)
    (port : GatewayPort) (signal : String) (h : gatewayBinding bindings port = some signal) :
    gatewaySignal path bindings port = signal := by
  simp [gatewaySignal, h]

theorem punctuation_names_agree :
    gatewayCandidate "///top--bidir__" .data = "top_bidir_din_i" ∧
    gatewayCandidate "///top--bidir__" .receive = "top_bidir_dout_o" ∧
    gatewayCandidate "///top--bidir__" .direction = "top_bidir_in_not_out_i" ∧
    gatewayCandidate "///---___" .data = "din_i" := by decide

end Casper.GpioBidir
