import Std

/-!
Resolved initialization for `xps_library/IO/one_gbe`, m2025a
`a56efef5066d816749dc5829c07173ad4dae4bdf`.

The eight mask values are metadata: `onegbe_mask.m` reads none of them and
introduces no validation or fallback defaults. It renames direct Gateway In
children before direct Gateway Out children. An unknown suffix produces the
source's `errordlg` diagnostic and processing continues.

This is a pure interpreter for the resolved discovery lists and character
sequences, not an execution of MATLAB `find_system`, regular expressions,
`set_param`, GUI dialogs, or the external HDL toolflow. `clearNameChars` uses a
single recursive coalescer for the source's replacement-and-collapse algorithm.
`rawClearName` keeps the source helper's empty-input/empty-index failures visible.
Every actual recognized callback suffix contains an alphanumeric character, so
neither failure can occur at that call site, for any parent string.
-/

namespace Casper.OneGbe

structure Config where
  localEn : Bool
  disCpuRx : Bool
  disCpuTx : Bool
  cpuPromiscuous : Bool
  localMac : Int
  localIp : Int
  localPort : Int
  localGateway : Int
  deriving DecidableEq

/-- Library-mask defaults, not callback fallback defaults. -/
def defaultConfig : Config :=
  { localEn := true, disCpuRx := false, disCpuTx := false,
    cpuPromiscuous := true, localMac := 20015998343868,
    localIp := 3232246026, localPort := 4321, localGateway := 1 }

def maskDefaults : List (String × String) :=
  [("local_en", "on"), ("dis_cpu_rx", "off"), ("dis_cpu_tx", "off"),
   ("cpu_promiscuous", "on"), ("local_mac", "hex2dec('123456789abc')"),
   ("local_ip", "hex2dec('c0a8290a')"), ("local_port", "4321"),
   ("local_gateway", "1")]

def flagConfigurations : List (Bool × Bool × Bool × Bool) :=
  [false, true].flatMap fun a =>
    [false, true].flatMap fun b =>
      [false, true].flatMap fun c =>
        [false, true].map fun d => (a, b, c, d)

theorem mask_parameter_count : maskDefaults.length = 8 := by decide

theorem flag_configuration_count : flagConfigurations.length = 16 := by decide

theorem every_flag_configuration (a b c d : Bool) :
    (a, b, c, d) ∈ flagConfigurations := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Exactly the ASCII letters and digits retained by `clear_name.m`; underscore
is handled as a separator together with every character the source replaces. -/
def nameAlphaNumeric (c : Char) : Bool :=
  decide ((48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨
    (65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨
    (97 ≤ c.toNat ∧ c.toNat ≤ 122))

def prependSeparator : List Char → List Char
  | [] => []
  | c :: cs => '_' :: c :: cs

/-- Skip leading separators, coalesce internal separators, and omit trailing
separators. The Boolean records whether a preceding identifier character exists. -/
def clearNameChars : Bool → List Char → List Char
  | _, [] => []
  | preceding, c :: cs =>
      if nameAlphaNumeric c then c :: clearNameChars true cs
      else if preceding then prependSeparator (clearNameChars false cs)
      else clearNameChars false cs

def HasNameCharacter (cs : List Char) : Prop :=
  ∃ c, c ∈ cs ∧ nameAlphaNumeric c = true

inductive NameFailure where
  | uninitializedResult
  | emptyIndexAfterTrim
  deriving DecidableEq

/-- The source helper does not return a successful empty string on either of
these domains. MATLAB-specific exception wording is outside the resolved model. -/
def rawClearName (cs : List Char) : Except NameFailure String :=
  if cs = [] then .error .uninitializedResult
  else if clearNameChars false cs = [] then .error .emptyIndexAfterTrim
  else .ok (String.ofList (clearNameChars false cs))

def canonicalGatewayName (cursys suffix : String) : String :=
  String.ofList (clearNameChars false (cursys.toList ++ suffix.toList))

theorem prependSeparator_nonempty {cs : List Char} (h : cs ≠ []) :
    prependSeparator cs ≠ [] := by
  cases cs <;> simp_all [prependSeparator]

theorem clearNameChars_nonempty (cs : List Char) (preceding : Bool)
    (h : HasNameCharacter cs) : clearNameChars preceding cs ≠ [] := by
  induction cs generalizing preceding with
  | nil =>
      rcases h with ⟨c, hc, _⟩
      cases hc
  | cons c cs ih =>
      by_cases hc : nameAlphaNumeric c = true
      · simp [clearNameChars, hc]
      · rcases h with ⟨d, hd, hchar⟩
        have htail : d ∈ cs := by
          rcases List.mem_cons.mp hd with hdc | hdc
          · subst d
            exact False.elim (hc hchar)
          · exact hdc
        have hrest := ih false ⟨d, htail, hchar⟩
        cases preceding
        · simpa [clearNameChars, hc] using hrest
        · simpa [clearNameChars, hc] using prependSeparator_nonempty hrest

theorem rawClearName_success (cs : List Char) (h : HasNameCharacter cs) :
    rawClearName cs = .ok (String.ofList (clearNameChars false cs)) := by
  have hclean := clearNameChars_nonempty cs false h
  have hinput : cs ≠ [] := by
    intro he
    subst cs
    rcases h with ⟨c, hc, _⟩
    cases hc
  simp [rawClearName, hinput, hclean]

theorem rawClearName_empty :
    rawClearName [] = .error .uninitializedResult := rfl

theorem rawClearName_all_separators :
    rawClearName " /___/ ".toList = .error .emptyIndexAfterTrim := rfl

/-- Declarative word boundaries are determined by adjacent raw characters,
independently of the coalescer's preceding-character state. -/
def startsNameWord : List Char → Bool
  | [] => false
  | c :: _ => nameAlphaNumeric c

def prependNameWord (c : Char) : List (List Char) → List (List Char)
  | [] => [[c]]
  | word :: words => (c :: word) :: words

/-- The maximal contiguous ASCII-alphanumeric segments of the raw input. -/
def nameWordSegments : List Char → List (List Char)
  | [] => []
  | c :: cs =>
      if nameAlphaNumeric c then
        if startsNameWord cs then prependNameWord c (nameWordSegments cs)
        else [c] :: nameWordSegments cs
      else nameWordSegments cs

/-- Render nonempty words with a single intervening underscore. This specification
does not invoke `clearNameChars` or any callback executable. -/
def joinNameSegments : List (List Char) → List Char
  | [] => []
  | word :: words => word ++ prependSeparator (joinNameSegments words)

theorem joinNameSegments_prepend (c : Char) (words : List (List Char)) :
    joinNameSegments (prependNameWord c words) = c :: joinNameSegments words := by
  cases words <;> rfl

theorem joinNameSegments_singleton (c : Char) (words : List (List Char)) :
    joinNameSegments ([c] :: words) = c :: prependSeparator (joinNameSegments words) := rfl

theorem clearNameChars_segment_rendering (cs : List Char) (preceding : Bool) :
    clearNameChars preceding cs =
      if preceding then
        if startsNameWord cs then joinNameSegments (nameWordSegments cs)
        else prependSeparator (joinNameSegments (nameWordSegments cs))
      else joinNameSegments (nameWordSegments cs) := by
  induction cs generalizing preceding with
  | nil => cases preceding <;> rfl
  | cons c cs ih =>
      have hfalse := ih false
      have htrue := ih true
      cases preceding <;>
        by_cases hchar : nameAlphaNumeric c = true <;>
        by_cases hnext : startsNameWord cs = true <;>
        simp_all [clearNameChars, nameWordSegments, startsNameWord,
          joinNameSegments_prepend, joinNameSegments_singleton]

/-- Coalescer correctness against the independent maximal-word specification. -/
theorem normalization_word_segments (cs : List Char) :
    clearNameChars false cs = joinNameSegments (nameWordSegments cs) := by
  simpa using clearNameChars_segment_rendering cs false

theorem canonical_name_word_segments (cursys suffix : String) :
    canonicalGatewayName cursys suffix =
      String.ofList (joinNameSegments
        (nameWordSegments (cursys.toList ++ suffix.toList))) := by
  simp [canonicalGatewayName, normalization_word_segments]

inductive GatewayDirection where
  | gatewayIn
  | gatewayOut
  deriving DecidableEq

/-- Source branch order, `onegbe_mask.m` lines 32–53. -/
def gatewayInSuffixes : List String :=
  ["_app_tx_afull", "_app_tx_overflow", "_app_rx_data", "_app_rx_dvld",
   "_app_rx_srcip", "_app_rx_srcport", "_app_rx_eof", "_app_rx_badframe",
   "_app_rx_overrun", "_app_dbg_data", "_app_dbg_dvld"]

/-- Source branch order, `onegbe_mask.m` lines 63–78. -/
def gatewayOutSuffixes : List String :=
  ["_app_tx_rst", "_app_rx_rst", "_app_tx_data", "_app_tx_dvld",
   "_app_tx_destip", "_app_tx_destport", "_app_tx_eof", "_app_rx_ack"]

def gatewaySuffixes : GatewayDirection → List String
  | .gatewayIn => gatewayInSuffixes
  | .gatewayOut => gatewayOutSuffixes

theorem gateway_suffix_counts :
    gatewayInSuffixes.length = 11 ∧ gatewayOutSuffixes.length = 8 := by decide

theorem recognized_suffix_has_name_character (direction : GatewayDirection)
    (suffix : String) (h : suffix ∈ gatewaySuffixes direction) :
    'a' ∈ suffix.toList := by
  cases direction with
  | gatewayIn =>
      simp only [gatewaySuffixes, gatewayInSuffixes, List.mem_cons,
        List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        decide
  | gatewayOut =>
      simp only [gatewaySuffixes, gatewayOutSuffixes, List.mem_cons,
        List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem callback_name_helper_succeeds (cursys suffix : String)
    (direction : GatewayDirection) (h : suffix ∈ gatewaySuffixes direction) :
    rawClearName (cursys.toList ++ suffix.toList) =
      .ok (canonicalGatewayName cursys suffix) := by
  apply rawClearName_success
  exact ⟨ 'a', List.mem_append.mpr (Or.inr
    (recognized_suffix_has_name_character direction suffix h)), by decide⟩

/-- A transparent resolved end-anchored string test. Unlike the external regex
engine, this operation acts directly on finite Lean character lists. -/
def hasSuffix (name suffix : String) : Bool :=
  suffix.toList.isSuffixOf name.toList

theorem hasSuffix_iff_exists_prefix (name suffix : String) :
    hasSuffix name suffix = true ↔
      ∃ initial, initial ++ suffix.toList = name.toList :=
  List.isSuffixOf_iff_suffix

def selectSuffix : List String → String → Option String
  | [], _ => none
  | suffix :: suffixes, name =>
      if hasSuffix name suffix then some suffix else selectSuffix suffixes name

/-- A specification predicate, independent of the suffix-search executable. -/
def NoMatchingSuffix (suffixes : List String) (name : String) : Prop :=
  ∀ suffix, suffix ∈ suffixes → hasSuffix name suffix = false

/-- The chosen suffix matches and every earlier source branch does not. -/
def FirstMatchingSuffix (suffixes : List String) (name chosen : String) : Prop :=
  ∃ before after, suffixes = before ++ chosen :: after ∧
    NoMatchingSuffix before name ∧ hasSuffix name chosen = true

theorem selectSuffix_contract (suffixes : List String) (name : String) :
    match selectSuffix suffixes name with
    | none => NoMatchingSuffix suffixes name
    | some chosen => FirstMatchingSuffix suffixes name chosen := by
  induction suffixes with
  | nil => simp [selectSuffix, NoMatchingSuffix]
  | cons suffix suffixes ih =>
      by_cases hmatch : hasSuffix name suffix = true
      · simp only [selectSuffix, hmatch, ↓reduceIte]
        exact ⟨[], suffixes, rfl, by simp [NoMatchingSuffix], hmatch⟩
      · have hfalse : hasSuffix name suffix = false := by
          cases hbool : hasSuffix name suffix <;> simp_all
        cases hrest : selectSuffix suffixes name with
        | none =>
            simp only [hrest] at ih
            simp only [selectSuffix, hfalse, Bool.false_eq_true, ↓reduceIte, hrest]
            intro candidate hmember
            rcases List.mem_cons.mp hmember with he | he
            · subst candidate
              exact hfalse
            · exact ih candidate he
        | some chosen =>
            simp only [hrest] at ih
            simp only [selectSuffix, hfalse, Bool.false_eq_true, ↓reduceIte, hrest]
            rcases ih with ⟨before, after, hsplit, hnone, hchosen⟩
            refine ⟨suffix :: before, after, ?_, ?_, hchosen⟩
            · simp [hsplit]
            · intro candidate hmember
              rcases List.mem_cons.mp hmember with he | he
              · subst candidate
                exact hfalse
              · exact hnone candidate he

theorem selected_suffix_is_member (suffixes : List String) (name chosen : String)
    (h : selectSuffix suffixes name = some chosen) : chosen ∈ suffixes := by
  have hc := selectSuffix_contract suffixes name
  simp only [h] at hc
  rcases hc with ⟨before, after, he, _, _⟩
  simp [he]

structure Gateway where
  parent : String
  name : String
  deriving DecidableEq

structure RenameEvent where
  direction : GatewayDirection
  before : Gateway
  after : Gateway
  diagnostic : Option String
  deriving DecidableEq

def unknownGatewayMessage (gateway : Gateway) : String :=
  "Unkown gateway: " ++ gateway.parent ++ "/" ++ gateway.name

def renameGateway (direction : GatewayDirection) (cursys : String)
    (gateway : Gateway) : RenameEvent :=
  match selectSuffix (gatewaySuffixes direction) gateway.name with
  | none =>
      ⟨direction, gateway, gateway, some (unknownGatewayMessage gateway)⟩
  | some suffix =>
      ⟨direction, gateway,
        { gateway with name := canonicalGatewayName cursys suffix }, none⟩

/-- Direct public clauses for the resolved callback. Neither this predicate nor
`FirstMatchingSuffix` calls `renameGateway` or `selectSuffix`. -/
def RenameContract (direction : GatewayDirection) (cursys : String)
    (gateway : Gateway) (event : RenameEvent) : Prop :=
  event.direction = direction ∧ event.before = gateway ∧
  event.after.parent = gateway.parent ∧
    ((∃ suffix, FirstMatchingSuffix (gatewaySuffixes direction) gateway.name suffix ∧
       event.after.name = canonicalGatewayName cursys suffix ∧ event.diagnostic = none) ∨
     (NoMatchingSuffix (gatewaySuffixes direction) gateway.name ∧
       event.after.name = gateway.name ∧
       event.diagnostic = some (unknownGatewayMessage gateway)))

theorem renameGateway_contract (direction : GatewayDirection) (cursys : String)
    (gateway : Gateway) :
    RenameContract direction cursys gateway (renameGateway direction cursys gateway) := by
  have hc := selectSuffix_contract (gatewaySuffixes direction) gateway.name
  cases hs : selectSuffix (gatewaySuffixes direction) gateway.name with
  | none =>
      simp only [hs] at hc
      simp only [renameGateway, hs]
      exact ⟨rfl, rfl, rfl, Or.inr ⟨hc, rfl, rfl⟩⟩
  | some suffix =>
      simp only [hs] at hc
      simp only [renameGateway, hs]
      exact ⟨rfl, rfl, rfl, Or.inl ⟨suffix, hc, rfl, rfl⟩⟩

theorem selected_callback_name_uses_successful_helper
    (direction : GatewayDirection) (cursys name suffix : String)
    (h : selectSuffix (gatewaySuffixes direction) name = some suffix) :
    rawClearName (cursys.toList ++ suffix.toList) =
      .ok (canonicalGatewayName cursys suffix) :=
  callback_name_helper_succeeds cursys suffix direction
    (selected_suffix_is_member (gatewaySuffixes direction) name suffix h)

def renameGateways (direction : GatewayDirection) (cursys : String) :
    List Gateway → List RenameEvent
  | [] => []
  | gateway :: gateways =>
      renameGateway direction cursys gateway :: renameGateways direction cursys gateways

structure InitResult where
  configuration : Config
  events : List RenameEvent
  deriving DecidableEq

/-- `find_system` discovery order is an explicit input. Diagnostics never stop
either traversal; Gateway In traversal always precedes Gateway Out traversal. -/
def initializeWrapper (configuration : Config) (cursys : String)
    (gatewayIns gatewayOuts : List Gateway) : InitResult :=
  ⟨configuration,
    renameGateways .gatewayIn cursys gatewayIns ++
      renameGateways .gatewayOut cursys gatewayOuts⟩

/-- Pairwise correspondence fixes list length and position independently of
both traversal executables. -/
inductive RenameListContract (direction : GatewayDirection) (cursys : String) :
    List Gateway → List RenameEvent → Prop where
  | nil : RenameListContract direction cursys [] []
  | cons {gateway : Gateway} {gateways : List Gateway}
      {event : RenameEvent} {events : List RenameEvent} :
      RenameContract direction cursys gateway event →
      RenameListContract direction cursys gateways events →
      RenameListContract direction cursys (gateway :: gateways) (event :: events)

/-- Independent relational contract for the complete resolved initialization.
Configuration preservation has no signedness, range, or flag-value hypotheses. -/
def InitContract (configuration : Config) (cursys : String)
    (gatewayIns gatewayOuts : List Gateway) (result : InitResult) : Prop :=
  result.configuration = configuration ∧
  ∃ inEvents outEvents, result.events = inEvents ++ outEvents ∧
    RenameListContract .gatewayIn cursys gatewayIns inEvents ∧
    RenameListContract .gatewayOut cursys gatewayOuts outEvents

theorem renameGateways_contract (direction : GatewayDirection) (cursys : String)
    (gateways : List Gateway) :
    RenameListContract direction cursys gateways
      (renameGateways direction cursys gateways) := by
  induction gateways with
  | nil => exact .nil
  | cons gateway gateways ih =>
      exact .cons (renameGateway_contract direction cursys gateway) ih

theorem initialize_contract (configuration : Config) (cursys : String)
    (gatewayIns gatewayOuts : List Gateway) :
    InitContract configuration cursys gatewayIns gatewayOuts
      (initializeWrapper configuration cursys gatewayIns gatewayOuts) := by
  refine ⟨rfl, renameGateways .gatewayIn cursys gatewayIns,
    renameGateways .gatewayOut cursys gatewayOuts, rfl, ?_, ?_⟩
  · exact renameGateways_contract .gatewayIn cursys gatewayIns
  · exact renameGateways_contract .gatewayOut cursys gatewayOuts

theorem renameGateway_before (direction : GatewayDirection) (cursys : String)
    (gateway : Gateway) :
    (renameGateway direction cursys gateway).before = gateway := by
  unfold renameGateway
  split <;> rfl

theorem renameGateway_direction (direction : GatewayDirection) (cursys : String)
    (gateway : Gateway) :
    (renameGateway direction cursys gateway).direction = direction := by
  unfold renameGateway
  split <;> rfl

theorem renameGateways_identity_order (direction : GatewayDirection) (cursys : String)
    (gateways : List Gateway) :
    (renameGateways direction cursys gateways).map RenameEvent.before = gateways := by
  induction gateways with
  | nil => rfl
  | cons gateway gateways ih =>
      simp [renameGateways, renameGateway_before, ih]

theorem renameGateways_length (direction : GatewayDirection) (cursys : String)
    (gateways : List Gateway) :
    (renameGateways direction cursys gateways).length = gateways.length := by
  induction gateways <;> simp_all [renameGateways]

theorem renameGateways_directions (direction : GatewayDirection) (cursys : String)
    (gateways : List Gateway) :
    (renameGateways direction cursys gateways).map RenameEvent.direction =
      List.replicate gateways.length direction := by
  induction gateways with
  | nil => rfl
  | cons gateway gateways ih =>
      simp [renameGateways, renameGateway_direction, ih, List.replicate_succ]

theorem initialize_identity_order (configuration : Config) (cursys : String)
    (gatewayIns gatewayOuts : List Gateway) :
    (initializeWrapper configuration cursys gatewayIns gatewayOuts).events.map RenameEvent.before =
      gatewayIns ++ gatewayOuts := by
  simp [initializeWrapper, renameGateways_identity_order]

theorem initialize_phase_order (configuration : Config) (cursys : String)
    (gatewayIns gatewayOuts : List Gateway) :
    (initializeWrapper configuration cursys gatewayIns gatewayOuts).events.map RenameEvent.direction =
      List.replicate gatewayIns.length .gatewayIn ++
        List.replicate gatewayOuts.length .gatewayOut := by
  simp [initializeWrapper, renameGateways_directions]

theorem initialize_event_count (configuration : Config) (cursys : String)
    (gatewayIns gatewayOuts : List Gateway) :
    (initializeWrapper configuration cursys gatewayIns gatewayOuts).events.length =
      gatewayIns.length + gatewayOuts.length := by
  simp [initializeWrapper, renameGateways_length]

theorem initialize_configuration_preserved (configuration : Config) (cursys : String)
    (gatewayIns gatewayOuts : List Gateway) :
    (initializeWrapper configuration cursys gatewayIns gatewayOuts).configuration = configuration := rfl

theorem initialize_configuration_independent (first second : Config) (cursys : String)
    (gatewayIns gatewayOuts : List Gateway) :
    (initializeWrapper first cursys gatewayIns gatewayOuts).events =
      (initializeWrapper second cursys gatewayIns gatewayOuts).events := rfl

/-- All four signed metadata fields remain arbitrary; no implicit nonnegative
or hardware-width hypothesis excludes the callback's unvalidated cases. -/
theorem arbitrary_integer_metadata_preserved (a b c d : Bool)
    (mac ip port gateway : Int) (cursys : String)
    (gatewayIns gatewayOuts : List Gateway) :
    (initializeWrapper ⟨a, b, c, d, mac, ip, port, gateway⟩ cursys
      gatewayIns gatewayOuts).configuration =
      ⟨a, b, c, d, mac, ip, port, gateway⟩ := rfl

theorem empty_discovery_succeeds (configuration : Config) (cursys : String) :
    initializeWrapper configuration cursys [] [] = ⟨configuration, []⟩ := rfl

theorem default_configuration_values :
    defaultConfig.localEn = true ∧ defaultConfig.disCpuRx = false ∧
    defaultConfig.disCpuTx = false ∧ defaultConfig.cpuPromiscuous = true ∧
    defaultConfig.localMac = 20015998343868 ∧ defaultConfig.localIp = 3232246026 ∧
    defaultConfig.localPort = 4321 ∧ defaultConfig.localGateway = 1 := by decide

theorem arbitrary_parent_normalization_witness :
    canonicalGatewayName "///a // b__" "_app_tx_data" = "a_b_app_tx_data" := by decide

theorem normalization_collision_witness :
    canonicalGatewayName "a/b" "_app_tx_data" =
      canonicalGatewayName "a_b" "_app_tx_data" := by decide

theorem negative_metadata_witness :
    (initializeWrapper ⟨false, true, false, false, -1, -2, -3, -4⟩ "p" [] []).configuration =
      ⟨false, true, false, false, -1, -2, -3, -4⟩ := by decide

/-- The first unknown gateway neither terminates the input pass nor suppresses
the later output pass. Diagnostics retain the original parent/name spelling. -/
theorem unknown_gateway_continuation_witness :
    let result := initializeWrapper defaultConfig " /board/one gbe "
      [⟨"p", "bad"⟩, ⟨"p", "old_app_rx_data"⟩]
      [⟨"q", "other_app_tx_rst"⟩]
    result.events.map (fun e => (e.after.name, e.diagnostic)) =
      [("bad", some "Unkown gateway: p/bad"),
       ("board_one_gbe_app_rx_data", none),
       ("board_one_gbe_app_tx_rst", none)] := by decide

theorem default_gateway_name_witness :
    (renameGateway .gatewayIn "xps_library/IO/one_gbe"
      ⟨"xps_library/IO/one_gbe", "old_app_rx_srcport"⟩).after.name =
      "xps_library_IO_one_gbe_app_rx_srcport" := by decide

/-- Certificate-facing configuration partition; the Cartesian inventory has 16
entries and contains every combination of the four independent flags. -/
theorem configurations_exhaustive (configuration : Config) :
    flagConfigurations.length = 16 ∧
      (configuration.localEn, configuration.disCpuRx, configuration.disCpuTx,
        configuration.cpuPromiscuous) ∈ flagConfigurations :=
  ⟨flag_configuration_count, every_flag_configuration _ _ _ _⟩

theorem initialization_contract (configuration : Config) (cursys : String)
    (gatewayIns gatewayOuts : List Gateway) :
    InitContract configuration cursys gatewayIns gatewayOuts
      (initializeWrapper configuration cursys gatewayIns gatewayOuts) :=
  initialize_contract configuration cursys gatewayIns gatewayOuts

theorem metadata_preserved (configuration : Config) (cursys : String)
    (gatewayIns gatewayOuts : List Gateway) :
    (initializeWrapper configuration cursys gatewayIns gatewayOuts).configuration = configuration :=
  initialize_configuration_preserved configuration cursys gatewayIns gatewayOuts

theorem default_config :
    defaultConfig.localEn = true ∧ defaultConfig.disCpuRx = false ∧
    defaultConfig.disCpuTx = false ∧ defaultConfig.cpuPromiscuous = true ∧
    defaultConfig.localMac = 20015998343868 ∧ defaultConfig.localIp = 3232246026 ∧
    defaultConfig.localPort = 4321 ∧ defaultConfig.localGateway = 1 :=
  default_configuration_values

end Casper.OneGbe
