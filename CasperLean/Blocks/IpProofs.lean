import CasperLean.Blocks.Ip
import CasperLean.Core.Ports

/-!
Independent public contract for the resolved IP metadata initializer.
The specification lists descriptor data directly and partitions resolved inputs.
It never calls initializationProgram, readAttribute, appendIp, evalExpression,
evalFields, or initializeIp. The interpreter evaluates an expression program;
the proofs relate that execution to this independent data-level specification.
-/

namespace Casper.Blocks.Ip

universe u v

def descriptorSpecification (path name moduleName : Value α) : Record α :=
  [("path", path), ("name", name), ("module_name", moduleName),
   ("vendor", .text "User_Company"), ("library", .text "SysGen"),
   ("version", .text "1.0")]

def registrationSpecification (cfg : Config α) (resolve : OpaqueAppend α) :
    Except InitError (Record α) :=
  match cfg.libPath with
  | none => .error .missingPath
  | some path => match cfg.ipName with
    | none => .error .missingName
    | some (.text name) =>
        .ok (descriptorSpecification path (.text name) (.text (name ++ "_ip")))
    | some (.other name) => match resolve name with
      | .error message => .error (.addition message)
      | .ok moduleName => .ok (descriptorSpecification path (.other name) moduleName)

/-- Exactly the source's one assignment, after successful RHS evaluation. -/
def InitializationContract (cfg : Config α) (resolve : OpaqueAppend α)
    (old : State α β) (result : Outcome α β) : Prop :=
  match registrationSpecification cfg resolve with
  | .error error => result.error = some error ∧ result.state = old
  | .ok fields => result.error = none ∧ result.state.ips = [fields] ∧
      result.state.otherState = old.otherState

theorem fields_refine (cfg : Config α) (resolve : OpaqueAppend α) :
    evalFields cfg resolve initializationProgram = registrationSpecification cfg resolve := by
  cases cfg with
  | mk path name =>
    cases path with
    | none => rfl
    | some path =>
      cases name with
      | none => rfl
      | some name =>
        cases name with
        | text name => rfl
        | other name =>
          cases h : resolve name <;>
            simp [evalFields, evalExpression, initializationProgram, readAttribute,
              appendIp, registrationSpecification, descriptorSpecification, h]

theorem initialize_refines (cfg : Config α) (resolve : OpaqueAppend α)
    (old : State α β) : InitializationContract cfg resolve old (initializeIp cfg resolve old) := by
  unfold initializeIp
  rw [fields_refine]
  cases h : registrationSpecification cfg resolve <;>
    simp [InitializationContract, h]

theorem descriptor_exact_keys (path name moduleName : Value α) :
    (descriptorSpecification path name moduleName).map Prod.fst =
      ["path", "name", "module_name", "vendor", "library", "version"] ∧
    (descriptorSpecification path name moduleName).length = 6 := by
  exact ⟨rfl, rfl⟩

theorem successful_cardinality (cfg : Config α) (resolve : OpaqueAppend α)
    (old : State α β) (success : (initializeIp cfg resolve old).error = none) :
    (initializeIp cfg resolve old).state.ips.length = 1 := by
  have h := initialize_refines cfg resolve old
  cases hs : registrationSpecification cfg resolve with
  | error error =>
    simp [InitializationContract, hs] at h
    rw [h.1] at success
    cases success
  | ok fields =>
    simp [InitializationContract, hs] at h
    rw [h.2.1]
    rfl

theorem unrelated_state_preserved (cfg : Config α) (resolve : OpaqueAppend α)
    (old : State α β) : (initializeIp cfg resolve old).state.otherState = old.otherState := by
  unfold initializeIp
  cases evalFields cfg resolve initializationProgram <;> rfl

theorem failed_rhs_preserves_state (cfg : Config α) (resolve : OpaqueAppend α)
    (old : State α β) (error : InitError)
    (failure : (initializeIp cfg resolve old).error = some error) :
    (initializeIp cfg resolve old).state = old := by
  unfold initializeIp at *
  cases h : evalFields cfg resolve initializationProgram <;> simp_all

theorem missing_path_priority (name : Option (Value α)) (resolve : OpaqueAppend α)
    (old : State α β) : initializeIp ⟨none, name⟩ resolve old = ⟨some .missingPath, old⟩ := rfl

theorem missing_name_error (path : Value α) (resolve : OpaqueAppend α)
    (old : State α β) : initializeIp ⟨some path, none⟩ resolve old = ⟨some .missingName, old⟩ := rfl

theorem opaque_addition_failure (path : Value α) (name : α) (message : String)
    (resolve : OpaqueAppend α) (old : State α β)
    (failure : resolve name = .error message) :
    initializeIp ⟨some path, some (.other name)⟩ resolve old =
      ⟨some (.addition message), old⟩ := by
  simp [initializeIp, evalFields, evalExpression, initializationProgram, readAttribute,
    appendIp, failure]

theorem opaque_addition_success (path : Value α) (name : α) (moduleName : Value α)
    (resolve : OpaqueAppend α) (old : State α β)
    (success : resolve name = .ok moduleName) :
    initializeIp ⟨some path, some (.other name)⟩ resolve old =
      ⟨none, ⟨[descriptorSpecification path (.other name) moduleName], old.otherState⟩⟩ := by
  simp [initializeIp, evalFields, evalExpression, initializationProgram, readAttribute,
    appendIp, success, descriptorSpecification]

/-- Repeating initialization cannot accumulate descriptors, even after a failure. -/
theorem initialize_idempotent (cfg : Config α) (resolve : OpaqueAppend α)
    (old : State α β) :
    (initializeIp cfg resolve (initializeIp cfg resolve old).state).state =
      (initializeIp cfg resolve old).state := by
  unfold initializeIp
  cases evalFields cfg resolve initializationProgram <;> rfl

theorem old_registrations_replaced (path : Value α) (name : String)
    (resolve : OpaqueAppend α) (first second : List (Record α)) (rest : β) :
    initializeIp (resolvedConfig path name) resolve ⟨first, rest⟩ =
      initializeIp (resolvedConfig path name) resolve ⟨second, rest⟩ := rfl

theorem last_successful_call_wins (first : Config α) (path : Value α) (name : String)
    (resolve : OpaqueAppend α) (old : State α β) :
    (initializeIp (resolvedConfig path name) resolve (initializeIp first resolve old).state).state =
      (initializeIp (resolvedConfig path name) resolve old).state := by
  change State.mk [descriptorSpecification path (.text name) (.text (name ++ "_ip"))]
      (initializeIp first resolve old).state.otherState =
    State.mk [descriptorSpecification path (.text name) (.text (name ++ "_ip"))] old.otherState
  rw [unrelated_state_preserved]

/-- Independent arbitrary-finite-call contract: select the last successful registration. -/
def historySpecification (resolve : OpaqueAppend α) :
    List (Config α) → List (Record α) → List (Record α)
  | [], previous => previous
  | cfg :: rest, previous =>
      match registrationSpecification cfg resolve with
      | .error _ => historySpecification resolve rest previous
      | .ok fields => historySpecification resolve rest [fields]

theorem calls_refine (resolve : OpaqueAppend α) (calls : List (Config α))
    (old : State α β) :
    (executeCalls resolve calls old).ips = historySpecification resolve calls old.ips ∧
    (executeCalls resolve calls old).otherState = old.otherState := by
  induction calls generalizing old with
  | nil => exact ⟨rfl, rfl⟩
  | cons cfg rest ih =>
    have tail := ih (initializeIp cfg resolve old).state
    constructor
    · simp only [executeCalls, tail.1, historySpecification]
      unfold initializeIp
      rw [fields_refine]
      cases registrationSpecification cfg resolve <;> rfl
    · exact tail.2.trans (unrelated_state_preserved cfg resolve old)

theorem calls_append (resolve : OpaqueAppend α) (first second : List (Config α))
    (old : State α β) :
    executeCalls resolve (first ++ second) old =
      executeCalls resolve second (executeCalls resolve first old) := by
  induction first generalizing old with
  | nil => rfl
  | cons cfg rest ih => simp only [List.cons_append, executeCalls, ih]

theorem inherited_hooks_empty :
    inheritedHooks.children = [] ∧ inheritedHooks.constraints = [] ∧
    inheritedHooks.tclCommands = [] ∧ inheritedHooks.buildSources = [] ∧
    inheritedHooks.customHdl = [] ∧ inheritedHooks.xsctCommands = none ∧
    inheritedHooks.deviceTreeNode = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem inherited_top_identity (top : τ) :
    modifyTopState top = top ∧ modifyBlockDesignState top = top ∧ finalizeTop top = top := by
  exact ⟨rfl, rfl, rfl⟩

theorem inherited_none_returns :
    modifyTopReturn = none ∧ modifyBlockDesignReturn = none ∧ drcReturn = none := by
  exact ⟨rfl, rfl, rfl⟩

theorem default_platform_unrestricted (name : String) : defaultPlatformSupported name = true := rfl

theorem full_family_contract (cfg : Config α) (resolve : OpaqueAppend α)
    (old : State α β) (top : τ) :
    InitializationContract cfg resolve old (initializeIp cfg resolve old) ∧
    (initializeIp cfg resolve old).state.otherState = old.otherState ∧
    libraryInterface.inputPorts = [] ∧ libraryInterface.outputPorts = [] ∧
    libraryInterface.childBlocks = [] ∧ libraryInterface.wires = [] ∧
    inheritedHooks = ⟨[], [], [], [], [], none, none⟩ ∧
    modifyTopState top = top ∧ modifyBlockDesignState top = top ∧ finalizeTop top = top ∧
    modifyTopReturn = none ∧ modifyBlockDesignReturn = none ∧ drcReturn = none := by
  exact ⟨initialize_refines cfg resolve old, unrelated_state_preserved cfg resolve old,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- No string validation is inserted: empty strings still produce one descriptor. -/
theorem empty_string_witness (resolve : OpaqueAppend α) (old : State α β) :
    initializeIp (resolvedConfig (.text "") "") resolve old =
      ⟨none, ⟨[descriptorSpecification (.text "") (.text "") (.text "_ip")], old.otherState⟩⟩ := rfl

theorem suffix_is_appended_again (path : Value α) (resolve : OpaqueAppend α)
    (old : State α β) :
    initializeIp (resolvedConfig path "name_ip") resolve old =
      ⟨none, ⟨[descriptorSpecification path (.text "name_ip") (.text "name_ip_ip")],
        old.otherState⟩⟩ := rfl

theorem unicode_and_whitespace_preserved (resolve : OpaqueAppend α) (old : State α β) :
    initializeIp (resolvedConfig (.text " 目錄/../IP ") "μ core") resolve old =
      ⟨none, ⟨[descriptorSpecification (.text " 目錄/../IP ") (.text "μ core")
        (.text "μ core_ip")], old.otherState⟩⟩ := rfl

/-- An ordinary unsupported integer name, with its resolved TypeError outcome. -/
theorem unsupported_name_witness (old : State Nat β) :
    initializeIp ⟨some (.other 7), some (.other 42)⟩
      (fun _ => .error "TypeError") old = ⟨some (.addition "TypeError"), old⟩ := rfl

theorem opaque_nonstring_success_witness (old : State Nat β) :
    initializeIp ⟨some (.other 7), some (.other 42)⟩
      (fun _ => .ok (.other 99)) old =
      ⟨none, ⟨[descriptorSpecification (.other 7) (.other 42) (.other 99)], old.otherState⟩⟩ := rfl

theorem failed_call_then_success_witness (resolve : OpaqueAppend α)
    (path : Value α) (name : String) (old : State α β) :
    executeCalls resolve [⟨none, none⟩, resolvedConfig path name] old =
      ⟨[descriptorSpecification path (.text name) (.text (name ++ "_ip"))], old.otherState⟩ := rfl


/-- Independent character-level grammar for a literal Tcl double-quoted word. -/
def TclSpecialCharacter (c : Char) : Prop :=
  c = '\\' ∨ c = '$' ∨ c = '[' ∨ c = ']' ∨ c = Char.ofNat 34

inductive TclLiteralBodyContract : List Char → List Char → Prop where
  | nil : TclLiteralBodyContract [] []
  | escaped {c source encoded} : TclSpecialCharacter c →
      TclLiteralBodyContract source encoded →
      TclLiteralBodyContract (c :: source) ('\\' :: c :: encoded)
  | ordinary {c source encoded} : ¬ TclSpecialCharacter c →
      TclLiteralBodyContract source encoded → TclLiteralBodyContract (c :: source) (c :: encoded)

def TclWordContract (path word : List Char) : Prop :=
  ∃ body, TclLiteralBodyContract path body ∧ word = Char.ofNat 34 :: body ++ [Char.ofNat 34]

/-- Repository registration performs exactly one list append between read and write. -/
def LibraryCommandsContract (path : List Char) (commands : List (List Char)) : Prop :=
  ∃ word, TclWordContract path word ∧ commands =
    ["set repos [get_property ip_repo_paths [current_project]]\n".toList,
     "lappend repos ".toList ++ word ++ ['\n'],
     "set_property ip_repo_paths $repos [current_project]\n".toList,
     "update_ip_catalog\n".toList]


theorem tcl_special_contract (c : Char) : tclSpecial c = true ↔ TclSpecialCharacter c := by
  simp [tclSpecial, TclSpecialCharacter, or_assoc]

theorem tcl_escape_contract (path : List Char) :
    TclLiteralBodyContract path (tclEscape path) := by
  induction path with
  | nil => exact .nil
  | cons c rest ih =>
      by_cases h : tclSpecial c = true
      · simpa [tclEscape, h] using
          TclLiteralBodyContract.escaped ((tcl_special_contract c).mp h) ih
      · have hn : ¬ TclSpecialCharacter c := fun hc => h ((tcl_special_contract c).mpr hc)
        simpa [tclEscape, h] using TclLiteralBodyContract.ordinary hn ih

theorem tcl_word_contract (path : List Char) : TclWordContract path (tclWord path) := by
  exact ⟨tclEscape path, tcl_escape_contract path, rfl⟩

theorem library_commands_contract (path : List Char) :
    LibraryCommandsContract path (libraryCommands path) := by
  refine ⟨tclWord path, tcl_word_contract path, ?_⟩
  simp [libraryCommands, libraryProgram, renderRepositoryInstruction, tclWord, List.append_assoc]


/-- The resolved serializer's type partition, stated independently of YAML construction. -/
def scalarSpecification : SanitizeInput → Scalar
  | .logical b => .boolean b
  | .integer n | .wholeDouble n => .integer n
  | .fraction json => .decimal json
  | .nan => .nan
  | .positiveInfinity => .positiveInfinity
  | .negativeInfinity => .negativeInfinity
  | .emptyNonChar => .null
  | .text text | .stringified text => .text text

theorem typed_scalar_transport (input : SanitizeInput) :
    constructAtom (sanitizeScalar input) = scalarSpecification input := by
  cases input <;> try rfl
  rename_i json
  cases he : hasExponent json <;> simp [sanitizeScalar, constructAtom, scalarSpecification, he]

def ParameterContract (input : ParameterInput) (result : Except String YamlAtom) : Prop :=
  (input.raw = "" ∧ result = .ok (.jsonString "")) ∨
  (input.raw ≠ "" ∧ input.evaluated = true ∧ input.edit = true ∧
    ((∃ message, input.resolved = .error message ∧ result = .error message) ∨
     ∃ value atom, input.resolved = .ok value ∧ result = .ok atom ∧
       constructAtom atom = scalarSpecification value)) ∨
  (input.raw ≠ "" ∧ (input.evaluated = false ∨ input.edit = false) ∧
    result = .ok (.jsonString input.raw))

theorem parameter_export_refines (input : ParameterInput) :
    ParameterContract input (exportParameter input) := by
  by_cases empty : input.raw = ""
  · exact Or.inl ⟨empty, by simp [exportParameter, evaluateParameter, empty, sanitizeScalar]⟩
  · by_cases evaluated : input.evaluated = true
    · by_cases edit : input.edit = true
      · apply Or.inr
        apply Or.inl
        refine ⟨empty, evaluated, edit, ?_⟩
        cases hr : input.resolved with
        | error message =>
            exact Or.inl ⟨message, rfl,
              by simp [exportParameter, evaluateParameter, empty, evaluated, edit, hr]⟩
        | ok value =>
            exact Or.inr ⟨value, sanitizeScalar value, rfl,
              by simp [exportParameter, evaluateParameter, empty, evaluated, edit, hr],
              typed_scalar_transport value⟩
      · have editFalse : input.edit = false := by simpa using edit
        exact Or.inr (Or.inr ⟨empty, Or.inr editFalse,
          by simp [exportParameter, evaluateParameter, empty, editFalse, sanitizeScalar]⟩)
    · have evaluatedFalse : input.evaluated = false := by simpa using evaluated
      exact Or.inr (Or.inr ⟨empty, Or.inl evaluatedFalse,
        by simp [exportParameter, evaluateParameter, empty, evaluatedFalse, sanitizeScalar]⟩)

theorem typed_ip_configuration (path name : String) :
    blockConfig (exportedIpFields path name) = resolvedConfig (.text path) name := rfl

theorem typed_ip_transport (path name : String) (resolve : OpaqueAppend YamlNode)
    (old : State YamlNode β) :
    initializeExportedIp path name resolve old =
      ⟨none, ⟨[descriptorSpecification (.text path) (.text name) (.text (name ++ "_ip"))],
        old.otherState⟩⟩ := rfl

/-- Scalar-node validation and original spelling, not Python's constructed scalar value. -/
def LegacyFieldContract (fields : BlockFields) (name : String)
    (result : Except FrontendError YamlNode) : Prop :=
  match lookupField fields name with
  | some (.scalar _ spelling) =>
      ((name = "lib_path" ∨ blankScalar spelling = false) ∧
        result = .ok (.scalar (.text spelling) spelling)) ∨
      (name ≠ "lib_path" ∧ blankScalar spelling = true ∧
        result = .error (.invalidLegacyField name))
  | _ => result = .error (.invalidLegacyField name)

theorem restore_field_refines (fields : BlockFields) (name : String) :
    LegacyFieldContract fields name (restoreField fields name) := by
  cases hl : lookupField fields name with
  | none => simp [LegacyFieldContract, restoreField, hl]
  | some node =>
      cases node with
      | sequence => simp [LegacyFieldContract, restoreField, hl]
      | mapping => simp [LegacyFieldContract, restoreField, hl]
      | scalar value spelling =>
          by_cases hn : name = "lib_path"
          · subst name
            cases hb : blankScalar spelling <;> simp [LegacyFieldContract, restoreField, hl, hb]
          · cases hb : blankScalar spelling <;> simp [LegacyFieldContract, restoreField, hl, hn, hb]

theorem restored_field_is_exact_string (fields : BlockFields) (name : String) (node : YamlNode)
    (h : restoreField fields name = .ok node) :
    ∃ original spelling, lookupField fields name = some (.scalar original spelling) ∧
      node = .scalar (.text spelling) spelling ∧
      (name = "lib_path" ∨ blankScalar spelling = false) := by
  have contract := restore_field_refines fields name
  rw [h] at contract
  cases hl : lookupField fields name with
  | none => simp [LegacyFieldContract, hl] at contract
  | some found =>
      cases found with
      | sequence => simp [LegacyFieldContract, hl] at contract
      | mapping => simp [LegacyFieldContract, hl] at contract
      | scalar original spelling =>
          simp [LegacyFieldContract, hl] at contract
          exact ⟨original, spelling, rfl, contract.2, contract.1⟩

theorem legacy_path_allows_blank (fields : BlockFields) (original : Scalar) (spelling : String)
    (h : lookupField fields "lib_path" = some (.scalar original spelling)) :
    restoreField fields "lib_path" = .ok (.scalar (.text spelling) spelling) := by
  simp [restoreField, h]

/-- Ordered validation stops at its first failure before any field copy is committed. -/
inductive RestorationsContract (fields : BlockFields) :
    List String → Except FrontendError BlockFields → Prop where
  | nil : RestorationsContract fields [] (.ok [])
  | firstFailure {name rest error} : LegacyFieldContract fields name (.error error) →
      RestorationsContract fields (name :: rest) (.error error)
  | laterFailure {name rest node error} : LegacyFieldContract fields name (.ok node) →
      RestorationsContract fields rest (.error error) →
      RestorationsContract fields (name :: rest) (.error error)
  | next {name rest node replacements} : LegacyFieldContract fields name (.ok node) →
      RestorationsContract fields rest (.ok replacements) →
      RestorationsContract fields (name :: rest) (.ok ((name, node) :: replacements))

theorem collect_restorations_refines (fields : BlockFields) (names : List String) :
    RestorationsContract fields names (collectRestorations fields names) := by
  induction names with
  | nil => exact .nil
  | cons name rest ih =>
      have field := restore_field_refines fields name
      cases hr : restoreField fields name with
      | error error =>
          rw [hr] at field
          simpa [collectRestorations, hr] using RestorationsContract.firstFailure field
      | ok node =>
          rw [hr] at field
          cases ht : collectRestorations fields rest with
          | error error =>
              rw [ht] at ih
              simpa [collectRestorations, hr, ht] using RestorationsContract.laterFailure field ih
          | ok replacements =>
              rw [ht] at ih
              simpa [collectRestorations, hr, ht] using RestorationsContract.next field ih

/-- Every occurrence retains its key and either receives the selected node or stays unchanged. -/
inductive ReplacementContract : BlockFields → BlockFields → BlockFields → Prop where
  | nil (replacements) : ReplacementContract [] replacements []
  | next {name before after rest replacements copied} :
      ((lookupField replacements name = none ∧ after = before) ∨
       ∃ node, lookupField replacements name = some node ∧ after = node) →
      ReplacementContract rest replacements copied →
      ReplacementContract ((name, before) :: rest) replacements ((name, after) :: copied)

theorem replace_fields_refines (fields replacements : BlockFields) :
    ReplacementContract fields replacements (replaceFields fields replacements) := by
  induction fields with
  | nil => exact .nil replacements
  | cons field rest ih =>
      cases field with
      | mk name value =>
          apply ReplacementContract.next
          · cases hl : lookupField replacements name with
            | none => exact Or.inl ⟨rfl, rfl⟩
            | some node => exact Or.inr ⟨node, rfl, rfl⟩
          · exact ih

def LegacyIpContract (fields : BlockFields) (result : Except FrontendError BlockFields) : Prop :=
  match result with
  | .error error => RestorationsContract fields (legacyNames fields) (.error error)
  | .ok copied => ∃ replacements,
      RestorationsContract fields (legacyNames fields) (.ok replacements) ∧
      ReplacementContract fields replacements copied

theorem restore_legacy_ip_refines (fields : BlockFields) :
    LegacyIpContract fields (restoreLegacyIp fields) := by
  have hc := collect_restorations_refines fields (legacyNames fields)
  unfold restoreLegacyIp
  cases hr : collectRestorations fields (legacyNames fields) with
  | error error => simpa [LegacyIpContract, hr] using hc
  | ok replacements =>
      exact ⟨replacements, by simpa [hr] using hc, replace_fields_refines fields replacements⟩

/-- This family projects IP blocks only; register legacy repair is a separate family. -/
def IpBlockDomain (fields : BlockFields) : Prop :=
  lookupField fields "tag" = none ∨
    ∃ original, lookupField fields "tag" = some (.scalar original "xps:ip")

def IpOnly (blocks : List BlockFields) : Prop := ∀ fields ∈ blocks, IpBlockDomain fields

def LegacyBlockContract (fields : BlockFields)
    (result : Except FrontendError BlockFields) : Prop :=
  match lookupField fields "tag" with
  | none => result = .error .missingTag
  | some (.scalar _ spelling) =>
      (spelling = "xps:ip" ∧ LegacyIpContract fields result) ∨
      (spelling ≠ "xps:ip" ∧ result = .ok fields)
  | some _ => result = .ok fields

theorem restore_legacy_block_refines (fields : BlockFields) :
    LegacyBlockContract fields (restoreLegacyBlock fields) := by
  cases hl : lookupField fields "tag" with
  | none => simp [restoreLegacyBlock, LegacyBlockContract, hl]
  | some node =>
      cases node with
      | sequence => simp [restoreLegacyBlock, LegacyBlockContract, hl]
      | mapping => simp [restoreLegacyBlock, LegacyBlockContract, hl]
      | scalar original spelling =>
          by_cases ht : spelling = "xps:ip"
          · simpa [restoreLegacyBlock, LegacyBlockContract, hl, ht] using restore_legacy_ip_refines fields
          · simp [restoreLegacyBlock, LegacyBlockContract, hl, ht]

inductive LegacyBlocksContract : List BlockFields → FrontendOutcome → Prop where
  | nil : LegacyBlocksContract [] ⟨none, []⟩
  | firstFailure {fields rest error} : LegacyBlockContract fields (.error error) →
      LegacyBlocksContract (fields :: rest) ⟨some error, fields :: rest⟩
  | next {fields rest fixed tail} : LegacyBlockContract fields (.ok fixed) →
      LegacyBlocksContract rest tail → LegacyBlocksContract (fields :: rest) ⟨tail.error, fixed :: tail.blocks⟩

theorem legacy_blocks_refine (blocks : List BlockFields) :
    LegacyBlocksContract blocks (restoreLegacyBlocks blocks) := by
  induction blocks with
  | nil => exact .nil
  | cons fields rest ih =>
      have hf := restore_legacy_block_refines fields
      cases hr : restoreLegacyBlock fields with
      | error error =>
          rw [hr] at hf
          simpa [restoreLegacyBlocks, hr] using LegacyBlocksContract.firstFailure hf
      | ok fixed =>
          rw [hr] at hf
          simpa [restoreLegacyBlocks, hr] using LegacyBlocksContract.next hf ih

theorem legacy_ip_projection_contract (blocks : List BlockFields) (_domain : IpOnly blocks) :
    LegacyBlocksContract blocks (restoreLegacyBlocks blocks) := legacy_blocks_refine blocks

def PeripheralContract (version : Option Scalar) (blocks : List BlockFields)
    (outcome : FrontendOutcome) : Prop :=
  match version with
  | none => LegacyBlocksContract blocks outcome
  | some (.integer 1) => outcome.error = none ∧ outcome.blocks = blocks
  | some _ => outcome.error = some .unsupportedVersion ∧ outcome.blocks = blocks

theorem prepare_peripheral_refines (version : Option Scalar) (blocks : List BlockFields)
    (_domain : version = none → IpOnly blocks) :
    PeripheralContract version blocks (preparePeripheral version blocks) := by
  cases version with
  | none => exact legacy_blocks_refine blocks
  | some version =>
      cases version <;> simp [PeripheralContract, preparePeripheral]
      split <;> simp_all

theorem exact_version_guard (version : Scalar) (blocks : List BlockFields) :
    (preparePeripheral (some version) blocks).error = none ↔ version = .integer 1 := by
  cases version <;> simp [preparePeripheral]
  split <;> simp_all
  all_goals intro h; subst_vars; contradiction

theorem tcl_literal_body_roundtrip (path : Text) : tclLiteralBody (tclEscape path) = path := by
  induction path with
  | nil => rfl
  | cons c rest ih =>
      by_cases hs : tclSpecial c = true
      · simp [tclEscape, hs, tclLiteralBody, ih]
      · have hn : c ≠ '\\' := by
          intro hc
          subst c
          simp [tclSpecial] at hs
        simp [tclEscape, hs, tclLiteralBody, hn, ih]

/-- lappend receives one decoded path, independent of whitespace or metacharacters. -/
theorem literal_repository_path_appended (path : Text) (old : RepositoryState β) :
    addLibrary path old =
      ⟨old.projectPaths ++ [path], old.projectPaths ++ [path],
        old.catalogUpdates + 1, old.unrelated⟩ := by
  simp [addLibrary, runRepositoryProgram, libraryProgram, executeRepositoryInstruction,
    tcl_literal_body_roundtrip]

theorem repository_paths_in_order (paths : List Text) (old : RepositoryState β) :
    (addLibraries paths old).projectPaths = old.projectPaths ++ paths := by
  induction paths generalizing old with
  | nil => simp [addLibraries]
  | cons path rest ih =>
      change (addLibraries rest (addLibrary path old)).projectPaths = old.projectPaths ++ path :: rest
      rw [ih, literal_repository_path_appended]
      simp [List.append_assoc]

theorem repository_updates_exact (paths : List Text) (old : RepositoryState β) :
    (addLibraries paths old).catalogUpdates = old.catalogUpdates + paths.length := by
  induction paths generalizing old with
  | nil => simp [addLibraries]
  | cons path rest ih =>
      change (addLibraries rest (addLibrary path old)).catalogUpdates = old.catalogUpdates + (path :: rest).length
      rw [ih, literal_repository_path_appended]
      simp [Nat.add_comm, Nat.add_left_comm]

theorem repository_unrelated_preserved (paths : List Text) (old : RepositoryState β) :
    (addLibraries paths old).unrelated = old.unrelated := by
  induction paths generalizing old with
  | nil => rfl
  | cons path rest ih =>
      change (addLibraries rest (addLibrary path old)).unrelated = old.unrelated
      rw [ih, literal_repository_path_appended]

theorem repository_commands_pre_synth : libraryStage = "pre_synth" := rfl

/-- Typed v1 generation, unchanged initializer, and one literal repository append compose. -/
theorem full_pipeline_contract (path name : String) (resolve : OpaqueAppend YamlNode)
    (old : State YamlNode β) (repository : RepositoryState γ) :
    preparePeripheral (some (.integer 1)) [exportedIpFields path name] =
      ⟨none, [exportedIpFields path name]⟩ ∧
    initializeExportedIp path name resolve old =
      ⟨none, ⟨[descriptorSpecification (.text path) (.text name) (.text (name ++ "_ip"))],
        old.otherState⟩⟩ ∧
    LibraryCommandsContract path.toList (libraryCommands path.toList) ∧
    addLibrary path.toList repository =
      ⟨repository.projectPaths ++ [path.toList], repository.projectPaths ++ [path.toList],
        repository.catalogUpdates + 1, repository.unrelated⟩ ∧
    libraryStage = "pre_synth" :=
  ⟨rfl, typed_ip_transport path name resolve old, library_commands_contract path.toList,
    literal_repository_path_appended path.toList repository, rfl⟩

end Casper.Blocks.Ip

namespace Casper.Blocks.Ip
namespace Simulink

def platform : Casper.Simulink.PlatformBlock where
  family := "ip"
  kind := "metadata"
  notes := "Append the IP descriptor and preserve unrelated build state."

theorem contract (cfg : Config α) (resolve : OpaqueAppend α)
    (old : State α β) (top : τ) :
    InitializationContract cfg resolve old (initializeIp cfg resolve old) ∧
    (initializeIp cfg resolve old).state.otherState = old.otherState ∧
    libraryInterface.inputPorts = [] ∧ libraryInterface.outputPorts = [] ∧
    libraryInterface.childBlocks = [] ∧ libraryInterface.wires = [] ∧
    inheritedHooks = ⟨[], [], [], [], [], none, none⟩ ∧
    modifyTopState top = top ∧ modifyBlockDesignState top = top ∧ finalizeTop top = top ∧
    modifyTopReturn = none ∧ modifyBlockDesignReturn = none ∧ drcReturn = none :=
  full_family_contract cfg resolve old top

end Simulink
end Casper.Blocks.Ip
