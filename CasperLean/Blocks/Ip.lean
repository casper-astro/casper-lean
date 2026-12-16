import Std

/-!
Resolved, source-grounded metadata interpreter for xps_library/Utilities/ip.
Pinned mlib_devel: 399af2dbf3766648359443b6389f79f72bb1368b.
The catalog subsystem has no ports or internal circuit. This module interprets
the ordered Python dictionary expressions in ip.initialize; it is not Netlist.run.
Stable ordinary attributes and side-effect-free resolved opaque addition are the
explicit Python boundary. No behavior of the arbitrary registered IP is assumed.
-/

namespace Casper.Blocks.Ip

universe u v

/-- Python values at the resolved boundary; opaque values need not be strings. -/
inductive Value (α : Type u) where
  | text (value : String)
  | other (value : α)
  deriving DecidableEq

inductive InitError where
  | missingPath
  | missingName
  | addition (message : String)
  deriving DecidableEq

structure Config (α : Type u) where
  libPath : Option (Value α)
  ipName : Option (Value α)

/-- The opaque case represents the already-resolved result of value + '_ip'. -/
abbrev OpaqueAppend (α : Type u) := α → Except String (Value α)

abbrev Record (α : Type u) := List (String × Value α)

/-- Every unmodeled instance attribute is retained in `otherState`. -/
structure State (α : Type u) (β : Type v) where
  ips : List (Record α)
  otherState : β

structure Outcome (α : Type u) (β : Type v) where
  error : Option InitError
  state : State α β

inductive Attribute where
  | libPath
  | ipName
  deriving DecidableEq

inductive Expression where
  | readAttr (name : Attribute)
  | literal (text : String)
  | appendIp (value : Expression)
  deriving DecidableEq

/-- Exact field order and expressions of ip.py lines 5-10. -/
def initializationProgram : List (String × Expression) :=
  [("path", .readAttr .libPath),
   ("name", .readAttr .ipName),
   ("module_name", .appendIp (.readAttr .ipName)),
   ("vendor", .literal "User_Company"),
   ("library", .literal "SysGen"),
   ("version", .literal "1.0")]

def readAttribute (cfg : Config α) : Attribute → Except InitError (Value α)
  | .libPath => match cfg.libPath with
    | none => .error .missingPath
    | some value => .ok value
  | .ipName => match cfg.ipName with
    | none => .error .missingName
    | some value => .ok value

def appendIp (resolve : OpaqueAppend α) : Value α → Except InitError (Value α)
  | .text value => .ok (.text (value ++ "_ip"))
  | .other value => match resolve value with
    | .error message => .error (.addition message)
    | .ok result => .ok result

def evalExpression (cfg : Config α) (resolve : OpaqueAppend α) :
    Expression → Except InitError (Value α)
  | .readAttr name => readAttribute cfg name
  | .literal text => .ok (.text text)
  | .appendIp expression => match evalExpression cfg resolve expression with
    | .error error => .error error
    | .ok value => appendIp resolve value

/-- Left-to-right expression evaluation stops at the first failure. -/
def evalFields (cfg : Config α) (resolve : OpaqueAppend α) :
    List (String × Expression) → Except InitError (Record α)
  | [] => .ok []
  | (key, expression) :: rest => match evalExpression cfg resolve expression with
    | .error error => .error error
    | .ok value => match evalFields cfg resolve rest with
      | .error error => .error error
      | .ok fields => .ok ((key, value) :: fields)

/-- RHS evaluation finishes before the sole assignment to self.ips. -/
def initializeIp (cfg : Config α) (resolve : OpaqueAppend α) (old : State α β) :
    Outcome α β :=
  match evalFields cfg resolve initializationProgram with
  | .error error => ⟨some error, old⟩
  | .ok fields => ⟨none, ⟨[fields], old.otherState⟩⟩

def resolvedConfig (path : Value α) (name : String) : Config α :=
  ⟨some path, some (.text name)⟩

/-- Repeated initializer calls, including failures, on the same ordinary object. -/
def executeCalls (resolve : OpaqueAppend α) :
    List (Config α) → State α β → State α β
  | [], old => old
  | cfg :: rest, old => executeCalls resolve rest (initializeIp cfg resolve old).state

structure MaskParameter where
  name : String
  editor : String
  expressionText : String
  evaluateAttribute : Option Bool
  deriving DecidableEq

structure Interface where
  blockName : String
  sid : String
  tag : String
  inputPorts : List String
  outputPorts : List String
  childBlocks : List String
  wires : List (String × String)
  parameters : List MaskParameter
  initializationCallback : Option String
  parameterCallbacks : List String
  deriving DecidableEq

/-- XML expression texts are not asserted to be evaluated Python defaults. -/
def libraryInterface : Interface where
  blockName := "ip"
  sid := "263:266"
  tag := "xps:ip"
  inputPorts := []
  outputPorts := []
  childBlocks := []
  wires := []
  parameters := [⟨"lib_path", "edit", "lib_path", none⟩,
                 ⟨"ip_name", "edit", "ip_name", none⟩]
  initializationCallback := none
  parameterCallbacks := []

/-- Contributions of inherited hooks, not arbitrary constructor attribute injection. -/
structure HookContributions where
  children : List String
  constraints : List String
  tclCommands : List (String × List String)
  buildSources : List String
  customHdl : List (String × String)
  xsctCommands : Option String
  deviceTreeNode : Option String
  deriving DecidableEq

def inheritedHooks : HookContributions := ⟨[], [], [], [], [], none, none⟩

/-- Post-call top state; the Python hook's separate return value is None. -/
def modifyTopState (top : τ) : τ := top

/-- Post-call block-design state, not the Python method's return value. -/
def modifyBlockDesignState (design : τ) : τ := design

def modifyTopReturn : Option Unit := none

def modifyBlockDesignReturn : Option Unit := none

def drcReturn : Option Unit := none

def finalizeTop (top : τ) : τ := top

/-- The constructor's unoverridden platform support sentinel is 'all'. -/
def defaultPlatformSupported (_platformName : String) : Bool := true

theorem configuration_partition (cfg : Config α) :
    cfg.libPath = none ∨
    (∃ path, cfg.libPath = some path ∧ cfg.ipName = none) ∨
    (∃ path name, cfg.libPath = some path ∧ cfg.ipName = some (.text name)) ∨
    (∃ path name, cfg.libPath = some path ∧ cfg.ipName = some (.other name)) := by
  cases hp : cfg.libPath with
  | none => exact Or.inl rfl
  | some path =>
    cases hn : cfg.ipName with
    | none => exact Or.inr (Or.inl ⟨path, rfl, rfl⟩)
    | some name =>
      cases name with
      | text name => exact Or.inr (Or.inr (Or.inl ⟨path, name, rfl, rfl⟩))
      | other name => exact Or.inr (Or.inr (Or.inr ⟨path, name, rfl, rfl⟩))

theorem program_field_order :
    initializationProgram.map Prod.fst =
      ["path", "name", "module_name", "vendor", "library", "version"] := rfl

theorem empty_public_interface :
    libraryInterface.inputPorts = [] ∧ libraryInterface.outputPorts = [] ∧
    libraryInterface.childBlocks = [] ∧ libraryInterface.wires = [] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem mask_expression_texts :
    libraryInterface.parameters =
      [⟨"lib_path", "edit", "lib_path", none⟩,
       ⟨"ip_name", "edit", "ip_name", none⟩] ∧
    libraryInterface.initializationCallback = none ∧
    libraryInterface.parameterCallbacks = [] := by
  exact ⟨rfl, rfl, rfl⟩


/-- Semantic values after the scalar library primitives have resolved. Decimal
spellings describe finite nonintegral JSON numbers; arbitrary decimal validity,
MATLAB floating point and the YAML library are explicit primitive boundaries. -/
inductive Scalar where
  | text (value : String)
  | boolean (value : Bool)
  | integer (value : Int)
  | decimal (json : String)
  | nan
  | positiveInfinity
  | negativeInfinity
  | null
  deriving DecidableEq

/-- Exhaustive source branches of yaml_sanitize at the resolved MATLAB boundary.
The wholeDouble branch records the integral value already resolved by fix(value).
stringified is the resolved num2str result for the final fallback branch. -/
inductive SanitizeInput where
  | logical (value : Bool)
  | integer (value : Int)
  | wholeDouble (value : Int)
  | fraction (json : String)
  | nan
  | positiveInfinity
  | negativeInfinity
  | emptyNonChar
  | text (value : String)
  | stringified (value : String)
  deriving DecidableEq

/-- Typed YAML scalar grammar. jsonString stores the decoded JSON contents,
including the three explicitly escaped YAML line-separator characters. This is
an invocation-level model of jsonencode, not an unproved raw-byte JSON codec. -/
inductive YamlAtom where
  | jsonString (contents : String)
  | jsonBoolean (value : Bool)
  | decimalInteger (value : Int)
  | jsonFraction (json : String)
  | explicitFloat (json : String)
  | nan
  | positiveInfinity
  | negativeInfinity
  | null
  deriving DecidableEq

def hasExponent (json : String) : Bool :=
  json.toList.any (fun c => c == 'e' || c == 'E')

def sanitizeScalar : SanitizeInput → YamlAtom
  | .logical b => .jsonBoolean b
  | .integer n => .decimalInteger n
  | .wholeDouble n => .decimalInteger n
  | .fraction json => if hasExponent json then .explicitFloat json else .jsonFraction json
  | .nan => .nan
  | .positiveInfinity => .positiveInfinity
  | .negativeInfinity => .negativeInfinity
  | .emptyNonChar => .null
  | .text s => .jsonString s
  | .stringified s => .jsonString s

/-- PeripheralLoader leaves IP scalar construction to the ordinary YAML library;
its width rewriting applies only to DDR4. These are resolved scalar primitives. -/
def constructAtom : YamlAtom → Scalar
  | .jsonString s => .text s
  | .jsonBoolean b => .boolean b
  | .decimalInteger n => .integer n
  | .jsonFraction s => .decimal s
  | .explicitFloat s => .decimal s
  | .nan => .nan
  | .positiveInfinity => .positiveInfinity
  | .negativeInfinity => .negativeInfinity
  | .null => .null

structure ParameterInput where
  raw : String
  evaluated : Bool
  edit : Bool
  resolved : Except String SanitizeInput

/-- eval_param calls slResolve only for a nonempty evaluated edit parameter. -/
def evaluateParameter (input : ParameterInput) : Except String SanitizeInput :=
  if input.raw = "" then .ok (.text "")
  else if input.evaluated && input.edit then input.resolved
  else .ok (.text input.raw)

def exportParameter (input : ParameterInput) : Except String YamlAtom :=
  match evaluateParameter input with
  | .error message => .error message
  | .ok value => .ok (sanitizeScalar value)

/-- A composed scalar retains both its construction value and exact node spelling.
sequence/mapping represent the only nonscalar distinction needed by IP restoration.
YAML composition and flatten_mapping are explicit resolved library boundaries. -/
inductive YamlNode where
  | scalar (value : Scalar) (spelling : String)
  | sequence
  | mapping
  deriving DecidableEq

abbrev BlockFields := List (String × YamlNode)

/-- Python dict construction after flatten_mapping: the last duplicate wins. -/
def lookupField (fields : BlockFields) (name : String) : Option YamlNode :=
  match fields with
  | [] => none
  | (key, value) :: rest =>
      match lookupField rest name with
      | some found => some found
      | none => if key = name then some value else none

def pythonWhitespace (c : Char) : Bool :=
  [9, 10, 11, 12, 13, 28, 29, 30, 31, 32, 133, 160, 5760,
    8192, 8193, 8194, 8195, 8196, 8197, 8198, 8199, 8200, 8201, 8202,
    8232, 8233, 8239, 8287, 12288].contains c.toNat

def blankScalar (s : String) : Bool := s.toList.all pythonWhitespace

inductive FrontendError where
  | missingTag
  | invalidLegacyField (name : String)
  | unsupportedVersion
  deriving DecidableEq

def legacyNames (fields : BlockFields) : List String :=
  ["ip_name"] ++ ["name", "lib_path"].filter (fun n => (lookupField fields n).isSome)

/-- Validation precedes replacement; lib_path uniquely allows an empty scalar. -/
def restoreField (fields : BlockFields) (name : String) : Except FrontendError YamlNode :=
  match lookupField fields name with
  | some (.scalar _ spelling) =>
      if name != "lib_path" && blankScalar spelling then .error (.invalidLegacyField name)
      else .ok (.scalar (.text spelling) spelling)
  | _ => .error (.invalidLegacyField name)

def collectRestorations (fields : BlockFields) : List String → Except FrontendError BlockFields
  | [] => .ok []
  | name :: rest =>
      match restoreField fields name with
      | .error error => .error error
      | .ok value =>
          match collectRestorations fields rest with
          | .error error => .error error
          | .ok replacements => .ok ((name, value) :: replacements)

/-- Every occurrence is replaced using the winning field's spelling; the original
mapping and all node aliases are values and remain available unchanged. -/
def replaceFields (fields replacements : BlockFields) : BlockFields :=
  fields.map (fun (name, value) => (name, (lookupField replacements name).getD value))

def restoreLegacyIp (fields : BlockFields) : Except FrontendError BlockFields :=
  match collectRestorations fields (legacyNames fields) with
  | .error error => .error error
  | .ok replacements => .ok (replaceFields fields replacements)

/-- Only the IP branch is included. Register reset restoration is a separate
family; other block tags are transported unchanged in this IP-local closure. -/
def restoreLegacyBlock (fields : BlockFields) : Except FrontendError BlockFields :=
  match lookupField fields "tag" with
  | none => .error .missingTag
  | some (.scalar _ spelling) =>
      if spelling = "xps:ip" then restoreLegacyIp fields else .ok fields
  | some _ => .ok fields

structure FrontendOutcome where
  error : Option FrontendError
  blocks : List BlockFields
  deriving DecidableEq

/-- Earlier block replacements persist if a later block rejects; the failing
block itself and the remaining tail have not been replaced. -/
def restoreLegacyBlocks : List BlockFields → FrontendOutcome
  | [] => ⟨none, []⟩
  | fields :: rest =>
      match restoreLegacyBlock fields with
      | .error error => ⟨some error, fields :: rest⟩
      | .ok fixed =>
          let tail := restoreLegacyBlocks rest
          ⟨tail.error, fixed :: tail.blocks⟩

/-- type(version) is int and version == 1: bool, float, and text do not pass. -/
def preparePeripheral (version : Option Scalar) (blocks : List BlockFields) : FrontendOutcome :=
  match version with
  | none => restoreLegacyBlocks blocks
  | some (.integer 1) => ⟨none, blocks⟩
  | some _ => ⟨some .unsupportedVersion, blocks⟩

def nodeValue : YamlNode → Value YamlNode
  | .scalar (.text text) _ => .text text
  | value => .other value

def blockConfig (fields : BlockFields) : Config YamlNode :=
  ⟨(lookupField fields "lib_path").map nodeValue,
   (lookupField fields "ip_name").map nodeValue⟩

/-- Typed gen_block_file output for the IP fields; arbitrary extra fields remain
separate because duplicate user-provided core keys are not generated here. -/
def exportedIpFields (path name : String) : BlockFields :=
  [("tag", .scalar (constructAtom (sanitizeScalar (.text "xps:ip"))) "xps:ip"),
   ("lib_path", .scalar (constructAtom (sanitizeScalar (.text path))) path),
   ("ip_name", .scalar (constructAtom (sanitizeScalar (.text name))) name)]

def initializeExportedIp (path name : String) (resolve : OpaqueAppend YamlNode)
    (old : State YamlNode β) : Outcome YamlNode β :=
  initializeIp (blockConfig (exportedIpFields path name)) resolve old

abbrev Text := List Char

def tclSpecial (c : Char) : Bool :=
  c == '\\' || c == '$' || c == '[' || c == ']' || c == Char.ofNat 34

def tclEscape : Text → Text
  | [] => []
  | c :: cs => if tclSpecial c then '\\' :: c :: tclEscape cs else c :: tclEscape cs

/-- Decoder restricted to literal bodies produced by helpers.tcl_word. -/
def tclLiteralBody : Text → Text
  | [] => []
  | '\\' :: c :: cs => c :: tclLiteralBody cs
  | c :: cs => c :: tclLiteralBody cs

def tclWord (path : Text) : Text := [Char.ofNat 34] ++ tclEscape path ++ [Char.ofNat 34]

inductive RepositoryInstruction where
  | readCurrent
  | appendLiteral (body : Text)
  | writeCurrent
  | updateCatalog
  deriving DecidableEq

def libraryProgram (path : Text) : List RepositoryInstruction :=
  [.readCurrent, .appendLiteral (tclEscape path), .writeCurrent, .updateCatalog]

def renderRepositoryInstruction : RepositoryInstruction → Text
  | .readCurrent => "set repos [get_property ip_repo_paths [current_project]]\n".toList
  | .appendLiteral body => "lappend repos ".toList ++ [Char.ofNat 34] ++ body ++ [Char.ofNat 34, '\n']
  | .writeCurrent => "set_property ip_repo_paths $repos [current_project]\n".toList
  | .updateCatalog => "update_ip_catalog\n".toList

/-- add_tcl_cmd defaults to pre_synth and appends a line feed to every command. -/
def libraryCommands (path : Text) : List Text :=
  (libraryProgram path).map renderRepositoryInstruction

def libraryStage : String := "pre_synth"

structure RepositoryState (β : Type v) where
  projectPaths : List Text
  variablePaths : List Text
  catalogUpdates : Nat
  unrelated : β

def executeRepositoryInstruction (instruction : RepositoryInstruction)
    (state : RepositoryState β) : RepositoryState β :=
  match instruction with
  | .readCurrent => ⟨state.projectPaths, state.projectPaths, state.catalogUpdates, state.unrelated⟩
  | .appendLiteral body =>
      ⟨state.projectPaths, state.variablePaths ++ [tclLiteralBody body], state.catalogUpdates, state.unrelated⟩
  | .writeCurrent => ⟨state.variablePaths, state.variablePaths, state.catalogUpdates, state.unrelated⟩
  | .updateCatalog => ⟨state.projectPaths, state.variablePaths, state.catalogUpdates + 1, state.unrelated⟩

def runRepositoryProgram (program : List RepositoryInstruction) (state : RepositoryState β) :
    RepositoryState β := program.foldl (fun s instruction => executeRepositoryInstruction instruction s) state

def addLibrary (path : Text) (state : RepositoryState β) : RepositoryState β :=
  runRepositoryProgram (libraryProgram path) state

/-- IP descriptors are consumed in order; each add_library preserves every prior
repository entry and makes one exact append before add_ip is dispatched. -/
def addLibraries (paths : List Text) (state : RepositoryState β) : RepositoryState β :=
  paths.foldl (fun s path => addLibrary path s) state


/-- A later occurrence overrides every earlier occurrence, including merged keys. -/
theorem lookup_field_append (left right : BlockFields) (name : String) :
    lookupField (left ++ right) name =
      (match lookupField right name with
      | some value => some value
      | none => lookupField left name) := by
  induction left with
  | nil => cases h : lookupField right name <;> simp [lookupField, h]
  | cons entry rest ih =>
      rcases entry with ⟨key, value⟩
      simp only [List.cons_append, lookupField]
      rw [ih]
      cases lookupField right name <;> simp

theorem replace_fields_keys (fields replacements : BlockFields) :
    (replaceFields fields replacements).map Prod.fst = fields.map Prod.fst := by
  induction fields with
  | nil => rfl
  | cons entry rest ih =>
      rcases entry with ⟨key, value⟩
      simp only [replaceFields, List.map_cons]
      exact congrArg (List.cons key) ih

theorem replace_fields_length (fields replacements : BlockFields) :
    (replaceFields fields replacements).length = fields.length := by
  simp [replaceFields]

/-- Replacement preserves duplicate positions while consistently using the last
winning replacement. Missing original keys are not inserted by copying. -/
theorem lookup_replaced_field (fields replacements : BlockFields) (name : String) :
    lookupField (replaceFields fields replacements) name =
      (lookupField fields name).map
        (fun old => (lookupField replacements name).getD old) := by
  induction fields with
  | nil => rfl
  | cons entry rest ih =>
      rcases entry with ⟨key, value⟩
      change (match lookupField (replaceFields rest replacements) name with
        | some found => some found
        | none => if key = name then some ((lookupField replacements key).getD value) else none) =
        (match lookupField rest name with
        | some found => some found
        | none => if key = name then some value else none).map
          (fun old => (lookupField replacements name).getD old)
      rw [ih]
      cases h : lookupField rest name with
      | some found => rfl
      | none =>
          by_cases eqKey : key = name
          · subst key
            simp
          · simp [eqKey]

theorem collected_restoration_keys (fields : BlockFields) (names : List String)
    (replacements : BlockFields)
    (success : collectRestorations fields names = .ok replacements) :
    replacements.map Prod.fst = names := by
  induction names generalizing replacements with
  | nil =>
      simp only [collectRestorations, Except.ok.injEq] at success
      subst replacements
      rfl
  | cons name rest ih =>
      cases one : restoreField fields name with
      | error error => simp [collectRestorations, one] at success
      | ok value =>
          cases tail : collectRestorations fields rest with
          | error error => simp [collectRestorations, one, tail] at success
          | ok remaining =>
              simp only [collectRestorations, one, tail, Except.ok.injEq] at success
              subst replacements
              simp only [List.map_cons]
              exact congrArg (List.cons name) (ih remaining tail)

theorem collected_restoration_valid (fields : BlockFields) (names : List String)
    (replacements : BlockFields)
    (success : collectRestorations fields names = .ok replacements) :
    ∀ name value, (name, value) ∈ replacements → restoreField fields name = .ok value := by
  induction names generalizing replacements with
  | nil =>
      simp only [collectRestorations, Except.ok.injEq] at success
      subst replacements
      simp
  | cons name rest ih =>
      cases one : restoreField fields name with
      | error error => simp [collectRestorations, one] at success
      | ok value =>
          cases tail : collectRestorations fields rest with
          | error error => simp [collectRestorations, one, tail] at success
          | ok remaining =>
              simp only [collectRestorations, one, tail, Except.ok.injEq] at success
              subst replacements
              intro selected result member
              simp only [List.mem_cons] at member
              rcases member with equal | member
              · cases equal
                exact one
              · exact ih remaining tail selected result member

end Casper.Blocks.Ip
