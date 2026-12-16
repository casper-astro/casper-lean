import CasperLean.Blocks.ExceptionConstraint

/-!
Resolved execution of exception_constr_mask.m and its reachable clear_name
helper. Discovery is represented by the ordered list of direct children whose
mask type is exactly Delay Block. Simulink discovery and duplicate-name failures
remain external; the planner explicitly retains writes preceding a bad suffix.
-/

namespace Casper.Blocks.ExceptionConstraint

def asciiNameChar (c : Char) : Bool :=
  decide ((48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨
    (65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨ c.toNat = 95 ∨
    (97 ≤ c.toNat ∧ c.toNat ≤ 122))

def normalizeChar (c : Char) : Char :=
  if asciiNameChar c then c else '_'

/-- A true initial flag removes the leading run as well as adjacent repeats. -/
def collapseUnderscores : Bool → List Char → List Char
  | _, [] => []
  | previous, c :: rest =>
      if c = '_' then
        if previous then collapseUnderscores true rest
        else '_' :: collapseUnderscores true rest
      else c :: collapseUnderscores false rest

def trimTrailingUnderscores : List Char → List Char
  | [] => []
  | c :: rest =>
      let tail := trimTrailingUnderscores rest
      if c = '_' ∧ tail = [] then [] else c :: tail

def clearNameChars (text : List Char) : List Char :=
  trimTrailingUnderscores (collapseUnderscores true (text.map normalizeChar))

/-- The total empty-string extension is never used by the actual mask call,
which appends the nonempty suffix _delay before invoking this helper. -/
def clearName (text : String) : String :=
  String.ofList (clearNameChars text.toList)

def maskTargetName (blockPath : String) : String :=
  clearName (blockPath ++ "_delay")

/-- A declarative normalization relation. Every nonseparator is retained in
order. Initial/repeated separators disappear; an interior separator is emitted
once exactly when the normalized suffix is nonempty; trailing ones disappear.
The previous flag records whether a separator is already present to the left.
This specification does not call collapseUnderscores or trimTrailingUnderscores. -/
inductive NameNormalization : Bool → List Char → List Char → Prop where
  | nil (previous : Bool) : NameNormalization previous [] []
  | skipSeparator {rest output : List Char}
      (tail : NameNormalization true rest output) :
      NameNormalization true ('_' :: rest) output
  | trailingSeparator {rest : List Char}
      (tail : NameNormalization true rest []) :
      NameNormalization false ('_' :: rest) []
  | interiorSeparator {rest : List Char} {c : Char} {output : List Char}
      (tail : NameNormalization true rest (c :: output)) :
      NameNormalization false ('_' :: rest) ('_' :: c :: output)
  | character (previous : Bool) {c : Char} {rest output : List Char}
      (nonseparator : c ≠ '_') (tail : NameNormalization false rest output) :
      NameNormalization previous (c :: rest) (c :: output)

theorem normalize_char_contract (c : Char) :
    (asciiNameChar c = true ∧ normalizeChar c = c) ∨
    (asciiNameChar c = false ∧ normalizeChar c = '_') := by
  cases h : asciiNameChar c <;> simp [normalizeChar, h]

theorem collapse_trim_normalizes (text : List Char) (previous : Bool) :
    NameNormalization previous text
      (trimTrailingUnderscores (collapseUnderscores previous text)) := by
  induction text generalizing previous with
  | nil => exact .nil previous
  | cons c rest ih =>
      by_cases hc : c = '_'
      · subst c
        cases previous with
        | true =>
            simpa [collapseUnderscores] using NameNormalization.skipSeparator (ih true)
        | false =>
            cases ht : trimTrailingUnderscores (collapseUnderscores true rest) with
            | nil =>
                have tail : NameNormalization true rest [] := by simpa [ht] using ih true
                simpa [collapseUnderscores, trimTrailingUnderscores, ht] using
                  NameNormalization.trailingSeparator tail
            | cons first output =>
                have tail : NameNormalization true rest (first :: output) := by
                  simpa [ht] using ih true
                simpa [collapseUnderscores, trimTrailingUnderscores, ht] using
                  NameNormalization.interiorSeparator tail
      · simpa [collapseUnderscores, trimTrailingUnderscores, hc] using
          NameNormalization.character previous hc (ih false)

theorem normalization_preserves_characters {previous : Bool} {text output : List Char}
    (normal : NameNormalization previous text output) :
    output.filter (fun c => c != '_') = text.filter (fun c => c != '_') := by
  induction normal with
  | nil => rfl
  | skipSeparator _ ih => simpa using ih
  | trailingSeparator _ ih => simpa using ih
  | interiorSeparator _ ih => simpa using ih
  | character _ hc _ ih => simp [hc, ih]

theorem clear_name_contract (text : List Char) :
    NameNormalization true (text.map normalizeChar) (clearNameChars text) ∧
    (clearNameChars text).filter (fun c => c != '_') =
      (text.map normalizeChar).filter (fun c => c != '_') := by
  have normal := collapse_trim_normalizes (text.map normalizeChar) true
  exact ⟨normal, normalization_preserves_characters normal⟩

theorem mask_name_normalization (blockPath : String) :
    NameNormalization true ((blockPath ++ "_delay").toList.map normalizeChar)
      (clearNameChars (blockPath ++ "_delay").toList) ∧
    maskTargetName blockPath = String.ofList (clearNameChars (blockPath ++ "_delay").toList) := by
  exact ⟨(clear_name_contract _).1, rfl⟩

theorem appended_delay_is_nonempty (text : List Char) :
    clearNameChars (text ++ ['_', 'd', 'e', 'l', 'a', 'y']) ≠ [] := by
  have retained := (clear_name_contract (text ++ ['_', 'd', 'e', 'l', 'a', 'y'])).2
  have suffix : ((['_', 'd', 'e', 'l', 'a', 'y'] : List Char).map normalizeChar).filter
      (fun c => c != '_') = ['d', 'e', 'l', 'a', 'y'] := by decide
  simp only [List.map_append, List.filter_append] at retained
  rw [suffix] at retained
  intro empty
  have length_eq := congrArg List.length retained
  simp [empty] at length_eq

structure DelayChild where
  path : String
  name : String
  deriving DecidableEq

structure Rename where
  path : String
  oldName : String
  newName : String
  deriving DecidableEq

inductive MaskResult where
  | success (writes : List Rename)
  | error (writes : List Rename) (message : String)
  deriving DecidableEq

def renameFor (blockPath : String) (child : DelayChild) : Rename :=
  ⟨child.path, child.name, maskTargetName blockPath⟩

def prependWrite (write : Rename) : MaskResult → MaskResult
  | .success writes => .success (write :: writes)
  | .error writes message => .error (write :: writes) message

def renameChildren (blockPath : String) : List DelayChild → MaskResult
  | [] => .success []
  | child :: rest =>
      if child.name.endsWith "delay" then
        prependWrite (renameFor blockPath child) (renameChildren blockPath rest)
      else .error [] ("Unknown gateway name: " ++ child.path)

def GoodChildren (children : List DelayChild) : Prop :=
  ∀ child ∈ children, child.name.endsWith "delay" = true

/-- The independent mask contract is either the whole ordered write list, or
the writes preceding the first malformed discovered child. -/
def MaskContract (blockPath : String) (children : List DelayChild)
    (result : MaskResult) : Prop :=
  (GoodChildren children ∧
    result = .success (children.map (renameFor blockPath))) ∨
  ∃ before bad after,
    children = before ++ bad :: after ∧
    GoodChildren before ∧ bad.name.endsWith "delay" = false ∧
    result = .error (before.map (renameFor blockPath))
      ("Unknown gateway name: " ++ bad.path)

theorem clear_name_ascii_examples :
    clearName " __a//b  _C_ " = "a_b_C" ∧
    clearName "a`b" = "a_b" ∧ clearName "a[b]" = "a_b" := by
  decide

theorem canonical_mask_target :
    maskTargetName "xps_library/Utilities/exception_constraint" =
      "xps_library_Utilities_exception_constraint_delay" := by
  decide

theorem empty_mask_traversal (blockPath : String) :
    renameChildren blockPath [] = .success [] := rfl

theorem rename_all_good (blockPath : String) (children : List DelayChild)
    (good : GoodChildren children) :
    renameChildren blockPath children = .success (children.map (renameFor blockPath)) := by
  induction children with
  | nil => rfl
  | cons child rest ih =>
      have hc := good child (by simp)
      have hr : GoodChildren rest := by
        intro item hm
        exact good item (by simp [hm])
      simp [renameChildren, hc, ih hr, prependWrite]

theorem rename_first_error (blockPath : String) (before after : List DelayChild)
    (bad : DelayChild) (good : GoodChildren before)
    (malformed : bad.name.endsWith "delay" = false) :
    renameChildren blockPath (before ++ bad :: after) =
      .error (before.map (renameFor blockPath)) ("Unknown gateway name: " ++ bad.path) := by
  induction before with
  | nil => simp [renameChildren, malformed]
  | cons child rest ih =>
      have hc := good child (by simp)
      have hr : GoodChildren rest := by
        intro item hm
        exact good item (by simp [hm])
      simp [renameChildren, hc, ih hr, prependWrite]

theorem rename_children_contract (blockPath : String) (children : List DelayChild) :
    MaskContract blockPath children (renameChildren blockPath children) := by
  induction children with
  | nil =>
      left
      exact ⟨by intro child h; simp at h, rfl⟩
  | cons child rest ih =>
      cases hc : child.name.endsWith "delay" with
      | false =>
          right
          refine ⟨[], child, rest, rfl, ?_, hc, ?_⟩
          · intro item hm
            simp at hm
          · simp [renameChildren, hc]
      | true =>
          rcases ih with ⟨good, result⟩ | ⟨before, bad, after, parts, good, malformed, result⟩
          · left
            constructor
            · intro item hm
              rcases List.mem_cons.mp hm with h | h
              · subst item
                exact hc
              · exact good item h
            · simp [renameChildren, hc, result, prependWrite]
          · right
            refine ⟨child :: before, bad, after, ?_, ?_, malformed, ?_⟩
            · simp [parts]
            · intro item hm
              rcases List.mem_cons.mp hm with h | h
              · subst item
                exact hc
              · exact good item h
            · simp [renameChildren, hc, result, prependWrite]

theorem canonical_rename (blockPath oldPath : String) :
    renameChildren blockPath [⟨oldPath, "xps_library_Utilities_exception_constraint_delay"⟩] =
      .success [⟨oldPath, "xps_library_Utilities_exception_constraint_delay",
        maskTargetName blockPath⟩] := by
  have suffix : ("xps_library_Utilities_exception_constraint_delay" : String).endsWith
      "delay" = true := by
    rw [String.endsWith_eq_endsWith_toSlice, String.Slice.endsWith_string_iff]
    decide
  simp [renameChildren, suffix, prependWrite, renameFor]

theorem malformed_child_witness (blockPath : String) :
    renameChildren blockPath [⟨"p/first", "first_delay"⟩, ⟨"p/bad", "register"⟩,
      ⟨"p/later", "later_delay"⟩] =
    .error [⟨"p/first", "first_delay", maskTargetName blockPath⟩]
      "Unknown gateway name: p/bad" := by
  have good : ("first_delay" : String).endsWith "delay" = true := by
    rw [String.endsWith_eq_endsWith_toSlice, String.Slice.endsWith_string_iff]
    decide
  have bad : ("register" : String).endsWith "delay" = false := by
    rw [String.endsWith_eq_endsWith_toSlice, String.Slice.endsWith_string_eq_false_iff]
    decide
  simp [renameChildren, good, bad, prependWrite, renameFor]

end Casper.Blocks.ExceptionConstraint

namespace Casper.Blocks.ExceptionConstraint

/-!
The repaired resolver interprets names and query observations, rather than an
uninterpreted matching flag. Observations record the actual cell NAME, every
OUT pin NAME, and the aggregate connected-net NAME collection returned by the
vendor queries. They do not assume that arbitrary cells with these names have
the hardware semantics of the catalog Delay.

Tcl integer sorting is modeled at its signed 64-bit conversion boundary:
digit strings with a leading zero are octal, values through 2^64-1 convert to
signed words, and larger or malformed values fail. The resolver checks every
bus before its caller may apply the prepared commands.
-/

inductive WidthValue where
  | integer (value : Int)
  | other
  deriving DecidableEq

structure GenerationContext where
  delayWidth : WidthValue
  userModules : Option (List String)
  deriving DecidableEq

def exactPositiveWidth : WidthValue → Option Nat
  | .integer value => if 0 < value then some value.toNat else none
  | .other => none

def userModuleChoices (fullpath : String) (modules : List String) : List String :=
  [modelName fullpath, modelName fullpath ++ "_ip"].filter
    (fun candidate => decide (candidate ∈ modules))

def selectUserModule (fullpath : String) : Option (List String) → Option String
  | none => some (modelName fullpath ++ "_ip")
  | some modules =>
      match userModuleChoices fullpath modules with
      | [selected] => some selected
      | _ => none

/-- This sanitizer preserves underscore runs and does not trim either edge. -/
def hierarchyChars : Bool → List Char → List Char
  | _, [] => []
  | previousInvalid, c :: rest =>
      if asciiNameChar c then c :: hierarchyChars false rest
      else if previousInvalid then hierarchyChars true rest
      else '_' :: hierarchyChars true rest

def hierarchyName (name : String) : String :=
  String.ofList (hierarchyChars false name.toList)

def generatedHierarchy (fullpath : String) : List String :=
  ((modelName fullpath ++ "_struct") :: (fullpath.splitOn "/").drop 1).map hierarchyName

structure PreparedException where
  originalPath : String
  userModule : String
  delayName : String
  width : Nat
  hierarchy : List String
  ipWrapper : Bool
  commands : List String
  unmanaged : Bool
  resolverVersion : Nat
  deriving DecidableEq

def prepareException (cfg : Config) (ctx : GenerationContext) :
    Except String (Option PreparedException) :=
  match genConstraints cfg with
  | .error message => .error message
  | .ok [] => .ok none
  | .ok (command :: commands) =>
      match exactPositiveWidth ctx.delayWidth with
      | none => .error "invalid Delay output width"
      | some width =>
          match selectUserModule cfg.fullpath ctx.userModules with
          | none => .error "expected one user module"
          | some selected => .ok (some {
              originalPath := cfg.fullpath
              userModule := selected
              delayName := maskTargetName cfg.fullpath
              width := width
              hierarchy := generatedHierarchy cfg.fullpath
              ipWrapper := selected == modelName cfg.fullpath ++ "_ip"
              commands := command :: commands
              unmanaged := true
              resolverVersion := 2 })

def PreparedContract (cfg : Config) (ctx : GenerationContext)
    (prepared : PreparedException) : Prop :=
  prepared.originalPath = cfg.fullpath ∧
  prepared.delayName = maskTargetName cfg.fullpath ∧
  exactPositiveWidth ctx.delayWidth = some prepared.width ∧
  0 < prepared.width ∧
  selectUserModule cfg.fullpath ctx.userModules = some prepared.userModule ∧
  prepared.hierarchy = generatedHierarchy cfg.fullpath ∧
  prepared.ipWrapper = (prepared.userModule == modelName cfg.fullpath ++ "_ip") ∧
  genConstraints cfg = .ok prepared.commands ∧
  prepared.commands ≠ [] ∧ prepared.unmanaged = true ∧ prepared.resolverVersion = 2

theorem exact_positive_width (value : WidthValue) (width : Nat)
    (h : exactPositiveWidth value = some width) : 0 < width := by
  cases value with
  | other => simp [exactPositiveWidth] at h
  | integer value =>
      simp only [exactPositiveWidth] at h
      split at h
      · cases h
        omega
      · contradiction

theorem prepare_exception_contract (cfg : Config) (ctx : GenerationContext)
    (prepared : PreparedException)
    (h : prepareException cfg ctx = .ok (some prepared)) :
    PreparedContract cfg ctx prepared := by
  unfold prepareException at h
  cases hc : genConstraints cfg with
  | error message => simp [hc] at h
  | ok commands =>
      cases commands with
      | nil => simp [hc] at h
      | cons command commands =>
          cases hw : exactPositiveWidth ctx.delayWidth with
          | none => simp [hc, hw] at h
          | some width =>
              cases hm : selectUserModule cfg.fullpath ctx.userModules with
              | none => simp [hc, hw, hm] at h
              | some selected =>
                  simp [hc, hw, hm] at h
                  subst prepared
                  exact ⟨rfl, rfl, hw, exact_positive_width _ _ hw, hm, rfl,
                    rfl, hc, by simp, rfl, rfl⟩

theorem prepare_inactive (cfg : Config) (ctx : GenerationContext)
    (h : genConstraints cfg = .ok []) : prepareException cfg ctx = .ok none := by
  simp [prepareException, h]

/-- Enumerates precisely the independently optional generated components. -/
def optionalHierarchy : List String → List (List String)
  | [] => [[]]
  | component :: rest =>
      optionalHierarchy rest ++ (optionalHierarchy rest).map (component :: ·)

def hierarchyPrefix : List String → String
  | [] => ""
  | component :: rest => component ++ "/" ++ hierarchyPrefix rest

def wrapperPrefixes (prepared : PreparedException) : List String :=
  if prepared.ipWrapper then ["", "inst/", "U0/"] else [""]

def relativeCellNames (prepared : PreparedException) : List String :=
  (wrapperPrefixes prepared).flatMap fun wrapper =>
    (optionalHierarchy prepared.hierarchy).map fun components =>
      wrapper ++ hierarchyPrefix components ++ prepared.delayName

def trimScope (currentInstance : String) : String :=
  String.ofList
    (((currentInstance.toList.dropWhile (· == '/')).reverse.dropWhile (· == '/')).reverse)

def exceptionRoot (prepared : PreparedException) (currentInstance : String) : String :=
  let scope := trimScope currentInstance
  (if scope = "" then "" else scope ++ "/") ++ prepared.userModule ++ "_inst"

def stripLiteralPrefix : List Char → List Char → Option (List Char)
  | [], input => some input
  | _ :: _, [] => none
  | expected :: expectedPrefix, actual :: input =>
      if expected = actual then stripLiteralPrefix expectedPrefix input else none

theorem strip_literal_prefix_exact (expectedPrefix input suffix : List Char)
    (h : stripLiteralPrefix expectedPrefix input = some suffix) :
    input = expectedPrefix ++ suffix := by
  induction expectedPrefix generalizing input with
  | nil => simpa [stripLiteralPrefix] using h
  | cons expected expectedPrefix ih =>
      cases input with
      | nil => simp [stripLiteralPrefix] at h
      | cons actual input =>
          by_cases he : expected = actual
          · subst actual
            simp only [stripLiteralPrefix] at h
            simp [ih input h]
          · simp [stripLiteralPrefix, he] at h

def asciiDigit (c : Char) : Bool := decide (48 ≤ c.toNat ∧ c.toNat ≤ 57)

/-- A final nonempty decimal-digit bracket suffix is lexical; conversion is later. -/
def splitEndpointIndex (name : String) : String × Option (List Char) :=
  match name.toList.reverse with
  | ']' :: rest =>
      let digits := rest.takeWhile asciiDigit
      if digits = [] then (name, none)
      else
        match rest.dropWhile asciiDigit with
        | '[' :: stem => (String.ofList stem.reverse, some digits.reverse)
        | _ => (name, none)
  | _ => (name, none)

inductive EndpointKind where
  | cell
  | net
  deriving DecidableEq

def allowedRelativeName (prepared : PreparedException) (kind : EndpointKind)
    (name : String) : Bool :=
  match kind with
  | .cell => (relativeCellNames prepared).any (fun expected => name.toLower == expected.toLower)
  | .net =>
      let stem := (splitEndpointIndex name).1
      (relativeCellNames prepared).any fun expected =>
        stem.toLower == (expected ++ "_q").toLower ||
        stem.toLower == (expected ++ "_q_net").toLower

def matchesEndpoint (prepared : PreparedException) (currentInstance : String)
    (kind : EndpointKind) (name : String) : Bool :=
  match stripLiteralPrefix (exceptionRoot prepared currentInstance ++ "/").toList name.toList with
  | none => false
  | some relative => allowedRelativeName prepared kind (String.ofList relative)

/-- This equality preserves every character, including root capitalization. -/
def ScopedEndpoint (root name : String) : Prop :=
  ∃ suffix : List Char, name.toList = (root ++ "/").toList ++ suffix

def RelativeNameContract (prepared : PreparedException) (kind : EndpointKind)
    (name : String) : Prop :=
  match kind with
  | .cell => ∃ expected ∈ relativeCellNames prepared, name.toLower = expected.toLower
  | .net => ∃ expected ∈ relativeCellNames prepared,
      (splitEndpointIndex name).1.toLower = (expected ++ "_q").toLower ∨
      (splitEndpointIndex name).1.toLower = (expected ++ "_q_net").toLower

theorem allowed_relative_name_contract (prepared : PreparedException) (kind : EndpointKind)
    (name : String) : allowedRelativeName prepared kind name = true ↔
      RelativeNameContract prepared kind name := by
  cases kind <;> simp [allowedRelativeName, RelativeNameContract, List.any_eq_true]

theorem scoped_endpoint_exact (prepared : PreparedException) (currentInstance : String)
    (kind : EndpointKind) (name : String)
    (h : matchesEndpoint prepared currentInstance kind name = true) :
    ScopedEndpoint (exceptionRoot prepared currentInstance) name ∧
      ∃ relative : List Char,
        name.toList = (exceptionRoot prepared currentInstance ++ "/").toList ++ relative ∧
        RelativeNameContract prepared kind (String.ofList relative) := by
  unfold matchesEndpoint at h
  cases hs : stripLiteralPrefix
      (exceptionRoot prepared currentInstance ++ "/").toList name.toList with
  | none => rw [hs] at h; contradiction
  | some relative =>
      rw [hs] at h
      have exactScope := strip_literal_prefix_exact _ _ _ hs
      exact ⟨⟨relative, exactScope⟩, relative, exactScope,
        (allowed_relative_name_contract prepared kind _).mp h⟩

def parseBaseDigits (base : Nat) : Nat → List Char → Option Nat
  | value, [] => some value
  | value, c :: rest =>
      if asciiDigit c && c.toNat - 48 < base then
        parseBaseDigits base (base * value + (c.toNat - 48)) rest
      else none

/-- Tcl's integer-sort conversion, including octal and signed-word boundaries. -/
def tclIntegerIndex (digits : List Char) : Option Int :=
  if digits = [] then none
  else
    let base := if digits.head? = some '0' then 8 else 10
    match parseBaseDigits base 0 digits with
    | none => none
    | some value =>
        if value < 18446744073709551616 then
          if value < 9223372036854775808 then some (Int.ofNat value)
          else some (Int.ofNat value - 18446744073709551616)
        else none

structure IndexedEndpoint where
  stem : String
  bit : Int
  deriving DecidableEq, BEq

def collectBusIndices : List String → Option (List IndexedEndpoint)
  | [] => some []
  | name :: rest =>
      match collectBusIndices rest with
      | none => none
      | some entries =>
          let parsed := splitEndpointIndex name
          match parsed.2 with
          | none => some entries
          | some token =>
              match tclIntegerIndex token with
              | none => none
              | some value => some (⟨parsed.1, value⟩ :: entries)

def sortedUniqueBits (entries : List IndexedEndpoint) : List Int :=
  ((entries.map (·.bit)).mergeSort).eraseDups

def distinctStems (entries : List IndexedEndpoint) : List String :=
  (entries.map (·.stem)).eraseDups

def busCheck (width count : Nat) (entries : List IndexedEndpoint) : Bool :=
  (count == width) &&
  (if 1 < width then entries.length == width else true) &&
  (if entries = [] then true else
    (distinctStems entries).length == 1 &&
    (sortedUniqueBits entries).length == count &&
    (sortedUniqueBits entries).head? == some 0 &&
    (sortedUniqueBits entries).getLast? == some (Int.ofNat width - 1))

/-- Independent declarative requirements of a complete, single-stem bus. -/
def CompleteBusShape (width count : Nat) (entries : List IndexedEndpoint) : Prop :=
  count = width ∧
  (1 < width → entries.length = width) ∧
  (entries ≠ [] →
    (distinctStems entries).length = 1 ∧
    (sortedUniqueBits entries).length = count ∧
    (sortedUniqueBits entries).head? = some 0 ∧
    (sortedUniqueBits entries).getLast? = some (Int.ofNat width - 1))

def CompleteBus (width : Nat) (bus : List String) : Prop :=
  ∃ entries, collectBusIndices bus = some entries ∧ CompleteBusShape width bus.length entries

theorem bus_check_iff_complete_shape (width count : Nat) (entries : List IndexedEndpoint) :
    busCheck width count entries = true ↔ CompleteBusShape width count entries := by
  by_cases hw : 1 < width <;> by_cases he : entries = [] <;>
    simp [busCheck, CompleteBusShape, hw, he, Bool.and_eq_true, and_assoc]

inductive ResolverError where
  | ambiguousCells
  | pinNetDisagreement
  | missingOutput
  | invalidInteger
  | incompleteBus
  deriving DecidableEq

def validateBus (width : Nat) (bus : List String) : Except ResolverError Unit :=
  match collectBusIndices bus with
  | none => .error .invalidInteger
  | some entries =>
      if busCheck width bus.length entries then .ok () else .error .incompleteBus

def BusFailure (width : Nat) (bus : List String) (error : ResolverError) : Prop :=
  match error with
  | .invalidInteger => collectBusIndices bus = none
  | .incompleteBus => ∃ entries,
      collectBusIndices bus = some entries ∧ ¬ CompleteBusShape width bus.length entries
  | _ => False

theorem validate_bus_success_iff (width : Nat) (bus : List String) :
    validateBus width bus = .ok () ↔ CompleteBus width bus := by
  cases hp : collectBusIndices bus with
  | none => simp [validateBus, CompleteBus, hp]
  | some entries =>
      simp [validateBus, CompleteBus, hp, bus_check_iff_complete_shape]

theorem validate_bus_error_iff (width : Nat) (bus : List String) (error : ResolverError) :
    validateBus width bus = .error error ↔ BusFailure width bus error := by
  cases hp : collectBusIndices bus with
  | none => cases error <;> simp [validateBus, BusFailure, hp]
  | some entries =>
      cases error <;> by_cases hb : busCheck width bus.length entries = true <;>
        simp [validateBus, BusFailure, hp, ← bus_check_iff_complete_shape, hb]

def validateBuses (width : Nat) : List (List String) → Except ResolverError Unit
  | [] => .ok ()
  | bus :: rest =>
      match validateBus width bus with
      | .error error => .error error
      | .ok _ => validateBuses width rest

def FirstBusFailure (width : Nat) : List (List String) → ResolverError → Prop
  | [], _ => False
  | bus :: rest, error =>
      BusFailure width bus error ∨ (CompleteBus width bus ∧ FirstBusFailure width rest error)

theorem validate_buses_success_iff (width : Nat) (buses : List (List String)) :
    validateBuses width buses = .ok () ↔ ∀ bus ∈ buses, CompleteBus width bus := by
  induction buses with
  | nil => simp [validateBuses]
  | cons bus rest ih =>
      cases hv : validateBus width bus with
      | error error =>
          have bad : ¬ CompleteBus width bus := by
            intro good
            have := (validate_bus_success_iff width bus).mpr good
            simp [hv] at this
          simp [validateBuses, hv, bad]
      | ok value =>
          cases value
          have good := (validate_bus_success_iff width bus).mp hv
          simp [validateBuses, hv, good, ih]

theorem validate_buses_error_iff (width : Nat) (buses : List (List String))
    (error : ResolverError) :
    validateBuses width buses = .error error ↔ FirstBusFailure width buses error := by
  induction buses with
  | nil => simp [validateBuses, FirstBusFailure]
  | cons bus rest ih =>
      cases hv : validateBus width bus with
      | error actual =>
          have bad : ¬ CompleteBus width bus := by
            intro good
            have := (validate_bus_success_iff width bus).mpr good
            simp [hv] at this
          simp [validateBuses, hv, FirstBusFailure, bad,
            ← validate_bus_error_iff width bus error]
      | ok value =>
          cases value
          have good := (validate_bus_success_iff width bus).mp hv
          have bad : ¬ BusFailure width bus error := by
            rw [← validate_bus_error_iff]
            simp [hv]
          simp [validateBuses, hv, FirstBusFailure, good, bad, ih]

structure CellObservation where
  name : String
  outputPins : List String
  connectedNets : List String
  deriving DecidableEq

structure ResolverObservation where
  cells : List CellObservation
  nets : List String
  deriving DecidableEq

def matchingCells (prepared : PreparedException) (currentInstance : String)
    (observation : ResolverObservation) : List CellObservation :=
  observation.cells.filter (fun cell => matchesEndpoint prepared currentInstance .cell cell.name)

def matchingNets (prepared : PreparedException) (currentInstance : String)
    (observation : ResolverObservation) : List String :=
  observation.nets.filter (matchesEndpoint prepared currentInstance .net)

def PinAgreement (cell : CellObservation) (nets : List String) : Prop :=
  cell.outputPins.length = nets.length ∧ cell.connectedNets.Perm nets

def SelectionAgreement (cells : List CellObservation) (nets : List String) : Prop :=
  match cells with
  | [cell] => nets = [] ∨ PinAgreement cell nets
  | _ => True

def selectionAgreementDecidable (cells : List CellObservation) (nets : List String) :
    Decidable (SelectionAgreement cells nets) := by
  unfold SelectionAgreement
  split <;> (try dsimp [PinAgreement]) <;> infer_instance

def selectedThrough (cells : List CellObservation) (nets : List String) : List String :=
  match cells with
  | [cell] => cell.outputPins
  | _ => nets

def selectedBuses (cells : List CellObservation) (nets : List String) : List (List String) :=
  (if nets = [] then [] else [nets]) ++
    match cells with
    | [cell] => [cell.outputPins]
    | _ => []

structure ResolverPlan where
  through : List String
  buses : List (List String)
  deriving DecidableEq

def resolveException (prepared : PreparedException) (currentInstance : String)
    (observation : ResolverObservation) : Except ResolverError ResolverPlan :=
  let cells := matchingCells prepared currentInstance observation
  let nets := matchingNets prepared currentInstance observation
  letI := selectionAgreementDecidable cells nets
  if 1 < cells.length then .error .ambiguousCells
  else if ¬ SelectionAgreement cells nets then .error .pinNetDisagreement
  else
    let through := selectedThrough cells nets
    let buses := selectedBuses cells nets
    if through = [] then .error .missingOutput
    else
      match validateBuses prepared.width buses with
      | .error error => .error error
      | .ok _ => .ok ⟨through, buses⟩

def ResolverSuccess (prepared : PreparedException) (cells : List CellObservation)
    (nets : List String) (plan : ResolverPlan) : Prop :=
  cells.length ≤ 1 ∧ SelectionAgreement cells nets ∧
  plan.through = selectedThrough cells nets ∧ plan.buses = selectedBuses cells nets ∧
  plan.through ≠ [] ∧ ∀ bus ∈ plan.buses, CompleteBus prepared.width bus

def ResolverContract (prepared : PreparedException) (currentInstance : String)
    (observation : ResolverObservation) (result : Except ResolverError ResolverPlan) : Prop :=
  let cells := matchingCells prepared currentInstance observation
  let nets := matchingNets prepared currentInstance observation
  match result with
  | .ok plan => ResolverSuccess prepared cells nets plan
  | .error .ambiguousCells => 1 < cells.length
  | .error .pinNetDisagreement => cells.length ≤ 1 ∧ ¬ SelectionAgreement cells nets
  | .error .missingOutput => cells.length ≤ 1 ∧ SelectionAgreement cells nets ∧
      selectedThrough cells nets = []
  | .error error => cells.length ≤ 1 ∧ SelectionAgreement cells nets ∧
      selectedThrough cells nets ≠ [] ∧ FirstBusFailure prepared.width (selectedBuses cells nets) error

theorem first_bus_failure_kind (width : Nat) (buses : List (List String))
    (error : ResolverError) (h : FirstBusFailure width buses error) :
    error = .invalidInteger ∨ error = .incompleteBus := by
  induction buses with
  | nil => simp [FirstBusFailure] at h
  | cons bus rest ih =>
      rcases h with first | next
      · cases error <;> simp_all [BusFailure]
      · exact ih next.2

theorem resolver_refines (prepared : PreparedException) (currentInstance : String)
    (observation : ResolverObservation) :
    ResolverContract prepared currentInstance observation
      (resolveException prepared currentInstance observation) := by
  letI := selectionAgreementDecidable (matchingCells prepared currentInstance observation)
    (matchingNets prepared currentInstance observation)
  by_cases hcells : 1 < (matchingCells prepared currentInstance observation).length
  · simp [resolveException, hcells, ResolverContract]
  ·
    have bounded : (matchingCells prepared currentInstance observation).length ≤ 1 := by omega
    by_cases agreement : SelectionAgreement (matchingCells prepared currentInstance observation)
        (matchingNets prepared currentInstance observation)
    · by_cases empty : selectedThrough (matchingCells prepared currentInstance observation)
          (matchingNets prepared currentInstance observation) = []
      · simp [resolveException, hcells, agreement, empty, ResolverContract, bounded]
      ·
        cases hv : validateBuses prepared.width
            (selectedBuses (matchingCells prepared currentInstance observation)
              (matchingNets prepared currentInstance observation)) with
        | ok value =>
            cases value
            have good := (validate_buses_success_iff _ _).mp hv
            simp [resolveException, hcells, agreement, empty, hv, ResolverContract,
              ResolverSuccess, bounded]
            exact good
        | error error =>
            have failure := (validate_buses_error_iff _ _ error).mp hv
            rcases first_bus_failure_kind _ _ _ failure with he | he <;> subst error <;>
              simp [resolveException, hcells, agreement, empty, hv, ResolverContract,
                bounded, failure]
    · simp [resolveException, hcells, agreement, ResolverContract, bounded]

theorem resolver_rejects_ambiguous (prepared : PreparedException) (currentInstance : String)
    (observation : ResolverObservation)
    (h : 1 < (matchingCells prepared currentInstance observation).length) :
    resolveException prepared currentInstance observation = .error .ambiguousCells := by
  simp [resolveException, h]

theorem resolver_success_contract (prepared : PreparedException) (currentInstance : String)
    (observation : ResolverObservation) (plan : ResolverPlan)
    (h : resolveException prepared currentInstance observation = .ok plan) :
    ResolverSuccess prepared (matchingCells prepared currentInstance observation)
      (matchingNets prepared currentInstance observation) plan := by
  have contract := resolver_refines prepared currentInstance observation
  rw [h] at contract
  exact contract

theorem resolver_success_complete_bus (prepared : PreparedException) (currentInstance : String)
    (observation : ResolverObservation) (plan : ResolverPlan)
    (h : resolveException prepared currentInstance observation = .ok plan) :
    plan.through ≠ [] ∧ ∀ bus ∈ plan.buses, CompleteBus prepared.width bus := by
  exact (resolver_success_contract prepared currentInstance observation plan h).2.2.2.2

theorem resolver_selected_cell_pins (prepared : PreparedException) (currentInstance : String)
    (observation : ResolverObservation) (plan : ResolverPlan) (cell : CellObservation)
    (hs : matchingCells prepared currentInstance observation = [cell])
    (h : resolveException prepared currentInstance observation = .ok plan) :
    plan.through = cell.outputPins := by
  have success := resolver_success_contract prepared currentInstance observation plan h
  simpa [hs, selectedThrough] using success.2.2.1

theorem resolver_selected_named_nets (prepared : PreparedException) (currentInstance : String)
    (observation : ResolverObservation) (plan : ResolverPlan)
    (hs : matchingCells prepared currentInstance observation = [])
    (h : resolveException prepared currentInstance observation = .ok plan) :
    plan.through = matchingNets prepared currentInstance observation := by
  have success := resolver_success_contract prepared currentInstance observation plan h
  simpa [hs, selectedThrough] using success.2.2.1

theorem resolver_matching_net_scope (prepared : PreparedException) (currentInstance : String)
    (observation : ResolverObservation) (name : String)
    (h : name ∈ matchingNets prepared currentInstance observation) :
    ScopedEndpoint (exceptionRoot prepared currentInstance) name := by
  have matched := (List.mem_filter.mp h).2
  exact (scoped_endpoint_exact prepared currentInstance .net name matched).1

theorem resolver_matching_cell_scope (prepared : PreparedException) (currentInstance : String)
    (observation : ResolverObservation) (cell : CellObservation)
    (h : cell ∈ matchingCells prepared currentInstance observation) :
    ScopedEndpoint (exceptionRoot prepared currentInstance) cell.name := by
  have matched := (List.mem_filter.mp h).2
  exact (scoped_endpoint_exact prepared currentInstance .cell cell.name matched).1

/-- Failed resolution exposes no commands to the application stage. -/
def validatedCommands (prepared : PreparedException) (currentInstance : String)
    (observation : ResolverObservation) : Except ResolverError (List String) :=
  match resolveException prepared currentInstance observation with
  | .error error => .error error
  | .ok _ => .ok prepared.commands

theorem no_commands_before_validation (prepared : PreparedException) (currentInstance : String)
    (observation : ResolverObservation) (commands : List String)
    (h : validatedCommands prepared currentInstance observation = .ok commands) :
    commands = prepared.commands ∧ ∃ plan,
      resolveException prepared currentInstance observation = .ok plan ∧
      ResolverSuccess prepared (matchingCells prepared currentInstance observation)
        (matchingNets prepared currentInstance observation) plan := by
  cases hr : resolveException prepared currentInstance observation with
  | error error => simp [validatedCommands, hr] at h
  | ok plan =>
      simp [validatedCommands, hr] at h
      exact ⟨h.symm, plan, rfl,
        resolver_success_contract prepared currentInstance observation plan hr⟩

theorem selected_through_is_validated (cells : List CellObservation) (nets : List String)
    (h : selectedThrough cells nets ≠ []) :
    selectedThrough cells nets ∈ selectedBuses cells nets := by
  cases cells with
  | nil =>
      simp only [selectedThrough] at h
      simp [selectedThrough, selectedBuses, h]
  | cons cell rest =>
      cases rest with
      | nil => simp [selectedThrough, selectedBuses]
      | cons next rest =>
          simp only [selectedThrough] at h
          simp [selectedThrough, selectedBuses, h]

theorem resolver_through_complete (prepared : PreparedException) (currentInstance : String)
    (observation : ResolverObservation) (plan : ResolverPlan)
    (h : resolveException prepared currentInstance observation = .ok plan) :
    CompleteBus prepared.width plan.through := by
  have success := resolver_success_contract prepared currentInstance observation plan h
  have nonempty : selectedThrough (matchingCells prepared currentInstance observation)
      (matchingNets prepared currentInstance observation) ≠ [] := by
    rw [← success.2.2.1]
    exact success.2.2.2.2.1
  have member := selected_through_is_validated _ _ nonempty
  rw [← success.2.2.1, ← success.2.2.2.1] at member
  exact success.2.2.2.2.2 plan.through member

theorem endpoint_rejects_outside_scope (prepared : PreparedException) (currentInstance : String)
    (kind : EndpointKind) (name : String)
    (h : ¬ ScopedEndpoint (exceptionRoot prepared currentInstance) name) :
    matchesEndpoint prepared currentInstance kind name = false := by
  cases hm : matchesEndpoint prepared currentInstance kind name with
  | false => rfl
  | true => exact False.elim (h (scoped_endpoint_exact _ _ _ _ hm).1)

theorem endpoint_rejects_outside_grammar (prepared : PreparedException) (currentInstance : String)
    (kind : EndpointKind) (name : String)
    (h : ∀ relative : List Char,
      name.toList = (exceptionRoot prepared currentInstance ++ "/").toList ++ relative →
      ¬ RelativeNameContract prepared kind (String.ofList relative)) :
    matchesEndpoint prepared currentInstance kind name = false := by
  cases hm : matchesEndpoint prepared currentInstance kind name with
  | false => rfl
  | true =>
      rcases (scoped_endpoint_exact _ _ _ _ hm).2 with ⟨relative, scope, grammar⟩
      exact False.elim (h relative scope grammar)

theorem scalar_bus_witness : validateBus 1 ["q"] = .ok () := by rfl

theorem complete_indexed_bus_witness :
    validateBus 3 ["q[2]", "q[0]", "q[1]"] = .ok () := by cbv

theorem incomplete_bus_rejected_witness :
    validateBus 3 ["q[0]", "q[1]"] = .error .incompleteBus := by rfl

theorem mixed_stems_rejected_witness :
    validateBus 2 ["q[0]", "Q[1]"] = .error .incompleteBus := by rfl

theorem tcl_octal_index_witness : tclIntegerIndex "010".toList = some 8 := by rfl

theorem tcl_invalid_octal_witness : tclIntegerIndex "08".toList = none := by rfl

theorem tcl_signed_index_witness :
    tclIntegerIndex "18446744073709551615".toList = some (-1) := by rfl

theorem tcl_overflow_index_witness :
    tclIntegerIndex "18446744073709551616".toList = none := by rfl

theorem duplicate_index_rejected_witness :
    validateBus 2 ["q[00]", "q[0]"] = .error .incompleteBus := by cbv

end Casper.Blocks.ExceptionConstraint
