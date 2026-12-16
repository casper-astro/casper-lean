import CasperLean.Blocks.RcsTypes

/-!
Repaired RCS resolution at mlib_devel 399af2dbf3766648359443b6389f79f72bb1368b.
MATLAB bdroot/FileName, fileparts/fullfile, UTC posixtime rounding, Java double
mtime conversion, strtrim and decimal regexp-token conversion are explicit
resolved primitive observations. Requests preserve their source arguments.
The model computes shell quoting, Git hash guards, SVN status columns, command
order, fallbacks and register writes. It does not establish checkout truth.
-/
namespace Casper.Rcs

def modeText : Mode → String
  | .timestamp => "timestamp"
  | .git => "git"
  | .svn => "svn"

def parseMode (text : String) : Option Mode :=
  if text = "timestamp" then some .timestamp
  else if text = "git" then some .git
  else if text = "svn" then some .svn else none

inductive RuntimeOS where
  | unix
  | windows
  | unknown
  deriving DecidableEq

def detectOS (isPC isUnix : Bool) : RuntimeOS :=
  if isPC then .windows else if isUnix then .unix else .unknown

structure RevisionReport where
  status : Int
  revision : Int
  dirty : Int
  deriving DecidableEq

inductive ProbeOutcome where
  | returned (report : RevisionReport)
  | raises
  deriving DecidableEq

def failedRevision : RevisionReport := ⟨1, 0, 1⟩

def dirtyBit (dirty : Bool) : Int := if dirty then 1 else 0

structure PathParts where
  directory : String := ""
  stem : String := ""
  extension : String := ""
  deriving DecidableEq

inductive SystemResult where
  | returned (status : Int) (output : String)
  | raises
  deriving DecidableEq

/-- Trimmed Git text and SVN decimal tokens are observations of the named MATLAB
library calls, not asserted facts about the repository. Status matching below is concrete. -/
structure RevisionObservation where
  gitLog : SystemResult := .returned 1 ""
  gitTrimmedLog : String := ""
  gitStatus : SystemResult := .returned 1 ""
  svnInfo : SystemResult := .returned 1 ""
  svnRevisionToken : Option Nat := none
  svnStatus : SystemResult := .returned 1 ""
  windowsSvn : SystemResult := .returned 1 ""
  windowsUpdatedToken : Option Nat := none
  windowsCommittedToken : Option Nat := none
  deriving DecidableEq

structure RevisionExecution where
  outcome : ProbeOutcome
  commands : List String
  deriving DecidableEq


/-- The five-character close/single-quote/reopen sequence used by shell_quote. -/
def shellQuoteEscape : List Char :=
  [Char.ofNat 39, Char.ofNat 34, Char.ofNat 39, Char.ofNat 34, Char.ofNat 39]

def shellEscape : List Char → List Char
  | [] => []
  | c :: rest => if c = Char.ofNat 39 then shellQuoteEscape ++ shellEscape rest
      else c :: shellEscape rest

/-- Decoder for the bodies emitted by shell_quote; no arbitrary shell evaluation. -/
def shellLiteralBody : List Char → List Char
  | a :: b :: c :: d :: e :: rest =>
      if a = Char.ofNat 39 ∧ b = Char.ofNat 34 ∧ c = Char.ofNat 39 ∧
          d = Char.ofNat 34 ∧ e = Char.ofNat 39 then
        Char.ofNat 39 :: shellLiteralBody rest
      else a :: shellLiteralBody (b :: c :: d :: e :: rest)
  | c :: rest => c :: shellLiteralBody rest
  | [] => []

def shellQuotedChars (value : List Char) : List Char :=
  Char.ofNat 39 :: shellEscape value ++ [Char.ofNat 39]

def shellQuote (value : String) : String := String.ofList (shellQuotedChars value.toList)

/-- A POSIX single-quoted body, with every embedded apostrophe closed, quoted
inside double quotes and reopened. No expansion or word delimiter is exposed. -/
inductive ShellBodyContract : List Char → List Char → Prop where
  | nil : ShellBodyContract [] []
  | apostrophe {source body} : ShellBodyContract source body →
      ShellBodyContract (Char.ofNat 39 :: source) (shellQuoteEscape ++ body)
  | ordinary {c source body} : c ≠ Char.ofNat 39 → ShellBodyContract source body →
      ShellBodyContract (c :: source) (c :: body)

def ShellWordContract (value word : List Char) : Prop :=
  ∃ body, ShellBodyContract value body ∧
    word = Char.ofNat 39 :: body ++ [Char.ofNat 39]

theorem shell_body_contract (value : List Char) : ShellBodyContract value (shellEscape value) := by
  induction value with
  | nil => exact .nil
  | cons c rest ih =>
      by_cases quote : c = Char.ofNat 39
      · subst c
        simpa [shellEscape] using ShellBodyContract.apostrophe ih
      · simpa [shellEscape, quote] using ShellBodyContract.ordinary quote ih

theorem shell_literal_ordinary (c : Char) (rest : List Char) (plain : c ≠ Char.ofNat 39) :
    shellLiteralBody (c :: rest) = c :: shellLiteralBody rest := by
  cases rest with
  | nil => rfl
  | cons a rest =>
      cases rest with
      | nil => rfl
      | cons b rest =>
          cases rest with
          | nil => rfl
          | cons d rest =>
              cases rest with
              | nil => rfl
              | cons e rest => simp [shellLiteralBody, plain]

theorem shell_escape_roundtrip (value : List Char) :
    shellLiteralBody (shellEscape value) = value := by
  induction value with
  | nil => rfl
  | cons c rest ih =>
      by_cases quote : c = Char.ofNat 39
      · subst c
        simp [shellEscape, shellQuoteEscape, shellLiteralBody, ih]
      · simp only [shellEscape, quote, ite_false]
        rw [shell_literal_ordinary c (shellEscape rest) quote, ih]

theorem shell_word_contract (value : String) :
    ShellWordContract value.toList (shellQuote value).toList := by
  exact ⟨shellEscape value.toList, shell_body_contract value.toList, by simp [shellQuote, shellQuotedChars]⟩

theorem shell_quoted_injective (left right : List Char)
    (equal : shellQuotedChars left = shellQuotedChars right) : left = right := by
  have samePrefix := List.append_cancel_right equal
  have body := (List.cons.inj samePrefix).2
  have decoded := congrArg shellLiteralBody body
  simpa only [shell_escape_roundtrip] using decoded

theorem shell_quote_injective (left right : String)
    (equal : shellQuote left = shellQuote right) : left = right := by
  have chars := congrArg String.toList equal
  simp only [shellQuote, String.toList_ofList] at chars
  have values := shell_quoted_injective left.toList right.toList chars
  have strings := congrArg String.ofList values
  simpa using strings



def gitPathspec (file : String) : String :=
  if file = "" then " --" else " -- " ++ shellQuote file

def gitPrefix (directory : String) : String := "git --literal-pathspecs -C " ++ shellQuote directory

def gitLogCommand (directory file : String) : String :=
  gitPrefix directory ++ " log -1 --format=%H" ++ gitPathspec file

def gitDirtyCommand (directory file : String) : String :=
  gitPrefix directory ++ " status --porcelain=v1 --untracked-files=no --ignore-submodules=untracked" ++
    gitPathspec file

def svnTarget (target : String) : String := " -- " ++ shellQuote (target ++ "@") ++ " 2>&1"

def svnInfoCommand (target : String) : String := "LC_ALL=C svn info" ++ svnTarget target

def svnDirtyCommand (target : String) : String := "LC_ALL=C svn status --quiet" ++ svnTarget target

def windowsSvnCommand (target : String) : String :=
  "SubWCRev.exe " ++ String.singleton (Char.ofNat 34) ++ target ++ String.singleton (Char.ofNat 34)

def lowerHex (c : Char) : Bool :=
  decide ((48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 102))

def hexDigit (c : Char) : Nat := if c.toNat ≤ 57 then c.toNat - 48 else c.toNat - 87

def validGitHash (hash : String) : Bool :=
  decide (7 ≤ hash.toList.length) && hash.toList.all lowerHex

def gitHashRevision (hash : String) : Nat :=
  (hash.toList.take 7).foldl (fun n c => n * 16 + hexDigit c) 0

def charPrefix : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: rest, b :: source => a == b && charPrefix rest source

def containsChars (needle : List Char) : List Char → Bool
  | [] => needle.isEmpty
  | c :: rest => charPrefix needle (c :: rest) || containsChars needle rest

def sourceLines : List Char → List (List Char)
  | [] => [[]]
  | c :: rest =>
      if c = '\n' then [] :: sourceLines rest
      else match sourceLines rest with
        | [] => [[c]]
        | line :: lines => (c :: line) :: lines

def svnDirtyLine (line : List Char) : Bool :=
  decide (8 ≤ line.length) &&
  (line[7]? == some ' ' || line[7]? == some '\t') &&
  (("ACDMR!~".toList.any (fun c => line[0]? == some c)) ||
    line[1]? == some 'M' || line[1]? == some 'C' || line[6]? == some 'C')

def svnDirtyOutput (output : String) : Bool := (sourceLines output.toList).any svnDirtyLine

def svnDiagnostic (output : String) : Bool :=
  (sourceLines output.toList).any (charPrefix "svn:".toList)

def executeGit (directory file : String) (obs : RevisionObservation) : RevisionExecution :=
  let first := gitLogCommand directory file
  let second := gitDirtyCommand directory file
  match obs.gitLog with
  | .raises => ⟨.raises, [first]⟩
  | .returned status _ =>
      if status ≠ 0 ∨ validGitHash obs.gitTrimmedLog = false then ⟨.returned failedRevision, [first]⟩
      else match obs.gitStatus with
        | .raises => ⟨.raises, [first, second]⟩
        | .returned status output =>
            if status ≠ 0 then ⟨.returned failedRevision, [first, second]⟩
            else ⟨.returned ⟨0, Int.ofNat (gitHashRevision obs.gitTrimmedLog),
              dirtyBit (output != "")⟩, [first, second]⟩

def executeUnixSvn (target : String) (obs : RevisionObservation) : RevisionExecution :=
  let first := svnInfoCommand target
  let second := svnDirtyCommand target
  match obs.svnInfo with
  | .raises => ⟨.raises, [first]⟩
  | .returned status _ =>
      if status ≠ 0 then ⟨.returned failedRevision, [first]⟩
      else match obs.svnRevisionToken with
        | none => ⟨.returned failedRevision, [first]⟩
        | some revision => match obs.svnStatus with
          | .raises => ⟨.raises, [first, second]⟩
          | .returned status output =>
              if status ≠ 0 ∨ svnDiagnostic output = true then ⟨.returned failedRevision, [first, second]⟩
              else ⟨.returned ⟨0, Int.ofNat revision, dirtyBit (svnDirtyOutput output)⟩, [first, second]⟩

def executeWindowsSvn (target : String) (obs : RevisionObservation) : RevisionExecution :=
  let command := windowsSvnCommand target
  match obs.windowsSvn with
  | .raises => ⟨.raises, [command]⟩
  | .returned status output =>
      let token := obs.windowsUpdatedToken.or obs.windowsCommittedToken
      if status ≠ 0 then ⟨.returned failedRevision, [command]⟩
      else match token with
        | none => ⟨.returned failedRevision, [command]⟩
        | some revision => ⟨.returned ⟨0, Int.ofNat revision,
            dirtyBit (containsChars "Local modifications".toList output.toList)⟩, [command]⟩

def getRevisionInfo (os : RuntimeOS) (source directory file target : String)
    (obs : RevisionObservation) : RevisionExecution :=
  if source = "git" ∧ os = .unix then executeGit directory file obs
  else if source = "svn" ∧ os = .unix then executeUnixSvn target obs
  else if source = "svn" ∧ os = .windows then executeWindowsSvn target obs
  else ⟨.returned failedRevision, []⟩

/-- Integer observations are after round(posixtime(datetime(now,UTC))) and after
floor(double(JavaMillis)/1000), respectively. No exact-Int64 division is assumed. -/
structure RawEnvironment where
  maskMatches : Bool := true
  isPC : Bool := false
  isUnix : Bool := true
  appSource : Option String := none
  libSource : Option String := none
  applicationFileName : String := ""
  workingDirectory : String := ""
  fileparts : String → PathParts := fun path => ⟨"", path, ""⟩
  fullfile : String → String → String := fun directory file => directory ++ file
  statFile : String → Option Int := fun _ => some 0
  mlibDevelPath : String := ""
  mlibRoot : String := ""
  appCurrentTime : Int := 0
  libCurrentTime : Int := 0
  appProbe : RevisionObservation := {}
  libProbe : RevisionObservation := {}
  userValue : Int := 0

structure CurrentTimeRequest where
  constructor : String
  timeZone : String
  epochConversion : String
  rounding : String
  deriving DecidableEq

def currentTimeRequest : CurrentTimeRequest := ⟨"now", "UTC", "posixtime", "round"⟩

structure FileTimestampRequest where
  path : String
  linkOptions : List String
  conversion : String
  deriving DecidableEq

def fileTimestampRequest (path : String) : FileTimestampRequest :=
  ⟨path, [], "floor(double(toMillis()) / 1000)"⟩

structure PendingSection where
  source : String
  revision : Int
  dirty : Int
  deriving DecidableEq

inductive ResolveError where
  | maskMismatch
  | applicationProbe
  | applicationTimestamp
  | applicationMode
  | libraryProbe
  | libraryMode
  deriving DecidableEq

structure ResolveFailure where
  cause : ResolveError
  applicationWritten : Option SectionValues
  deriving DecidableEq

def requestedSource (setting : Option String) : String := setting.getD "timestamp"

def libraryPath (env : RawEnvironment) : String :=
  if env.mlibDevelPath = "" then env.mlibRoot else env.mlibDevelPath

def applicationDirectory (env : RawEnvironment) : String :=
  let directory := (env.fileparts env.applicationFileName).directory
  if directory = "" then env.workingDirectory else directory

def applicationFile (env : RawEnvironment) : String :=
  let parts := env.fileparts env.applicationFileName
  parts.stem ++ parts.extension

def applicationRevisionExecution (env : RawEnvironment) : RevisionExecution :=
  if env.applicationFileName = "" then ⟨.returned failedRevision, []⟩
  else getRevisionInfo (detectOS env.isPC env.isUnix) (requestedSource env.appSource)
    (applicationDirectory env) (applicationFile env)
    (env.fullfile (applicationDirectory env) (applicationFile env)) env.appProbe

def libraryRevisionExecution (env : RawEnvironment) : RevisionExecution :=
  if libraryPath env = "" then ⟨.returned failedRevision, []⟩
  else getRevisionInfo (detectOS env.isPC env.isUnix) (requestedSource env.libSource)
    (libraryPath env) "" (env.fullfile (libraryPath env) "") env.libProbe

/-- Retained low-level adapter for arbitrary resolved reports. The source-facing
environment passes the concrete command interpreter above, not arbitrary reports. -/
def revisionProbe (os : RuntimeOS) (source : String) (outcome : ProbeOutcome) : ProbeOutcome :=
  if os = .windows ∧ source = "git" then .returned failedRevision else outcome

def prepareSection (os : RuntimeOS) (source : String) (locationPresent : Bool)
    (outcome : ProbeOutcome) : Except Unit PendingSection :=
  if !locationPresent then .ok ⟨"timestamp", 0, 1⟩
  else if source = "git" ∨ source = "svn" then
    match revisionProbe os source outcome with
    | .raises => .error ()
    | .returned report => .ok ⟨if report.status = 0 then source else "timestamp",
        report.revision, report.dirty⟩
  else .ok ⟨source, 0, 1⟩

/-- A caught Java stat failure supplies zero on every operating system. -/
def applicationTimestamp (env : RawEnvironment) : Int :=
  if env.applicationFileName = "" then env.appCurrentTime
  else (env.statFile env.applicationFileName).getD 0

def finishSection (pending : PendingSection) (timestamp : Int) : Option SectionValues :=
  (parseMode pending.source).map fun mode => ⟨mode, timestamp, pending.revision, pending.dirty⟩

def applicationPreparation (env : RawEnvironment) : Except Unit PendingSection :=
  prepareSection (detectOS env.isPC env.isUnix) (requestedSource env.appSource)
    (env.applicationFileName != "") (applicationRevisionExecution env).outcome

def libraryPreparation (env : RawEnvironment) : Except Unit PendingSection :=
  prepareSection (detectOS env.isPC env.isUnix) (requestedSource env.libSource)
    (libraryPath env != "") (libraryRevisionExecution env).outcome

def resolveApplication (env : RawEnvironment) : Except ResolveError SectionValues :=
  match applicationPreparation env with
  | .error _ => .error .applicationProbe
  | .ok pending => match finishSection pending (applicationTimestamp env) with
    | none => .error .applicationMode
    | some values => .ok values

def resolveLibrary (env : RawEnvironment) : Except ResolveError SectionValues :=
  match libraryPreparation env with
  | .error _ => .error .libraryProbe
  | .ok pending => match finishSection pending env.libCurrentTime with
    | none => .error .libraryMode
    | some values => .ok values

def resolve (env : RawEnvironment) : Except ResolveFailure RegisterValues :=
  if !env.maskMatches then .error ⟨.maskMismatch, none⟩
  else match resolveApplication env with
    | .error cause => .error ⟨cause, none⟩
    | .ok app => match resolveLibrary env with
      | .error cause => .error ⟨cause, some app⟩
      | .ok lib => .ok ⟨app, lib, env.userValue⟩

/-- Independent truth table for the isolated report-to-section adapter. -/
def PreparationContract (os : RuntimeOS) (source : String) (present : Bool)
    (outcome : ProbeOutcome) (result : Except Unit PendingSection) : Prop :=
  (present = false ∧ result = .ok ⟨"timestamp", 0, 1⟩) ∨
  (present = true ∧ source ≠ "git" ∧ source ≠ "svn" ∧ result = .ok ⟨source, 0, 1⟩) ∨
  (present = true ∧ os = .windows ∧ source = "git" ∧ result = .ok ⟨"timestamp", 0, 1⟩) ∨
  (present = true ∧ (source = "git" ∨ source = "svn") ∧ ¬(os = .windows ∧ source = "git") ∧
    match outcome with
    | .raises => result = .error ()
    | .returned report =>
      (report.status = 0 ∧ result = .ok ⟨source, report.revision, report.dirty⟩) ∨
      (report.status ≠ 0 ∧ result = .ok ⟨"timestamp", report.revision, report.dirty⟩))

theorem parse_modeText (mode : Mode) : parseMode (modeText mode) = some mode := by
  cases mode <;> rfl


theorem prepareSection_iff_contract (os : RuntimeOS) (source : String)
    (present : Bool) (outcome : ProbeOutcome) (result : Except Unit PendingSection) :
    prepareSection os source present outcome = result ↔
      PreparationContract os source present outcome result := by
  cases outcome with
  | raises =>
    cases present <;> cases os <;> by_cases hg : source = "git" <;>
      by_cases hs : source = "svn" <;>
      simp_all [PreparationContract, prepareSection, revisionProbe, failedRevision, eq_comm]
  | returned report =>
    by_cases hr : report.status = 0 <;> cases present <;> cases os <;>
      by_cases hg : source = "git" <;> by_cases hs : source = "svn" <;>
      simp_all [PreparationContract, prepareSection, revisionProbe, failedRevision, eq_comm]


theorem prepareSection_satisfies_contract (os : RuntimeOS) (source : String)
    (present : Bool) (outcome : ProbeOutcome) :
    PreparationContract os source present outcome
      (prepareSection os source present outcome) :=
  (prepareSection_iff_contract os source present outcome _).mp rfl


theorem parseMode_eq_some_iff (text : String) (mode : Mode) :
    parseMode text = some mode ↔ text = modeText mode := by
  cases mode <;> by_cases ht : text = "timestamp" <;>
    by_cases hg : text = "git" <;> by_cases hs : text = "svn" <;>
    simp_all [parseMode, modeText]


theorem parseMode_eq_none_iff (text : String) :
    parseMode text = none ↔ text ≠ "timestamp" ∧ text ≠ "git" ∧ text ≠ "svn" := by
  by_cases ht : text = "timestamp" <;> by_cases hg : text = "git" <;>
    by_cases hs : text = "svn" <;> simp_all [parseMode]


theorem finishSection_eq_some_iff (pending : PendingSection) (timestamp : Int)
    (values : SectionValues) :
    finishSection pending timestamp = some values ↔
      values.timestamp = timestamp ∧ values.revision = pending.revision ∧
      values.dirty = pending.dirty ∧ pending.source = modeText values.mode := by
  constructor
  · intro h
    cases hp : parseMode pending.source with
    | none => simp [finishSection, hp] at h
    | some mode =>
      simp [finishSection, hp] at h
      cases h
      exact ⟨rfl, rfl, rfl, (parseMode_eq_some_iff _ _).mp hp⟩
  · intro h
    rcases h with ⟨ht, hr, hd, hm⟩
    have hp : parseMode pending.source = some values.mode :=
      (parseMode_eq_some_iff _ _).mpr hm
    cases values with
    | mk mode valueTime valueRevision valueDirty =>
      dsimp at ht hr hd hp
      subst valueTime
      subst valueRevision
      subst valueDirty
      simp [finishSection, hp]


theorem finishSection_eq_none_iff (pending : PendingSection) (timestamp : Int) :
    finishSection pending timestamp = none ↔
      pending.source ≠ "timestamp" ∧ pending.source ≠ "git" ∧ pending.source ≠ "svn" := by
  have heq : finishSection pending timestamp = none ↔ parseMode pending.source = none := by
    cases hp : parseMode pending.source <;> simp [finishSection, hp]
  exact heq.trans (parseMode_eq_none_iff pending.source)


theorem requested_source_default : requestedSource none = "timestamp" := rfl


theorem requested_source_explicit (text : String) :
    requestedSource (some text) = text := rfl


theorem library_path_primary (env : RawEnvironment) (h : env.mlibDevelPath ≠ "") :
    libraryPath env = env.mlibDevelPath := by
  simp [libraryPath, h]


theorem library_path_legacy (env : RawEnvironment) (h : env.mlibDevelPath = "") :
    libraryPath env = env.mlibRoot := by
  simp [libraryPath, h]


theorem prepare_without_location (os : RuntimeOS) (source : String)
    (outcome : ProbeOutcome) :
    prepareSection os source false outcome = .ok ⟨"timestamp", 0, 1⟩ := rfl


theorem prepare_timestamp (os : RuntimeOS) (present : Bool) (outcome : ProbeOutcome) :
    prepareSection os "timestamp" present outcome = .ok ⟨"timestamp", 0, 1⟩ := by
  cases present <;> simp [prepareSection]


theorem prepare_git_success (revision dirty : Int) :
    prepareSection .unix "git" true (.returned ⟨0, revision, dirty⟩) =
      .ok ⟨"git", revision, dirty⟩ := rfl


theorem prepare_svn_success (os : RuntimeOS) (revision dirty : Int) :
    prepareSection os "svn" true (.returned ⟨0, revision, dirty⟩) =
      .ok ⟨"svn", revision, dirty⟩ := by
  simp [prepareSection, revisionProbe]


theorem prepare_git_failed_values_retained (report : RevisionReport)
    (h : report.status ≠ 0) :
    prepareSection .unix "git" true (.returned report) =
      .ok ⟨"timestamp", report.revision, report.dirty⟩ := by
  simp [prepareSection, revisionProbe, h]


theorem prepare_svn_failed_values_retained (os : RuntimeOS) (report : RevisionReport)
    (h : report.status ≠ 0) :
    prepareSection os "svn" true (.returned report) =
      .ok ⟨"timestamp", report.revision, report.dirty⟩ := by
  simp [prepareSection, revisionProbe, h]


theorem prepare_windows_git (outcome : ProbeOutcome) :
    prepareSection .windows "git" true outcome = .ok ⟨"timestamp", 0, 1⟩ := by
  simp [prepareSection, revisionProbe, failedRevision]


theorem finish_known_mode (mode : Mode) (timestamp revision dirty : Int) :
    finishSection ⟨modeText mode, revision, dirty⟩ timestamp =
      some ⟨mode, timestamp, revision, dirty⟩ := by
  simp [finishSection, parse_modeText]


theorem library_without_path (env : RawEnvironment)
    (hp : env.mlibDevelPath = "") (hl : env.mlibRoot = "") :
    resolveLibrary env = .ok ⟨.timestamp, env.libCurrentTime, 0, 1⟩ := by
  simp [resolveLibrary, libraryPreparation, libraryPath, prepareSection, finishSection, parseMode, hp, hl]


theorem mask_error_first (env : RawEnvironment) (h : env.maskMatches = false) :
    resolve env = .error ⟨.maskMismatch, none⟩ := by
  simp [resolve, h]


theorem application_error_before_library (env : RawEnvironment) (cause : ResolveError)
    (hm : env.maskMatches = true) (ha : resolveApplication env = .error cause) :
    resolve env = .error ⟨cause, none⟩ := by
  simp [resolve, hm, ha]


theorem library_error_preserves_application (env : RawEnvironment)
    (app : SectionValues) (cause : ResolveError) (hm : env.maskMatches = true)
    (ha : resolveApplication env = .ok app) (hl : resolveLibrary env = .error cause) :
    resolve env = .error ⟨cause, some app⟩ := by
  simp [resolve, hm, ha, hl]


theorem resolve_success (env : RawEnvironment) (app lib : SectionValues)
    (hm : env.maskMatches = true) (ha : resolveApplication env = .ok app)
    (hl : resolveLibrary env = .ok lib) :
    resolve env = .ok ⟨app, lib, env.userValue⟩ := by
  simp [resolve, hm, ha, hl]


theorem resolve_preserves_user (env : RawEnvironment) (values : RegisterValues)
    (h : resolve env = .ok values) : values.user = env.userValue := by
  cases hm : env.maskMatches with
  | false => simp [resolve, hm] at h
  | true =>
    cases ha : resolveApplication env with
    | error cause => simp [resolve, hm, ha] at h
    | ok app =>
      cases hl : resolveLibrary env with
      | error cause => simp [resolve, hm, ha, hl] at h
      | ok lib =>
        simp [resolve, hm, ha, hl] at h
        cases h
        rfl


theorem resolve_default_values :
    resolve {} = .ok ⟨⟨.timestamp, 0, 0, 1⟩, ⟨.timestamp, 0, 0, 1⟩, 0⟩ := rfl


theorem failed_probe_keeps_nonboolean_dirty :
    prepareSection .unix "git" true (.returned ⟨1, 23, 128⟩) =
      .ok ⟨"timestamp", 23, 128⟩ := rfl



/-- Source clock request, independent of locale and the host wall-clock display. -/
def UtcTimeContract : Prop :=
  currentTimeRequest.constructor = "now" ∧ currentTimeRequest.timeZone = "UTC" ∧
  currentTimeRequest.epochConversion = "posixtime" ∧ currentTimeRequest.rounding = "round"

theorem utc_time_contract : UtcTimeContract := ⟨rfl, rfl, rfl, rfl⟩

def TimestampContract (env : RawEnvironment) (timestamp : Int) : Prop :=
  (env.applicationFileName = "" ∧ UtcTimeContract ∧ timestamp = env.appCurrentTime) ∨
  (env.applicationFileName ≠ "" ∧
    (fileTimestampRequest env.applicationFileName).path = env.applicationFileName ∧
    (fileTimestampRequest env.applicationFileName).linkOptions = [] ∧
    (fileTimestampRequest env.applicationFileName).conversion = "floor(double(toMillis()) / 1000)" ∧
    ((env.statFile env.applicationFileName = none ∧ timestamp = 0) ∨
     env.statFile env.applicationFileName = some timestamp))

theorem application_timestamp_contract (env : RawEnvironment) :
    TimestampContract env (applicationTimestamp env) := by
  by_cases hp : env.applicationFileName = ""
  · exact Or.inl ⟨hp, utc_time_contract, by simp [applicationTimestamp, hp]⟩
  · apply Or.inr
    refine ⟨hp, rfl, rfl, rfl, ?_⟩
    cases hs : env.statFile env.applicationFileName with
    | none => exact Or.inl ⟨rfl, by simp [applicationTimestamp, hp, hs]⟩
    | some timestamp => exact Or.inr (by simp [applicationTimestamp, hp, hs])

/-- Source selection and all register fields are specified independently of the resolver. -/
def SectionResolutionContract (preparation : Except Unit PendingSection → Prop)
    (timestamp : Int) (probeError modeError : ResolveError)
    (result : Except ResolveError SectionValues) : Prop :=
  (preparation (.error ()) ∧ result = .error probeError) ∨
  ∃ pending, preparation (.ok pending) ∧
    (((pending.source ≠ "timestamp" ∧ pending.source ≠ "git" ∧ pending.source ≠ "svn") ∧
       result = .error modeError) ∨
     ∃ values, pending.source = modeText values.mode ∧ values.timestamp = timestamp ∧
       values.revision = pending.revision ∧ values.dirty = pending.dirty ∧ result = .ok values)

def ApplicationContract (env : RawEnvironment) (result : Except ResolveError SectionValues) : Prop :=
  ∃ timestamp, TimestampContract env timestamp ∧
    SectionResolutionContract
      (PreparationContract (detectOS env.isPC env.isUnix) (requestedSource env.appSource)
        (env.applicationFileName != "") (applicationRevisionExecution env).outcome)
      timestamp .applicationProbe .applicationMode result

def LibraryContract (env : RawEnvironment) (result : Except ResolveError SectionValues) : Prop :=
  UtcTimeContract ∧ SectionResolutionContract
    (PreparationContract (detectOS env.isPC env.isUnix) (requestedSource env.libSource)
      (libraryPath env != "") (libraryRevisionExecution env).outcome)
    env.libCurrentTime .libraryProbe .libraryMode result

theorem application_refines (env : RawEnvironment) : ApplicationContract env (resolveApplication env) := by
  refine ⟨applicationTimestamp env, application_timestamp_contract env, ?_⟩
  have hp := prepareSection_satisfies_contract (detectOS env.isPC env.isUnix)
    (requestedSource env.appSource) (env.applicationFileName != "") (applicationRevisionExecution env).outcome
  change PreparationContract _ _ _ _ (applicationPreparation env) at hp
  cases hs : applicationPreparation env with
  | error error =>
      cases error
      exact Or.inl ⟨by simpa [hs] using hp, by simp [resolveApplication, hs]⟩
  | ok pending =>
      apply Or.inr
      refine ⟨pending, by simpa [hs] using hp, ?_⟩
      cases hf : finishSection pending (applicationTimestamp env) with
      | none => exact Or.inl ⟨(finishSection_eq_none_iff _ _).mp hf,
          by simp [resolveApplication, hs, hf]⟩
      | some values =>
          have hv := (finishSection_eq_some_iff _ _ _).mp hf
          exact Or.inr ⟨values, hv.2.2.2, hv.1, hv.2.1, hv.2.2.1,
            by simp [resolveApplication, hs, hf]⟩

theorem library_refines (env : RawEnvironment) : LibraryContract env (resolveLibrary env) := by
  refine ⟨utc_time_contract, ?_⟩
  have hp := prepareSection_satisfies_contract (detectOS env.isPC env.isUnix)
    (requestedSource env.libSource) (libraryPath env != "") (libraryRevisionExecution env).outcome
  change PreparationContract _ _ _ _ (libraryPreparation env) at hp
  cases hs : libraryPreparation env with
  | error error =>
      cases error
      exact Or.inl ⟨by simpa [hs] using hp, by simp [resolveLibrary, hs]⟩
  | ok pending =>
      apply Or.inr
      refine ⟨pending, by simpa [hs] using hp, ?_⟩
      cases hf : finishSection pending env.libCurrentTime with
      | none => exact Or.inl ⟨(finishSection_eq_none_iff _ _).mp hf,
          by simp [resolveLibrary, hs, hf]⟩
      | some values =>
          have hv := (finishSection_eq_some_iff _ _ _).mp hf
          exact Or.inr ⟨values, hv.2.2.2, hv.1, hv.2.1, hv.2.2.1,
            by simp [resolveLibrary, hs, hf]⟩

/-- Exhaustive source-order outcomes, including committed application state on later failure. -/
def ResolutionContract (env : RawEnvironment) (result : Except ResolveFailure RegisterValues) : Prop :=
  (env.maskMatches = false ∧ result = .error ⟨.maskMismatch, none⟩) ∨
  (env.maskMatches = true ∧
    ((∃ cause, ApplicationContract env (.error cause) ∧ result = .error ⟨cause, none⟩) ∨
     ∃ app, ApplicationContract env (.ok app) ∧
       ((∃ cause, LibraryContract env (.error cause) ∧ result = .error ⟨cause, some app⟩) ∨
        ∃ lib, LibraryContract env (.ok lib) ∧ result = .ok ⟨app, lib, env.userValue⟩)))

theorem resolution_refines (env : RawEnvironment) : ResolutionContract env (resolve env) := by
  cases hm : env.maskMatches with
  | false => exact Or.inl ⟨hm, by simp [resolve, hm]⟩
  | true =>
      apply Or.inr
      refine ⟨hm, ?_⟩
      have ha := application_refines env
      cases he : resolveApplication env with
      | error cause =>
          exact Or.inl ⟨cause, by simpa [he] using ha, by simp [resolve, hm, he]⟩
      | ok app =>
          apply Or.inr
          refine ⟨app, by simpa [he] using ha, ?_⟩
          have hl := library_refines env
          cases hf : resolveLibrary env with
          | error cause =>
              exact Or.inl ⟨cause, by simpa [hf] using hl, by simp [resolve, hm, he, hf]⟩
          | ok lib =>
              exact Or.inr ⟨lib, by simpa [hf] using hl, by simp [resolve, hm, he, hf]⟩

theorem detected_os_priority (isPC isUnix : Bool) :
    (isPC = true → detectOS isPC isUnix = .windows) ∧
    (isPC = false ∧ isUnix = true → detectOS isPC isUnix = .unix) ∧
    (isPC = false ∧ isUnix = false → detectOS isPC isUnix = .unknown) := by
  cases isPC <;> cases isUnix <;> simp [detectOS]

theorem saved_model_fileparts_request (env : RawEnvironment) :
    applicationFile env = (env.fileparts env.applicationFileName).stem ++
      (env.fileparts env.applicationFileName).extension := rfl

theorem saved_relative_directory_uses_pwd (env : RawEnvironment)
    (h : (env.fileparts env.applicationFileName).directory = "") :
    applicationDirectory env = env.workingDirectory := by simp [applicationDirectory, h]

theorem saved_directory_preserved (env : RawEnvironment)
    (h : (env.fileparts env.applicationFileName).directory ≠ "") :
    applicationDirectory env = (env.fileparts env.applicationFileName).directory := by
  simp [applicationDirectory, h]

theorem saved_file_timestamp_literal (env : RawEnvironment)
    (saved : env.applicationFileName ≠ "") :
    applicationTimestamp env = (env.statFile env.applicationFileName).getD 0 ∧
    (fileTimestampRequest env.applicationFileName).path = env.applicationFileName ∧
    (fileTimestampRequest env.applicationFileName).linkOptions = [] := by
  exact ⟨by simp [applicationTimestamp, saved], rfl, rfl⟩

theorem failed_stat_timestamp_zero (env : RawEnvironment)
    (saved : env.applicationFileName ≠ "") (failed : env.statFile env.applicationFileName = none) :
    applicationTimestamp env = 0 := by simp [applicationTimestamp, saved, failed]

theorem unsaved_application_uses_current_time (env : RawEnvironment) (h : env.applicationFileName = "") :
    resolveApplication env = .ok ⟨.timestamp, env.appCurrentTime, 0, 1⟩ := by
  simp [resolveApplication, applicationPreparation, prepareSection, applicationTimestamp,
    finishSection, parseMode, h]

theorem saved_timestamp_all_platforms (env : RawEnvironment)
    (source : env.appSource = some "timestamp") (saved : env.applicationFileName ≠ "") :
    resolveApplication env = .ok ⟨.timestamp, (env.statFile env.applicationFileName).getD 0, 0, 1⟩ := by
  simp [resolveApplication, applicationPreparation, prepareSection, requestedSource, source,
    applicationTimestamp, saved, finishSection, parseMode]

theorem saved_windows_git_fallback (env : RawEnvironment)
    (source : env.appSource = some "git") (saved : env.applicationFileName ≠ "") (windows : env.isPC = true) :
    resolveApplication env = .ok ⟨.timestamp, (env.statFile env.applicationFileName).getD 0, 0, 1⟩ := by
  simp [resolveApplication, applicationPreparation, prepareSection, requestedSource, source,
    applicationTimestamp, saved, detectOS, windows, revisionProbe, failedRevision, finishSection, parseMode]

theorem git_common_directory_and_pathspec (directory file : String) :
    gitLogCommand directory file = gitPrefix directory ++ " log -1 --format=%H" ++ gitPathspec file ∧
    gitDirtyCommand directory file = gitPrefix directory ++
      " status --porcelain=v1 --untracked-files=no --ignore-submodules=untracked" ++ gitPathspec file := ⟨rfl, rfl⟩

theorem git_directory_sensitive (left right : String) (h : gitPrefix left = gitPrefix right) : left = right := by
  apply shell_quote_injective
  have chars := congrArg String.toList h
  simp only [gitPrefix, String.toList_append] at chars
  have body := List.append_cancel_left chars
  have words := congrArg String.ofList body
  simpa using words

theorem svn_status_literal_target (target : String) :
    svnInfoCommand target = "LC_ALL=C svn info -- " ++ shellQuote (target ++ "@") ++ " 2>&1" ∧
    svnDirtyCommand target = "LC_ALL=C svn status --quiet -- " ++ shellQuote (target ++ "@") ++ " 2>&1" := by
  constructor <;> simp only [svnInfoCommand, svnDirtyCommand, svnTarget, ← String.append_assoc] <;> rfl

theorem git_log_failure_stops (directory file : String) (obs : RevisionObservation)
    (status : Int) (output : String) (log : obs.gitLog = .returned status output)
    (bad : status ≠ 0 ∨ validGitHash obs.gitTrimmedLog = false) :
    executeGit directory file obs = ⟨.returned failedRevision, [gitLogCommand directory file]⟩ := by
  simp [executeGit, log, bad]

theorem git_status_failure_clears_revision (directory file : String) (obs : RevisionObservation)
    (logOutput statusOutput : String) (status : Int)
    (log : obs.gitLog = .returned 0 logOutput) (valid : validGitHash obs.gitTrimmedLog = true)
    (dirty : obs.gitStatus = .returned status statusOutput) (failed : status ≠ 0) :
    executeGit directory file obs =
      ⟨.returned failedRevision, [gitLogCommand directory file, gitDirtyCommand directory file]⟩ := by
  simp [executeGit, log, valid, dirty, failed]

theorem git_query_success (directory file : String) (obs : RevisionObservation)
    (logOutput statusOutput : String) (log : obs.gitLog = .returned 0 logOutput)
    (valid : validGitHash obs.gitTrimmedLog = true) (dirty : obs.gitStatus = .returned 0 statusOutput) :
    executeGit directory file obs =
      ⟨.returned ⟨0, Int.ofNat (gitHashRevision obs.gitTrimmedLog), dirtyBit (statusOutput != "")⟩,
        [gitLogCommand directory file, gitDirtyCommand directory file]⟩ := by
  simp [executeGit, log, valid, dirty]

theorem svn_info_failure_stops (target : String) (obs : RevisionObservation)
    (status : Int) (output : String) (info : obs.svnInfo = .returned status output)
    (bad : status ≠ 0) :
    executeUnixSvn target obs = ⟨.returned failedRevision, [svnInfoCommand target]⟩ := by
  simp [executeUnixSvn, info, bad]

theorem svn_missing_token_stops (target : String) (obs : RevisionObservation)
    (output : String) (info : obs.svnInfo = .returned 0 output) (missing : obs.svnRevisionToken = none) :
    executeUnixSvn target obs = ⟨.returned failedRevision, [svnInfoCommand target]⟩ := by
  simp [executeUnixSvn, info, missing]

theorem svn_status_diagnostic_rejected (target : String) (obs : RevisionObservation)
    (revision : Nat) (infoOutput statusOutput : String)
    (info : obs.svnInfo = .returned 0 infoOutput) (token : obs.svnRevisionToken = some revision)
    (status : obs.svnStatus = .returned 0 statusOutput) (diagnostic : svnDiagnostic statusOutput = true) :
    executeUnixSvn target obs =
      ⟨.returned failedRevision, [svnInfoCommand target, svnDirtyCommand target]⟩ := by
  simp [executeUnixSvn, info, token, status, diagnostic]

theorem unsupported_probe_runs_no_command (source directory file target : String)
    (obs : RevisionObservation) :
    getRevisionInfo .unknown source directory file target obs = ⟨.returned failedRevision, []⟩ := by
  simp [getRevisionInfo]

theorem windows_git_runs_no_command (directory file target : String) (obs : RevisionObservation) :
    getRevisionInfo .windows "git" directory file target obs = ⟨.returned failedRevision, []⟩ := by
  simp [getRevisionInfo]

theorem svn_administrative_flags_not_dirty :
    svnDirtyLine "    K   file".toList = false ∧
    svnDirtyLine "?       file".toList = false ∧
    svnDirtyLine " M      file".toList = true ∧
    svnDirtyLine "      C file".toList = true := by decide


theorem lower_hex_digit_bound (c : Char) (valid : lowerHex c = true) : hexDigit c < 16 := by
  have range : (48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 102) :=
    of_decide_eq_true valid
  unfold hexDigit
  split <;> omega

theorem lower_hex_take (chars : List Char) (count : Nat) (valid : chars.all lowerHex = true) :
    (chars.take count).all lowerHex = true := by
  induction count generalizing chars with
  | zero => rfl
  | succ count ih =>
      cases chars with
      | nil => rfl
      | cons c rest =>
          simp only [List.all_cons, Bool.and_eq_true] at valid
          simpa [List.take_succ_cons, valid.1] using ih rest valid.2

theorem hex_fold_bound (chars : List Char) (initial : Nat)
    (valid : chars.all lowerHex = true) :
    chars.foldl (fun n c => n * 16 + hexDigit c) initial <
      (initial + 1) * 16 ^ chars.length := by
  induction chars generalizing initial with
  | nil => simp
  | cons c rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at valid
      have digit := lower_hex_digit_bound c valid.1
      calc
        (c :: rest).foldl (fun n c => n * 16 + hexDigit c) initial =
            rest.foldl (fun n c => n * 16 + hexDigit c) (initial * 16 + hexDigit c) := rfl
        _ < (initial * 16 + hexDigit c + 1) * 16 ^ rest.length := ih _ valid.2
        _ ≤ ((initial + 1) * 16) * 16 ^ rest.length :=
            Nat.mul_le_mul_right _ (by omega)
        _ = (initial + 1) * 16 ^ (c :: rest).length := by
            simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm]

theorem git_hash_revision_bound (hash : String) (valid : validGitHash hash = true) :
    gitHashRevision hash < 268435456 := by
  simp only [validGitHash, Bool.and_eq_true] at valid
  have length : 7 ≤ hash.toList.length := of_decide_eq_true valid.1
  have bound := hex_fold_bound (hash.toList.take 7) 0 (lower_hex_take _ 7 valid.2)
  simpa [gitHashRevision, List.length_take, Nat.min_eq_left length] using bound


/-- Every reachable helper report is either the exact failure triple or a
nonnegative successful revision with a Boolean dirty value. -/
def NormalizedReport (report : RevisionReport) : Prop :=
  (report.status = 1 ∧ report.revision = 0 ∧ report.dirty = 1) ∨
  (report.status = 0 ∧ 0 ≤ report.revision ∧ (report.dirty = 0 ∨ report.dirty = 1))

def ReportOutcomeContract : ProbeOutcome → Prop
  | .raises => True
  | .returned report => NormalizedReport report

theorem failed_report_normalized : NormalizedReport failedRevision := Or.inl ⟨rfl, rfl, rfl⟩

theorem dirty_bit_boolean (dirty : Bool) : dirtyBit dirty = 0 ∨ dirtyBit dirty = 1 := by
  cases dirty <;> simp [dirtyBit]

theorem successful_report_normalized (revision : Nat) (dirty : Bool) :
    NormalizedReport ⟨0, Int.ofNat revision, dirtyBit dirty⟩ := by
  exact Or.inr ⟨rfl, Int.natCast_nonneg revision, dirty_bit_boolean dirty⟩

theorem git_reports_normalized (directory file : String) (obs : RevisionObservation) :
    ReportOutcomeContract (executeGit directory file obs).outcome := by
  cases hl : obs.gitLog with
  | raises => simp [executeGit, hl, ReportOutcomeContract]
  | returned status output =>
      by_cases bad : status ≠ 0 ∨ validGitHash obs.gitTrimmedLog = false
      · simp [executeGit, hl, bad, ReportOutcomeContract, failed_report_normalized]
      · cases hs : obs.gitStatus with
        | raises => simp [executeGit, hl, bad, hs, ReportOutcomeContract]
        | returned status output =>
            by_cases failed : status ≠ 0
            · simp [executeGit, hl, bad, hs, failed, ReportOutcomeContract, failed_report_normalized]
            · simpa [executeGit, hl, bad, hs, failed, ReportOutcomeContract] using
                successful_report_normalized (gitHashRevision obs.gitTrimmedLog) (output != "")

theorem unix_svn_reports_normalized (target : String) (obs : RevisionObservation) :
    ReportOutcomeContract (executeUnixSvn target obs).outcome := by
  cases hi : obs.svnInfo with
  | raises => simp [executeUnixSvn, hi, ReportOutcomeContract]
  | returned status output =>
      by_cases bad : status ≠ 0
      · simp [executeUnixSvn, hi, bad, ReportOutcomeContract, failed_report_normalized]
      · cases ht : obs.svnRevisionToken with
        | none => simp [executeUnixSvn, hi, bad, ht, ReportOutcomeContract, failed_report_normalized]
        | some revision =>
            cases hs : obs.svnStatus with
            | raises => simp [executeUnixSvn, hi, bad, ht, hs, ReportOutcomeContract]
            | returned status output =>
                by_cases failed : status ≠ 0 ∨ svnDiagnostic output = true
                · simp [executeUnixSvn, hi, bad, ht, hs, failed, ReportOutcomeContract, failed_report_normalized]
                · simpa [executeUnixSvn, hi, bad, ht, hs, failed, ReportOutcomeContract] using
                    successful_report_normalized revision (svnDirtyOutput output)

theorem windows_svn_reports_normalized (target : String) (obs : RevisionObservation) :
    ReportOutcomeContract (executeWindowsSvn target obs).outcome := by
  cases hs : obs.windowsSvn with
  | raises => simp [executeWindowsSvn, hs, ReportOutcomeContract]
  | returned status output =>
      by_cases bad : status ≠ 0
      · simp [executeWindowsSvn, hs, bad, ReportOutcomeContract, failed_report_normalized]
      · cases ht : obs.windowsUpdatedToken.or obs.windowsCommittedToken with
        | none => simp [executeWindowsSvn, hs, bad, ht, ReportOutcomeContract, failed_report_normalized]
        | some revision =>
            simpa [executeWindowsSvn, hs, bad, ht, ReportOutcomeContract] using
              successful_report_normalized revision (containsChars "Local modifications".toList output.toList)

theorem revision_reports_normalized (os : RuntimeOS) (source directory file target : String)
    (obs : RevisionObservation) :
    ReportOutcomeContract (getRevisionInfo os source directory file target obs).outcome := by
  by_cases hg : source = "git" ∧ os = .unix
  · simpa [getRevisionInfo, hg] using git_reports_normalized directory file obs
  · by_cases hu : source = "svn" ∧ os = .unix
    · simpa [getRevisionInfo, hg, hu] using unix_svn_reports_normalized target obs
    · by_cases hw : source = "svn" ∧ os = .windows
      · simpa [getRevisionInfo, hg, hu, hw] using windows_svn_reports_normalized target obs
      · simpa [getRevisionInfo, hg, hu, hw, ReportOutcomeContract] using failed_report_normalized

theorem failed_revision_is_canonical (os : RuntimeOS) (source directory file target : String)
    (obs : RevisionObservation) (report : RevisionReport)
    (h : (getRevisionInfo os source directory file target obs).outcome = .returned report)
    (failed : report.status ≠ 0) : report = failedRevision := by
  have normalized := revision_reports_normalized os source directory file target obs
  rw [h] at normalized
  rcases normalized with hf | hs
  · cases report
    simp_all [failedRevision]
  · exact False.elim (failed hs.1)

/-- A consistent successful observation for each supported revision backend. -/
def productiveRevisionObservation : RevisionObservation where
  gitLog := .returned 0 "0000007\n"
  gitTrimmedLog := "0000007"
  gitStatus := .returned 0 ""
  svnInfo := .returned 0 "Revision: 7\n"
  svnRevisionToken := some 7
  svnStatus := .returned 0 ""
  windowsSvn := .returned 0 "Updated to revision 7"
  windowsUpdatedToken := some 7
  windowsCommittedToken := none

def resolveWitnessSection (mode : Mode) (timestamp : Int) : SectionValues :=
  match mode with
  | .timestamp => ⟨.timestamp, timestamp, 0, 1⟩
  | .git => ⟨.git, timestamp, 7, 0⟩
  | .svn => ⟨.svn, timestamp, 7, 0⟩

def resolveWitnessEnv (appMode libMode : Mode) (appTime libTime user : Int) : RawEnvironment :=
  { appSource := some (modeText appMode)
    libSource := some (modeText libMode)
    applicationFileName := "project/design.slx"
    workingDirectory := "project"
    fileparts := fun _ => ⟨"project", "design", ".slx"⟩
    fullfile := fun directory file => if file = "" then directory else directory ++ "/" ++ file
    statFile := fun _ => some appTime
    mlibDevelPath := "libraries"
    appCurrentTime := appTime
    libCurrentTime := libTime
    appProbe := productiveRevisionObservation
    libProbe := productiveRevisionObservation
    userValue := user }

/-- All nine mode pairs have source-reachable Boolean-dirty observations. -/
theorem resolve_productive_all_mode_pairs (appMode libMode : Mode) (appTime libTime user : Int) :
    resolve (resolveWitnessEnv appMode libMode appTime libTime user) =
      .ok ⟨resolveWitnessSection appMode appTime, resolveWitnessSection libMode libTime, user⟩ := by
  cases appMode <;> cases libMode <;> cbv

theorem resolve_productive_without_locations (env : RawEnvironment)
    (hm : env.maskMatches = true) (ha : env.applicationFileName = "")
    (hd : env.mlibDevelPath = "") (hl : env.mlibRoot = "") :
    resolve env = .ok ⟨⟨.timestamp, env.appCurrentTime, 0, 1⟩,
      ⟨.timestamp, env.libCurrentTime, 0, 1⟩, env.userValue⟩ := by
  exact resolve_success env _ _ hm (unsaved_application_uses_current_time env ha)
    (library_without_path env hd hl)


/-- Independent pattern for SVN's seven status columns followed by a separator.
Administrative-only flags in columns three through six do not mark a change. -/
def SvnDirtyLineSpecification : List Char → Prop
  | item :: property :: _ :: _ :: _ :: _ :: tree :: separator :: _ =>
      (separator = ' ' ∨ separator = '\t') ∧
      (item = 'A' ∨ item = 'C' ∨ item = 'D' ∨ item = 'M' ∨ item = 'R' ∨
        item = '!' ∨ item = '~' ∨ property = 'M' ∨ property = 'C' ∨ tree = 'C')
  | _ => False

theorem svn_dirty_line_contract (line : List Char) :
    svnDirtyLine line = true ↔ SvnDirtyLineSpecification line := by
  cases line with
  | nil => simp [svnDirtyLine, SvnDirtyLineSpecification]
  | cons a tail =>
      cases tail with
      | nil => simp [svnDirtyLine, SvnDirtyLineSpecification]
      | cons b tail =>
          cases tail with
          | nil => simp [svnDirtyLine, SvnDirtyLineSpecification]
          | cons c tail =>
              cases tail with
              | nil => simp [svnDirtyLine, SvnDirtyLineSpecification]
              | cons d tail =>
                  cases tail with
                  | nil => simp [svnDirtyLine, SvnDirtyLineSpecification]
                  | cons e tail =>
                      cases tail with
                      | nil => simp [svnDirtyLine, SvnDirtyLineSpecification]
                      | cons f tail =>
                          cases tail with
                          | nil => simp [svnDirtyLine, SvnDirtyLineSpecification]
                          | cons g tail =>
                              cases tail with
                              | nil => simp [svnDirtyLine, SvnDirtyLineSpecification]
                              | cons separator tail =>
                                  simp [svnDirtyLine, SvnDirtyLineSpecification, or_assoc]


theorem svn_query_success (target : String) (obs : RevisionObservation)
    (revision : Nat) (infoOutput statusOutput : String)
    (info : obs.svnInfo = .returned 0 infoOutput) (token : obs.svnRevisionToken = some revision)
    (status : obs.svnStatus = .returned 0 statusOutput) (diagnostic : svnDiagnostic statusOutput = false) :
    executeUnixSvn target obs =
      ⟨.returned ⟨0, Int.ofNat revision, dirtyBit (svnDirtyOutput statusOutput)⟩,
        [svnInfoCommand target, svnDirtyCommand target]⟩ := by
  simp [executeUnixSvn, info, token, status, diagnostic]

theorem windows_svn_updated_token_priority (target : String) (obs : RevisionObservation)
    (revision : Nat) (output : String)
    (status : obs.windowsSvn = .returned 0 output) (updated : obs.windowsUpdatedToken = some revision) :
    executeWindowsSvn target obs =
      ⟨.returned ⟨0, Int.ofNat revision, dirtyBit (containsChars "Local modifications".toList output.toList)⟩,
        [windowsSvnCommand target]⟩ := by
  simp [executeWindowsSvn, status, updated]

theorem windows_svn_committed_token_fallback (target : String) (obs : RevisionObservation)
    (revision : Nat) (output : String)
    (status : obs.windowsSvn = .returned 0 output) (updated : obs.windowsUpdatedToken = none)
    (committed : obs.windowsCommittedToken = some revision) :
    executeWindowsSvn target obs =
      ⟨.returned ⟨0, Int.ofNat revision, dirtyBit (containsChars "Local modifications".toList output.toList)⟩,
        [windowsSvnCommand target]⟩ := by
  simp [executeWindowsSvn, status, updated, committed]

theorem windows_svn_missing_tokens_rejected (target : String) (obs : RevisionObservation)
    (output : String) (status : obs.windowsSvn = .returned 0 output)
    (updated : obs.windowsUpdatedToken = none) (committed : obs.windowsCommittedToken = none) :
    executeWindowsSvn target obs = ⟨.returned failedRevision, [windowsSvnCommand target]⟩ := by
  simp [executeWindowsSvn, status, updated, committed]

end Casper.Rcs
