import Std

namespace Casper.Blocks.Dcp

/-- Finite Unicode scalar text. Python surrogate-encoded paths are a runtime boundary. -/
abbrev Text := List Char

inductive Parameter where
  | missing
  | nonText
  | text (value : Text)
  deriving DecidableEq

inductive GlobReply where
  | failed
  | matches (paths : List Text)
  deriving DecidableEq

structure Input where
  parameter : Parameter
  diagnostic : GlobReply
  printOK : Bool
  registration : GlobReply
  deriving DecidableEq

structure RootConfig where
  explicitRoot : Option Text
  environmentRoot : Option Text
  isDirectory : Bool
  deriving DecidableEq

inductive Failure where
  | missingRoot
  | invalidRoot
  | missingParameter
  | nonTextParameter
  | diagnosticGlob
  | diagnosticPrint
  | registrationGlob
  | noCheckpoint
  | checkpointGlob
  deriving DecidableEq

/-- Ghost occurrence identity; erasing the first two fields gives Python's source string. -/
structure Occurrence where
  request : Nat
  position : Nat
  path : Text
  deriving DecidableEq

structure Diagnostic where
  printedPath : Text
  paths : List Text
  deriving DecidableEq

inductive Call where
  | firstGlob (pattern : Text)
  | print (pattern : Text) (paths : List Text)
  | secondGlob (pattern : Text)
  | checkpointExists (path : Text)
  | checkpointGlob (pattern : Text)
  | checkpointIsFile (path : Text)
  deriving DecidableEq

structure State where
  sources : List Occurrence
  diagnostics : List Diagnostic
  calls : List Call
  deriving DecidableEq

def emptyState : State := ⟨[], [], []⟩

structure Result where
  state : State
  failure : Option Failure
  deriving DecidableEq

def rejected (state : State) (reason : Failure) : Result := ⟨state, some reason⟩

/-- Executable character semantics of Python rstrip('/'), not path normalization. -/
def trimRight : Text → Text
  | [] => []
  | c :: cs =>
      let rest := trimRight cs
      if c = '/' ∧ rest = [] then [] else c :: rest

def checkRoot (cfg : RootConfig) (raw : Text) : Except Failure Text :=
  let root := trimRight raw
  if cfg.isDirectory then .ok root else .error .invalidRoot

/-- Root lookup, rstrip, and directory validation occur before parameter lookup. -/
def prepareRoot (cfg : RootConfig) : Except Failure Text :=
  match cfg.explicitRoot with
  | some raw => checkRoot cfg raw
  | none =>
      match cfg.environmentRoot with
      | some raw => checkRoot cfg raw
      | none => .error .missingRoot

/-- Source uses only a leading forward slash, with no normpath/expanduser operation. -/
def resolvePath (root path : Text) : Text :=
  match path with
  | '/' :: _ => path
  | _ => root ++ '/' :: path

def recordCall (state : State) (call : Call) : State :=
  { state with calls := state.calls ++ [call] }

def recordDiagnostic (state : State) (pattern : Text) (paths : List Text) : State :=
  { state with diagnostics := state.diagnostics ++ [⟨pattern, paths⟩] }

/-- The source loop appends one occurrence at a time, preserving its existing prior. -/
def appendLoop (request position : Nat) (paths : List Text) (state : State) : State :=
  match paths with
  | [] => state
  | path :: tail =>
      appendLoop request (position + 1) tail
        { state with sources := state.sources ++ [⟨request, position, path⟩] }

def afterPrint (pattern : Text) (request : Nat) (input : Input) (state : State) : Result :=
  let called := recordCall state (.secondGlob pattern)
  match input.registration with
  | .failed => rejected called .registrationGlob
  | .matches paths => ⟨appendLoop request 0 paths called, none⟩

def afterDiagnostic (path pattern : Text) (request : Nat) (input : Input)
    (paths : List Text) (state : State) : Result :=
  let called := recordCall state (.print path paths)
  if input.printOK then
    afterPrint pattern request input (recordDiagnostic called path paths)
  else rejected called .diagnosticPrint

def runText (root path : Text) (request : Nat) (input : Input) (state : State) : Result :=
  let pattern := resolvePath root path
  let called := recordCall state (.firstGlob pattern)
  match input.diagnostic with
  | .failed => rejected called .diagnosticGlob
  | .matches paths => afterDiagnostic path pattern request input paths called

/-- Retained generic YellowBlock.add_source helper; repaired dcp.initialize does not call it. -/
def executeAddSource (root : Text) (request : Nat) (input : Input) (state : State) : Result :=
  match input.parameter with
  | .missing => rejected state .missingParameter
  | .nonText => rejected state .nonTextParameter
  | .text path => runText root path request input state

/-- One isfile observation per candidate occurrence, permitting filesystem races. -/
structure CheckpointCandidate where
  path : Text
  isFile : Bool
  deriving DecidableEq

inductive CheckpointGlob where
  | failed
  | matches (candidates : List CheckpointCandidate)
  deriving DecidableEq

structure CheckpointInput where
  parameter : Parameter
  targetExists : Bool
  targetIsFile : Bool
  glob : CheckpointGlob
  deriving DecidableEq

/-- Python Unicode whitespace for the supported scalar-string domain. -/
def pythonWhitespace (c : Char) : Bool :=
  [9, 10, 11, 12, 13, 28, 29, 30, 31, 32, 133, 160, 5760,
    8192, 8193, 8194, 8195, 8196, 8197, 8198, 8199, 8200, 8201, 8202,
    8232, 8233, 8239, 8287, 12288].contains c.toNat

def blankCheckpoint (path : Text) : Bool := path.all pythonWhitespace

/-- POSIX os.path.join, retaining the configured text, including edge spaces. -/
def checkpointPath (root path : Text) : Text :=
  if path.head? = some '/' then path
  else if root = [] then path
  else if root.reverse.head? = some '/' then root ++ path
  else root ++ '/' :: path

/-- The suffix tested by filename.lower().endswith('.dcp'). -/
def checkpointExtension (path : Text) : Bool :=
  match path.reverse with
  | p :: c :: d :: '.' :: _ =>
      (p == 'p' || p == 'P') && (c == 'c' || c == 'C') && (d == 'd' || d == 'D')
  | _ => false

def filterCheckpoints : List CheckpointCandidate → List Text
  | [] => []
  | candidate :: tail =>
      if checkpointExtension candidate.path && candidate.isFile then
        candidate.path :: filterCheckpoints tail
      else filterCheckpoints tail

/-- Short-circuit suffix checking avoids isfile on non-checkpoint candidates. -/
def checkpointFileCalls : List CheckpointCandidate → List Call
  | [] => []
  | candidate :: tail =>
      if checkpointExtension candidate.path then
        .checkpointIsFile candidate.path :: checkpointFileCalls tail
      else checkpointFileCalls tail

def finishCheckpoints (request : Nat) (candidates : List CheckpointCandidate) (state : State) : Result :=
  let checked := { state with calls := state.calls ++ checkpointFileCalls candidates }
  match filterCheckpoints candidates with
  | [] => rejected checked .noCheckpoint
  | path :: paths => ⟨appendLoop request 0 (path :: paths) checked, none⟩

def registerCheckpoint (root : Text) (request : Nat) (input : CheckpointInput) (state : State) : Result :=
  match input.parameter with
  | .missing | .nonText => rejected state .noCheckpoint
  | .text path =>
      if blankCheckpoint path then rejected state .noCheckpoint
      else
        let target := checkpointPath root path
        let checked := recordCall state (.checkpointExists target)
        if input.targetExists then
          finishCheckpoints request [⟨target, input.targetIsFile⟩] checked
        else
          let called := recordCall checked (.checkpointGlob target)
          match input.glob with
          | .failed => rejected called .checkpointGlob
          | .matches candidates => finishCheckpoints request candidates called

/-- Repaired ordinary DCP initialization; no inherited two-glob registration call. -/
def initializeDcp (cfg : RootConfig) (input : CheckpointInput) : Result :=
  match prepareRoot cfg with
  | .error reason => rejected emptyState reason
  | .ok root => registerCheckpoint root 0 input emptyState

def tclSpecial (c : Char) : Bool :=
  c == '\\' || c == '$' || c == '[' || c == ']' || c == Char.ofNat 34

def tclEscape : Text → Text
  | [] => []
  | c :: cs => if tclSpecial c then '\\' :: c :: tclEscape cs else c :: tclEscape cs

/-- Decoder for bodies emitted by helpers.tcl_word, not an arbitrary Tcl evaluator. -/
def tclLiteralBody : Text → Text
  | [] => []
  | '\\' :: c :: cs => c :: tclLiteralBody cs
  | c :: cs => c :: tclLiteralBody cs

def tclWord (path : Text) : Text := [Char.ofNat 34] ++ tclEscape path ++ [Char.ofNat 34]

def tclSingleList (path : Text) : Text := "[list ".toList ++ tclWord path ++ "]".toList

inductive BackendMode where
  | project
  | partition
  | nonproject
  deriving DecidableEq

def checkpointCommand (mode : BackendMode) (path : Text) : Text :=
  let command := match mode with
    | .project => "import_files -force "
    | .partition => "import_files -force -of_objects [get_reconfig_modules user_top-toolflow] "
    | .nonproject => "add_files "
  command.toList ++ tclSingleList path

def posixBasename (path : Text) : Text :=
  path.foldl (fun acc c => if c = '/' then [] else acc ++ [c]) []

/-- splitext ignores leading basename dots, even though endswith accepts .dcp. -/
def backendCheckpointExtension (path : Text) : Bool :=
  let base := posixBasename path
  checkpointExtension path && (base.take (base.length - 4)).any (fun c => c != '.')

inductive BackendProbe where
  | isDirectory (path : Text)
  | listDirectory (path : Text)
  deriving DecidableEq

structure BackendPlan where
  probes : List BackendProbe
  commands : List Text
  deriving DecidableEq

/-- Checkpoint projection of the backend dispatch; other extension readers are external. -/
def checkpointBackend (mode : BackendMode) (path : Text) (isDirectory : Bool)
    (entries : List Text) : BackendPlan :=
  match mode with
  | .project | .partition => ⟨[], [checkpointCommand mode path]⟩
  | .nonproject =>
      let paths := if isDirectory then entries.map (checkpointPath path) else [path]
      let probes := [.isDirectory path] ++ if isDirectory then [.listDirectory path] else []
      ⟨probes, (paths.filter backendCheckpointExtension).map (checkpointCommand .nonproject)⟩

/-- General add_source history: stop at the first error; request IDs are history positions. -/
def runHistory (root : Text) (request : Nat) (inputs : List Input) (state : State) : Result :=
  match inputs with
  | [] => ⟨state, none⟩
  | input :: tail =>
      let result := executeAddSource root request input state
      match result.failure with
      | some _ => result
      | none => runHistory root (request + 1) tail result.state

structure SuccessfulInput where
  path : Text
  diagnostic : List Text
  registration : List Text
  deriving DecidableEq

def SuccessfulInput.toInput (input : SuccessfulInput) : Input :=
  ⟨.text input.path, .matches input.diagnostic, true, .matches input.registration⟩

structure Interface where
  ports : List Text
  parameters : List Text
  evaluatesParameter : Bool
  storedDefault : Option Text
  maskType : Text
  tag : Text
  children : List Text
  wires : List (Text × Text)
  deriving DecidableEq

def interface : Interface :=
  ⟨[], ["dcp_file".toList], false, none, "ip".toList, "xps:dcp".toList, [], []⟩

structure Hooks where
  requires : List Text
  provides : List Text
  exclusiveRequires : List Text
  ips : List Text
  children : List Text
  constraints : List Text
  tcl : List (Text × List Text)
  customHdl : List (Text × Text)
  buildDirSources : List (Text × Text)
  xsct : Option (List Text)
  deviceTree : Option Text
  templateProject : Option Text
  platformSupport : Text
  deriving DecidableEq

def hooks : Hooks := ⟨[], [], [], [], [], [], [], [], [], none, none, none, "all".toList⟩

def supports (_platform : Text) : Bool := true
def drc : Unit := ()

def modifyTop {α : Type} (top : α) : α := top
def modifyBlockDesign {α : Type} (design : α) : α := design
def finalizeTop {α : Type} (top : α) : α := top

theorem interface_no_ports : interface.ports = [] ∧ interface.children = [] ∧ interface.wires = [] :=
  ⟨rfl, rfl, rfl⟩

end Casper.Blocks.Dcp
