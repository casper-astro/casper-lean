import CasperLean.Blocks.DcpModel

namespace Casper.Blocks.Dcp

/-- Independent mathematical suffix specification for rstrip('/'). -/
def TrimSpec (raw root : Text) : Prop :=
  ∃ count, raw = root ++ List.replicate count '/' ∧
    (root = [] ∨ ∃ prior last, root = prior ++ [last] ∧ last ≠ '/')

/-- Denotational path contract, expressed by the first-character observation. -/
def specifiedPath (root path : Text) : Text :=
  if path.head? = some '/' then path else root ++ ['/'] ++ path

/-- Independent ordered occurrence list, not an execution of the append loop. -/
def recorded (request position : Nat) : List Text → List Occurrence
  | [] => []
  | path :: tail => ⟨request, position, path⟩ :: recorded request (position + 1) tail

def erase (sources : List Occurrence) : List Text := sources.map Occurrence.path

/-- Direct output clauses; this definition does not call the executable registration code. -/
def specifiedText (root path : Text) (request : Nat) (input : Input) (before : State) : Result :=
  let pattern := specifiedPath root path
  match input.diagnostic with
  | .failed =>
      ⟨{ before with calls := before.calls ++ [.firstGlob pattern] }, some .diagnosticGlob⟩
  | .matches diagnostic =>
      if input.printOK then
        match input.registration with
        | .failed =>
            ⟨⟨before.sources,
               before.diagnostics ++ [⟨path, diagnostic⟩],
               before.calls ++ [.firstGlob pattern, .print path diagnostic, .secondGlob pattern]⟩,
              some .registrationGlob⟩
        | .matches paths =>
            ⟨⟨before.sources ++ recorded request 0 paths,
               before.diagnostics ++ [⟨path, diagnostic⟩],
               before.calls ++ [.firstGlob pattern, .print path diagnostic, .secondGlob pattern]⟩,
              none⟩
      else
        ⟨{ before with calls := before.calls ++ [.firstGlob pattern, .print path diagnostic] },
          some .diagnosticPrint⟩

def specifiedRegistration (root : Text) (request : Nat) (input : Input) (before : State) : Result :=
  match input.parameter with
  | .missing => ⟨before, some .missingParameter⟩
  | .nonText => ⟨before, some .nonTextParameter⟩
  | .text path => specifiedText root path request input before

/-- Independent POSIX join cases used by the repaired initializer and directory reader. -/
def specifiedCheckpointPath (root path : Text) : Text :=
  if path.head? = some '/' ∨ root = [] then path
  else if root.getLast? = some '/' then root ++ path else root ++ ['/'] ++ path

def specifiedCheckpointMatches (candidates : List CheckpointCandidate) : List Text :=
  (candidates.filter (fun c => checkpointExtension c.path && c.isFile)).map CheckpointCandidate.path

def specifiedCheckpointCalls (candidates : List CheckpointCandidate) : List Call :=
  (candidates.filter (fun c => checkpointExtension c.path)).map (fun c => Call.checkpointIsFile c.path)

def specifiedCheckpointFinish (request : Nat) (candidates : List CheckpointCandidate)
    (before : State) : Result :=
  let paths := specifiedCheckpointMatches candidates
  ⟨⟨before.sources ++ recorded request 0 paths, before.diagnostics,
      before.calls ++ specifiedCheckpointCalls candidates⟩,
    if paths = [] then some .noCheckpoint else none⟩

/-- Direct branch specification: no call to registerCheckpoint or its append/filter loops. -/
def specifiedCheckpoint (root : Text) (request : Nat) (input : CheckpointInput) (before : State) : Result :=
  match input.parameter with
  | .missing | .nonText => ⟨before, some .noCheckpoint⟩
  | .text path =>
      if blankCheckpoint path then ⟨before, some .noCheckpoint⟩
      else
        let target := specifiedCheckpointPath root path
        if input.targetExists then
          specifiedCheckpointFinish request [⟨target, input.targetIsFile⟩]
            { before with calls := before.calls ++ [.checkpointExists target] }
        else
          match input.glob with
          | .failed =>
              ⟨{ before with calls := before.calls ++ [.checkpointExists target, .checkpointGlob target] },
                some .checkpointGlob⟩
          | .matches candidates =>
              specifiedCheckpointFinish request candidates
                { before with calls := before.calls ++ [.checkpointExists target, .checkpointGlob target] }

def CheckpointConfigurationClass (root : Text) (input : CheckpointInput) : Nat :=
  match input.parameter with
  | .missing => 0
  | .nonText => 1
  | .text path =>
      if blankCheckpoint path then 2
      else if input.targetExists then
        if checkpointExtension (checkpointPath root path) && input.targetIsFile then 3 else 4
      else match input.glob with
        | .failed => 5
        | .matches candidates => if specifiedCheckpointMatches candidates = [] then 6 else 7

/-- Complete repaired constructor contract: normalized root and every observed branch. -/
def FamilyContract (cfg : RootConfig) (input : CheckpointInput) (result : Result) : Prop :=
  match cfg.explicitRoot, cfg.environmentRoot with
  | none, none => result = ⟨emptyState, some .missingRoot⟩
  | some raw, _ | none, some raw =>
      ∃ root, TrimSpec raw root ∧
        if cfg.isDirectory then result = specifiedCheckpoint root 0 input emptyState
        else result = ⟨emptyState, some .invalidRoot⟩

/-- Independent fail-stop fold over the denotational registration specification. -/
def specifiedHistory (root : Text) (request : Nat) (inputs : List Input) (before : State) : Result :=
  match inputs with
  | [] => ⟨before, none⟩
  | input :: tail =>
      let result := specifiedRegistration root request input before
      match result.failure with
      | some _ => result
      | none => specifiedHistory root (request + 1) tail result.state

def historyEvents (request : Nat) : List SuccessfulInput → List Occurrence
  | [] => []
  | input :: tail => recorded request 0 input.registration ++ historyEvents (request + 1) tail

/-- Exact branch partition after the root has passed its own earlier validation. -/
def ConfigurationClass (input : Input) : Nat :=
  match input.parameter with
  | .missing => 0
  | .nonText => 1
  | .text _ =>
      match input.diagnostic with
      | .failed => 2
      | .matches _ =>
          if input.printOK then
            match input.registration with
            | .failed => 4
            | .matches [] => 5
            | .matches (_ :: _) => 6
          else 3

theorem recorded_nil (request position : Nat) : recorded request position [] = [] := rfl

end Casper.Blocks.Dcp
