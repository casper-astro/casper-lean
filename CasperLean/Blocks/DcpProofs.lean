import CasperLean.Blocks.DcpSpec
import CasperLean.Core.Ports

namespace Casper.Blocks.Dcp

theorem trimRight_spec (raw : Text) : TrimSpec raw (trimRight raw) := by
  induction raw with
  | nil => exact ⟨0, rfl, Or.inl rfl⟩
  | cons c cs ih =>
      rcases ih with ⟨count, parts, ending⟩
      by_cases drop : c = '/' ∧ trimRight cs = []
      · rcases drop with ⟨rfl, empty⟩
        have trimmed : trimRight ('/' :: cs) = [] := by simp [trimRight, empty]
        have suffix : cs = List.replicate count '/' := by simpa [empty] using parts
        refine ⟨count + 1, ?_, Or.inl trimmed⟩
        rw [trimmed]
        simp [suffix, List.replicate_succ]
      · refine ⟨count, ?_, ?_⟩
        · simpa only [trimRight, ite_eq_right drop, List.cons_append] using congrArg (List.cons c) parts
        · simp only [trimRight, ite_eq_right drop]
          rcases ending with empty | ⟨prior, last, ending, nonSlash⟩
          · right
            refine ⟨[], c, ?_, ?_⟩
            · simp [empty]
            · intro slash
              exact drop ⟨slash, empty⟩
          · right
            exact ⟨c :: prior, last, by simp [ending], nonSlash⟩

theorem path_correct (root path : Text) : resolvePath root path = specifiedPath root path := by
  cases path with
  | nil => simp [resolvePath, specifiedPath]
  | cons c cs =>
      by_cases slash : c = '/'
      · subst c
        simp [resolvePath, specifiedPath]
      · simp [resolvePath, specifiedPath, slash]

theorem appendLoop_correct (request position : Nat) (paths : List Text) (before : State) :
    appendLoop request position paths before =
      { before with sources := before.sources ++ recorded request position paths } := by
  induction paths generalizing position before with
  | nil => simp [appendLoop, recorded]
  | cons path tail ih => simp [appendLoop, recorded, ih, List.append_assoc]

theorem erase_recorded (request position : Nat) (paths : List Text) :
    erase (recorded request position paths) = paths := by
  induction paths generalizing position with
  | nil => rfl
  | cons path tail ih =>
      change path :: erase (recorded request (position + 1) tail) = path :: tail
      rw [ih]

theorem recorded_length (request position : Nat) (paths : List Text) :
    (recorded request position paths).length = paths.length := by
  induction paths generalizing position with
  | nil => rfl
  | cons path tail ih => simp [recorded, ih]

/-- Every emitted occurrence has exactly the source input's index and payload. -/
theorem occurrence_identity (request position : Nat) (paths : List Text) (index : Nat) :
    (recorded request position paths)[index]? =
      paths[index]?.map (fun path => Occurrence.mk request (position + index) path) := by
  induction paths generalizing position index with
  | nil => simp [recorded]
  | cons path tail ih =>
      cases index with
      | zero => simp [recorded]
      | succ index => simp [recorded, ih, Nat.add_comm, Nat.add_left_comm]

theorem registration_correct (root : Text) (request : Nat) (input : Input) (before : State) :
    executeAddSource root request input before = specifiedRegistration root request input before := by
  rcases input with ⟨parameter, diagnostic, printOK, registration⟩
  cases parameter with
  | missing => rfl
  | nonText => rfl
  | text path =>
      cases diagnostic <;> cases printOK <;> cases registration <;>
        simp [executeAddSource, specifiedRegistration, specifiedText, runText, afterDiagnostic,
          afterPrint, recordCall, recordDiagnostic, rejected, appendLoop_correct,
          path_correct, List.append_assoc]

theorem checkpoint_path_correct (root path : Text) :
    checkpointPath root path = specifiedCheckpointPath root path := by
  by_cases absolute : path.head? = some '/' <;>
    by_cases empty : root = [] <;>
    simp [checkpointPath, specifiedCheckpointPath, absolute, empty]

theorem checkpoint_filter_correct (candidates : List CheckpointCandidate) :
    filterCheckpoints candidates = specifiedCheckpointMatches candidates := by
  induction candidates with
  | nil => rfl
  | cons candidate tail ih =>
      simp only [filterCheckpoints, specifiedCheckpointMatches, List.filter_cons]
      split <;> simp_all [specifiedCheckpointMatches]

theorem checkpoint_file_calls_correct (candidates : List CheckpointCandidate) :
    checkpointFileCalls candidates = specifiedCheckpointCalls candidates := by
  induction candidates with
  | nil => rfl
  | cons candidate tail ih =>
      simp only [checkpointFileCalls, specifiedCheckpointCalls, List.filter_cons]
      split <;> simp_all [specifiedCheckpointCalls]

theorem checkpoint_finish_correct (request : Nat) (candidates : List CheckpointCandidate) (before : State) :
    finishCheckpoints request candidates before = specifiedCheckpointFinish request candidates before := by
  simp only [finishCheckpoints, checkpoint_filter_correct, checkpoint_file_calls_correct]
  cases paths : specifiedCheckpointMatches candidates with
  | nil => simp [specifiedCheckpointFinish, paths, rejected, recorded]
  | cons path tail => simp [specifiedCheckpointFinish, paths, appendLoop_correct]

theorem checkpoint_registration_correct (root : Text) (request : Nat) (input : CheckpointInput) (before : State) :
    registerCheckpoint root request input before = specifiedCheckpoint root request input before := by
  rcases input with ⟨parameter, existsFlag, isFile, glob⟩
  cases parameter <;> cases existsFlag <;> cases glob <;>
    simp [registerCheckpoint, specifiedCheckpoint, rejected, recordCall, checkpoint_path_correct,
      checkpoint_finish_correct, List.append_assoc]

/-- All root/parameter/observation branches are quantified; no output-correctness premise. -/
theorem family_contract (cfg : RootConfig) (input : CheckpointInput) :
    FamilyContract cfg input (initializeDcp cfg input) := by
  cases explicit : cfg.explicitRoot with
  | none =>
      cases environment : cfg.environmentRoot with
      | none => simp [FamilyContract, initializeDcp, prepareRoot, explicit, environment, rejected]
      | some raw =>
          simp only [FamilyContract, explicit, environment]
          refine ⟨trimRight raw, trimRight_spec raw, ?_⟩
          cases directory : cfg.isDirectory <;>
            simp [initializeDcp, prepareRoot, checkRoot, explicit, environment, directory,
              rejected, checkpoint_registration_correct]
  | some raw =>
      simp only [FamilyContract, explicit]
      refine ⟨trimRight raw, trimRight_spec raw, ?_⟩
      cases directory : cfg.isDirectory <;>
        simp [initializeDcp, prepareRoot, checkRoot, explicit, directory, rejected, checkpoint_registration_correct]

theorem initialization_correct (cfg : RootConfig) (input : CheckpointInput) (root : Text)
    (prepared : prepareRoot cfg = .ok root) :
    initializeDcp cfg input = specifiedCheckpoint root 0 input emptyState := by
  simp [initializeDcp, prepared, checkpoint_registration_correct]

theorem history_correct (root : Text) (request : Nat) (inputs : List Input) (before : State) :
    runHistory root request inputs before = specifiedHistory root request inputs before := by
  induction inputs generalizing request before with
  | nil => rfl
  | cons input tail ih =>
      simp only [runHistory, specifiedHistory, registration_correct]
      split <;> simp_all

theorem successful_registration (root : Text) (request : Nat) (input : SuccessfulInput) (before : State) :
    (executeAddSource root request input.toInput before).failure = none ∧
    (executeAddSource root request input.toInput before).state.sources =
      before.sources ++ recorded request 0 input.registration := by
  simp [registration_correct, specifiedRegistration, specifiedText, SuccessfulInput.toInput]

/-- All finite successful histories terminate and deliver every registered occurrence. -/
theorem productive_history (root : Text) (request : Nat) (inputs : List SuccessfulInput) (before : State) :
    (runHistory root request (inputs.map SuccessfulInput.toInput) before).failure = none ∧
    (runHistory root request (inputs.map SuccessfulInput.toInput) before).state.sources =
      before.sources ++ historyEvents request inputs := by
  induction inputs generalizing request before with
  | nil => simp [runHistory, historyEvents]
  | cons input tail ih =>
      have step := successful_registration root request input before
      simp only [List.map_cons, runHistory, step.1]
      have rest := ih (request + 1) (executeAddSource root request input.toInput before).state
      constructor
      · exact rest.1
      · simpa [historyEvents, step.2, List.append_assoc] using rest.2

theorem registration_erasure (root : Text) (request : Nat) (input : SuccessfulInput) (before : State) :
    erase (executeAddSource root request input.toInput before).state.sources =
      erase before.sources ++ input.registration := by
  rw [(successful_registration root request input before).2]
  simp only [erase, List.map_append]
  exact congrArg (List.append (erase before.sources)) (erase_recorded request 0 input.registration)

theorem erase_append (left right : List Occurrence) :
    erase (left ++ right) = erase left ++ erase right := by simp [erase]

theorem historyEvents_append (request : Nat) (left right : List SuccessfulInput) :
    historyEvents request (left ++ right) =
      historyEvents request left ++ historyEvents (request + left.length) right := by
  induction left generalizing request with
  | nil => simp [historyEvents]
  | cons input tail ih =>
      simp [historyEvents, ih, List.append_assoc, Nat.add_comm, Nat.add_left_comm]

theorem erase_historyEvents (request : Nat) (inputs : List SuccessfulInput) :
    erase (historyEvents request inputs) = (inputs.map SuccessfulInput.registration).flatten := by
  induction inputs generalizing request with
  | nil => rfl
  | cons input tail ih => simp [historyEvents, erase_append, erase_recorded, ih]

theorem history_erasure (root : Text) (request : Nat) (inputs : List SuccessfulInput) (before : State) :
    erase (runHistory root request (inputs.map SuccessfulInput.toInput) before).state.sources =
      erase before.sources ++ (inputs.map SuccessfulInput.registration).flatten := by
  rw [(productive_history root request inputs before).2, erase_append, erase_historyEvents]

theorem history_prefix_consistency (root : Text) (request : Nat) (prior suffix : List Input)
    (before : State) (success : (runHistory root request prior before).failure = none) :
    runHistory root request (prior ++ suffix) before =
      runHistory root (request + prior.length) suffix (runHistory root request prior before).state := by
  induction prior generalizing request before with
  | nil => simp [runHistory]
  | cons input tail ih =>
      cases branch : (executeAddSource root request input before).failure with
      | some reason => simp [runHistory, branch] at success
      | none =>
          simp only [List.cons_append, runHistory, branch]
          have tailSuccess :
              (runHistory root (request + 1) tail (executeAddSource root request input before).state).failure = none := by
            simpa [runHistory, branch] using success
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            ih (request + 1) (executeAddSource root request input before).state tailSuccess

theorem configurations_exhaustive (input : Input) :
    ConfigurationClass input = 0 ∨ ConfigurationClass input = 1 ∨
    ConfigurationClass input = 2 ∨ ConfigurationClass input = 3 ∨
    ConfigurationClass input = 4 ∨ ConfigurationClass input = 5 ∨ ConfigurationClass input = 6 := by
  rcases input with ⟨parameter, diagnostic, printOK, registration⟩
  cases parameter <;> cases diagnostic <;> cases printOK <;> cases registration <;>
    simp [ConfigurationClass] <;> split <;> simp_all

theorem root_validation_priority (cfg : RootConfig) (input : CheckpointInput) (reason : Failure)
    (badRoot : prepareRoot cfg = .error reason) :
    initializeDcp cfg input = ⟨emptyState, some reason⟩ := by
  simp [initializeDcp, badRoot, rejected]

theorem missing_parameter_priority (root : Text) (request : Nat) (diagnostic registration : GlobReply)
    (printOK : Bool) (before : State) :
    executeAddSource root request ⟨.missing, diagnostic, printOK, registration⟩ before =
      ⟨before, some .missingParameter⟩ := rfl

theorem nontext_parameter_rejected (root : Text) (request : Nat) (diagnostic registration : GlobReply)
    (printOK : Bool) (before : State) :
    executeAddSource root request ⟨.nonText, diagnostic, printOK, registration⟩ before =
      ⟨before, some .nonTextParameter⟩ := rfl

theorem diagnostic_independence (root path : Text) (request : Nat) (a b paths : List Text) (before : State) :
    (executeAddSource root request (SuccessfulInput.toInput ⟨path, a, paths⟩) before).state.sources =
      (executeAddSource root request (SuccessfulInput.toInput ⟨path, b, paths⟩) before).state.sources := by
  simp [registration_correct, specifiedRegistration, specifiedText, SuccessfulInput.toInput]

theorem failed_registration_preserves_prefix (root path : Text) (request : Nat)
    (diagnostic : List Text) (before : State) :
    (executeAddSource root request ⟨.text path, .matches diagnostic, true, .failed⟩ before).state.sources =
      before.sources := by
  simp [registration_correct, specifiedRegistration, specifiedText]

theorem print_failure_precedes_second_glob (root path : Text) (request : Nat)
    (diagnostic : List Text) (registration : GlobReply) (before : State) :
    executeAddSource root request ⟨.text path, .matches diagnostic, false, registration⟩ before =
      ⟨{ before with calls := before.calls ++
        [.firstGlob (specifiedPath root path), .print path diagnostic] },
        some .diagnosticPrint⟩ := by
  simp [registration_correct, specifiedRegistration, specifiedText]

/-- Productive witness for every literal path and every finite result list, including zero size. -/
theorem productive_witness (root path : Text) (paths : List Text) :
    ∃ input : Input,
      input.parameter = .text path ∧
      (executeAddSource root 0 input emptyState).failure = none ∧
      erase (executeAddSource root 0 input emptyState).state.sources = paths := by
  refine ⟨SuccessfulInput.toInput ⟨path, [], paths⟩, rfl, ?_, ?_⟩
  · exact (successful_registration root 0 ⟨path, [], paths⟩ emptyState).1
  · simpa [erase, emptyState] using registration_erasure root 0 ⟨path, [], paths⟩ emptyState

theorem explicit_root_witness :
    prepareRoot ⟨some "hdl/".toList, none, true⟩ = .ok "hdl".toList := rfl

theorem environment_root_witness :
    prepareRoot ⟨none, some "hdl/".toList, true⟩ = .ok "hdl".toList := rfl

theorem duplicate_payloads_keep_distinct_occurrences (path : Text) :
    recorded 0 0 [path, path] = [⟨0, 0, path⟩, ⟨0, 1, path⟩] ∧
    (Occurrence.mk 0 0 path) ≠ (Occurrence.mk 0 1 path) := by
  constructor
  · rfl
  · intro equal
    have positions := congrArg Occurrence.position equal
    exact Nat.zero_ne_one positions

theorem absolute_path_ignores_root (left right tail : Text) :
    resolvePath left ('/' :: tail) = resolvePath right ('/' :: tail) := rfl

theorem relative_empty_path (root : Text) : resolvePath root [] = root ++ ['/'] := rfl

theorem relative_dot_is_not_normalized :
    resolvePath "hdl".toList "../custom.txt".toList = "hdl/../custom.txt".toList := by decide

theorem slash_only_root_is_empty (count : Nat) : trimRight (List.replicate count '/') = [] := by
  induction count with
  | zero => rfl
  | succ count ih => simp [List.replicate_succ, trimRight, ih]

theorem no_stored_default : interface.storedDefault = none ∧ interface.evaluatesParameter = false :=
  ⟨rfl, rfl⟩

theorem checkpoint_empty_rejected (request : Nat) (candidates : List CheckpointCandidate) (before : State)
    (empty : specifiedCheckpointMatches candidates = []) :
    (finishCheckpoints request candidates before).failure = some .noCheckpoint ∧
    (finishCheckpoints request candidates before).state.sources = before.sources := by
  simp [checkpoint_finish_correct, specifiedCheckpointFinish, empty, recorded]

theorem checkpoint_success_iff_nonempty (request : Nat) (candidates : List CheckpointCandidate) (before : State) :
    (finishCheckpoints request candidates before).failure = none ↔
      specifiedCheckpointMatches candidates ≠ [] := by
  simp [checkpoint_finish_correct, specifiedCheckpointFinish]

theorem checkpoint_successful_append (request : Nat) (candidates : List CheckpointCandidate) (before : State)
    (nonempty : specifiedCheckpointMatches candidates ≠ []) :
    (finishCheckpoints request candidates before).failure = none ∧
    (finishCheckpoints request candidates before).state.sources =
      before.sources ++ recorded request 0 (specifiedCheckpointMatches candidates) ∧
    (finishCheckpoints request candidates before).state.diagnostics = before.diagnostics := by
  simp [checkpoint_finish_correct, specifiedCheckpointFinish, nonempty]

theorem checkpoint_filter_membership (path : Text) (candidates : List CheckpointCandidate) :
    path ∈ specifiedCheckpointMatches candidates ↔
      ∃ candidate ∈ candidates, candidate.path = path ∧
        checkpointExtension candidate.path = true ∧ candidate.isFile = true := by
  constructor
  · intro present
    obtain ⟨candidate, selected, same⟩ := List.mem_map.mp present
    obtain ⟨member, accepted⟩ := List.mem_filter.mp selected
    have both : checkpointExtension candidate.path = true ∧ candidate.isFile = true := by
      simpa using accepted
    exact ⟨candidate, member, same, both.1, both.2⟩
  · rintro ⟨candidate, member, same, suffix, file⟩
    apply List.mem_map.mpr
    exact ⟨candidate, List.mem_filter.mpr ⟨member, by simp [suffix, file]⟩, same⟩

theorem checkpoint_exact_path_precedes_glob (root path : Text) (request : Nat) (isFile : Bool)
    (left right : CheckpointGlob) (before : State) :
    registerCheckpoint root request ⟨.text path, true, isFile, left⟩ before =
      registerCheckpoint root request ⟨.text path, true, isFile, right⟩ before := by
  simp [registerCheckpoint]

theorem checkpoint_invalid_parameter (root : Text) (request : Nat) (existsFlag isFile : Bool)
    (glob : CheckpointGlob) (before : State) :
    registerCheckpoint root request ⟨.missing, existsFlag, isFile, glob⟩ before = rejected before .noCheckpoint ∧
    registerCheckpoint root request ⟨.nonText, existsFlag, isFile, glob⟩ before = rejected before .noCheckpoint :=
  ⟨rfl, rfl⟩

theorem checkpoint_blank_rejected (root path : Text) (request : Nat) (existsFlag isFile : Bool)
    (glob : CheckpointGlob) (before : State) (blank : blankCheckpoint path = true) :
    registerCheckpoint root request ⟨.text path, existsFlag, isFile, glob⟩ before = rejected before .noCheckpoint := by
  simp [registerCheckpoint, blank]

theorem checkpoint_configurations_exhaustive (root : Text) (input : CheckpointInput) :
    CheckpointConfigurationClass root input < 8 := by
  rcases input with ⟨parameter, existsFlag, isFile, glob⟩
  cases parameter <;> cases existsFlag <;> cases glob <;>
    simp [CheckpointConfigurationClass] <;> split <;> simp_all <;> split <;> simp_all

theorem productive_initialization (cfg : RootConfig) (root path : Text)
    (candidates : List CheckpointCandidate) (prepared : prepareRoot cfg = .ok root)
    (nonblank : blankCheckpoint path = false) (nonempty : specifiedCheckpointMatches candidates ≠ []) :
    let input : CheckpointInput := ⟨.text path, false, false, .matches candidates⟩
    (initializeDcp cfg input).failure = none ∧
    erase (initializeDcp cfg input).state.sources = specifiedCheckpointMatches candidates := by
  simp [initializeDcp, prepared, checkpoint_registration_correct, specifiedCheckpoint,
    nonblank, specifiedCheckpointFinish, nonempty, emptyState, erase_recorded]

theorem checkpoint_filter_order (left right : List CheckpointCandidate) :
    specifiedCheckpointMatches (left ++ right) =
      specifiedCheckpointMatches left ++ specifiedCheckpointMatches right := by
  simp [specifiedCheckpointMatches]

theorem tcl_escape_roundtrip (path : Text) : tclLiteralBody (tclEscape path) = path := by
  induction path with
  | nil => rfl
  | cons c cs ih =>
      by_cases special : tclSpecial c = true
      · simp [tclEscape, special, tclLiteralBody, ih]
      · have nonSlash : c ≠ '\\' := by
          intro equal
          subst c
          simp [tclSpecial] at special
        simp [tclEscape, special, tclLiteralBody, nonSlash, ih]

theorem nonproject_checkpoint_full_path (path : Text) (entries : List Text)
    (extension : backendCheckpointExtension path = true) :
    checkpointBackend .nonproject path false entries =
      ⟨[.isDirectory path], ["add_files ".toList ++ tclSingleList path]⟩ := by
  simp [checkpointBackend, extension, checkpointCommand]

theorem project_checkpoint_single_list (path : Text) (directory : Bool) (entries : List Text) :
    checkpointBackend .project path directory entries =
      ⟨[], ["import_files -force ".toList ++ "[list ".toList ++ tclWord path ++ "]".toList]⟩ ∧
    checkpointBackend .partition path directory entries =
      ⟨[], ["import_files -force -of_objects [get_reconfig_modules user_top-toolflow] ".toList ++
        "[list ".toList ++ tclWord path ++ "]".toList]⟩ ∧
    tclLiteralBody (tclEscape path) = path := by
  simp [checkpointBackend, checkpointCommand, tclSingleList, tcl_escape_roundtrip]

theorem directory_checkpoint_full_paths (directory : Text) (entries : List Text) :
    (checkpointBackend .nonproject directory true entries).commands =
      ((entries.map (checkpointPath directory)).filter backendCheckpointExtension).map
        (checkpointCommand .nonproject) := rfl

theorem dotfile_dispatch_boundary : checkpointExtension ".dcp".toList = true ∧
    backendCheckpointExtension ".dcp".toList = false := by decide

theorem whitespace_not_trimmed :
    checkpointPath "hdl".toList " name with spaces.DCP".toList =
      "hdl/ name with spaces.DCP".toList := by decide

theorem empty_root_join : checkpointPath [] "design.dcp".toList = "design.dcp".toList := by decide

theorem deferred_mask_label : interface.maskType = "ip".toList := rfl

theorem inherited_hooks {α : Type} (top : α) :
    hooks.requires = [] ∧ hooks.provides = [] ∧ hooks.exclusiveRequires = [] ∧
    hooks.ips = [] ∧ hooks.children = [] ∧ hooks.constraints = [] ∧ hooks.tcl = [] ∧
    hooks.customHdl = [] ∧ hooks.buildDirSources = [] ∧ hooks.xsct = none ∧ hooks.deviceTree = none ∧
    hooks.templateProject = none ∧ hooks.platformSupport = "all".toList ∧
    modifyTop top = top ∧ modifyBlockDesign top = top ∧ finalizeTop top = top := by
  repeat constructor

end Casper.Blocks.Dcp

namespace Casper.Blocks.Dcp
namespace Simulink

def platform : Casper.Simulink.PlatformBlock where
  family := "dcp"
  kind := "checkpoint"
  notes := "Resolve the root directory and register the design checkpoint."

theorem contract (cfg : RootConfig) (input : CheckpointInput) :
    FamilyContract cfg input (initializeDcp cfg input) :=
  family_contract cfg input

end Simulink
end Casper.Blocks.Dcp
