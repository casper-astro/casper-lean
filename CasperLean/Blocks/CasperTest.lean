import Std

/-! Resolved argument, mask and session semantics of the test launcher. -/
namespace CasperLean.Blocks.CasperTest

structure Config where
  testsLocation : String
  testsFile : String
  testType : String
  subsection : String
  block : String
  stopFirstFail : String
  deriving DecidableEq

def initializerDefaults : Config :=
  ⟨"/opt/casper_git_devel/casper_library/Tests", "tester_input.txt", "unit",
    "Misc", "adder_tree", "on"⟩

def maskDefaults : Config :=
  ⟨"/opt/casper_git_devel/casper_library/Tests", "tester_input.txt",
    "section from block", "Downconverter", "lo_osc", "on"⟩

structure Overrides where
  testsLocation : Option String := none
  testsFile : Option String := none
  testType : Option String := none
  subsection : Option String := none
  block : Option String := none
  stopFirstFail : Option String := none

def resolve (o : Overrides) : Config :=
  ⟨o.testsLocation.getD initializerDefaults.testsLocation,
   o.testsFile.getD initializerDefaults.testsFile,
   o.testType.getD initializerDefaults.testType,
   o.subsection.getD initializerDefaults.subsection,
   o.block.getD initializerDefaults.block,
   o.stopFirstFail.getD initializerDefaults.stopFirstFail⟩

def maskOverrides (c : Config) : Overrides :=
  ⟨some c.testsLocation, some c.testsFile, some c.testType,
   some c.subsection, some c.block, some c.stopFirstFail⟩

def parameterNames : List String :=
  ["tests_location", "tests_file", "test_type", "subsection", "block", "stop_first_fail"]

def menuModes : List String := ["all", "section", "section from block", "unit"]

def signalInputs : List String := []
def signalOutputs : List String := []
def signalChildren : List String := []

structure Invocation where
  testsFile : String
  testType : String
  subsection : String
  block : String
  stopFirstFail : String
  deriving DecidableEq

def invocation (c : Config) : Invocation :=
  ⟨c.testsFile, c.testType, c.subsection, c.block, c.stopFirstFail⟩

abbrev Pairs := List (String × String)

/-- Each level follows the first defaults cell of the preceding level.
    Missing on the entire chain represents the helper's NaN fallback. -/
def getVar (key : String) : List Pairs → Option String
  | [] => none
  | args :: defaults => (args.lookup key).or (getVar key defaults)

theorem lookup_step (q k v : String) (xs : Pairs) :
    ((k,v)::xs).lookup q = if q = k then some v else xs.lookup q := by
  by_cases h : q = k
  · simp [h]
  · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr h, ite_eq_right h]

theorem getVar_first_key (key value : String) (prior rest : Pairs) (defaults : List Pairs)
    (h : ∀ p ∈ prior, key ≠ p.1) :
    getVar key ((prior ++ (key, value) :: rest) :: defaults) = some value := by
  have hnone : prior.lookup key = none := List.lookup_eq_none_iff.mpr (by simpa using h)
  simp [getVar, List.lookup_append, hnone]

theorem getVar_value_collision (key other : String) (rest : Pairs) (defaults : List Pairs)
    (h : key ≠ other) :
    getVar key (((other, key) :: rest) :: defaults) = getVar key (rest :: defaults) := by
  simp [getVar, lookup_step, h]

theorem getVar_fallback (key : String) (args : Pairs) (defaults : List Pairs)
    (h : ∀ p ∈ args, key ≠ p.1) :
    getVar key (args :: defaults) = getVar key defaults ∧ getVar key [] = none := by
  have hnone : args.lookup key = none := List.lookup_eq_none_iff.mpr (by simpa using h)
  simp [getVar, hnone]

def resolveArgs (args : Pairs) : Config :=
  resolve ⟨getVar "tests_location" [args], getVar "tests_file" [args],
    getVar "test_type" [args], getVar "subsection" [args],
    getVar "block" [args], getVar "stop_first_fail" [args]⟩

def runnerArgs (c : Config) : Pairs :=
  [("tests_file", c.testsFile), ("test_type", c.testType), ("subsection", c.subsection),
   ("block", c.block), ("stop_first_fail", c.stopFirstFail)]

def callbackArgs (c : Config) : Pairs := ("tests_location", c.testsLocation) :: runnerArgs c

theorem resolveArgs_contract (args : Pairs) :
    resolveArgs args =
      ⟨(args.lookup "tests_location").getD "/opt/casper_git_devel/casper_library/Tests",
       (args.lookup "tests_file").getD "tester_input.txt",
       (args.lookup "test_type").getD "unit", (args.lookup "subsection").getD "Misc",
       (args.lookup "block").getD "adder_tree", (args.lookup "stop_first_fail").getD "on"⟩ := by
  simp [resolveArgs, getVar, resolve, initializerDefaults]

theorem forwarding_contract (c : Config) :
    resolveArgs (callbackArgs c) = c ∧
    invocation (resolveArgs (runnerArgs c)) =
      ⟨c.testsFile, c.testType, c.subsection, c.block, c.stopFirstFail⟩ := by
  exact ⟨rfl, rfl⟩

/-- Pairs zip MaskNames with current MaskValues. Values are text after
    mat2str for any non-character override. A duplicate name changes only once. -/
def writeFirst (key value : String) : Pairs → Pairs
  | [] => []
  | (name, old) :: rest =>
    if key = name then (name, value) :: rest else (name, old) :: writeFirst key value rest

def maskValues (current overrides : Pairs) : Pairs :=
  overrides.foldl (fun mask p => writeFirst p.1 p.2 mask) current

def unknownKeys (current overrides : Pairs) : List String :=
  (overrides.map Prod.fst).filter (fun k => (current.lookup k).isNone)

theorem writeFirst_names (k v : String) (m : Pairs) :
    (writeFirst k v m).map Prod.fst = m.map Prod.fst := by
  induction m with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨name, old⟩
    by_cases h : k = name <;> simp [writeFirst, h, ih]

theorem writeFirst_lookup (k v q : String) (m : Pairs) :
    (writeFirst k v m).lookup q =
      (m.lookup q).map (fun old => if k = q then v else old) := by
  induction m with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨name, old⟩
    by_cases h : k = name <;> by_cases e : q = name <;>
      simp_all [writeFirst, lookup_step, Ne.symm]

theorem mask_values_contract (m args : Pairs) (q : String) :
    (maskValues m args).map Prod.fst = m.map Prod.fst ∧
    (maskValues m args).lookup q =
      (m.lookup q).map (fun old => (args.reverse.lookup q).getD old) := by
  induction args generalizing m with
  | nil => simp [maskValues]
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    have h := ih (writeFirst k v m)
    constructor
    · exact h.1.trans (writeFirst_names _ _ _)
    · change (maskValues (writeFirst k v m) rest).lookup q = _
      rw [h.2, writeFirst_lookup, List.reverse_cons, List.lookup_append]
      cases rest.reverse.lookup q <;> by_cases he : q = k <;>
        simp [he, Ne.symm, Option.map_map, Function.comp_def]

theorem omitted_mask_preserved (m args : Pairs) (k : String)
    (h : ∀ p ∈ args, k ≠ p.1) :
    (maskValues m args).lookup k = m.lookup k := by
  have hn : args.reverse.lookup k = none := List.lookup_eq_none_iff.mpr (by simpa using h)
  simp [(mask_values_contract m args k).2, hn]

theorem unknown_mask_skipped (m args : Pairs) (k v : String) (h : m.lookup k = none) :
    maskValues m ((k,v)::args) = maskValues m args ∧
    unknownKeys m ((k,v)::args) = k :: unknownKeys m args := by
  have he : writeFirst k v m = m := by
    induction m with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨q, old⟩
      by_cases hk : k = q
      · simp [hk] at h
      · simp only [lookup_step, ite_eq_right hk] at h
        simp [writeFirst, hk, ih h]
  simp [maskValues, he, unknownKeys, h]

structure Session where
  originalPath : String := ""
  wasLoaded : Bool := false
  originalFile : String := ""
  parentDirty : Bool := false
  busDirty : Bool := false
  downDirty : Bool := false
  loadedAtExit : Bool := false

inductive Command where
  | log (message channel : String)
  | checkMask (expected : String)
  | resolveVariable (name value : String)
  | snapshotPath (path : String)
  | checkLoaded (name : String)
  | requireClean (name : String) (loadedAndDirty : Bool)
  | fileName (name : String)
  | armRestore
  | addPath (path : String)
  | closeSystem (name : String) (save : Bool)
  | testLibrary (arguments : Invocation)
  | loadSystem (name : String)
  | armPath (path : String)
  | setPath (path : String)
  deriving DecidableEq

def resolvedVariables (c : Config) : List Command :=
  [.resolveVariable "tests_location" c.testsLocation,
   .resolveVariable "tests_file" c.testsFile,
   .resolveVariable "test_type" c.testType,
   .resolveVariable "subsection" c.subsection,
   .resolveVariable "block" c.block,
   .resolveVariable "stop_first_fail" c.stopFirstFail]

inductive Reply where
  | returned
  | threw (message : String)
  deriving DecidableEq

structure Event where
  ordinal : Nat
  command : Command
  reply : Reply
  deriving DecidableEq

structure Trace where
  events : List Event
  exception : Option (Nat × String)
  deriving DecidableEq

abbrev Responses := Nat → Command → Reply

/- A primitive may fail at any invocation. A failure records an attempted
operation, not an assertion that the external operation had no partial effects. -/
def runCommands (responses : Responses) : Nat → List Command → Trace
  | _, [] => ⟨[], none⟩
  | n, cmd :: rest =>
    match responses n cmd with
    | .threw message => ⟨[⟨n, cmd, .threw message⟩], some (n, message)⟩
    | .returned =>
      let tail := runCommands responses (n + 1) rest
      ⟨⟨n, cmd, .returned⟩ :: tail.events, tail.exception⟩

/- Independent big-step effect specification. It contains no call to the
executable interpreter and requires the exact externally observed reply at each
step; no assumption states the desired final behavior. -/
inductive Executes (responses : Responses) : Nat → List Command → Trace → Prop where
  | done (n) : Executes responses n [] ⟨[], none⟩
  | failure (n cmd rest message) (h : responses n cmd = .threw message) :
      Executes responses n (cmd :: rest)
        ⟨[⟨n, cmd, .threw message⟩], some (n, message)⟩
  | success (n cmd rest tail) (h : responses n cmd = .returned)
      (ht : Executes responses (n + 1) rest tail) :
      Executes responses n (cmd :: rest)
        ⟨⟨n, cmd, .returned⟩ :: tail.events, tail.exception⟩

theorem runCommands_contract (responses : Responses) (n : Nat) (commands : List Command) :
    Executes responses n commands (runCommands responses n commands) := by
  induction commands generalizing n with
  | nil => exact Executes.done n
  | cons cmd rest ih =>
    cases h : responses n cmd with
    | threw message =>
      simpa [runCommands, h] using Executes.failure n cmd rest message h
    | returned =>
      simpa [runCommands, h] using
        Executes.success n cmd rest (runCommands responses (n + 1) rest) h (ih (n + 1))

theorem Executes.unique {responses : Responses} {n commands result}
    (h : Executes responses n commands result) :
    runCommands responses n commands = result := by
  induction h with
  | done n => rfl
  | failure n cmd rest message hr => simp [runCommands, hr]
  | success n cmd rest tail hr ht ih => simp [runCommands, hr, ih]

theorem runCommands_prefix (responses : Responses) (n : Nat) (commands : List Command) :
    ∃ unattempted, commands =
      (runCommands responses n commands).events.map Event.command ++ unattempted := by
  induction commands generalizing n with
  | nil => exact ⟨[], rfl⟩
  | cons cmd rest ih =>
    cases h : responses n cmd with
    | threw message => exact ⟨rest, by simp [runCommands, h]⟩
    | returned =>
      obtain ⟨unattempted, hu⟩ := ih (n + 1)
      exact ⟨unattempted, by simpa [runCommands, h] using congrArg (List.cons cmd) hu⟩

def successfulEvents : Nat → List Command → List Event
  | _, [] => []
  | n, cmd :: rest => ⟨n, cmd, .returned⟩ :: successfulEvents (n + 1) rest

theorem runCommands_all_return (responses : Responses)
    (h : ∀ n cmd, responses n cmd = .returned) (n : Nat) (commands : List Command) :
    runCommands responses n commands = ⟨successfulEvents n commands, none⟩ := by
  induction commands generalizing n with
  | nil => rfl
  | cons cmd rest ih => simp [runCommands, h, successfulEvents, ih]

def checkedResponses (actualMask : String) (external : Responses) : Responses :=
  fun n command =>
    match external n command with
    | .threw message => .threw message
    | .returned =>
      match command with
      | .checkMask expected =>
        if actualMask = expected then .returned
        else .threw "casper:MaskTypeMismatch"
      | .requireClean _ true => .threw "casper:test:DirtyLibrary"
      | _ => .returned

theorem callback_defaults_contract :
    resolve ({} : Overrides) = initializerDefaults ∧
    resolve (maskOverrides maskDefaults) = maskDefaults ∧
    maskDefaults.testType = "section from block" ∧
    initializerDefaults.testType = "unit" ∧
    maskDefaults.subsection = "Downconverter" ∧
    initializerDefaults.subsection = "Misc" ∧
    maskDefaults.block = "lo_osc" ∧ initializerDefaults.block = "adder_tree" := by
  decide

theorem resolved_mask_forwards_all (c : Config) : resolve (maskOverrides c) = c := by
  cases c
  rfl

theorem complete_interface :
    signalInputs = [] ∧ signalOutputs = [] ∧ signalChildren = [] ∧
    parameterNames.length = 6 ∧ menuModes = ["all", "section", "section from block", "unit"] := by
  decide

inductive ConsecutiveEvents : Nat → List Event → Prop where
  | nil (n) : ConsecutiveEvents n []
  | cons (n command reply rest) (h : ConsecutiveEvents (n + 1) rest) :
      ConsecutiveEvents n (⟨n, command, reply⟩ :: rest)

theorem event_identity_order (responses : Responses) (n : Nat) (commands : List Command) :
    ConsecutiveEvents n (runCommands responses n commands).events := by
  induction commands generalizing n with
  | nil => exact ConsecutiveEvents.nil n
  | cons cmd rest ih =>
    cases h : responses n cmd with
    | threw message =>
      simpa [runCommands, h] using
        ConsecutiveEvents.cons n cmd (.threw message) [] (ConsecutiveEvents.nil (n + 1))
    | returned =>
      simpa [runCommands, h] using
        ConsecutiveEvents.cons n cmd .returned
          (runCommands responses (n + 1) rest).events (ih (n + 1))

def returning : Responses := fun _ _ => .returned

def guardCommands (c : Config) (s : Session) : List Command :=
  [.log "entering test_init" "trace", .checkMask "test"] ++ resolvedVariables c ++
  [.log "got variables" "test_init_detailed_trace",
   .snapshotPath s.originalPath, .checkLoaded "casper_library"] ++
  (if s.wasLoaded then
    [.requireClean "casper_library" s.parentDirty, .fileName "casper_library"] ++
    (if s.originalFile = "" then [] else
      [.requireClean "casper_library_bus" s.busDirty,
       .requireClean "casper_library_downconverter" s.downDirty])
   else []) ++ [.armRestore]

def preCommands (c : Config) (s : Session) : List Command :=
  [.addPath c.testsLocation, .log "added tests_location path" "test_init_detailed_trace"] ++
  (if s.wasLoaded && s.originalFile != "" then [.closeSystem "casper_library" false] else [])

def postCommands : List Command := [.log "exiting test_init" "trace"]

def initializerScript (c : Config) (s : Session) : List Command :=
  preCommands c s ++ [.testLibrary (invocation (resolveArgs (runnerArgs c)))] ++ postCommands

def restoreCommands (s : Session) : List Command :=
  [.checkLoaded "casper_library"] ++
  (if s.wasLoaded then
    if s.loadedAtExit then [] else [.setPath s.originalPath, .loadSystem s.originalFile]
   else if s.loadedAtExit then [.closeSystem "casper_library" false] else [])

structure Restoration where
  library : Trace
  path : Trace

/-- The nested path guard runs even when a library callback raises. -/
def restoreSession (s : Session) (ext : Responses) (n : Nat) : Restoration :=
  let calls := runCommands ext (n + 1) (restoreCommands s)
  let library : Trace := ⟨⟨n, .armPath s.originalPath, .returned⟩ :: calls.events, calls.exception⟩
  ⟨library, runCommands ext (n + library.events.length) [.setPath s.originalPath]⟩

def SourceGuard (c : Config) (s : Session) : List Command :=
  [.log "entering test_init" "trace", .checkMask "test",
   .resolveVariable "tests_location" c.testsLocation,
   .resolveVariable "tests_file" c.testsFile,
   .resolveVariable "test_type" c.testType,
   .resolveVariable "subsection" c.subsection,
   .resolveVariable "block" c.block,
   .resolveVariable "stop_first_fail" c.stopFirstFail,
   .log "got variables" "test_init_detailed_trace",
   .snapshotPath s.originalPath, .checkLoaded "casper_library"] ++
  (if s.wasLoaded then
    [.requireClean "casper_library" s.parentDirty, .fileName "casper_library"] ++
    (if s.originalFile = "" then [] else
      [.requireClean "casper_library_bus" s.busDirty,
       .requireClean "casper_library_downconverter" s.downDirty])
   else []) ++ [.armRestore]

def SourcePrelude (c : Config) (s : Session) : List Command :=
  [.addPath c.testsLocation, .log "added tests_location path" "test_init_detailed_trace"] ++
    (if s.wasLoaded = true ∧ s.originalFile ≠ "" then [.closeSystem "casper_library" false] else [])

def SourcePostlude : List Command := [.log "exiting test_init" "trace"]

def RestoreContract (s : Session) (ext : Responses) (n : Nat) (r : Restoration) : Prop :=
  (∃ calls, Executes ext (n + 1) ([.checkLoaded "casper_library"] ++
    (if s.wasLoaded = true ∧ s.loadedAtExit = false then
       [.setPath s.originalPath, .loadSystem s.originalFile]
     else if s.wasLoaded = false ∧ s.loadedAtExit = true then [.closeSystem "casper_library" false]
     else [])) calls ∧
    r.library = ⟨⟨n, .armPath s.originalPath, .returned⟩ :: calls.events, calls.exception⟩) ∧
  Executes ext (n + r.library.events.length) [.setPath s.originalPath] r.path

theorem restore_contract (s : Session) (ext : Responses) (n : Nat) :
    RestoreContract s ext n (restoreSession s ext n) := by
  refine ⟨⟨runCommands ext (n + 1) (restoreCommands s), ?_, rfl⟩, runCommands_contract _ _ _⟩
  cases h : s.wasLoaded <;> cases e : s.loadedAtExit <;>
    simp [restoreCommands, h, e, runCommands_contract]

theorem path_attempted (s : Session) (ext : Responses) (n : Nat) :
    (restoreSession s ext n).path.events.map Event.command = [.setPath s.originalPath] := by
  simp only [restoreSession, runCommands]
  split <;> rfl

structure Initialization where
  guardTrace : Trace
  active : Option Trace
  cleanup : Option Restoration

def runInitializer (c : Config) (s : Session) (actualMask : String) (external : Responses) :
    Initialization :=
  let ext := checkedResponses actualMask external
  let g := runCommands ext 0 (guardCommands c s)
  if g.exception.isSome then ⟨g, none, none⟩
  else
    let active := runCommands ext g.events.length (initializerScript c s)
    ⟨g, some active, some (restoreSession s external (g.events.length + active.events.length))⟩

def InitializerContract (c : Config) (s : Session) (actualMask : String) (external : Responses)
    (r : Initialization) : Prop :=
  let ext := checkedResponses actualMask external
  let g := r.guardTrace
  Executes ext 0 (SourceGuard c s) g ∧
    if g.exception.isSome then r.active = none ∧ r.cleanup = none
    else ∃ t u, r.active = some t ∧ r.cleanup = some u ∧
      Executes ext g.events.length (SourcePrelude c s ++
        [.testLibrary ⟨c.testsFile, c.testType, c.subsection, c.block, c.stopFirstFail⟩] ++
          SourcePostlude) t ∧ RestoreContract s external (g.events.length + t.events.length) u

theorem script_shape (c : Config) (s : Session) :
    guardCommands c s = SourceGuard c s ∧ preCommands c s = SourcePrelude c s ∧
    initializerScript c s = SourcePrelude c s ++
      [.testLibrary ⟨c.testsFile, c.testType, c.subsection, c.block, c.stopFirstFail⟩] ++
      [.log "exiting test_init" "trace"] := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp [initializerScript, preCommands, SourcePrelude,
    forwarding_contract, postCommands]

theorem initializer_contract (c : Config) (s : Session) (actualMask : String) (external : Responses) :
    InitializerContract c s actualMask external (runInitializer c s actualMask external) := by
  unfold runInitializer
  dsimp only
  rw [(script_shape c s).1, (script_shape c s).2.2]
  split <;> dsimp only [InitializerContract] <;> split
  · exact ⟨runCommands_contract _ _ _, rfl, rfl⟩
  · contradiction
  · contradiction
  · exact ⟨runCommands_contract _ _ _, _, _, rfl, rfl, runCommands_contract _ _ _, restore_contract _ _ _⟩

theorem initializer_exact_prefix (c : Config) (s : Session) (actualMask : String)
    (external : Responses) :
    ∃ rest, SourceGuard c s =
      (runInitializer c s actualMask external).guardTrace.events.map Event.command ++ rest := by
  unfold runInitializer
  dsimp only
  rw [(script_shape c s).1]
  split <;> exact runCommands_prefix _ _ _

theorem wrong_mask_stops_before_resolution (c : Config) (s : Session) (actual : String)
    (h : actual ≠ "test") :
    (runInitializer c s actual returning).guardTrace.exception =
      some (1, "casper:MaskTypeMismatch") ∧
    (runInitializer c s actual returning).active = none := by
  simp [runInitializer, guardCommands, runCommands, checkedResponses, returning, h]

theorem valid_mask_returning (c : Config) :
    (runInitializer c {} "test" returning).active =
      some ⟨successfulEvents 12 (initializerScript c {}), none⟩ := by
  rfl

theorem dirty_library_guard (c : Config) (s : Session) (hp : s.wasLoaded = true)
    (hd : s.parentDirty = true ∨
      (s.originalFile ≠ "" ∧ (s.busDirty = true ∨ s.downDirty = true))) :
    (runInitializer c s "test" returning).active = none ∧
    (runInitializer c s "test" returning).cleanup = none := by
  rcases hd with hd | ⟨hf, hd | hd⟩
  · simp [runInitializer, guardCommands, resolvedVariables, runCommands, checkedResponses,
      returning, hp, hd]
  · cases h : s.parentDirty <;> simp [runInitializer, guardCommands, resolvedVariables,
      runCommands, checkedResponses, returning, hp, hd, hf, h]
  · cases h : s.parentDirty <;> cases b : s.busDirty <;>
      simp [runInitializer, guardCommands, resolvedVariables, runCommands, checkedResponses,
        returning, hp, hd, hf, h, b]

end CasperLean.Blocks.CasperTest
