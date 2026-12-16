import CasperLean.Blocks.XpsRfsoc

/-!
An instruction interpreter for the pinned RFSoC mask callback body.  Its state
records planned configuration requests; it does not execute MATLAB or claim
that a vendor request succeeds.  The fixed primary function now matches
its filename. MATLAB dispatch remains an external bridge.
The resolved parser result is an explicit input.  The ASCII adapter connects
every advertised menu value to a concrete parser without assuming callback
correctness or claiming unrestricted MATLAB regexp equivalence.
-/

namespace Casper.Blocks.XpsRfsoc

structure Environment where
  rootName : String
  currentSystem : String
  currentBlock : String
  hubs : List String
  deriving DecidableEq, BEq

structure InitInput where
  environment : Environment
  parameters : Parameters
  resolvedHardware : Option ParsedHardware
  deriving DecidableEq, BEq

def asciiInput (environment : Environment) (parameters : Parameters) : InitInput :=
  ⟨environment, parameters, parseAscii parameters.hwSys⟩

structure HardwareRequest where
  hub : String
  currentSystem : String
  partName : String
  deriving DecidableEq, BEq

/-- Names and selections in this state are requested values, not vendor receipts. -/
structure RequestState where
  blockName : String
  lastSelection : Option HardwareRequest
  deriving DecidableEq, BEq

inductive Command where
  | rename (block name : String)
  | selectHardware (hub currentSystem part : String)
  deriving DecidableEq, BEq

inductive InitStatus where
  | running | skipped | hubError | parseError | configured | programError
  deriving DecidableEq, BEq

def hubErrorMessage : String :=
  "XPS block must be on the same level as the Vitis Model Composer Hub block"

def platformErrorPrefix : String :=
  "Hardware platform format should be \"hardware_system:hardware_subsystem\": "

def diagnostic (input : InitInput) : InitStatus → Option String
  | .hubError => some hubErrorMessage
  | .parseError => some (platformErrorPrefix ++ input.parameters.hwSys)
  | .programError => some "Invalid configuration instruction order"
  | _ => none

inductive InitInstruction where
  | libraryGuard | requireSingleHub | resolveHardware | rename | selectHardware
  deriving DecidableEq, BEq

/-- Source order: library guard, hub cardinality, parse, rename, vendor request. -/
def sourceProgram : List InitInstruction :=
  [.libraryGuard, .requireSingleHub, .resolveHardware, .rename, .selectHardware]

structure InitMachine where
  input : InitInput
  state : RequestState
  hub : Option String
  parsed : Option ParsedHardware
  commands : List Command
  status : InitStatus
  deriving DecidableEq, BEq

def initialMachine (input : InitInput) (state : RequestState) : InitMachine :=
  ⟨input, state, none, none, [], .running⟩

def stepInit (instruction : InitInstruction) (machine : InitMachine) : InitMachine :=
  match machine.status with
  | .running =>
    match instruction with
    | .libraryGuard =>
      if machine.input.environment.rootName = "xps_library" then
        { machine with status := .skipped }
      else machine
    | .requireSingleHub =>
      match machine.input.environment.hubs with
      | [hub] => { machine with hub := some hub }
      | _ => { machine with status := .hubError }
    | .resolveHardware =>
      match machine.input.resolvedHardware with
      | some parsed => { machine with parsed := some parsed }
      | none => { machine with status := .parseError }
    | .rename =>
      match machine.parsed with
      | some parsed =>
        { machine with
          state := { machine.state with blockName := parsed.platformName },
          commands := machine.commands ++
            [.rename machine.input.environment.currentBlock parsed.platformName] }
      | none => { machine with status := .programError }
    | .selectHardware =>
      match machine.hub, machine.parsed with
      | some hub, some parsed =>
        { machine with
          state := { machine.state with lastSelection := some ⟨hub, machine.input.environment.currentSystem, parsed.partName⟩ },
          commands := machine.commands ++
            [.selectHardware hub machine.input.environment.currentSystem parsed.partName],
          status := .configured }
      | _, _ => { machine with status := .programError }
  | _ => machine

def runProgram : List InitInstruction → InitMachine → InitMachine
  | [], machine => machine
  | instruction :: rest, machine => runProgram rest (stepInit instruction machine)

structure InitResult where
  status : InitStatus
  state : RequestState
  commands : List Command
  parameters : Parameters
  error : Option String
  deriving DecidableEq, BEq

def runInit (input : InitInput) (initial : RequestState) : InitResult :=
  let final := runProgram sourceProgram (initialMachine input initial)
  ⟨final.status, final.state, final.commands, input.parameters, diagnostic input final.status⟩

theorem run_init_library (input : InitInput) (initial : RequestState)
    (hroot : input.environment.rootName = "xps_library") :
    runInit input initial =
      ⟨.skipped, initial, [], input.parameters, none⟩ := by
  simp [runInit, sourceProgram, initialMachine, runProgram, stepInit, hroot, diagnostic]

theorem run_init_bad_hubs (input : InitInput) (initial : RequestState)
    (hroot : input.environment.rootName ≠ "xps_library")
    (hcount : input.environment.hubs.length ≠ 1) :
    runInit input initial =
      ⟨.hubError, initial, [], input.parameters, some hubErrorMessage⟩ := by
  cases hh : input.environment.hubs with
  | nil =>
    simp [runInit, sourceProgram, initialMachine, runProgram, stepInit, hroot, hh, diagnostic]
  | cons hub rest =>
    cases rest with
    | nil => simp [hh] at hcount
    | cons next tail =>
      simp [runInit, sourceProgram, initialMachine, runProgram, stepInit, hroot, hh, diagnostic]

theorem run_init_bad_parse (input : InitInput) (initial : RequestState) (hub : String)
    (hroot : input.environment.rootName ≠ "xps_library")
    (hhubs : input.environment.hubs = [hub])
    (hparse : input.resolvedHardware = none) :
    runInit input initial =
      ⟨.parseError, initial, [], input.parameters,
        some (platformErrorPrefix ++ input.parameters.hwSys)⟩ := by
  simp [runInit, sourceProgram, initialMachine, runProgram, stepInit,
    hroot, hhubs, hparse, diagnostic]

theorem run_init_configured (input : InitInput) (initial : RequestState)
    (hub : String) (parsed : ParsedHardware)
    (hroot : input.environment.rootName ≠ "xps_library")
    (hhubs : input.environment.hubs = [hub])
    (hparse : input.resolvedHardware = some parsed) :
    runInit input initial =
      { status := .configured,
        state := ⟨parsed.platformName,
          some ⟨hub, input.environment.currentSystem, parsed.partName⟩⟩,
        commands := [.rename input.environment.currentBlock parsed.platformName,
          .selectHardware hub input.environment.currentSystem parsed.partName],
        parameters := input.parameters, error := none } := by
  simp [runInit, sourceProgram, initialMachine, runProgram, stepInit,
    hroot, hhubs, hparse, diagnostic]

/-- Independent clauses: no call to the instruction interpreter or its entry point. -/
def InitContract (input : InitInput) (initial : RequestState) (result : InitResult) : Prop :=
  result.parameters = input.parameters ∧
  (input.environment.rootName = "xps_library" →
    result.status = .skipped ∧ result.state = initial ∧ result.commands = [] ∧
      result.error = none) ∧
  (input.environment.rootName ≠ "xps_library" → input.environment.hubs.length ≠ 1 →
    result.status = .hubError ∧ result.state = initial ∧ result.commands = [] ∧
      result.error = some hubErrorMessage) ∧
  (input.environment.rootName ≠ "xps_library" → ∀ hub : String,
    input.environment.hubs = [hub] → input.resolvedHardware = none →
    result.status = .parseError ∧ result.state = initial ∧ result.commands = [] ∧
      result.error = some (platformErrorPrefix ++ input.parameters.hwSys)) ∧
  (input.environment.rootName ≠ "xps_library" → ∀ hub : String, ∀ parsed : ParsedHardware,
    input.environment.hubs = [hub] → input.resolvedHardware = some parsed →
    result.status = .configured ∧ result.state.blockName = parsed.platformName ∧
      result.state.lastSelection = some ⟨hub, input.environment.currentSystem, parsed.partName⟩ ∧
      result.commands = [.rename input.environment.currentBlock parsed.platformName,
        .selectHardware hub input.environment.currentSystem parsed.partName] ∧
      result.error = none)

theorem run_init_contract (input : InitInput) (initial : RequestState) :
    InitContract input initial (runInit input initial) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro hroot
    rw [run_init_library input initial hroot]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · intro hroot hcount
    rw [run_init_bad_hubs input initial hroot hcount]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · intro hroot hub hhubs hparse
    rw [run_init_bad_parse input initial hub hroot hhubs hparse]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · intro hroot hub parsed hhubs hparse
    rw [run_init_configured input initial hub parsed hroot hhubs hparse]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The four independent clauses cover every environment and parser outcome. -/
theorem init_case_partition (input : InitInput) :
    input.environment.rootName = "xps_library" ∨
    (input.environment.rootName ≠ "xps_library" ∧ input.environment.hubs.length ≠ 1) ∨
    (input.environment.rootName ≠ "xps_library" ∧ ∃ hub : String,
      input.environment.hubs = [hub] ∧ input.resolvedHardware = none) ∨
    (input.environment.rootName ≠ "xps_library" ∧ ∃ hub : String,
      ∃ parsed : ParsedHardware,
      input.environment.hubs = [hub] ∧ input.resolvedHardware = some parsed) := by
  by_cases hroot : input.environment.rootName = "xps_library"
  · exact Or.inl hroot
  · apply Or.inr
    cases hh : input.environment.hubs with
    | nil => exact Or.inl ⟨hroot, by simp⟩
    | cons hub rest =>
      cases rest with
      | nil =>
        apply Or.inr
        cases hp : input.resolvedHardware with
        | none => exact Or.inl ⟨hroot, hub, rfl, rfl⟩
        | some parsed => exact Or.inr ⟨hroot, hub, parsed, rfl, rfl⟩
      | cons next tail =>
        apply Or.inl
        refine ⟨hroot, ?_⟩
        simp only [List.length_cons]
        omega

theorem run_init_terminal (input : InitInput) (initial : RequestState) :
    (runInit input initial).status = .skipped ∨
    (runInit input initial).status = .hubError ∨
    (runInit input initial).status = .parseError ∨
    (runInit input initial).status = .configured := by
  rcases init_case_partition input with hroot | ⟨hroot, hcount⟩ |
    ⟨hroot, hub, hhubs, hparse⟩ | ⟨hroot, hub, parsed, hhubs, hparse⟩
  · rw [run_init_library input initial hroot]
    exact Or.inl rfl
  · rw [run_init_bad_hubs input initial hroot hcount]
    exact Or.inr (Or.inl rfl)
  · rw [run_init_bad_parse input initial hub hroot hhubs hparse]
    exact Or.inr (Or.inr (Or.inl rfl))
  · rw [run_init_configured input initial hub parsed hroot hhubs hparse]
    exact Or.inr (Or.inr (Or.inr rfl))

theorem run_init_never_internal (input : InitInput) (initial : RequestState) :
    (runInit input initial).status ≠ .running ∧
    (runInit input initial).status ≠ .programError := by
  rcases run_init_terminal input initial with h | h | h | h <;> simp [h]

theorem request_state_ext (left right : RequestState)
    (hname : left.blockName = right.blockName)
    (hselection : left.lastSelection = right.lastSelection) : left = right := by
  cases left
  cases right
  simp_all

theorem init_result_ext (left right : InitResult)
    (hstatus : left.status = right.status)
    (hstate : left.state = right.state)
    (hcommands : left.commands = right.commands)
    (hparameters : left.parameters = right.parameters)
    (herror : left.error = right.error) : left = right := by
  cases left
  cases right
  simp_all

theorem init_contract_unique (input : InitInput) (initial : RequestState)
    (left right : InitResult) (hleft : InitContract input initial left)
    (hright : InitContract input initial right) : left = right := by
  have hp : left.parameters = right.parameters := hleft.1.trans hright.1.symm
  rcases init_case_partition input with hroot | ⟨hroot, hcount⟩ |
    ⟨hroot, hub, hhubs, hparse⟩ | ⟨hroot, hub, parsed, hhubs, hparse⟩
  · rcases hleft.2.1 hroot with ⟨ls, lst, lc, le⟩
    rcases hright.2.1 hroot with ⟨rs, rst, rc, re⟩
    exact init_result_ext _ _ (ls.trans rs.symm) (lst.trans rst.symm)
      (lc.trans rc.symm) hp (le.trans re.symm)
  · rcases hleft.2.2.1 hroot hcount with ⟨ls, lst, lc, le⟩
    rcases hright.2.2.1 hroot hcount with ⟨rs, rst, rc, re⟩
    exact init_result_ext _ _ (ls.trans rs.symm) (lst.trans rst.symm)
      (lc.trans rc.symm) hp (le.trans re.symm)
  · rcases hleft.2.2.2.1 hroot hub hhubs hparse with ⟨ls, lst, lc, le⟩
    rcases hright.2.2.2.1 hroot hub hhubs hparse with ⟨rs, rst, rc, re⟩
    exact init_result_ext _ _ (ls.trans rs.symm) (lst.trans rst.symm)
      (lc.trans rc.symm) hp (le.trans re.symm)
  · rcases hleft.2.2.2.2 hroot hub parsed hhubs hparse with ⟨ls, ln, lh, lc, le⟩
    rcases hright.2.2.2.2 hroot hub parsed hhubs hparse with ⟨rs, rn, rh, rc, re⟩
    exact init_result_ext _ _ (ls.trans rs.symm)
      (request_state_ext _ _ (ln.trans rn.symm) (lh.trans rh.symm))
      (lc.trans rc.symm) hp (le.trans re.symm)

theorem run_init_unique (input : InitInput) (initial : RequestState)
    (result : InitResult) (h : InitContract input initial result) :
    result = runInit input initial := by
  exact init_contract_unique input initial result (runInit input initial)
    h (run_init_contract input initial)

theorem run_init_metadata (input : InitInput) (initial : RequestState) :
    (runInit input initial).parameters = input.parameters := by
  rfl

theorem source_program_order :
    sourceProgram = [.libraryGuard, .requireSingleHub, .resolveHardware,
      .rename, .selectHardware] := by
  rfl

inductive DisplayResult where
  | label (text : String)
  | malformed (message : String)
  deriving DecidableEq, BEq

def runDisplay (input : InitInput) : DisplayResult :=
  if input.environment.hubs.isEmpty then .label "CASPER\nRFSoC"
  else match input.resolvedHardware with
    | some parsed => .label parsed.platformName
    | none => .malformed (platformErrorPrefix ++ input.parameters.hwSys)

def DisplayContract (input : InitInput) (result : DisplayResult) : Prop :=
  (input.environment.hubs = [] → result = .label "CASPER\nRFSoC") ∧
  (input.environment.hubs ≠ [] → ∀ parsed : ParsedHardware,
    input.resolvedHardware = some parsed → result = .label parsed.platformName) ∧
  (input.environment.hubs ≠ [] → input.resolvedHardware = none →
    result = .malformed (platformErrorPrefix ++ input.parameters.hwSys))

theorem run_display_contract (input : InitInput) :
    DisplayContract input (runDisplay input) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hhubs
    simp [runDisplay, hhubs]
  · intro hhubs parsed hparse
    cases h : input.environment.hubs with
    | nil => exact False.elim (hhubs h)
    | cons hub rest => simp [runDisplay, h, hparse]
  · intro hhubs hparse
    cases h : input.environment.hubs with
    | nil => exact False.elim (hhubs h)
    | cons hub rest => simp [runDisplay, h, hparse]

def productiveEnvironment : Environment :=
  ⟨"design", "design", "design/RFSoC", ["design/Hub"]⟩

def menuInput (board : Hardware) (tool : SynthesisTool)
    (userRate plRate period : String) : InitInput :=
  asciiInput productiveEnvironment (menuParameters board tool userRate plRate period)

theorem menu_init_exact (board : Hardware) (tool : SynthesisTool)
    (userRate plRate period : String) (initial : RequestState) :
    runInit (menuInput board tool userRate plRate period) initial =
      { status := .configured,
        state := ⟨board.platformName, some ⟨"design/Hub", "design", board.partName⟩⟩,
        commands := [.rename "design/RFSoC" board.platformName,
          .selectHardware "design/Hub" "design" board.partName],
        parameters := menuParameters board tool userRate plRate period, error := none } := by
  apply run_init_configured _ _ "design/Hub"
    ⟨board.platformName, board.partName⟩
  · simp [menuInput, asciiInput, productiveEnvironment]
  · rfl
  · exact parseAscii_menu board

theorem all_configurations_productive (board : Hardware) (tool : SynthesisTool)
    (userRate plRate period : String) (initial : RequestState) :
    ∃ result : InitResult,
      InitContract (menuInput board tool userRate plRate period) initial result ∧
      result.status = .configured ∧ result.commands.length = 2 ∧
      result.parameters = menuParameters board tool userRate plRate period := by
  refine ⟨runInit (menuInput board tool userRate plRate period) initial,
    run_init_contract _ _, ?_⟩
  rw [menu_init_exact]
  exact ⟨rfl, rfl, rfl⟩

def emptyState : RequestState := ⟨"RFSoC", none⟩

def malformedInput (root : String) (hubs : List String) : InitInput :=
  asciiInput ⟨root, "design", "design/RFSoC", hubs⟩
    { defaultParameters with hwSys := "-bad:part" }

theorem library_guard_priority_witness :
    (runInit (malformedInput "xps_library" []) emptyState).status = .skipped ∧
    (runInit (malformedInput "xps_library" []) emptyState).commands = [] := by
  rw [run_init_library _ _ rfl]
  exact ⟨rfl, rfl⟩

theorem hub_guard_priority_witness :
    (runInit (malformedInput "design" []) emptyState).status = .hubError ∧
    (runInit (malformedInput "design" ["hub0", "hub1"]) emptyState).status = .hubError ∧
    (runInit (malformedInput "design" ["hub0"]) emptyState).status = .parseError := by
  constructor
  · rw [run_init_bad_hubs _ _ (by decide) (by decide)]
  · constructor
    · rw [run_init_bad_hubs _ _ (by decide) (by decide)]
    · rw [run_init_bad_parse _ _ "hub0" (by decide) rfl (by decide)]

def multipleHubInput : InitInput :=
  asciiInput { productiveEnvironment with hubs := ["hub0", "hub1"] } defaultParameters

theorem display_initialization_guard_difference :
    (runInit multipleHubInput emptyState).status = .hubError ∧
    runDisplay multipleHubInput = .label "RFSoC4x2" := by
  constructor
  · rw [run_init_bad_hubs _ _ (by decide) (by decide)]
  · decide

theorem zero_hub_display_bypasses_parse :
    runDisplay (malformedInput "design" []) = .label "CASPER\nRFSoC" := by
  decide

theorem signed_and_empty_edit_witness :
    (runInit (menuInput .zcu208 .synplifyPro "-1" "0" "") emptyState).status = .configured ∧
    (runInit (menuInput .zcu208 .synplifyPro "-1" "0" "") emptyState).parameters =
      menuParameters .zcu208 .synplifyPro "-1" "0" "" := by
  rw [menu_init_exact]
  exact ⟨rfl, rfl⟩

inductive Callback where
  | initializeMask (input : InitInput)
  | display (input : InitInput)
  deriving DecidableEq, BEq

inductive Reply where
  | initialized (result : InitResult)
  | displayed (result : DisplayResult)
  deriving DecidableEq, BEq

structure CallbackOutcome where
  reply : Reply
  state : RequestState
  deriving DecidableEq, BEq

def runCallback (callback : Callback) (initial : RequestState) : CallbackOutcome :=
  match callback with
  | .initializeMask input =>
    let result := runInit input initial
    ⟨.initialized result, result.state⟩
  | .display input => ⟨.displayed (runDisplay input), initial⟩

def CallbackContract (callback : Callback) (initial : RequestState)
    (outcome : CallbackOutcome) : Prop :=
  match callback with
  | .initializeMask input =>
    ∃ result : InitResult, outcome.reply = .initialized result ∧
      outcome.state = result.state ∧ InitContract input initial result
  | .display input =>
    ∃ result : DisplayResult, outcome.reply = .displayed result ∧
      outcome.state = initial ∧ DisplayContract input result

theorem run_callback_contract (callback : Callback) (initial : RequestState) :
    CallbackContract callback initial (runCallback callback initial) := by
  cases callback with
  | initializeMask input => exact ⟨runInit input initial, rfl, rfl, run_init_contract _ _⟩
  | display input => exact ⟨runDisplay input, rfl, rfl, run_display_contract _⟩

structure Observation where
  position : Nat
  event : Callback
  before : RequestState
  outcome : CallbackOutcome
  deriving DecidableEq, BEq

structure HistoryResult where
  observations : List Observation
  state : RequestState
  deriving DecidableEq, BEq

def runCallbacks : List Callback → RequestState → Nat → HistoryResult
  | [], initial, _ => ⟨[], initial⟩
  | callback :: rest, initial, position =>
    let outcome := runCallback callback initial
    let tail := runCallbacks rest outcome.state (position + 1)
    ⟨⟨position, callback, initial, outcome⟩ :: tail.observations, tail.state⟩

/-- A relational event-by-event specification independent of runCallbacks. -/
inductive HistoryContract : Nat → RequestState → List Callback → HistoryResult → Prop where
  | nil (position : Nat) (initial : RequestState) :
      HistoryContract position initial [] ⟨[], initial⟩
  | cons {position : Nat} {initial : RequestState} {callback : Callback}
      {rest : List Callback} {outcome : CallbackOutcome} {tail : HistoryResult}
      (current : CallbackContract callback initial outcome)
      (remaining : HistoryContract (position + 1) outcome.state rest tail) :
      HistoryContract position initial (callback :: rest)
        ⟨⟨position, callback, initial, outcome⟩ :: tail.observations, tail.state⟩

theorem run_callbacks_contract (callbacks : List Callback) (initial : RequestState)
    (position : Nat) :
    HistoryContract position initial callbacks (runCallbacks callbacks initial position) := by
  induction callbacks generalizing initial position with
  | nil => exact .nil _ _
  | cons callback rest ih =>
    exact .cons (run_callback_contract callback initial)
      (ih (runCallback callback initial).state (position + 1))

theorem run_callbacks_length (callbacks : List Callback) (initial : RequestState)
    (position : Nat) :
    (runCallbacks callbacks initial position).observations.length = callbacks.length := by
  induction callbacks generalizing initial position with
  | nil => rfl
  | cons callback rest ih => simp [runCallbacks, ih]

theorem run_callbacks_event_order (callbacks : List Callback) (initial : RequestState)
    (position : Nat) :
    (runCallbacks callbacks initial position).observations.map Observation.event = callbacks := by
  induction callbacks generalizing initial position with
  | nil => rfl
  | cons callback rest ih => simp [runCallbacks, ih]

def eventPositions : Nat → Nat → List Nat
  | _, 0 => []
  | first, count + 1 => first :: eventPositions (first + 1) count

theorem run_callbacks_positions (callbacks : List Callback) (initial : RequestState)
    (position : Nat) :
    (runCallbacks callbacks initial position).observations.map Observation.position =
      eventPositions position callbacks.length := by
  induction callbacks generalizing initial position with
  | nil => rfl
  | cons callback rest ih => simp [runCallbacks, eventPositions, ih]

theorem event_positions_lower (first count value : Nat)
    (h : value ∈ eventPositions first count) : first ≤ value := by
  induction count generalizing first with
  | zero => simp [eventPositions] at h
  | succ count ih =>
    simp only [eventPositions, List.mem_cons] at h
    rcases h with h | h
    · omega
    · have bound := ih (first + 1) h
      omega

theorem event_positions_unique (first count : Nat) :
    (eventPositions first count).Nodup := by
  induction count generalizing first with
  | zero => simp [eventPositions]
  | succ count ih =>
    simp only [eventPositions, List.nodup_cons]
    constructor
    · intro h
      have bound := event_positions_lower (first + 1) count first h
      omega
    · exact ih (first + 1)

theorem run_callbacks_no_duplicate_positions (callbacks : List Callback)
    (initial : RequestState) (position : Nat) :
    ((runCallbacks callbacks initial position).observations.map Observation.position).Nodup := by
  rw [run_callbacks_positions]
  exact event_positions_unique _ _

theorem run_callbacks_append (leading following : List Callback) (initial : RequestState)
    (position : Nat) :
    runCallbacks (leading ++ following) initial position =
      let first := runCallbacks leading initial position
      let rest := runCallbacks following first.state (position + leading.length)
      ⟨first.observations ++ rest.observations, rest.state⟩ := by
  induction leading generalizing initial position with
  | nil => simp [runCallbacks]
  | cons callback leading ih =>
    simp [runCallbacks, ih, Nat.add_comm, Nat.add_left_comm]

end Casper.Blocks.XpsRfsoc
