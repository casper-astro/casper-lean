import CasperLean.Blocks.CasperTest

/-! Resolved semantics of Tests/test_library.m. Queries have explicit results.
    Each real and imaginary component carries its own NaN marker. -/
namespace CasperLean.Blocks.CasperTest.Runner

structure Options where
  testType : String
  subsection : String
  block : String
  stopFirstFail : String
  deriving DecidableEq

structure Data (α : Type) where
  shape : List Nat
  dataClass : String
  real : List (Option α)
  imag : List (Option α)
  deriving DecidableEq

def Agrees (a b : Data α) : Prop :=
  a.dataClass = b.dataClass ∧ a.shape = b.shape ∧ a.real = b.real ∧ a.imag = b.imag

instance instDecidableAgrees [DecidableEq α] (a b : Data α) : Decidable (Agrees a b) :=
  inferInstanceAs (Decidable (_ ∧ _))

def compareData [DecidableEq α] (a b : Data α) : Bool :=
  a.dataClass == b.dataClass && decide (a.shape = b.shape ∧ a.real = b.real) &&
    decide (a.imag = b.imag)

theorem compareData_contract [DecidableEq α] (a b : Data α) :
    compareData a b = true ↔ Agrees a b := by
  simp [compareData, Agrees, and_assoc]

theorem component_mismatch [DecidableEq α] (a b : Data α) (i : Nat)
    (h : a.real[i]? ≠ b.real[i]? ∨ a.imag[i]? ≠ b.imag[i]?) :
    compareData a b = false := by
  cases e : compareData a b with
  | false => rfl
  | true =>
    obtain ⟨_, _, hr, hi⟩ := (compareData_contract a b).mp e
    simp [hr, hi] at h

theorem nan_distinct [DecidableEq α] (v : α) (xs ys : List (Option α))
    (shape : List Nat) (cls : String) :
    compareData ⟨shape, cls, none :: xs, ys⟩ ⟨shape, cls, some v :: xs, ys⟩ = false ∧
    compareData ⟨shape, cls, xs, none :: ys⟩ ⟨shape, cls, xs, some v :: ys⟩ = false := by
  simp [compareData]

theorem shape_mismatch_witness :
    compareData (α := Int) ⟨[1,2], "double", [some 1, some 2], [some 0, some 0]⟩
      ⟨[2,1], "double", [some 1, some 2], [some 0, some 0]⟩ = false := by decide

structure Workspace (α : Type) where
  reference : Option (Data α) := none
  output : Option (Data α) := none
  deriving DecidableEq

/-- fileparts, find_system, handle observations, and the two MAT structs
    are resolved for this invocation. An absent load result denotes a throw. -/
structure Responses (α : Type) where
  fileStem : Option String := none
  alreadyLoaded : Bool := false
  modelFileKind : Int := 4
  libraryLookupSucceeded : Bool := true
  sourceFound : Bool := true
  warningSucceeded : Bool := true
  loadedHandle : Option String := some "H"
  partialHandle : Option String := none
  targetLookupSucceeded : Bool := true
  targetBlocks : List String := ["M/B"]
  position : String := "position"
  positionRead : Bool := true
  addBlockSucceeded : Bool := true
  mask : Pairs := []
  maskSucceeded : Bool := true
  deleted : Bool := true
  positioned : Bool := true
  liveHandle : Option String := some "H"
  outputExisted : Bool := false
  referenceFileKind : Int := 2
  outputFileKind : Int := 2
  referenceLoad : Option (Data α) := none
  outputLoad : Option (Data α) := none

structure Line (α : Type) where
  block : String
  location : String
  model : String
  parameters : Pairs := []
  responses : Responses α := {}

inductive Verdict where
  | passed
  | failed
  | ignored
  deriving DecidableEq

/-- The target query carries a literal escaped stem. Simulation operations
    carry the handle to close on an exception before rethrowing. -/
inductive Action where
  | call (op : String) (args : List String)
  | caught (op : String) (args : List String) (success : Bool)
  | targetSearch (root : String) (depth : Nat) (left literal right : String) (success : Bool)
  | setMask (dest : String) (args written : Pairs) (warn : List String) (success : Bool)
  | protectedCall (op : String) (args : List String) (closeOnThrow : Option String)
  deriving DecidableEq

inductive Event (α : Type) where
  | action (operation : Action)
  | closeModel (handle : String) (save : Bool)
  | verdict (lineNumber : Nat) (model : String) (value : Verdict)
  | summary
  deriving DecidableEq

structure Counts where
  passed : Nat := 0
  failed : Nat := 0
  ignored : Nat := 0
  deriving DecidableEq

def increment (s : Counts) : Verdict → Counts
  | .passed => { s with passed := s.passed + 1 }
  | .failed => { s with failed := s.failed + 1 }
  | .ignored => { s with ignored := s.ignored + 1 }

structure State (α : Type) where
  workspace : Workspace α := {}
  counts : Counts := {}
  externalCalls : Nat := 0
  deriving DecidableEq

def interruptible : Event α → Bool
  | .action (.call _ _) | .action (.protectedCall _ _ _) | .closeModel _ _ => true
  | _ => false

def applyEvent (s : State α) (e : Event α) : State α :=
  match e with
  | .verdict _ _ v => { s with counts := increment s.counts v }
  | _ => { s with externalCalls := s.externalCalls + (interruptible e).toNat }

def throwsAt (faultAt : Option Nat) (s : State α) (e : Event α) : Bool :=
  faultAt == some s.externalCalls && interruptible e

def unwindModel : Event α → Option String
  | .action (.protectedCall _ _ close) => close
  | _ => none

/-- Independent source accounting. Ordinary and protected calls, including
    load_system and model close, each occupy one external call ordinal.
    Setup outcomes handled by the source's catch are supplied separately. -/
def callCost : Event α → Nat
  | .action (.call _ _) => 1
  | .action (.protectedCall _ _ _) => 1
  | .action (.caught _ _ _) => 0
  | .action (.targetSearch _ _ _ _ _ _) => 0
  | .action (.setMask _ _ _ _ _) => 0
  | .closeModel _ _ => 1
  | .verdict _ _ _ => 0
  | .summary => 0

def SourceStep (s : State α) (e : Event α) : State α :=
  ⟨s.workspace, (match e with
    | .verdict _ _ v => increment s.counts v
    | _ => s.counts), s.externalCalls + callCost e⟩

theorem step_contract (s : State α) (e : Event α) :
    applyEvent s e = SourceStep s e := by
  cases e with
  | action op => cases op <;> rfl
  | closeModel | verdict | summary => rfl

theorem external_calls_step (s : State α) (e : Event α) :
    (applyEvent s e).externalCalls = s.externalCalls + callCost e := by
  rw [step_contract]
  rfl

theorem fault_eligibility (f : Option Nat) (s : State α) (e : Event α) :
    throwsAt f s e = true ↔ f = some s.externalCalls ∧ callCost e = 1 := by
  cases e with
  | action op => cases op <;> simp [throwsAt, interruptible, callCost]
  | closeModel | verdict | summary => simp [throwsAt, interruptible, callCost]

inductive Finish where
  | eof
  | sectionEnd (lineNumber : Nat)
  | unitEnd (lineNumber : Nat)
  | stopped (lineNumber : Nat) (verdict : Verdict)
  | fileMissing
  | headerMissing
  | libraryMissing (name : String)
  | dirtyLibrary (name : String)
  | sectionMissing
  | blockMissing
  deriving DecidableEq

structure Plan (α : Type) where
  events : List (Event α)
  finish : Finish

structure Execution (α : Type) where
  observed : List (Event α)
  state : State α
  fault : Option Nat
  errorClose : Option String
/-- Small-step executable semantics of the emitted effect program. -/
def execute (faultAt : Option Nat) : List (Event α) → State α → Execution α
  | [], s => ⟨[], s, none, none⟩
  | e :: es, s =>
    if throwsAt faultAt s e then ⟨[e], s, some s.externalCalls, unwindModel e⟩
    else
      let r := execute faultAt es (applyEvent s e)
      ⟨e :: r.observed, r.state, r.fault, r.errorClose⟩

/-- The specification uses the independent call ordinals on both branches. -/
inductive Executes (faultAt : Option Nat) :
    List (Event α) → State α → Execution α → Prop where
  | nil (s) : Executes faultAt [] s ⟨[], s, none, none⟩
  | fault (e es s) (h : faultAt = some s.externalCalls ∧ callCost e = 1) :
      Executes faultAt (e :: es) s ⟨[e], s, some s.externalCalls, unwindModel e⟩
  | step (e es s r) (h : ¬ (faultAt = some s.externalCalls ∧ callCost e = 1))
      (tail : Executes faultAt es (SourceStep s e) r) :
      Executes faultAt (e :: es) s ⟨e :: r.observed, r.state, r.fault, r.errorClose⟩

theorem execute_contract (faultAt : Option Nat) (events : List (Event α)) (s : State α) :
    Executes faultAt events s (execute faultAt events s) := by
  induction events generalizing s with
  | nil => exact .nil s
  | cons e es ih =>
    unfold execute
    rw [step_contract]
    split
    · exact .fault e es s ((fault_eligibility _ _ _).mp (by assumption))
    · exact .step e es s _ (mt (fault_eligibility _ _ _).mpr (by assumption)) (ih _)

/-- The failed attempt is observed but does not advance the completed-call
    counter. Its index is the next ordinal after every successful call. -/
theorem execution_call_count (events : List (Event α)) (s : State α) (f : Option Nat) :
    let r := execute f events s
    r.state.externalCalls + r.fault.isSome.toNat = s.externalCalls + (r.observed.map callCost).sum ∧
      (r.fault = none ∨ (r.fault = some r.state.externalCalls ∧ f = r.fault)) := by
  have h := execute_contract f events s
  generalize execute f events s = r at *
  induction h with
  | nil => simp
  | fault e es s h => simp [h.1, h.2]
  | step e es s r _ _ ih =>
    simpa [SourceStep, Nat.add_assoc] using ih

theorem execute_observed_prefix (faultAt : Option Nat) (events : List (Event α)) (s : State α) :
    ∃ rest, events = (execute faultAt events s).observed ++ rest := by
  induction events generalizing s with
  | nil => exact ⟨[], rfl⟩
  | cons e es ih =>
    unfold execute
    split
    · exact ⟨es, rfl⟩
    · obtain ⟨rest, hr⟩ := ih (applyEvent s e)
      exact ⟨rest, by simp only [List.cons_append]; exact congrArg (List.cons e) hr⟩

theorem no_fault_executes_all (events : List (Event α)) (s : State α) :
    (execute none events s).observed = events ∧
    (execute none events s).state = events.foldl applyEvent s ∧
    (execute none events s).fault = none ∧ (execute none events s).errorClose = none := by
  induction events generalizing s with
  | nil => simp [execute]
  | cons e es ih =>
    have hn : throwsAt none s e = false := by cases e <;> rfl
    simp [execute, hn, ih, List.foldl_cons]

theorem simulation_rethrows (op : String) (args : List String) (handle : Option String)
    (s : State α) (rest : List (Event α)) :
    execute (some s.externalCalls) (.action (.protectedCall op args handle) :: rest) s =
      ⟨[.action (.protectedCall op args handle)], s, some s.externalCalls, handle⟩ := by
  simp [execute, throwsAt, interruptible, unwindModel]

def modelName (l : Line α) := l.responses.fileStem.getD l.model
def replacement (l : Line α) := modelName l ++ "/" ++ l.block ++ "1"
def hasBlockChoice (l : Line α) := l.parameters.any (fun p => p.1 == "BlockChoice")
def targets (l : Line α) := l.responses.targetBlocks.filter (fun t => t != modelName l)

def setupReached (l : Line α) : Bool :=
  !l.location.isEmpty && !l.model.isEmpty && !l.responses.alreadyLoaded &&
    l.responses.modelFileKind == 4

def sourceReady (l : Line α) : Bool :=
  setupReached l && l.responses.libraryLookupSucceeded && l.responses.sourceFound

def owned (l : Line α) : Option String :=
  if sourceReady l then
    if l.responses.warningSucceeded then l.responses.loadedHandle.or l.responses.partialHandle
    else l.responses.partialHandle
  else none

def closeHandle (l : Line α) : Option String :=
  (owned l).filter (fun h => l.responses.liveHandle == some h)

def targetReached (l : Line α) : Bool :=
  sourceReady l && l.responses.warningSucceeded && l.responses.loadedHandle.isSome &&
    l.responses.targetLookupSucceeded && (targets l).length == 1

def additionReached (l : Line α) := targetReached l && l.responses.positionRead
def configureReached (l : Line α) :=
  additionReached l && l.responses.addBlockSucceeded && !hasBlockChoice l
def simulationReached (l : Line α) :=
  configureReached l && l.responses.maskSucceeded && l.responses.deleted && l.responses.positioned

def loadingReached (l : Line α) :=
  simulationReached l && l.responses.referenceFileKind == 2 && l.responses.outputFileKind == 2

def setupActions (l : Line α) : List Action :=
  let r := l.responses
  let name := modelName l
  let dest := replacement l
  let target := (targets l).headD ""
  (if l.location.isEmpty || l.model.isEmpty then [] else
    [.call "bdIsLoaded" [name]] ++
    (if r.alreadyLoaded then [] else [.call "exist" [l.model, "file"]])) ++
  (if setupReached l then
    [.caught "find_system" [l.location, "SearchDepth", "0", "Type", "block"] r.libraryLookupSucceeded]
   else []) ++
  (if sourceReady l then
    [.caught "warning" ["off", "Simulink:SL_LoadMdlParameterizedLink"] r.warningSucceeded] ++
    (if r.warningSucceeded then [.caught "load_system" [l.model] r.loadedHandle.isSome] else []) ++
    (if r.warningSucceeded && r.loadedHandle.isSome then
      [.targetSearch name 1 "^" l.block "\\d*$" r.targetLookupSucceeded]
     else [.call "bdIsLoaded" [name]] ++
       (if r.partialHandle.isSome then [.call "get_param" [name, "Handle"]] else []))
   else []) ++
  (if targetReached l then [.caught "get_param" [target, "Position"] r.positionRead] else []) ++
  (if additionReached l then [.caught "add_block" [l.location, dest] r.addBlockSucceeded] else []) ++
  (if configureReached l then
    [.setMask dest l.parameters (maskValues r.mask l.parameters)
      (unknownKeys r.mask l.parameters) r.maskSucceeded] ++
    (if r.maskSucceeded then [.caught "delete_block" [target] r.deleted] ++
      (if r.deleted then [.caught "set_param" [dest, "Position", r.position] r.positioned] else [])
     else [])
   else [])

/-- Current-directory output and path-resolved reference are distinct.
    A protected call records the exact cleanup action on any exception. -/
def simulateActions (l : Line α) : List Action :=
  let r := l.responses
  let ref := l.model ++ "_reference.mat"
  let out := l.model ++ "_output.mat"
  let call := fun op args => Action.protectedCall op args (closeHandle l)
  [call "exist" ["pwd", out, "file"]] ++
  (if r.outputExisted then [call "delete" ["pwd", out]] else []) ++
  [call "sim" [l.model], call "exist" [ref, "file"]] ++
  (if r.referenceFileKind == 2 then
    [call "exist" ["pwd", out, "file"]] ++
    (if r.outputFileKind == 2 then
      [call "load" [ref], call "load" ["pwd", out], call "isfield" ["ref_s", "reference"]] ++
      (if r.referenceLoad.isSome then
        [call "isfield" ["out_s", "output"]] ++
        (if r.outputLoad.isSome then [call "compare" ["ref_s.reference", "out_s.output"]] else [])
       else [])
     else [])
   else [])

def trialActions (l : Line α) : List Action :=
  setupActions l ++ if simulationReached l then simulateActions l else []

def compareTrial [DecidableEq α] (l : Line α) : Verdict :=
  if loadingReached l then
    match l.responses.referenceLoad, l.responses.outputLoad with
    | some a, some b => if compareData a b then .passed else .failed
    | _, _ => .ignored
  else .ignored

structure Trial (α : Type) where
  events : List (Event α)
  workspace : Workspace α
  verdict : Verdict
  stopped : Bool

def trial [DecidableEq α] (opts : Options) (ws : Workspace α) (n : Nat) (l : Line α) : Trial α :=
  let v := compareTrial l
  let close := if opts.stopFirstFail == "on" && v == .failed then none else closeHandle l
  ⟨(trialActions l).map Event.action ++ [.verdict n l.model v] ++
     close.toList.map (fun h => .closeModel h false), ws, v,
     opts.stopFirstFail == "on" && v != .passed⟩

/-- Literal gates and argument lists for the source projection, independent
    of the executable helpers and of the staged action constructors. -/
def SourceReady (l : Line α) : Bool :=
  let r := l.responses
  !l.location.isEmpty && !l.model.isEmpty && !r.alreadyLoaded && r.modelFileKind == 4 &&
    r.libraryLookupSucceeded && r.sourceFound

def SourceClose (l : Line α) : Option String :=
  let r := l.responses
  let handle := if SourceReady l then
    if r.warningSucceeded then r.loadedHandle.or r.partialHandle else r.partialHandle
    else none
  handle.filter (fun h => r.liveHandle == some h)

def SourceSimulation (l : Line α) : Bool :=
  let r := l.responses
  let found := r.targetBlocks.filter (fun x => x != r.fileStem.getD l.model)
  SourceReady l && r.warningSucceeded && r.loadedHandle.isSome &&
    r.targetLookupSucceeded && found.length == 1 && r.positionRead && r.addBlockSucceeded &&
    !(l.parameters.any (fun p => p.1 == "BlockChoice")) &&
    r.maskSucceeded && r.deleted && r.positioned

def SourceSetup (l : Line α) : List Action :=
  let r := l.responses
  let root := r.fileStem.getD l.model
  let filtered := r.targetBlocks.filter (fun t => t != root)
  let one := SourceReady l && r.warningSucceeded && r.loadedHandle.isSome &&
    r.targetLookupSucceeded && filtered.length == 1
  let dest := root ++ "/" ++ l.block ++ "1"
  (if l.location.isEmpty || l.model.isEmpty then [] else
    [.call "bdIsLoaded" [root]] ++
    (if r.alreadyLoaded then [] else [.call "exist" [l.model, "file"]])) ++
  (if !l.location.isEmpty && !l.model.isEmpty && !r.alreadyLoaded && r.modelFileKind == 4 then
    [.caught "find_system" [l.location, "SearchDepth", "0", "Type", "block"] r.libraryLookupSucceeded]
   else []) ++
  (if SourceReady l then
    [.caught "warning" ["off", "Simulink:SL_LoadMdlParameterizedLink"] r.warningSucceeded] ++
    (if r.warningSucceeded then [.caught "load_system" [l.model] r.loadedHandle.isSome] else []) ++
    (if r.warningSucceeded && r.loadedHandle.isSome then
      [.targetSearch root 1 "^" l.block "\\d*$" r.targetLookupSucceeded]
     else [.call "bdIsLoaded" [root]] ++
       (if r.partialHandle.isSome then [.call "get_param" [root, "Handle"]] else []))
   else []) ++
  (if one then [.caught "get_param" [filtered.headD "", "Position"] r.positionRead] else []) ++
  (if one && r.positionRead then [.caught "add_block" [l.location, dest] r.addBlockSucceeded] else []) ++
  (if one && r.positionRead && r.addBlockSucceeded &&
      !(l.parameters.any (fun p => p.1 == "BlockChoice")) then
    [.setMask dest l.parameters (maskValues r.mask l.parameters)
      ((l.parameters.map Prod.fst).filter (fun k => (r.mask.lookup k).isNone)) r.maskSucceeded] ++
    (if r.maskSucceeded then [.caught "delete_block" [filtered.headD ""] r.deleted] ++
      (if r.deleted then [.caught "set_param" [dest, "Position", r.position] r.positioned] else [])
     else [])
   else [])

def SourceCompare (l : Line α) : List Action :=
  let r := l.responses
  let ref := l.model ++ "_reference.mat"
  let out := l.model ++ "_output.mat"
  let op := fun name args => Action.protectedCall name args (SourceClose l)
  [op "exist" ["pwd", out, "file"]] ++
  (if r.outputExisted then [op "delete" ["pwd", out]] else []) ++
  [op "sim" [l.model], op "exist" [ref, "file"]] ++
  (if r.referenceFileKind == 2 then
    [op "exist" ["pwd", out, "file"]] ++
    (if r.outputFileKind == 2 then
      [op "load" [ref], op "load" ["pwd", out], op "isfield" ["ref_s", "reference"]] ++
      (if r.referenceLoad.isSome then
        [op "isfield" ["out_s", "output"]] ++
        (if r.outputLoad.isSome then [op "compare" ["ref_s.reference", "out_s.output"]] else [])
       else [])
     else [])
   else [])

theorem setup_contract (l : Line α) :
    setupActions l = SourceSetup l ∧ simulationReached l = SourceSimulation l ∧
    closeHandle l = SourceClose l := ⟨rfl, rfl, rfl⟩

theorem simulation_contract (l : Line α) :
    trialActions l = SourceSetup l ++ (if SourceSimulation l then SourceCompare l else []) := rfl

theorem stale_output_deleted (l : Line α) (h : l.responses.outputExisted = true) :
    (simulateActions l).take 3 =
      [.protectedCall "exist" ["pwd", l.model ++ "_output.mat", "file"] (closeHandle l),
       .protectedCall "delete" ["pwd", l.model ++ "_output.mat"] (closeHandle l),
       .protectedCall "sim" [l.model] (closeHandle l)] := by
  dsimp only [simulateActions]
  rw [h]
  rfl

def expectedVerdict [DecidableEq α] (l : Line α) : Verdict :=
  if SourceSimulation l && l.responses.referenceFileKind == 2 && l.responses.outputFileKind == 2 then
    match l.responses.referenceLoad, l.responses.outputLoad with
    | some a, some b => if Agrees a b then .passed else .failed
    | _, _ => .ignored
  else .ignored

theorem comparison_contract [DecidableEq α] (l : Line α) :
    compareTrial l = expectedVerdict l := by
  unfold compareTrial loadingReached expectedVerdict
  rw [(setup_contract l).2.1]
  split
  · cases l.responses.referenceLoad <;> cases l.responses.outputLoad <;>
      simp [compareData_contract]
  · rfl

def expectedEvents [DecidableEq α] (opts : Options) (n : Nat) (l : Line α) : List (Event α) :=
  let v := expectedVerdict l
  let close := if opts.stopFirstFail = "on" ∧ v = .failed then none else SourceClose l
  (SourceSetup l ++ (if SourceSimulation l then SourceCompare l else [])).map Event.action ++
    [.verdict n l.model v] ++ close.toList.map (fun h => .closeModel h false)

def TrialContract [DecidableEq α] (opts : Options) (ws : Workspace α)
    (n : Nat) (l : Line α) (result : Trial α) : Prop :=
  result.verdict = expectedVerdict l ∧ result.workspace = ws ∧
  result.events = expectedEvents opts n l ∧
  result.stopped = (opts.stopFirstFail == "on" && result.verdict != .passed)

theorem trial_classification [DecidableEq α] (opts : Options)
    (ws : Workspace α) (n : Nat) (l : Line α) :
    (trial opts ws n l).verdict = expectedVerdict l := comparison_contract l

theorem trial_workspace [DecidableEq α] (opts : Options)
    (ws : Workspace α) (n : Nat) (l : Line α) : (trial opts ws n l).workspace = ws := rfl

theorem trial_stop [DecidableEq α] (opts : Options) (ws : Workspace α) (n : Nat) (l : Line α) :
    (trial opts ws n l).stopped =
      (opts.stopFirstFail == "on" && (trial opts ws n l).verdict != .passed) := rfl

theorem trial_events [DecidableEq α] (opts : Options) (ws : Workspace α) (n : Nat) (l : Line α) :
    (trial opts ws n l).events = expectedEvents opts n l := by
  simp [trial, expectedEvents, comparison_contract, simulation_contract, (setup_contract l).2.2]

theorem trial_contract [DecidableEq α] (opts : Options)
    (ws : Workspace α) (n : Nat) (l : Line α) :
    TrialContract opts ws n l (trial opts ws n l) :=
  ⟨trial_classification _ _ _ _, rfl, trial_events _ _ _ _, rfl⟩

theorem pass_iff_fresh_pair [DecidableEq α] (opts : Options)
    (ws : Workspace α) (n : Nat) (l : Line α) :
    (trial opts ws n l).verdict = .passed ↔
      SourceSimulation l = true ∧ l.responses.referenceFileKind = 2 ∧
      l.responses.outputFileKind = 2 ∧
      ∃ a b, l.responses.referenceLoad = some a ∧ l.responses.outputLoad = some b ∧ Agrees a b := by
  rw [trial_classification]
  cases ha : l.responses.referenceLoad <;> cases hb : l.responses.outputLoad <;>
    simp [expectedVerdict, ha, hb, and_assoc]
  split <;> simp_all

theorem missing_field_ignored [DecidableEq α] (opts : Options)
    (ws : Workspace α) (n : Nat) (l : Line α)
    (h : l.responses.referenceLoad = none ∨ l.responses.outputLoad = none) :
    (trial opts ws n l).verdict = .ignored := by
  rw [trial_classification]
  rcases h with h | h <;> cases ha : l.responses.referenceLoad <;>
    simp_all [expectedVerdict]

theorem source_required [DecidableEq α] (opts : Options)
    (ws : Workspace α) (n : Nat) (l : Line α)
    (h : l.responses.libraryLookupSucceeded = false ∨ l.responses.sourceFound = false) :
    (trial opts ws n l).verdict = .ignored ∧ owned l = none ∧
    trialActions l = setupActions l ∧ additionReached l = false := by
  have hs : sourceReady l = false := by rcases h with h | h <;> simp [sourceReady, h]
  have ht : simulationReached l = false := by
    simp [simulationReached, configureReached, additionReached, targetReached, hs]
  simp [trial, compareTrial, loadingReached, ht, owned, hs, trialActions, additionReached, targetReached]

theorem unique_target_required [DecidableEq α] (opts : Options)
    (ws : Workspace α) (n : Nat) (l : Line α)
    (h : (l.responses.targetBlocks.filter (fun t => t != modelName l)).length ≠ 1) :
    (trial opts ws n l).verdict = .ignored ∧ additionReached l = false := by
  simp [trial, compareTrial, loadingReached, simulationReached, configureReached,
    additionReached, targetReached, targets, h]

theorem ownership_iff (l : Line α) (h : String) :
    closeHandle l = some h ↔ owned l = some h ∧ l.responses.liveHandle = some h := by
  simp [closeHandle, Option.filter_eq_some_iff]

def closedModels (es : List (Event α)) : List String :=
  es.filterMap (fun e => match e with
    | .closeModel handle _ => some handle
    | _ => none)

theorem closed_actions (ops : List Action) :
    closedModels (α := α) (ops.map Event.action) = [] := by
  induction ops with
  | nil => rfl
  | cons a as ih => exact ih

theorem trial_close_exact [DecidableEq α] (opts : Options)
    (ws : Workspace α) (n : Nat) (l : Line α) :
    closedModels (trial opts ws n l).events =
      if opts.stopFirstFail = "on" ∧ (trial opts ws n l).verdict = .failed
      then [] else (closeHandle l).toList := by
  have h := closed_actions (α := α) (trialActions l)
  unfold closedModels at *
  cases he : closeHandle l <;> by_cases hv : opts.stopFirstFail = "on" ∧ compareTrial l = .failed <;>
    simp [trial, he, hv, List.filterMap_append, h]

theorem close_at_most_once [DecidableEq α] (opts : Options)
    (ws : Workspace α) (n : Nat) (l : Line α) :
    (closedModels (trial opts ws n l).events).length ≤ 1 := by
  rw [trial_close_exact]
  split
  · decide
  · cases closeHandle l <;> simp

theorem preloaded_untouched [DecidableEq α] (opts : Options)
    (ws : Workspace α) (n : Nat) (l : Line α) (h : l.responses.alreadyLoaded = true) :
    (trial opts ws n l).verdict = .ignored ∧ owned l = none ∧
    closedModels (trial opts ws n l).events = [] := by
  rw [trial_close_exact]
  simp [trial, compareTrial, loadingReached, simulationReached, configureReached, additionReached,
    targetReached, closeHandle, owned, sourceReady, setupReached, h]

def successfulLine (data : Data α) : Line α :=
  ⟨"B", "L/B", "M", [], { referenceLoad := some data, outputLoad := some data }⟩

theorem productive_trial [DecidableEq α] (opts : Options)
    (data : Data α) (n : Nat) (ws : Workspace α) :
    (trial opts ws n (successfulLine data)).verdict = .passed ∧
    (trial opts ws n (successfulLine data)).stopped = false := by
  have hv : (trial opts ws n (successfulLine data)).verdict = .passed :=
    (pass_iff_fresh_pair _ _ _ _).mpr ⟨rfl, rfl, rfl, data, data, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [trial_stop, hv]

abbrev NumberedLine (α : Type) := Nat × Line α

def numberLines : Nat → List (Line α) → List (NumberedLine α)
  | _, [] => []
  | n, line :: rest => (n, line) :: numberLines (n + 1) rest

theorem numberLines_length (n : Nat) (lines : List (Line α)) :
    (numberLines n lines).length = lines.length := by
  induction lines generalizing n with
  | nil => rfl
  | cons line lines ih => simp [numberLines, ih]

def sectionHeader (subsection : String) (line : Line α) : Bool :=
  line.block == "%" && line.location == "#" && line.model == subsection

def sectionBoundary (opts : Options) (line : Line α) : Bool :=
  opts.testType != "all" && line.block == "%" && line.location == "#"

def unitBoundary (opts : Options) (line : Line α) : Bool :=
  opts.testType == "unit" && line.block != opts.block

def commentLine (line : Line α) : Bool := line.block.isEmpty || line.block.startsWith "%"

theorem dispatch_contract (o : Options) (l : Line α) :
    (sectionHeader o.subsection l = true ↔ l.block = "%" ∧ l.location = "#" ∧ l.model = o.subsection) ∧
    (sectionBoundary o l = true ↔ o.testType ≠ "all" ∧ l.block = "%" ∧ l.location = "#") ∧
    (commentLine l = true ↔ l.block = "" ∨ l.block.startsWith "%" = true) ∧
    (unitBoundary o l = true ↔ o.testType = "unit" ∧ l.block ≠ o.block) := by
  simp [sectionHeader, sectionBoundary, unitBoundary, commentLine, and_assoc]

/-- Search retains the matching row, so event identity is never reconstructed from payload. -/
def seekSection (subsection : String) : List (NumberedLine α) → Option (List (NumberedLine α))
  | [] => none
  | row :: rows => if sectionHeader subsection row.2 then some (row :: rows)
                  else seekSection subsection rows

inductive Selection (α : Type) where
  | ready (lines : List (NumberedLine α))
  | stopped (why : Finish)

def seekBlock (block : String) : List (NumberedLine α) → Selection α
  | [] => .stopped .blockMissing
  | row :: rows =>
    if row.2.block == block then .ready (row :: rows)
    else if row.2.block == "%" && row.2.location == "#" then .stopped .blockMissing
    else seekBlock block rows

def selectLines (opts : Options) (lines : List (NumberedLine α)) : Selection α :=
  if opts.testType == "all" then .ready lines
  else
    match seekSection opts.subsection lines with
    | none => .stopped .sectionMissing
    | some [] => .stopped .sectionMissing
    | some (header :: rest) =>
      if opts.testType == "section" then .ready rest
      else if opts.testType == "unit" || opts.testType == "section from block" then
        if opts.block == " " then .ready (header :: rest) else seekBlock opts.block rest
      else .ready (header :: rest)

/-- Independent suffix contract for the subsection search. -/
def SectionSuffix (subsection : String) (input suffix : List (NumberedLine α)) : Prop :=
  ∃ skipped row rest, input = skipped ++ row :: rest ∧ suffix = row :: rest ∧
    sectionHeader subsection row.2 = true ∧
    ∀ r ∈ skipped, sectionHeader subsection r.2 = false

theorem seekSection_sound (subsection : String) (lines suffix : List (NumberedLine α))
    (h : seekSection subsection lines = some suffix) : SectionSuffix subsection lines suffix := by
  induction lines with
  | nil => simp [seekSection] at h
  | cons row rows ih =>
    simp only [seekSection] at h
    split at h
    · cases h
      exact ⟨[], row, rows, rfl, rfl, by assumption, by simp⟩
    · obtain ⟨skipped, found, rest, hrows, hs, hf, hall⟩ := ih h
      refine ⟨row :: skipped, found, rest, ?_, hs, hf, ?_⟩
      · simp [hrows]
      · intro r hr
        rcases List.mem_cons.mp hr with hr | hr
        · subst r; simpa using ‹¬ sectionHeader subsection row.2 = true›
        · exact hall r hr

theorem seekSection_missing (subsection : String) (lines : List (NumberedLine α)) :
    seekSection subsection lines = none ↔ ∀ r ∈ lines, sectionHeader subsection r.2 = false := by
  induction lines with
  | nil => simp [seekSection]
  | cons row rows ih =>
    simp only [seekSection]
    split <;> simp_all

/-- Source search rules for the first matching block or the next section boundary. -/
inductive BlockSearch (block : String) : List (NumberedLine α) → Selection α → Prop where
  | nil : BlockSearch block [] (.stopped .blockMissing)
  | found (row rows) (h : (row.2.block == block) = true) :
      BlockSearch block (row :: rows) (.ready (row :: rows))
  | boundary (row rows) (h : (row.2.block == block) = false)
      (hb : (row.2.block == "%" && row.2.location == "#") = true) :
      BlockSearch block (row :: rows) (.stopped .blockMissing)
  | skip (row rows result) (h : (row.2.block == block) = false)
      (hb : (row.2.block == "%" && row.2.location == "#") = false)
      (tail : BlockSearch block rows result) :
      BlockSearch block (row :: rows) result

theorem seekBlock_contract (block : String) (lines : List (NumberedLine α)) :
    BlockSearch block lines (seekBlock block lines) := by
  induction lines with
  | nil => exact .nil
  | cons row rows ih =>
    unfold seekBlock
    split
    · exact .found row rows (by assumption)
    · have h : (row.2.block == block) = false := by simpa using ‹¬ (row.2.block == block) = true›
      split
      · exact .boundary row rows h (by assumption)
      · exact .skip row rows _ h (by simpa using ‹¬ (row.2.block == "%" && row.2.location == "#") = true›) ih

def BlockSuffix (block : String) (input suffix : List (NumberedLine α)) : Prop :=
  ∃ skipped row rest, input = skipped ++ row :: rest ∧ suffix = row :: rest ∧
    row.2.block = block ∧ ∀ r ∈ skipped,
      r.2.block ≠ block ∧ (r.2.block ≠ "%" ∨ r.2.location ≠ "#")

theorem seekBlock_first (block : String) (lines suffix : List (NumberedLine α))
    (h : seekBlock block lines = .ready suffix) : BlockSuffix block lines suffix := by
  induction lines with
  | nil => simp [seekBlock] at h
  | cons row rows ih =>
    unfold seekBlock at h
    split at h
    · cases h
      exact ⟨[], row, rows, rfl, rfl, by simpa using ‹(row.2.block == block) = true›, by simp⟩
    · have hm : row.2.block ≠ block := by simpa using ‹¬ (row.2.block == block) = true›
      split at h
      · cases h
      · obtain ⟨skipped, found, rest, hi, hs, hf, hall⟩ := ih h
        refine ⟨row :: skipped, found, rest, by simp [hi], hs, hf, ?_⟩
        intro r hr
        rcases List.mem_cons.mp hr with hr | hr
        · subst r
          refine ⟨hm, ?_⟩
          by_cases hb : row.2.block = "%"
          · exact Or.inr (by simpa [hb] using ‹¬ (row.2.block == "%" && row.2.location == "#") = true›)
          · exact Or.inl hb
        · exact hall r hr

/-- Independent complete partition of the resolved selector's source branches. -/
inductive SelectionContract (opts : Options) (input : List (NumberedLine α)) : Selection α → Prop where
  | all (h : opts.testType = "all") : SelectionContract opts input (.ready input)
  | missing (h : opts.testType ≠ "all")
      (absent : ∀ r ∈ input, sectionHeader opts.subsection r.2 = false) :
      SelectionContract opts input (.stopped .sectionMissing)
  | selectedSection (header rest) (h : opts.testType = "section")
      (found : SectionSuffix opts.subsection input (header :: rest)) :
      SelectionContract opts input (.ready rest)
  | sentinel (header rest) (h : opts.testType = "unit" ∨ opts.testType = "section from block")
      (space : opts.block = " ")
      (found : SectionSuffix opts.subsection input (header :: rest)) :
      SelectionContract opts input (.ready (header :: rest))
  | block (header rest selected) (h : opts.testType = "unit" ∨ opts.testType = "section from block")
      (space : opts.block ≠ " ") (found : SectionSuffix opts.subsection input (header :: rest))
      (search : BlockSearch opts.block rest selected) :
      SelectionContract opts input selected
  | other (header rest) (ha : opts.testType ≠ "all") (hs : opts.testType ≠ "section")
      (hu : opts.testType ≠ "unit") (hf : opts.testType ≠ "section from block")
      (found : SectionSuffix opts.subsection input (header :: rest)) :
      SelectionContract opts input (.ready (header :: rest))

theorem selection_contract (opts : Options) (lines : List (NumberedLine α)) :
    SelectionContract opts lines (selectLines opts lines) := by
  unfold selectLines
  split
  · exact .all (by simpa using ‹(opts.testType == "all") = true›)
  · have ha : opts.testType ≠ "all" := by simpa using ‹¬ (opts.testType == "all") = true›
    cases hs : seekSection opts.subsection lines with
    | none => exact .missing ha ((seekSection_missing _ _).mp hs)
    | some suffix =>
      have found := seekSection_sound opts.subsection lines suffix hs
      cases suffix with
      | nil =>
        obtain ⟨_, _, _, _, impossible, _⟩ := found
        cases impossible
      | cons header rest =>
        dsimp only
        split
        · exact .selectedSection header rest (by simpa using ‹(opts.testType == "section") = true›) found
        · have hsec : opts.testType ≠ "section" := by simpa using ‹¬ (opts.testType == "section") = true›
          split
          · have hm : opts.testType = "unit" ∨ opts.testType = "section from block" := by
              simpa using ‹(opts.testType == "unit" || opts.testType == "section from block") = true›
            split
            · exact .sentinel header rest hm (by simpa using ‹(opts.block == " ") = true›) found
            · exact .block header rest _ hm (by simpa using ‹¬ (opts.block == " ") = true›)
                found (seekBlock_contract _ _)
          · have hm : opts.testType ≠ "unit" ∧ opts.testType ≠ "section from block" := by
              simpa using ‹¬ (opts.testType == "unit" || opts.testType == "section from block") = true›
            exact .other header rest ha hsec hm.1 hm.2 found

theorem all_mode_reads_first (opts : Options) (lines : List (Line α))
    (h : opts.testType = "all") :
    selectLines opts (numberLines 2 lines) = .ready (numberLines 2 lines) := by
  simp [selectLines, h]

def body [DecidableEq α] (opts : Options) :
    List (NumberedLine α) → Workspace α → Plan α
  | [], _ => ⟨[], .eof⟩
  | (n, line) :: rest, ws =>
    if sectionBoundary opts line then ⟨[], .sectionEnd n⟩
    else if commentLine line then body opts rest ws
    else if unitBoundary opts line then ⟨[], .unitEnd n⟩
    else
      let current := trial opts ws n line
      if current.stopped then ⟨current.events, .stopped n current.verdict⟩
      else
        let tail := body opts rest current.workspace
        ⟨current.events ++ tail.events, tail.finish⟩

theorem skip_blank_or_comment [DecidableEq α] (opts : Options) (ws : Workspace α)
    (n : Nat) (l : Line α) (rest : List (NumberedLine α))
    (hs : opts.testType = "all" ∨ l.block ≠ "%" ∨ l.location ≠ "#")
    (hc : l.block = "" ∨ l.block.startsWith "%" = true) :
    body opts ((n,l)::rest) ws = body opts rest ws := by
  have h : sectionBoundary opts l = false := by
    rcases hs with hs | hs | hs <;> simp [sectionBoundary, hs]
  simp [body, h, (dispatch_contract opts l).2.2.1.mpr hc]

theorem boundary_priority [DecidableEq α] (opts : Options) (ws : Workspace α)
    (n : Nat) (l : Line α) (rest : List (NumberedLine α))
    (h : opts.testType ≠ "all") (hb : l.block = "%") (hl : l.location = "#") :
    body opts ((n,l)::rest) ws = ⟨[], .sectionEnd n⟩ := by
  simp [body, sectionBoundary, h, hb, hl]

inductive BodyContract [DecidableEq α] (opts : Options) :
    List (NumberedLine α) → Workspace α → Plan α → Prop where
  | nil (ws) : BodyContract opts [] ws ⟨[], .eof⟩
  | sectionEnd (n line rest ws) (h : sectionBoundary opts line = true) :
      BodyContract opts ((n,line)::rest) ws ⟨[], .sectionEnd n⟩
  | comment (n line rest ws result) (hs : sectionBoundary opts line = false)
      (hc : commentLine line = true) (tail : BodyContract opts rest ws result) :
      BodyContract opts ((n,line)::rest) ws result
  | unitEnd (n line rest ws) (hs : sectionBoundary opts line = false)
      (hc : commentLine line = false) (hu : unitBoundary opts line = true) :
      BodyContract opts ((n,line)::rest) ws ⟨[], .unitEnd n⟩
  | stopped (n line rest ws current) (hs : sectionBoundary opts line = false)
      (hc : commentLine line = false) (hu : unitBoundary opts line = false)
      (hcSpec : TrialContract opts ws n line current) (ht : current.stopped = true) :
      BodyContract opts ((n,line)::rest) ws ⟨current.events, .stopped n current.verdict⟩
  | next (n line rest ws current tailResult) (hs : sectionBoundary opts line = false)
      (hc : commentLine line = false) (hu : unitBoundary opts line = false)
      (hcSpec : TrialContract opts ws n line current) (ht : current.stopped = false)
      (tail : BodyContract opts rest current.workspace tailResult) :
      BodyContract opts ((n,line)::rest) ws
        ⟨current.events ++ tailResult.events, tailResult.finish⟩

theorem body_contract [DecidableEq α] (opts : Options)
    (lines : List (NumberedLine α)) (ws : Workspace α) :
    BodyContract opts lines ws (body opts lines ws) := by
  induction lines generalizing ws with
  | nil => exact .nil ws
  | cons row rows ih =>
    rcases row with ⟨n, line⟩
    unfold body
    split
    · exact .sectionEnd n line rows ws (by assumption)
    · have hs : sectionBoundary opts line = false := by simpa using ‹¬ sectionBoundary opts line = true›
      split
      · exact .comment n line rows ws _ hs (by assumption) (ih ws)
      · have hc : commentLine line = false := by simpa using ‹¬ commentLine line = true›
        split
        · exact .unitEnd n line rows ws hs hc (by assumption)
        · have hu : unitBoundary opts line = false := by simpa using ‹¬ unitBoundary opts line = true›
          dsimp only
          split
          · exact .stopped n line rows ws _ hs hc hu (trial_contract _ _ _ _) (by assumption)
          · exact .next n line rows ws _ _ hs hc hu (trial_contract _ _ _ _)
              (by simpa using ‹¬ (trial opts ws n line).stopped = true›) (ih _)

structure Library where
  name : String
  fileKind : Int
  fileStem : Option String := none
  alreadyLoaded : Bool := false
  busDirty : Bool := false
  downDirty : Bool := false

structure FileInput (α : Type) where
  fileName : String
  opened : Bool := true
  libraries : Option (List Library) := some []
  lines : List (Line α) := []
  faultAt : Option Nat := none
  initialLibs : List String := []
  exitLibs : List String := []
  stillLoaded : String → Bool := fun _ => true
  /-- Per-name close outcomes in the cleanup callback, independent of a
      possible outstanding exception from the main program. -/
  libraryCloseFails : String → Bool := fun _ => false

def parentLoad (lib : Library) : Bool :=
  lib.fileStem.getD lib.name == "casper_library" && !lib.alreadyLoaded

def dirtyChild (lib : Library) : Option String :=
  if parentLoad lib then
    if lib.busDirty then some "casper_library_bus"
    else if lib.downDirty then some "casper_library_downconverter"
    else none
  else none

def childChecks (lib : Library) : List (Event α) :=
  if parentLoad lib then
    [.action (.call "require_clean" ["casper_library_bus"])] ++
      (if lib.busDirty then [] else [.action (.call "require_clean" ["casper_library_downconverter"])])
  else []

def libraryPrelude : List Library → List (Event α) × Option Finish
  | [] => ([], none)
  | lib :: libs =>
    let here := [.action (.call "exist" [lib.name, "file"])]
    if lib.fileKind == 4 then
      match dirtyChild lib with
      | some name => (here ++ childChecks lib, some (.dirtyLibrary name))
      | none =>
        let tail := libraryPrelude libs
        (here ++ childChecks lib ++
          [.action (.call "warning" ["off", "Simulink:SL_LoadMdlParameterizedLink"]),
           .action (.call "load_system" [lib.name])] ++ tail.1, tail.2)
    else (here, some (.libraryMissing lib.name))

theorem child_checks_contract (lib : Library) :
    (childChecks lib : List (Event α)) =
      (if lib.fileStem.getD lib.name = "casper_library" ∧ lib.alreadyLoaded = false then
        [.action (.call "require_clean" ["casper_library_bus"])] ++
         (if lib.busDirty then [] else [.action (.call "require_clean" ["casper_library_downconverter"])])
       else []) ∧
    dirtyChild lib =
      (if lib.fileStem.getD lib.name = "casper_library" ∧ lib.alreadyLoaded = false then
         if lib.busDirty then some "casper_library_bus"
         else if lib.downDirty then some "casper_library_downconverter" else none
       else none) := by
  simp [childChecks, dirtyChild, parentLoad]

inductive LibraryContract : List Library → List (Event α) → Option Finish → Prop where
  | nil : LibraryContract [] [] none
  | missing (lib libs) (h : lib.fileKind ≠ 4) :
      LibraryContract (lib :: libs) [.action (.call "exist" [lib.name, "file"])]
        (some (.libraryMissing lib.name))
  | dirty (lib libs name) (h : lib.fileKind = 4) (hd : dirtyChild lib = some name) :
      LibraryContract (lib :: libs)
        ([.action (.call "exist" [lib.name, "file"])] ++ childChecks lib) (some (.dirtyLibrary name))
  | loaded (lib libs events missing) (h : lib.fileKind = 4) (hd : dirtyChild lib = none)
      (tail : LibraryContract libs events missing) :
      LibraryContract (lib :: libs)
        ([.action (.call "exist" [lib.name, "file"])] ++ childChecks lib ++
          [.action (.call "warning" ["off", "Simulink:SL_LoadMdlParameterizedLink"]),
           .action (.call "load_system" [lib.name])] ++ events) missing

theorem guarded_library_contract (libs : List Library) :
    LibraryContract libs (libraryPrelude libs : List (Event α) × Option Finish).1
      (libraryPrelude libs : List (Event α) × Option Finish).2 := by
  induction libs with
  | nil => exact .nil
  | cons lib libs ih =>
    unfold libraryPrelude
    dsimp only
    split
    · have h : lib.fileKind = 4 := by simpa using ‹(lib.fileKind == 4) = true›
      cases hd : dirtyChild lib with
      | some name => exact .dirty lib libs name h hd
      | none => exact .loaded lib libs _ _ h hd ih
    · exact .missing lib libs (by simpa using ‹¬ (lib.fileKind == 4) = true›)

theorem empty_library_prelude : libraryPrelude ([] : List Library) =
    (([], none) : List (Event α) × Option Finish) := rfl

def selectedPlan [DecidableEq α] (opts : Options) (file : FileInput α) : Plan α :=
  match selectLines opts (numberLines 2 file.lines) with
  | .stopped why => ⟨[], why⟩
  | .ready lines =>
    let result := body opts lines {}
    ⟨result.events ++ [.summary], result.finish⟩

theorem all_mode_body [DecidableEq α] (opts : Options) (file : FileInput α)
    (h : opts.testType = "all") :
    selectedPlan opts file =
      ⟨(body opts (numberLines 2 file.lines) {}).events ++ [.summary],
       (body opts (numberLines 2 file.lines) {}).finish⟩ := by
  simp [selectedPlan, all_mode_reads_first opts file.lines h]

inductive SelectedContract [DecidableEq α] (opts : Options)
    (file : FileInput α) : Plan α → Prop where
  | stopped (why) (selected : SelectionContract opts (numberLines 2 file.lines) (.stopped why)) :
      SelectedContract opts file ⟨[], why⟩
  | ready (lines result)
      (selected : SelectionContract opts (numberLines 2 file.lines) (.ready lines))
      (evaluated : BodyContract opts lines {} result) :
      SelectedContract opts file ⟨result.events ++ [.summary], result.finish⟩

theorem selected_contract [DecidableEq α] (opts : Options) (file : FileInput α) :
    SelectedContract opts file (selectedPlan opts file) := by
  have hs := selection_contract opts (numberLines 2 file.lines)
  unfold selectedPlan
  cases h : selectLines opts (numberLines 2 file.lines) with
  | stopped why => exact .stopped why (by simpa [h] using hs)
  | ready lines => exact .ready lines _ (by simpa [h] using hs) (body_contract _ _ _)

def plan [DecidableEq α] (opts : Options) (file : FileInput α) : Plan α :=
  let opened := [.action (.call "fopen" [file.fileName])]
  if !file.opened then ⟨opened, .fileMissing⟩
  else
    let header := opened ++ [.action (.call "fgetl/header" [file.fileName])]
    match file.libraries with
    | none => ⟨header, .headerMissing⟩
    | some libs =>
      let start := header ++ [.action (.call "loaded_libraries" [])]
      let loaded := libraryPrelude libs
      match loaded.2 with
      | some why => ⟨start ++ loaded.1, why⟩
      | none =>
        let selected := selectedPlan opts file
        ⟨start ++ loaded.1 ++ selected.events, selected.finish⟩

inductive PlanContract [DecidableEq α] (opts : Options) (file : FileInput α) : Plan α → Prop where
  | missingFile (h : file.opened = false) :
      PlanContract opts file ⟨[.action (.call "fopen" [file.fileName])], .fileMissing⟩
  | missingHeader (h : file.opened = true) (hl : file.libraries = none) :
      PlanContract opts file
        ⟨[.action (.call "fopen" [file.fileName]), .action (.call "fgetl/header" [file.fileName])],
          .headerMissing⟩
  | stopped (libs events why) (h : file.opened = true)
      (hl : file.libraries = some libs) (loaded : LibraryContract libs events (some why)) :
      PlanContract opts file
        ⟨[.action (.call "fopen" [file.fileName]), .action (.call "fgetl/header" [file.fileName]),
          .action (.call "loaded_libraries" [])] ++ events, why⟩
  | selected (libs events result) (h : file.opened = true)
      (hl : file.libraries = some libs) (loaded : LibraryContract libs events none)
      (selected : SelectedContract opts file result) :
      PlanContract opts file
        ⟨[.action (.call "fopen" [file.fileName]), .action (.call "fgetl/header" [file.fileName]),
          .action (.call "loaded_libraries" [])] ++ events ++ result.events, result.finish⟩

theorem plan_contract [DecidableEq α] (opts : Options) (file : FileInput α) :
    PlanContract opts file (plan opts file) := by
  cases hopen : file.opened with
  | false => simpa [plan, hopen] using (PlanContract.missingFile (opts := opts) hopen)
  | true =>
    cases hlibs : file.libraries with
    | none => simpa [plan, hopen, hlibs] using (PlanContract.missingHeader (opts := opts) hopen hlibs)
    | some libs =>
      have hl := guarded_library_contract (α := α) libs
      cases hp : (libraryPrelude libs : List (Event α) × Option Finish) with
      | mk events missing =>
        have hl' : LibraryContract libs events missing := by simpa [hp] using hl
        cases missing with
        | some why =>
          simpa [plan, hopen, hlibs, hp] using
            (PlanContract.stopped (opts := opts) libs events why hopen hlibs hl')
        | none =>
          simpa [plan, hopen, hlibs, hp] using
            (PlanContract.selected libs events (selectedPlan opts file) hopen hlibs hl'
              (selected_contract opts file))

/-- The two cleanup callbacks have independent scopes. The library trace
    includes the failing attempt and records its name separately. -/
structure Cleanup where
  input : Option String
  libraries : List String
  libraryFault : Option String

def acquiredLibraries (file : FileInput α) : List String :=
  (file.exitLibs.eraseDups.filter (fun name => !file.initialLibs.contains name)).mergeSort

/-- Eligibility is a description of the whole list under the supplied live
    observations. The actual callback only checks names it reaches. -/
def eligibleLibraries (file : FileInput α) : List String :=
  (acquiredLibraries file).filter file.stillLoaded

theorem release_iff (file : FileInput α) (name : String) :
    name ∈ eligibleLibraries file ↔
    name ∈ file.exitLibs ∧ name ∉ file.initialLibs ∧ file.stillLoaded name = true := by
  simp [eligibleLibraries, acquiredLibraries, List.mem_mergeSort, and_assoc]

/-- Tests/test_library.m 317–324. A live library is closed without saving.
    The first uncaught close failure exits this callback immediately. -/
def releaseInOrder (live fails : String → Bool) : List String → List String × Option String
  | [] => ([], none)
  | name :: rest =>
    if live name then
      if fails name then ([name], some name)
      else
        let tail := releaseInOrder live fails rest
        (name :: tail.1, tail.2)
    else releaseInOrder live fails rest

def ReleaseContract (fails : String → Bool) (eligible attempts : List String)
    (fault : Option String) : Prop :=
  attempts = eligible.takeWhile (fun n => !fails n) ++ (eligible.find? fails).toList ∧
  fault = eligible.find? fails

theorem release_in_order_contract (live fails : String → Bool) (names : List String) :
    ReleaseContract fails (names.filter live)
      (releaseInOrder live fails names).1 (releaseInOrder live fails names).2 := by
  induction names with
  | nil => exact ⟨rfl, rfl⟩
  | cons name rest ih =>
    cases hl : live name
    · simpa [releaseInOrder, hl] using ih
    · unfold ReleaseContract at ih
      cases hf : fails name <;>
        simp [ReleaseContract, releaseInOrder, hl, hf,
          ih.1, ih.2]

theorem release_success (fails : String → Bool) (names : List String)
    (h : ∀ name ∈ names, fails name = false) :
    names.takeWhile (fun n => !fails n) = names ∧ names.find? fails = none := by
  induction names with
  | nil => exact ⟨rfl, rfl⟩
  | cons name rest ih =>
    have ht := ih (fun n hn => h n (by simp [hn]))
    simp [List.takeWhile, h name (by simp), ht]

theorem release_abort (fails : String → Bool) (prior : List String)
    (bad : String) (later : List String)
    (h : ∀ name ∈ prior, fails name = false) (hb : fails bad = true) :
    (prior ++ bad :: later).takeWhile (fun n => !fails n) = prior ∧
    (prior ++ bad :: later).find? fails = some bad := by
  induction prior with
  | nil => simp [hb]
  | cons name rest ih =>
    have ht := ih (fun n hn => h n (by simp [hn]))
    simp [h name (by simp), ht]

def cleanup (file : FileInput α) (result : Execution α) : Cleanup :=
  let releases := if file.opened && file.libraries.isSome && result.state.externalCalls ≥ 3 then
    releaseInOrder file.stillLoaded file.libraryCloseFails (acquiredLibraries file)
    else ([], none)
  ⟨if file.opened && result.state.externalCalls > 0 then some file.fileName else none,
   releases.1, releases.2⟩

def CleanupContract (file : FileInput α) (e : Execution α) (c : Cleanup) : Prop :=
  c.input = (if file.opened = true ∧ 0 < e.state.externalCalls then some file.fileName else none) ∧
  ReleaseContract file.libraryCloseFails
    (if file.opened = true ∧ file.libraries.isSome = true ∧ 3 ≤ e.state.externalCalls then
      ((file.exitLibs.eraseDups.filter (fun name => !file.initialLibs.contains name)).mergeSort).filter
        file.stillLoaded else []) c.libraries c.libraryFault

theorem cleanup_contract (file : FileInput α) (e : Execution α) :
    CleanupContract file e (cleanup file e) := by
  simp only [CleanupContract, cleanup, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  constructor
  · trivial
  · split
    · exact release_in_order_contract _ _ _
    · exact ⟨rfl, rfl⟩

structure Result (α : Type) where
  plannedFinish : Finish
  execution : Execution α
  releases : Cleanup

def run [DecidableEq α] (opts : Options) (file : FileInput α) : Result α :=
  let program := plan opts file
  let e := execute file.faultAt program.events {}
  ⟨program.finish, e, cleanup file e⟩

def RunContract [DecidableEq α] (opts : Options) (file : FileInput α) (result : Result α) : Prop :=
  ∃ program, PlanContract opts file program ∧
    result.plannedFinish = program.finish ∧
    Executes file.faultAt program.events {} result.execution ∧
    CleanupContract file result.execution result.releases

theorem run_contract [DecidableEq α] (opts : Options) (file : FileInput α) :
    RunContract opts file (run opts file) :=
  ⟨plan opts file, plan_contract opts file, rfl, execute_contract _ _ _, cleanup_contract _ _⟩

theorem run_effects [DecidableEq α] (opts : Options) (file : FileInput α) :
    Executes file.faultAt (plan opts file).events {} (run opts file).execution ∧
    ∃ unexecuted, (plan opts file).events = (run opts file).execution.observed ++ unexecuted :=
  ⟨execute_contract _ _ _, execute_observed_prefix _ _ _⟩

theorem run_no_fault [DecidableEq α] (opts : Options) (file : FileInput α)
    (h : file.faultAt = none) :
    (run opts file).execution.observed = (plan opts file).events ∧
    (run opts file).execution.state = (plan opts file).events.foldl applyEvent {} ∧
    (run opts file).execution.fault = none ∧ (run opts file).execution.errorClose = none := by
  simpa [run, h] using no_fault_executes_all (plan opts file).events ({} : State α)

theorem calls_monotone (es : List (Event α)) (s : State α) (f : Option Nat) :
    s.externalCalls ≤ (execute f es s).state.externalCalls := by
  induction es generalizing s with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    unfold execute
    split
    · exact Nat.le_refl _
    · apply Nat.le_trans _ (ih (applyEvent s e))
      cases e <;> simp [applyEvent]

theorem file_cleanup_all_exits [DecidableEq α] (opts : Options) (file : FileInput α) :
    (run opts file).releases.input =
      if file.opened = true ∧ file.faultAt ≠ some 0 then some file.fileName else none := by
  have hp : ∃ tail, (plan opts file).events = .action (.call "fopen" [file.fileName]) :: tail := by
    unfold plan
    dsimp only
    split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · split <;> exact ⟨_, rfl⟩
  obtain ⟨ts, ht⟩ := hp
  have hm := calls_monotone ts { externalCalls := 1 } file.faultAt
  by_cases h : file.faultAt = some 0
  · simp [run, cleanup, ht, execute, throwsAt, interruptible, h]
  · simp [run, cleanup, ht, execute, throwsAt, interruptible, h, applyEvent]
    have hpos : 0 < (execute file.faultAt ts { externalCalls := 1 }).state.externalCalls := hm
    simp [hpos]

theorem library_cleanup_all_exits [DecidableEq α] (opts : Options) (file : FileInput α)
    (ho : file.opened = true) (libs : List Library) (hl : file.libraries = some libs)
    (h0 : file.faultAt ≠ some 0) (h1 : file.faultAt ≠ some 1) (h2 : file.faultAt ≠ some 2) :
    ReleaseContract file.libraryCloseFails (eligibleLibraries file)
      (run opts file).releases.libraries (run opts file).releases.libraryFault := by
  have hp : ∃ tail, (plan opts file).events =
      [.action (.call "fopen" [file.fileName]), .action (.call "fgetl/header" [file.fileName]),
       .action (.call "loaded_libraries" [])] ++ tail := by
    have hp := plan_contract opts file
    generalize plan opts file = p at *
    cases hp with
    | missingFile h => simp [h] at ho
    | missingHeader _ h => simp [h] at hl
    | stopped _ es _ _ _ _ => exact ⟨es, rfl⟩
    | selected _ es res _ _ _ _ => exact ⟨es ++ res.events, rfl⟩
  obtain ⟨ts, ht⟩ := hp
  have hm := calls_monotone ts { externalCalls := 3 } file.faultAt
  simpa [run, cleanup, ht, execute, throwsAt, interruptible, h0, h1, h2, applyEvent,
    ho, hl, hm, eligibleLibraries] using
    release_in_order_contract file.stillLoaded file.libraryCloseFails (acquiredLibraries file)

theorem library_cleanup_complete [DecidableEq α] (opts : Options) (file : FileInput α)
    (ho : file.opened = true) (libs : List Library) (hl : file.libraries = some libs)
    (h0 : file.faultAt ≠ some 0) (h1 : file.faultAt ≠ some 1) (h2 : file.faultAt ≠ some 2)
    (ok : ∀ name ∈ eligibleLibraries file, file.libraryCloseFails name = false) :
    (run opts file).releases.libraries = eligibleLibraries file ∧
    (run opts file).releases.libraryFault = none := by
  have h := library_cleanup_all_exits opts file ho libs hl h0 h1 h2
  have hs := release_success _ _ ok
  simpa [ReleaseContract, hs.1, hs.2] using h

theorem library_cleanup_aborts [DecidableEq α] (opts : Options) (file : FileInput α)
    (ho : file.opened = true) (libs : List Library) (hl : file.libraries = some libs)
    (h0 : file.faultAt ≠ some 0) (h1 : file.faultAt ≠ some 1) (h2 : file.faultAt ≠ some 2)
    (prior : List String) (bad : String) (later : List String)
    (order : eligibleLibraries file = prior ++ bad :: later)
    (ok : ∀ name ∈ prior, file.libraryCloseFails name = false)
    (fail : file.libraryCloseFails bad = true) :
    (run opts file).releases.libraries = prior ++ [bad] ∧
    (run opts file).releases.libraryFault = some bad := by
  have h := library_cleanup_all_exits opts file ho libs hl h0 h1 h2
  have hs := release_abort _ _ _ later ok fail
  simpa [ReleaseContract, order, hs.1, hs.2] using h

theorem first_close_failure (opts : Options) :
    let file : FileInput Int :=
      { fileName := "suite", exitLibs := ["B", "A"],
        libraryCloseFails := fun n => n == "A" }
    eligibleLibraries file = ["A", "B"] ∧
      (run opts file).releases.libraries = ["A"] ∧
      (run opts file).releases.libraryFault = some "A" := by
  dsimp only
  have order : (["B", "A"] : List String).mergeSort.filter (fun _ => true) = ["A", "B"] := by
    rw [List.mergeSort_pair]
    decide +kernel
  exact ⟨order, library_cleanup_aborts opts _ rfl [] rfl (by decide) (by decide) (by decide)
    [] "A" ["B"] order (by simp) rfl⟩

structure TestEvent where
  lineNumber : Nat
  model : String
  verdict : Verdict
  deriving DecidableEq

/-- Public event identity records source row, model name and classification. -/
def history : List (Event α) → List TestEvent
  | [] => []
  | .verdict n model v :: rest => ⟨n, model, v⟩ :: history rest
  | _ :: rest => history rest

theorem history_append (xs ys : List (Event α)) :
    history (xs ++ ys) = history xs ++ history ys := by
  induction xs with
  | nil => rfl
  | cons e es ih => cases e <;> simp [history, ih]

theorem history_ite (p : Prop) [Decidable p] (xs ys : List (Event α)) :
    history (if p then xs else ys) = if p then history xs else history ys := by
  by_cases h : p <;> simp [h]

theorem trial_history [DecidableEq α] (opts : Options)
    (ws : Workspace α) (n : Nat) (line : Line α) :
    history (trial opts ws n line).events =
      [⟨n, line.model, expectedVerdict line⟩] := by
  have h : ∀ ops : List Action, history (α := α) (ops.map Event.action) = [] := by
    intro ops
    induction ops with
    | nil => rfl
    | cons a as ih => exact ih
  simp only [trial, history_append, h, comparison_contract]
  split <;> cases closeHandle line <;> rfl

def rowIds (events : List (Event α)) : List Nat :=
  (history events).map TestEvent.lineNumber

theorem rowIds_append (xs ys : List (Event α)) :
    rowIds (xs ++ ys) = rowIds xs ++ rowIds ys := by
  simp [rowIds, history_append]

theorem trial_rowIds [DecidableEq α] (opts : Options)
    (ws : Workspace α) (n : Nat) (line : Line α) :
    rowIds (trial opts ws n line).events = [n] := by
  simp [rowIds, trial_history]

/-- The executable body preserves source-event order and emits at most once per input row. -/
theorem body_ordered [DecidableEq α] (opts : Options)
    (lines : List (NumberedLine α)) (ws : Workspace α) :
    (rowIds (body opts lines ws).events).Sublist (lines.map Prod.fst) := by
  induction lines generalizing ws with
  | nil => exact .slnil
  | cons row rows ih =>
    rcases row with ⟨n, line⟩
    unfold body
    split
    · exact List.nil_sublist _
    · split
      · exact .cons n (ih ws)
      · split
        · exact List.nil_sublist _
        · dsimp only
          split
          · simp only [trial_rowIds, List.map_cons]
            exact .cons_cons n (List.nil_sublist _)
          · simp only [rowIds_append, trial_rowIds, List.singleton_append, List.map_cons]
            exact .cons_cons n (ih _)

theorem numbered_ids_lower (n : Nat) (lines : List (Line α)) (k : Nat)
    (h : k ∈ (numberLines n lines).map Prod.fst) : n ≤ k := by
  induction lines generalizing n with
  | nil => simp [numberLines] at h
  | cons line lines ih =>
    simp only [numberLines, List.map_cons, List.mem_cons] at h
    rcases h with h | h
    · omega
    · have ht := ih (n + 1) h
      omega

theorem numbered_ids_nodup (n : Nat) (lines : List (Line α)) :
    ((numberLines n lines).map Prod.fst).Nodup := by
  induction lines generalizing n with
  | nil => simp [numberLines]
  | cons line lines ih =>
    simp only [numberLines, List.map_cons, List.nodup_cons]
    constructor
    · intro h
      have ht := numbered_ids_lower (n + 1) lines n h
      omega
    · exact ih _

/-- A separate first-fault interpreter cannot reorder the body history. -/
theorem execution_history_prefix (faultAt : Option Nat) (events : List (Event α)) (s : State α) :
    ∃ remaining, history events = history (execute faultAt events s).observed ++ remaining := by
  obtain ⟨rest, h⟩ := execute_observed_prefix faultAt events s
  refine ⟨history rest, ?_⟩
  calc
    history events = history ((execute faultAt events s).observed ++ rest) := congrArg history h
    _ = history (execute faultAt events s).observed ++ history rest := history_append _ _

def countRecorded (wanted : Verdict) (events : List (Event α)) : Nat :=
  ((history events).filter (fun event => event.verdict == wanted)).length

theorem countRecorded_append (wanted : Verdict) (xs ys : List (Event α)) :
    countRecorded wanted (xs ++ ys) = countRecorded wanted xs + countRecorded wanted ys := by
  simp [countRecorded, history_append]

/-- Counter arithmetic is exactly the multiplicity of recorded classifications. -/
theorem fold_counts (events : List (Event α)) (s : State α) :
    (events.foldl applyEvent s).counts =
      ⟨s.counts.passed + countRecorded .passed events,
       s.counts.failed + countRecorded .failed events,
       s.counts.ignored + countRecorded .ignored events⟩ := by
  induction events generalizing s with
  | nil => rcases s with ⟨ws, ⟨p, f, i⟩, calls⟩; rfl
  | cons e es ih =>
    cases e with
    | action op => simpa [applyEvent, history, countRecorded] using ih (applyEvent s (.action op))
    | closeModel name save =>
      simpa [applyEvent, history, countRecorded] using ih (applyEvent s (.closeModel name save))
    | summary => simpa [applyEvent, history, countRecorded, interruptible] using ih s
    | verdict n model v =>
      cases v <;> simp [List.foldl_cons, applyEvent, increment, countRecorded, history, ih,
        Nat.add_assoc, Nat.add_comm]

theorem no_fault_counts (events : List (Event α)) (s : State α) :
    (execute none events s).state.counts =
      ⟨s.counts.passed + countRecorded .passed events,
       s.counts.failed + countRecorded .failed events,
       s.counts.ignored + countRecorded .ignored events⟩ := by
  rw [(no_fault_executes_all events s).2.1]
  exact fold_counts _ _

/-- Every independently specified source plan has the expected exact counter observation. -/
theorem run_counts [DecidableEq α] (opts : Options) (file : FileInput α)
    (h : file.faultAt = none) :
    (run opts file).execution.state.counts =
      ⟨countRecorded .passed (plan opts file).events,
       countRecorded .failed (plan opts file).events,
       countRecorded .ignored (plan opts file).events⟩ := by
  simpa [run, h] using
    no_fault_counts (plan opts file).events ({} : State α)


def passingHistory : Nat → Nat → List TestEvent
  | _, 0 => []
  | n, count + 1 => ⟨n, "M", .passed⟩ :: passingHistory (n + 1) count

theorem productive_body [DecidableEq α] (opts : Options) (data : Data α)
    (count n : Nat) (ws : Workspace α) (hblock : opts.block = "B") :
    (body opts (numberLines n (List.replicate count (successfulLine data))) ws).finish = .eof ∧
    history (body opts (numberLines n (List.replicate count (successfulLine data))) ws).events =
      passingHistory n count := by
  induction count generalizing n ws with
  | zero => simp [numberLines, body, history, passingHistory]
  | succ count ih =>
    have hs : sectionBoundary opts (successfulLine data) = false := by
      simp [sectionBoundary, successfulLine]
    have hu : unitBoundary opts (successfulLine data) = false := by
      simp [unitBoundary, successfulLine, hblock]
    have hc : commentLine (successfulLine data) = false := by
      change (false || "B".startsWith "%") = false
      decide +kernel
    have ht := productive_trial opts data n ws
    have hv : expectedVerdict (successfulLine data) = .passed := by
      rw [← trial_classification opts ws n (successfulLine data)]
      exact ht.1
    simp only [List.replicate_succ, numberLines, body, hs, hu, hc,
      Bool.false_eq_true, ite_false, ht.2, history_append, trial_history, hv,
      passingHistory, List.singleton_append]
    exact ⟨(ih (n + 1) _).1, congrArg (List.cons ⟨n, "M", .passed⟩) (ih (n + 1) _).2⟩

theorem passingHistory_counts (n count : Nat) :
    ((passingHistory n count).filter (fun e => e.verdict == .passed)).length = count ∧
    ((passingHistory n count).filter (fun e => e.verdict == .failed)).length = 0 ∧
    ((passingHistory n count).filter (fun e => e.verdict == .ignored)).length = 0 := by
  induction count generalizing n with
  | zero => simp [passingHistory]
  | succ count ih => simp [passingHistory, ih]

theorem productive_body_counts [DecidableEq α] (opts : Options) (data : Data α)
    (count n : Nat) (ws : Workspace α) (hblock : opts.block = "B") :
    countRecorded .passed (body opts (numberLines n (List.replicate count (successfulLine data))) ws).events = count ∧
    countRecorded .failed (body opts (numberLines n (List.replicate count (successfulLine data))) ws).events = 0 ∧
    countRecorded .ignored (body opts (numberLines n (List.replicate count (successfulLine data))) ws).events = 0 := by
  unfold countRecorded
  rw [(productive_body opts data count n ws hblock).2]
  exact passingHistory_counts n count

def productiveFile (data : Data α) (count : Nat) : FileInput α :=
  { fileName := "tester_input.txt"
    lines := ⟨"%", "#", "S", [], {}⟩ :: List.replicate count (successfulLine data) }

def productiveOptions (mode stop : String) : Options := ⟨mode, "S", "B", stop⟩

theorem productive_plan [DecidableEq α] (mode stop : String) (data : Data α) (count : Nat)
    (hmode : mode = "all" ∨ mode = "section" ∨ mode = "unit" ∨ mode = "section from block") :
    plan (productiveOptions mode stop) (productiveFile data (count + 1)) =
      ⟨[.action (.call "fopen" ["tester_input.txt"]),
        .action (.call "fgetl/header" ["tester_input.txt"]),
        .action (.call "loaded_libraries" [])] ++
        (body (productiveOptions mode stop)
          (numberLines 3 (List.replicate (count + 1) (successfulLine data))) {}).events ++
          [.summary], .eof⟩ := by
  have hb := productive_body (productiveOptions mode stop) data (count + 1) 3 {} rfl
  rw [← hb.1]
  rcases hmode with rfl | rfl | rfl | rfl
  · have skip := skip_blank_or_comment (productiveOptions "all" stop) {} 2
      ⟨"%", "#", "S", [], {}⟩ (numberLines 3 (List.replicate (count + 1) (successfulLine data)))
      (Or.inl rfl) (Or.inr (by change "%".startsWith "%" = true; decide +kernel))
    rw [← skip]
    rfl
  all_goals rfl

theorem productive_run [DecidableEq α] (mode stop : String) (data : Data α) (count : Nat)
    (hmode : mode = "all" ∨ mode = "section" ∨ mode = "unit" ∨ mode = "section from block") :
    (run (productiveOptions mode stop) (productiveFile data (count + 1))).plannedFinish = .eof ∧
    (run (productiveOptions mode stop) (productiveFile data (count + 1))).execution.state.counts =
      ⟨count + 1, 0, 0⟩ := by
  have hp := productive_plan mode stop data count hmode
  have hc := productive_body_counts (productiveOptions mode stop) data (count + 1) 3 {} rfl
  constructor
  · simp [run, hp]
  · have counts := run_counts (productiveOptions mode stop) (productiveFile data (count + 1)) rfl
    rw [hp] at counts
    simp only [countRecorded_append, hc.1, hc.2.1, hc.2.2] at counts
    simpa [countRecorded, history] using counts

/-- The source's single-space sentinel skips block searching and retains the header. -/
theorem single_space_sentinel_witness :
    selectLines ⟨"unit", "S", " ", "on"⟩
      [(2, (⟨"%", "#", "S", [], {}⟩ : Line Int))] =
      .ready [(2, (⟨"%", "#", "S", [], {}⟩ : Line Int))] := by
  simp [selectLines, seekSection, sectionHeader]

/-- A requested percent token matches a header before the missing-block branch. -/
theorem percent_block_priority_witness :
    seekBlock "%" [(3, (⟨"%", "#", "next", [], {}⟩ : Line Int))] =
      .ready [(3, (⟨"%", "#", "next", [], {}⟩ : Line Int))] := by
  simp [seekBlock]

/-- Unknown modes are not coerced into a menu choice: the found header ends the body. -/
theorem unknown_mode_zero_tests_witness :
    (run ⟨"other", "S", "B", "on"⟩
      (productiveFile ⟨[1], "double", [some (0 : Int)], [some 0]⟩ 1)).execution.state.counts = ⟨0, 0, 0⟩ := by
  decide +kernel


/-- The helper's locals never write reference or output in the caller. -/
theorem effect_workspace (events : List (Event α)) (s : State α) :
    (events.foldl applyEvent s).workspace = s.workspace := by
  induction events generalizing s with
  | nil => rfl
  | cons e es ih => cases e <;> simp [applyEvent, ih]

theorem trial_replay_workspace [DecidableEq α] (opts : Options)
    (ws : Workspace α) (n : Nat) (l : Line α) :
    ((trial opts ws n l).events.foldl applyEvent { workspace := ws }).workspace =
      (trial opts ws n l).workspace := by
  rw [trial_workspace, effect_workspace]

theorem trial_execution_workspace [DecidableEq α] (opts : Options)
    (s : State α) (n : Nat) (l : Line α) :
    (execute none (trial opts s.workspace n l).events s).state.workspace = s.workspace := by
  rw [(no_fault_executes_all _ _).2.1, effect_workspace]

def mismatchLine : Line Int :=
  { block := "B", location := "L/B", model := "M"
    responses := {
      referenceLoad := some ⟨[1], "double", [some 0], [some 0]⟩
      outputLoad := some ⟨[1], "double", [some 1], [some 0]⟩ } }

theorem failed_comparison_keeps_model_witness :
    (trial ⟨"unit", "S", "B", "on"⟩ {} 3 mismatchLine).verdict = .failed ∧
    (trial ⟨"unit", "S", "B", "on"⟩ {} 3 mismatchLine).stopped = true ∧
    closedModels (trial ⟨"unit", "S", "B", "on"⟩ {} 3 mismatchLine).events = [] := by
  decide +kernel

theorem empty_section_witness :
    (run ⟨"section", "S", "B", "on"⟩
      (productiveFile ⟨[1], "double", [some (0 : Int)], [some 0]⟩ 0)).plannedFinish = .eof ∧
    (run ⟨"section", "S", "B", "on"⟩
      (productiveFile ⟨[1], "double", [some (0 : Int)], [some 0]⟩ 0)).execution.state.counts = ⟨0, 0, 0⟩ := by
  decide +kernel

end CasperLean.Blocks.CasperTest.Runner
