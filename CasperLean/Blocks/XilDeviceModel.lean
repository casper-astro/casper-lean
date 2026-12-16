import CasperLean.Blocks.XilDeviceSource

/-!
Resolved registration core and ownership-aware entry points for fixed xil_device.
`modifyTop` begins after an accepted ownership preflight. `modifyTopWithScope`
models the complete represented path, including the ownership mutation that
precedes duplicate lookup. `Reg` and `Other` remain uninterpreted, and integer
metadata retains negative and zero values. Python construction, dynamic
attribute failures and exception string rendering are external boundaries.
-/

namespace Casper.Blocks.XilDevice

universe u v

structure Device (Reg : Type u) where
  regname : String
  nbytes : Int
  mode : String
  typecode : Nat
  dataWidth : Nat
  baseAddr : Option Int
  highAddr : Option Int
  hdlSuffix : String
  clockSuffix : String
  memoryMap : List Reg
  axiMode : String
  origin : Option String := none
  devtype : Option String := none

structure Registry (Reg : Type u) (Other : Type v) where
  devices : List (Device Reg)
  count : Int
  untouched : Other

inductive RegistrationError where
  | duplicateName (name previous conflicting : String)
  | ownership (cause : OwnershipError)
  deriving DecidableEq

/-- Both represented failures raise ValueError; Python `repr` supplies rendering. -/
def RegistrationError.exceptionClass (_error : RegistrationError) : String := "ValueError"

structure StepResult (Reg : Type u) (Other : Type v) where
  state : Registry Reg Other
  error : Option RegistrationError

/-- Constructor fields before the caller installs its three metadata attributes. -/
def draftDevice (c : Config) : Device Reg where
  regname := c.uniqueName
  nbytes := c.memSize
  mode := "rw"
  typecode := 4
  dataWidth := 32
  baseAddr := none
  highAddr := none
  hdlSuffix := ""
  clockSuffix := ""
  memoryMap := []
  axiMode := ""
  origin := none
  devtype := none

/-- Complete descriptor for the ordinary two-popup frontend profile. -/
def registeredDevice (c : Config) : Device Reg where
  regname := c.uniqueName
  nbytes := c.memSize
  mode := "rw"
  typecode := 4
  dataWidth := 32
  baseAddr := some c.baseAddr
  highAddr := none
  hdlSuffix := ""
  clockSuffix := ""
  memoryMap := []
  axiMode := ""
  origin := some c.fullPath
  devtype := some (kindText c.kind)

/-- Resolve the returned Python object reference as its append position. -/
def setBaseAt : Nat → Int → List (Device Reg) → List (Device Reg)
  | _, _, [] => []
  | 0, b, d :: ds => { d with baseAddr := some b } :: ds
  | n + 1, b, d :: ds => d :: setBaseAt n b ds

def setOriginAt : Nat → String → List (Device Reg) → List (Device Reg)
  | _, _, [] => []
  | 0, path, d :: ds => { d with origin := some path } :: ds
  | n + 1, path, d :: ds => d :: setOriginAt n path ds

def setDevtypeAt : Nat → Option String → List (Device Reg) → List (Device Reg)
  | _, _, [] => []
  | 0, kind, d :: ds => { d with devtype := kind } :: ds
  | n + 1, kind, d :: ds => d :: setDevtypeAt n kind ds

/-- Python's `next` examines the ordered descriptor list from the beginning. -/
def firstRegistration (name : String) : List (Device Reg) → Option (Device Reg)
  | [] => none
  | d :: ds => if d.regname = name then some d else firstRegistration name ds

/-- Missing origin is distinct from an existing empty-string origin. -/
def registrationOrigin (d : Device Reg) : String :=
  d.origin.getD "<direct registration>"

/-- Only called on the duplicate branch, where a first registration exists. -/
def duplicateError (c : Config) (ds : List (Device Reg)) : RegistrationError :=
  .duplicateName c.uniqueName
    (((firstRegistration c.uniqueName ds).map registrationOrigin).getD
      "<direct registration>") c.fullPath

/-- Post-preflight helper: duplicate test, append, counter and returned reference. -/
def addInterface (c : Config) (s : Registry Reg Other) :
    Registry Reg Other × Option Nat :=
  if c.uniqueName ∈ s.devices.map (fun d => d.regname) then
    (s, none)
  else
    ({ s with devices := s.devices ++ [draftDevice c], count := s.count + 1 },
      some s.devices.length)

/-- Registration core after preflight. The assignments retain source order. -/
def modifyTop (c : Config) (s : Registry Reg Other) : StepResult Reg Other :=
  let added := addInterface c s
  match added.2 with
  | none => ⟨added.1, some (duplicateError c added.1.devices)⟩
  | some index =>
      let origins := setOriginAt index c.fullPath added.1.devices
      let addressed := setBaseAt index c.baseAddr origins
      let typed := setDevtypeAt index (some (kindText c.kind)) addressed
      ⟨{ added.1 with devices := typed }, none⟩

/-- Core invocation stops on the first uncaught duplicate-name exception. -/
def runRequests (s : Registry Reg Other) : List Config → StepResult Reg Other
  | [] => ⟨s, none⟩
  | c :: cs =>
      let next := modifyTop c s
      match next.error with
      | some _ => next
      | none => runRequests next.state cs

structure ScopedState (Reg : Type u) (Other : Type v) where
  registry : Registry Reg Other
  owners : OwnerMap

/-- The active peripheral can change at every toolflow invocation. -/
structure ScopedRequest where
  config : Config
  scope : Option ClaimContext := none

structure ScopedResult (Reg : Type u) (Other : Type v) where
  state : ScopedState Reg Other
  error : Option RegistrationError

/-- Full represented helper/caller path. Accepted claims are not rolled back. -/
def modifyTopWithScope (scope : Option ClaimContext) (c : Config)
    (s : ScopedState Reg Other) : ScopedResult Reg Other :=
  let claimed := claimRegister scope c.uniqueName s.owners
  match claimed.error with
  | some error => ⟨⟨s.registry, claimed.owners⟩, some (.ownership error)⟩
  | none =>
      let registered := modifyTop c s.registry
      ⟨⟨registered.state, claimed.owners⟩, registered.error⟩

def runScopedRequests (s : ScopedState Reg Other) :
    List ScopedRequest → ScopedResult Reg Other
  | [] => ⟨s, none⟩
  | request :: rest =>
      let next := modifyTopWithScope request.scope request.config s
      match next.error with
      | some _ => next
      | none => runScopedRequests next.state rest

/-- No helper creates a constraint, child, HDL source, IP, port, or runtime signal. -/
def generatedConstraints (_c : Config) : List String := []
def generatedChildren (_c : Config) : List String := []
def generatedSources (_c : Config) : List String := []
def generatedIPs (_c : Config) : List String := []

theorem setBaseAt_append (ds : List (Device Reg)) (d : Device Reg) (b : Int) :
    setBaseAt ds.length b (ds ++ [d]) = ds ++ [{ d with baseAddr := some b }] := by
  induction ds with
  | nil => rfl
  | cons x xs ih => simp [setBaseAt, ih]

theorem setOriginAt_append (ds : List (Device Reg)) (d : Device Reg) (path : String) :
    setOriginAt ds.length path (ds ++ [d]) = ds ++ [{ d with origin := some path }] := by
  induction ds with
  | nil => rfl
  | cons x xs ih => simp [setOriginAt, ih]

theorem setDevtypeAt_append (ds : List (Device Reg)) (d : Device Reg)
    (kind : Option String) :
    setDevtypeAt ds.length kind (ds ++ [d]) = ds ++ [{ d with devtype := kind }] := by
  induction ds with
  | nil => rfl
  | cons x xs ih => simp [setDevtypeAt, ih]

/-- Finishing the base assignment and subsequent devtype copy completes the record. -/
theorem setBase_finishes (c : Config) :
    ({ { { draftDevice (Reg := Reg) c with origin := some c.fullPath }
          with baseAddr := some c.baseAddr } with devtype := some (kindText c.kind) }) =
      registeredDevice c := by
  rfl

theorem firstRegistration_present (name : String) (ds : List (Device Reg))
    (present : name ∈ ds.map (fun d => d.regname)) :
    ∃ d, firstRegistration name ds = some d := by
  induction ds with
  | nil => simp at present
  | cons d ds ih =>
      by_cases sameName : d.regname = name
      · exact ⟨d, by simp [firstRegistration, sameName]⟩
      · have tail : name ∈ ds.map (fun d => d.regname) := by
          simpa [Ne.symm sameName] using present
        obtain ⟨previous, found⟩ := ih tail
        exact ⟨previous, by simp [firstRegistration, sameName, found]⟩

theorem firstRegistration_append (name : String) (before after : List (Device Reg))
    (fresh : name ∉ before.map (fun d => d.regname)) :
    firstRegistration name (before ++ after) = firstRegistration name after := by
  induction before with
  | nil => rfl
  | cons d ds ih =>
      have different : d.regname ≠ name := by
        intro h
        apply fresh
        simp [h]
      have tail : name ∉ ds.map (fun d => d.regname) := by
        intro h
        apply fresh
        simp [h]
      simp [firstRegistration, different, ih tail]

theorem fresh_registration (c : Config) (s : Registry Reg Other)
    (fresh : c.uniqueName ∉ s.devices.map (fun d => d.regname)) :
    modifyTop c s =
      ⟨{ s with devices := s.devices ++ [registeredDevice c], count := s.count + 1 },
        none⟩ := by
  simp [modifyTop, addInterface, fresh, setOriginAt_append, setBaseAt_append,
    setDevtypeAt_append, draftDevice, registeredDevice]

/-- Duplicate registration now raises an origin-aware ValueError without changing the registry. -/
theorem duplicate_failure (c : Config) (s : Registry Reg Other)
    (duplicate : c.uniqueName ∈ s.devices.map (fun d => d.regname)) :
    modifyTop c s = ⟨s, some (duplicateError c s.devices)⟩ := by
  simp [modifyTop, addInterface, duplicate]

theorem duplicate_failure_first (c : Config) (s : Registry Reg Other)
    (duplicate : c.uniqueName ∈ s.devices.map (fun d => d.regname))
    (previous : Device Reg) (first : firstRegistration c.uniqueName s.devices = some previous) :
    modifyTop c s =
      ⟨s, some (.duplicateName c.uniqueName (registrationOrigin previous) c.fullPath)⟩ := by
  simp [duplicate_failure c s duplicate, duplicateError, first]

theorem direct_registration_origin (d : Device Reg) (missing : d.origin = none) :
    registrationOrigin d = "<direct registration>" := by
  simp [registrationOrigin, missing]

theorem empty_registration_origin (d : Device Reg) (empty : d.origin = some "") :
    registrationOrigin d = "" := by
  simp [registrationOrigin, empty]

theorem devtype_stored (c : Config) :
    (registeredDevice (Reg := Reg) c).devtype = some (kindText c.kind) := rfl

theorem fullpath_stored (c : Config) :
    (registeredDevice (Reg := Reg) c).origin = some c.fullPath := rfl

/-- Distinct popup choices now produce distinct descriptor metadata. -/
theorem devtype_distinguishes_fresh (c : Config) :
    (registeredDevice (Reg := Reg) { c with kind := .axiGpio }).devtype ≠
      (registeredDevice (Reg := Reg) { c with kind := .axiQuadSpi }).devtype := by
  simp [registeredDevice, kindText]

theorem duplicate_devtype_independent (c : Config) (kind : Kind) (s : Registry Reg Other)
    (duplicate : c.uniqueName ∈ s.devices.map (fun d => d.regname)) :
    modifyTop { c with kind := kind } s = modifyTop c s := by
  simp [modifyTop, addInterface, duplicate, duplicateError]

theorem scoped_preflight_failure (scope : Option ClaimContext) (c : Config)
    (s : ScopedState Reg Other) (error : OwnershipError)
    (failed : (claimRegister scope c.uniqueName s.owners).error = some error) :
    modifyTopWithScope scope c s =
      ⟨⟨s.registry, (claimRegister scope c.uniqueName s.owners).owners⟩,
        some (.ownership error)⟩ := by
  simp [modifyTopWithScope, failed]

theorem scoped_preflight_success (scope : Option ClaimContext) (c : Config)
    (s : ScopedState Reg Other)
    (accepted : (claimRegister scope c.uniqueName s.owners).error = none) :
    modifyTopWithScope scope c s =
      ⟨⟨(modifyTop c s.registry).state, (claimRegister scope c.uniqueName s.owners).owners⟩,
        (modifyTop c s.registry).error⟩ := by
  simp [modifyTopWithScope, accepted]

theorem ancillary_generation_empty (c : Config) :
    generatedConstraints c = [] ∧ generatedChildren c = [] ∧
    generatedSources c = [] ∧ generatedIPs c = [] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end Casper.Blocks.XilDevice
