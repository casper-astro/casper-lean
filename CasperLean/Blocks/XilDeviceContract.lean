import CasperLean.Blocks.XilDeviceModel
import CasperLean.Core.Ports

/-!
Independent relations for post-preflight registration and the complete scoped
helper/caller path. Device fields, first matching origin, ownership transitions,
old-record prefixes, counters and frames are specified without calling the
executable registration functions. Context can change at every request.
-/

namespace Casper.Blocks.XilDevice

universe u v

structure DeviceSpec (c : Config) (d : Device Reg) : Prop where
  name : d.regname = c.uniqueName
  bytes : d.nbytes = c.memSize
  permissions : d.mode = "rw"
  code : d.typecode = 4
  width : d.dataWidth = 32
  base : d.baseAddr = some c.baseAddr
  high : d.highAddr = none
  suffix : d.hdlSuffix = ""
  clock : d.clockSuffix = ""
  registers : d.memoryMap = []
  busMode : d.axiMode = ""
  origin : d.origin = some c.fullPath
  devtype : d.devtype = some (kindText c.kind)

/-- Input-side relation identifying the first matching existing descriptor. -/
inductive FirstRegistration (name : String) : List (Device Reg) → Device Reg → Prop where
  | head (d : Device Reg) (rest : List (Device Reg)) (sameName : d.regname = name) :
      FirstRegistration name (d :: rest) d
  | tail (d : Device Reg) (rest : List (Device Reg)) (previous : Device Reg)
      (different : d.regname ≠ name) (first : FirstRegistration name rest previous) :
      FirstRegistration name (d :: rest) previous

inductive BackendSpec (c : Config) (s : Registry Reg Other) :
    StepResult Reg Other → Prop where
  | duplicate (previous : Device Reg)
      (first : FirstRegistration c.uniqueName s.devices previous) :
      BackendSpec c s
        ⟨s, some (.duplicateName c.uniqueName
          (previous.origin.getD "<direct registration>") c.fullPath)⟩
  | registered (fresh : c.uniqueName ∉ s.devices.map (fun d => d.regname))
      (d : Device Reg) (fields : DeviceSpec c d) :
      BackendSpec c s
        ⟨{ s with devices := s.devices ++ [d], count := s.count + 1 }, none⟩

/-- Independent post-preflight finite-prefix semantics; errors do not run the tail. -/
inductive BatchSpec : Registry Reg Other → List Config → StepResult Reg Other → Prop where
  | done (s : Registry Reg Other) : BatchSpec s [] ⟨s, none⟩
  | duplicate (s : Registry Reg Other) (c : Config) (cs : List Config)
      (previous : Device Reg) (first : FirstRegistration c.uniqueName s.devices previous) :
      BatchSpec s (c :: cs)
        ⟨s, some (.duplicateName c.uniqueName
          (previous.origin.getD "<direct registration>") c.fullPath)⟩
  | registered (s : Registry Reg Other) (c : Config) (cs : List Config)
      (fresh : c.uniqueName ∉ s.devices.map (fun d => d.regname))
      (d : Device Reg) (fields : DeviceSpec c d) (result : StepResult Reg Other)
      (tail : BatchSpec
        { s with devices := s.devices ++ [d], count := s.count + 1 } cs result) :
      BatchSpec s (c :: cs) result

/-- All ownership contexts, including failure before descriptor lookup. -/
inductive ScopedBackendSpec (scope : Option ClaimContext) (c : Config)
    (s : ScopedState Reg Other) : ScopedResult Reg Other → Prop where
  | rejected (owners : OwnerMap) (error : OwnershipError)
      (claim : OwnershipSpec scope c.uniqueName s.owners ⟨owners, some error⟩) :
      ScopedBackendSpec scope c s ⟨⟨s.registry, owners⟩, some (.ownership error)⟩
  | accepted (owners : OwnerMap) (result : StepResult Reg Other)
      (claim : OwnershipSpec scope c.uniqueName s.owners ⟨owners, none⟩)
      (registration : BackendSpec c s.registry result) :
      ScopedBackendSpec scope c s ⟨⟨result.state, owners⟩, result.error⟩

inductive ScopedBatchSpec :
    ScopedState Reg Other → List ScopedRequest → ScopedResult Reg Other → Prop where
  | done (s : ScopedState Reg Other) : ScopedBatchSpec s [] ⟨s, none⟩
  | stopped (s : ScopedState Reg Other) (request : ScopedRequest)
      (rest : List ScopedRequest) (next : ScopedResult Reg Other)
      (step : ScopedBackendSpec request.scope request.config s next)
      (failed : next.error ≠ none) : ScopedBatchSpec s (request :: rest) next
  | continued (s : ScopedState Reg Other) (request : ScopedRequest)
      (rest : List ScopedRequest) (next result : ScopedResult Reg Other)
      (step : ScopedBackendSpec request.scope request.config s next)
      (accepted : next.error = none) (tail : ScopedBatchSpec next.state rest result) :
      ScopedBatchSpec s (request :: rest) result

theorem registered_device_spec (c : Config) :
    DeviceSpec c (registeredDevice (Reg := Reg) c) := by
  constructor <;> rfl

theorem device_spec_exact (c : Config) (d : Device Reg) (h : DeviceSpec c d) :
    d = registeredDevice c := by
  cases d
  cases h
  simp_all [registeredDevice]

theorem first_registration_contract (name : String) (ds : List (Device Reg))
    (previous : Device Reg) (found : firstRegistration name ds = some previous) :
    FirstRegistration name ds previous := by
  induction ds with
  | nil => simp [firstRegistration] at found
  | cons d ds ih =>
      by_cases sameName : d.regname = name
      · have same : d = previous := by simpa [firstRegistration, sameName] using found
        subst previous
        exact .head d ds sameName
      · exact .tail d ds previous sameName (ih (by simpa [firstRegistration, sameName] using found))

theorem first_registration_exact (name : String) (ds : List (Device Reg))
    (previous : Device Reg) (first : FirstRegistration name ds previous) :
    firstRegistration name ds = some previous := by
  induction first with
  | head d rest sameName => simp [firstRegistration, sameName]
  | tail d rest previous different first ih => simp [firstRegistration, different, ih]

/-- Every resolved configuration and registry, after ownership preflight accepts. -/
theorem backend_contract (c : Config) (s : Registry Reg Other) :
    BackendSpec c s (modifyTop c s) := by
  by_cases present : c.uniqueName ∈ s.devices.map (fun d => d.regname)
  · obtain ⟨previous, found⟩ := firstRegistration_present c.uniqueName s.devices present
    rw [duplicate_failure_first c s present previous found]
    exact .duplicate previous (first_registration_contract _ _ _ found)
  · rw [fresh_registration c s present]
    exact .registered present (registeredDevice c) (registered_device_spec c)

/-- Arbitrarily long core histories, including failure at any position. -/
theorem trace_contract (s : Registry Reg Other) (cs : List Config) :
    BatchSpec s cs (runRequests s cs) := by
  induction cs generalizing s with
  | nil => exact .done s
  | cons c cs ih =>
      by_cases present : c.uniqueName ∈ s.devices.map (fun d => d.regname)
      · obtain ⟨previous, found⟩ := firstRegistration_present c.uniqueName s.devices present
        simpa [runRequests, duplicate_failure_first c s present previous found, registrationOrigin] using
          (BatchSpec.duplicate s c cs previous (first_registration_contract _ _ _ found))
      · simp only [runRequests, fresh_registration c s present]
        exact .registered s c cs present (registeredDevice c) (registered_device_spec c) _ (ih _)

/-- Independent all-context contract, with owner mutation exposed in the result. -/
theorem scoped_backend_contract (scope : Option ClaimContext) (c : Config)
    (s : ScopedState Reg Other) :
    ScopedBackendSpec scope c s (modifyTopWithScope scope c s) := by
  have claim := ownership_contract scope c.uniqueName s.owners
  cases hc : claimRegister scope c.uniqueName s.owners with
  | mk owners error =>
      cases error with
      | some error =>
          simpa [modifyTopWithScope, hc] using
            (ScopedBackendSpec.rejected owners error (by simpa [hc] using claim))
      | none =>
          simpa [modifyTopWithScope, hc] using
            (ScopedBackendSpec.accepted owners (modifyTop c s.registry)
              (by simpa [hc] using claim) (backend_contract c s.registry))

/-- Arbitrary per-request scopes and finite prefixes, with both failure priorities. -/
theorem scoped_trace_contract (s : ScopedState Reg Other) (requests : List ScopedRequest) :
    ScopedBatchSpec s requests (runScopedRequests s requests) := by
  induction requests generalizing s with
  | nil => exact .done s
  | cons request rest ih =>
      have step := scoped_backend_contract request.scope request.config s
      cases hn : modifyTopWithScope request.scope request.config s with
      | mk state error =>
          cases error with
          | some error =>
              simpa [runScopedRequests, hn] using
                (ScopedBatchSpec.stopped s request rest ⟨state, some error⟩
                  (by simpa [hn] using step) (by simp))
          | none =>
              simpa [runScopedRequests, hn] using
                (ScopedBatchSpec.continued s request rest ⟨state, none⟩
                  (runScopedRequests state rest) (by simpa [hn] using step) rfl (ih state))

/-- A successful invocation preserves the full old-record prefix, even with equal payloads. -/
theorem register_order (c : Config) (s : Registry Reg Other)
    (fresh : c.uniqueName ∉ s.devices.map (fun d => d.regname)) :
    (modifyTop c s).state.devices.take s.devices.length = s.devices ∧
    (modifyTop c s).state.devices.drop s.devices.length = [registeredDevice c] ∧
    (modifyTop c s).state.devices.map (fun d => d.regname) =
      s.devices.map (fun d => d.regname) ++ [c.uniqueName] := by
  rw [fresh_registration c s fresh]
  simp [registeredDevice]

theorem register_frame (c : Config) (s : Registry Reg Other) :
    (modifyTop c s).state.untouched = s.untouched := by
  by_cases h : c.uniqueName ∈ s.devices.map (fun d => d.regname)
  · simp [duplicate_failure c s h]
  · simp [fresh_registration c s h]

theorem success_iff_fresh (c : Config) (s : Registry Reg Other) :
    (modifyTop c s).error = none ↔
      c.uniqueName ∉ s.devices.map (fun d => d.regname) := by
  by_cases h : c.uniqueName ∈ s.devices.map (fun d => d.regname)
  · simp [duplicate_failure c s h, h]
  · simp [fresh_registration c s h, h]

theorem duplicate_priority (c : Config) (s : Registry Reg Other)
    (duplicate : c.uniqueName ∈ s.devices.map (fun d => d.regname))
    (address bytes : Int) (kind : Kind) :
    modifyTop { c with baseAddr := address, memSize := bytes, kind := kind } s =
      ⟨s, some (duplicateError c s.devices)⟩ := by
  exact duplicate_failure _ _ duplicate

theorem count_consistency (c : Config) (s : Registry Reg Other)
    (consistent : s.count = (s.devices.length : Int)) :
    (modifyTop c s).state.count = ((modifyTop c s).state.devices.length : Int) := by
  by_cases h : c.uniqueName ∈ s.devices.map (fun d => d.regname)
  · simpa [duplicate_failure c s h] using consistent
  · simp [fresh_registration c s h, consistent, Int.natCast_add]

/-- Every name, integer address/size, and popup mode admits a completed registration. -/
theorem parameterized_success (name fullPath : String) (address bytes : Int) (kind : Kind)
    (other : Other) :
    let c : Config := ⟨name, address, bytes, kind, fullPath⟩
    let s : Registry Reg Other := ⟨[], 0, other⟩
    (modifyTop c s).error = none ∧
    (modifyTop c s).state.count = 1 ∧
    (modifyTop c s).state.devices = [registeredDevice c] ∧
    DeviceSpec c (registeredDevice (Reg := Reg) c) := by
  dsimp
  rw [fresh_registration _ _ (by simp)]
  exact ⟨rfl, rfl, rfl, registered_device_spec _⟩

theorem negative_and_zero_are_metadata (other : Other) :
    (modifyTop ⟨"negative", -1, -2, .axiGpio, "model/negative"⟩
      (⟨[], 0, other⟩ : Registry Reg Other)).state.devices =
      [registeredDevice ⟨"negative", -1, -2, .axiGpio, "model/negative"⟩] ∧
    (modifyTop ⟨"zero", 0, 0, .axiQuadSpi, "model/zero"⟩
      (⟨[], 0, other⟩ : Registry Reg Other)).error = none := by
  constructor <;> rw [fresh_registration _ _ (by simp)] <;> rfl

theorem no_invented_upper_address (c : Config) :
    (registeredDevice (Reg := Reg) c).highAddr = none ∧
    (registeredDevice (Reg := Reg) c).nbytes = c.memSize := by
  exact ⟨rfl, rfl⟩

/-- Same resolved name collides even if all numeric metadata and the mode differ. -/
theorem name_collision_failure (a b : Config) (s : Registry Reg Other)
    (fresh : a.uniqueName ∉ s.devices.map (fun d => d.regname))
    (sameName : b.uniqueName = a.uniqueName) :
    modifyTop b (modifyTop a s).state =
      ⟨(modifyTop a s).state,
        some (.duplicateName b.uniqueName a.fullPath b.fullPath)⟩ := by
  rw [fresh_registration a s fresh]
  have present : b.uniqueName ∈ (s.devices ++ [registeredDevice (Reg := Reg) a]).map
      (fun d => d.regname) := by simp [registeredDevice, sameName]
  have found : firstRegistration b.uniqueName (s.devices ++ [registeredDevice (Reg := Reg) a]) =
      some (registeredDevice a) := by
    rw [sameName, firstRegistration_append _ _ _ fresh]
    simp [firstRegistration, registeredDevice]
  simpa [registrationOrigin, registeredDevice] using
    duplicate_failure_first b
      { s with devices := s.devices ++ [registeredDevice a], count := s.count + 1 }
      present (registeredDevice a) found

theorem failure_stops_tail (c : Config) (cs : List Config) (s : Registry Reg Other)
    (duplicate : c.uniqueName ∈ s.devices.map (fun d => d.regname)) :
    runRequests s (c :: cs) = ⟨s, some (duplicateError c s.devices)⟩ := by
  simp [runRequests, duplicate_failure c s duplicate]

/-- Successful prefixes can be extended; an arbitrary horizon adds no hidden state. -/
theorem runRequests_append_success (s : Registry Reg Other) (xs ys : List Config)
    (ok : (runRequests s xs).error = none) :
    runRequests s (xs ++ ys) = runRequests (runRequests s xs).state ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons c cs ih =>
      by_cases h : c.uniqueName ∈ s.devices.map (fun d => d.regname)
      · simp [runRequests, duplicate_failure c s h] at ok
      · simp only [List.cons_append, runRequests, fresh_registration c s h] at ok ⊢
        exact ih _ ok

theorem runRequests_append_failure (s : Registry Reg Other) (xs ys : List Config)
    (failed : (runRequests s xs).error ≠ none) :
    runRequests s (xs ++ ys) = runRequests s xs := by
  induction xs generalizing s with
  | nil => simp [runRequests] at failed
  | cons c cs ih =>
      by_cases h : c.uniqueName ∈ s.devices.map (fun d => d.regname)
      · simp [runRequests, duplicate_failure c s h]
      · simp only [List.cons_append, runRequests, fresh_registration c s h] at failed ⊢
        exact ih _ failed

theorem runRequests_frame (s : Registry Reg Other) (cs : List Config) :
    (runRequests s cs).state.untouched = s.untouched := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
      by_cases h : c.uniqueName ∈ s.devices.map (fun d => d.regname)
      · simp [runRequests, duplicate_failure c s h]
      · simp only [runRequests, fresh_registration c s h]
        exact ih _

def FreshNames (existing : List String) : List Config → Prop
  | [] => True
  | c :: cs => c.uniqueName ∉ existing ∧ FreshNames (existing ++ [c.uniqueName]) cs

/-- Input-side freshness suffices: one record per request, in input order. -/
theorem fresh_sequence_delivery (s : Registry Reg Other) (cs : List Config)
    (fresh : FreshNames (s.devices.map (fun d => d.regname)) cs) :
    (runRequests s cs).error = none ∧
    (runRequests s cs).state.devices = s.devices ++ cs.map (fun c => registeredDevice c) ∧
    (runRequests s cs).state.count = s.count + (cs.length : Int) ∧
    (runRequests s cs).state.untouched = s.untouched := by
  induction cs generalizing s with
  | nil => simp [runRequests]
  | cons c cs ih =>
      rcases fresh with ⟨first, rest⟩
      have rest' : FreshNames
          ((s.devices ++ [registeredDevice (Reg := Reg) c]).map (fun d => d.regname)) cs := by
        simpa [registeredDevice] using rest
      have tail := ih { s with devices := s.devices ++ [registeredDevice c], count := s.count + 1 } rest'
      simpa [runRequests, fresh_registration c s first, List.append_assoc,
        Int.add_assoc, Int.add_comm, Int.add_left_comm] using tail

/-- Equal numeric payloads with distinct names and both modes still produce two ordered events. -/
theorem two_distinct_names_delivery (address bytes : Int) (other : Other) :
    let s : Registry Reg Other := ⟨[], 0, other⟩
    let cs : List Config := [⟨"left", address, bytes, .axiGpio, "model/left"⟩,
                            ⟨"right", address, bytes, .axiQuadSpi, "model/right"⟩]
    (runRequests s cs).error = none ∧
    (runRequests s cs).state.devices.map (fun d => d.regname) = ["left", "right"] ∧
    (runRequests s cs).state.count = 2 := by
  dsimp
  have h := fresh_sequence_delivery (⟨[], 0, other⟩ : Registry Reg Other)
    [⟨"left", address, bytes, .axiGpio, "model/left"⟩, ⟨"right", address, bytes, .axiQuadSpi, "model/right"⟩]
    (by simp [FreshNames])
  refine ⟨h.1, ?_, ?_⟩
  · rw [h.2.1]
    rfl
  · simpa using h.2.2.1

theorem family_contract (c : Config) (s : Registry Reg Other) (cs : List Config) :
    BackendSpec c s (modifyTop c s) ∧
    BatchSpec s cs (runRequests s cs) ∧
    (modifyTop c s).state.untouched = s.untouched ∧
    generatedConstraints c = [] ∧ generatedChildren c = [] ∧
    generatedSources c = [] ∧ generatedIPs c = [] := by
  exact ⟨backend_contract c s, trace_contract s cs, register_frame c s,
    ancillary_generation_empty c⟩


/-- The independent first-match witness entails actual input name membership. -/
theorem first_registration_present_spec (name : String) (ds : List (Device Reg))
    (previous : Device Reg) (first : FirstRegistration name ds previous) :
    name ∈ ds.map (fun d => d.regname) := by
  induction first with
  | head d rest sameName => simp [sameName]
  | tail d rest previous different first ih => simp [ih]

/-- First matching descriptor, including a direct registration with no origin. -/
theorem duplicate_from_first (c : Config) (s : Registry Reg Other) (previous : Device Reg)
    (first : FirstRegistration c.uniqueName s.devices previous) :
    modifyTop c s =
      ⟨s, some (.duplicateName c.uniqueName
        (previous.origin.getD "<direct registration>") c.fullPath)⟩ := by
  exact duplicate_failure_first c s (first_registration_present_spec _ _ _ first)
    previous (first_registration_exact _ _ _ first)

theorem duplicate_direct_origin (c : Config) (s : Registry Reg Other) (previous : Device Reg)
    (first : FirstRegistration c.uniqueName s.devices previous) (missing : previous.origin = none) :
    modifyTop c s =
      ⟨s, some (.duplicateName c.uniqueName "<direct registration>" c.fullPath)⟩ := by
  simpa [missing] using duplicate_from_first c s previous first

theorem duplicate_empty_origin (c : Config) (s : Registry Reg Other) (previous : Device Reg)
    (first : FirstRegistration c.uniqueName s.devices previous) (empty : previous.origin = some "") :
    modifyTop c s = ⟨s, some (.duplicateName c.uniqueName "" c.fullPath)⟩ := by
  simpa [empty] using duplicate_from_first c s previous first

/-- Successful records expose both newly copied fields at the public append position. -/
theorem fresh_metadata_delivery (c : Config) (s : Registry Reg Other)
    (fresh : c.uniqueName ∉ s.devices.map (fun d => d.regname)) :
    ((modifyTop c s).state.devices.drop s.devices.length).map
      (fun d => (d.origin, d.devtype)) = [(some c.fullPath, some (kindText c.kind))] := by
  simp [fresh_registration c s fresh, registeredDevice]

theorem resolved_fullpath_registration (c : Config) (original : Option String)
    (shortened : String) (s : Registry Reg Other)
    (fresh : c.uniqueName ∉ s.devices.map (fun d => d.regname)) :
    let resolved := { c with fullPath := resolveFullpath original shortened }
    ((modifyTop resolved s).state.devices.drop s.devices.length).map Device.origin =
      [some (resolveFullpath original shortened)] := by
  dsimp
  rw [fresh_registration { c with fullPath := resolveFullpath original shortened } s fresh]
  simp [registeredDevice]

/-- Every core step preserves old records and adds at most its completed descriptor. -/
theorem register_prefix (c : Config) (s : Registry Reg Other) :
    ∃ appended : List (Device Reg),
      (modifyTop c s).state.devices = s.devices ++ appended ∧
      (modifyTop c s).state.count = s.count + (appended.length : Int) := by
  by_cases present : c.uniqueName ∈ s.devices.map (fun d => d.regname)
  · exact ⟨[], by simp [duplicate_failure c s present], by simp [duplicate_failure c s present]⟩
  · exact ⟨[registeredDevice c], by simp [fresh_registration c s present],
      by simp [fresh_registration c s present]⟩

theorem scoped_registry_frame (scope : Option ClaimContext) (c : Config)
    (s : ScopedState Reg Other) :
    (modifyTopWithScope scope c s).state.registry.untouched = s.registry.untouched := by
  cases h : (claimRegister scope c.uniqueName s.owners).error with
  | none => rw [scoped_preflight_success scope c s h]; exact register_frame c s.registry
  | some error => rw [scoped_preflight_failure scope c s error h]

theorem scoped_owner_frame (scope : Option ClaimContext) (c : Config)
    (s : ScopedState Reg Other) (key : OwnerKey) (other : key ≠ ("register", c.uniqueName)) :
    (modifyTopWithScope scope c s).state.owners key = s.owners key := by
  cases h : (claimRegister scope c.uniqueName s.owners).error with
  | none => rw [scoped_preflight_success scope c s h]; exact ownership_frame scope c.uniqueName s.owners key other
  | some error => rw [scoped_preflight_failure scope c s error h]; exact ownership_frame scope c.uniqueName s.owners key other

theorem scoped_owner_preserves_existing (scope : Option ClaimContext) (c : Config)
    (s : ScopedState Reg Other) (key : OwnerKey) (previous : String)
    (present : s.owners key = some previous) :
    (modifyTopWithScope scope c s).state.owners key = some previous := by
  cases h : (claimRegister scope c.uniqueName s.owners).error with
  | none =>
      rw [scoped_preflight_success scope c s h]
      exact ownership_preserves_existing scope c.uniqueName s.owners key previous present
  | some error =>
      rw [scoped_preflight_failure scope c s error h]
      exact ownership_preserves_existing scope c.uniqueName s.owners key previous present

/-- Registry and counter framing on duplicate does not conceal the preflight's owner insertion. -/
theorem scoped_duplicate_contract (scope : Option ClaimContext) (c : Config)
    (s : ScopedState Reg Other)
    (accepted : (claimRegister scope c.uniqueName s.owners).error = none)
    (duplicate : c.uniqueName ∈ s.registry.devices.map (fun d => d.regname)) :
    modifyTopWithScope scope c s =
      ⟨⟨s.registry, (claimRegister scope c.uniqueName s.owners).owners⟩,
        some (duplicateError c s.registry.devices)⟩ := by
  rw [scoped_preflight_success scope c s accepted, duplicate_failure c s.registry duplicate]

/-- An accepted preflight with unchanged owners yields a completely unchanged state on duplicate. -/
theorem scoped_duplicate_unchanged (scope : Option ClaimContext) (c : Config)
    (s : ScopedState Reg Other)
    (accepted : (claimRegister scope c.uniqueName s.owners).error = none)
    (ownersUnchanged : (claimRegister scope c.uniqueName s.owners).owners = s.owners)
    (duplicate : c.uniqueName ∈ s.registry.devices.map (fun d => d.regname)) :
    (modifyTopWithScope scope c s).state = s := by
  rw [scoped_duplicate_contract scope c s accepted duplicate, ownersUnchanged]

/-- An earlier ownership conflict has priority and retains the complete state. -/
theorem scoped_ownership_priority (context : ClaimContext) (c : Config)
    (s : ScopedState Reg Other) (previous : String)
    (applies : ClaimApplies context c.uniqueName)
    (present : s.owners ("register", c.uniqueName) = some previous)
    (different : previous ≠ context.sourcePath) :
    modifyTopWithScope (some context) c s =
      ⟨s, some (.ownership (.conflict c.uniqueName previous context.sourcePath))⟩ := by
  simp [modifyTopWithScope, ownership_conflict context c.uniqueName previous s.owners applies present different]

/-- `setdefault` is not rolled back when the subsequent duplicate check fails. -/
theorem scoped_duplicate_keeps_new_owner (context : ClaimContext) (c : Config)
    (s : ScopedState Reg Other) (applies : ClaimApplies context c.uniqueName)
    (absent : s.owners ("register", c.uniqueName) = none)
    (duplicate : c.uniqueName ∈ s.registry.devices.map (fun d => d.regname)) :
    (modifyTopWithScope (some context) c s).state.registry = s.registry ∧
    (modifyTopWithScope (some context) c s).state.owners ("register", c.uniqueName) = some context.sourcePath ∧
    (modifyTopWithScope (some context) c s).error = some (duplicateError c s.registry.devices) := by
  simp [modifyTopWithScope, claimRegister, applies, absent, duplicate_failure c s.registry duplicate]

theorem scoped_registry_prefix (scope : Option ClaimContext) (c : Config)
    (s : ScopedState Reg Other) :
    ∃ appended : List (Device Reg),
      (modifyTopWithScope scope c s).state.registry.devices = s.registry.devices ++ appended ∧
      (modifyTopWithScope scope c s).state.registry.count = s.registry.count + (appended.length : Int) := by
  cases h : (claimRegister scope c.uniqueName s.owners).error with
  | none =>
      rw [scoped_preflight_success scope c s h]
      exact register_prefix c s.registry
  | some error =>
      rw [scoped_preflight_failure scope c s error h]
      exact ⟨[], by simp⟩

theorem scoped_count_consistency (scope : Option ClaimContext) (c : Config)
    (s : ScopedState Reg Other) (consistent : s.registry.count = (s.registry.devices.length : Int)) :
    (modifyTopWithScope scope c s).state.registry.count =
      ((modifyTopWithScope scope c s).state.registry.devices.length : Int) := by
  obtain ⟨appended, records, count⟩ := scoped_registry_prefix scope c s
  rw [records, count, consistent, List.length_append, Int.natCast_add]

theorem runScopedRequests_append_success (s : ScopedState Reg Other)
    (xs ys : List ScopedRequest) (ok : (runScopedRequests s xs).error = none) :
    runScopedRequests s (xs ++ ys) = runScopedRequests (runScopedRequests s xs).state ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons request rest ih =>
      cases h : (modifyTopWithScope request.scope request.config s).error with
      | some error => simp [runScopedRequests, h] at ok
      | none =>
          simp only [List.cons_append, runScopedRequests, h] at ok ⊢
          exact ih _ ok

theorem runScopedRequests_append_failure (s : ScopedState Reg Other)
    (xs ys : List ScopedRequest) (failed : (runScopedRequests s xs).error ≠ none) :
    runScopedRequests s (xs ++ ys) = runScopedRequests s xs := by
  induction xs generalizing s with
  | nil => simp [runScopedRequests] at failed
  | cons request rest ih =>
      cases h : (modifyTopWithScope request.scope request.config s).error with
      | some error => simp [runScopedRequests, h]
      | none =>
          simp only [List.cons_append, runScopedRequests, h] at failed ⊢
          exact ih _ failed

theorem scoped_failure_stops_tail (s : ScopedState Reg Other) (request : ScopedRequest)
    (rest : List ScopedRequest) (error : RegistrationError)
    (failed : (modifyTopWithScope request.scope request.config s).error = some error) :
    runScopedRequests s (request :: rest) = modifyTopWithScope request.scope request.config s := by
  simp [runScopedRequests, failed]

theorem runScopedRequests_frame (s : ScopedState Reg Other) (requests : List ScopedRequest) :
    (runScopedRequests s requests).state.registry.untouched = s.registry.untouched := by
  induction requests generalizing s with
  | nil => rfl
  | cons request rest ih =>
      cases h : (modifyTopWithScope request.scope request.config s).error with
      | some error => simpa [runScopedRequests, h] using scoped_registry_frame request.scope request.config s
      | none =>
          simpa [runScopedRequests, h] using
            (ih (modifyTopWithScope request.scope request.config s).state).trans
              (scoped_registry_frame request.scope request.config s)

theorem runScopedRequests_owner_frame (s : ScopedState Reg Other) (requests : List ScopedRequest)
    (key : OwnerKey) (other : ∀ request ∈ requests, key ≠ ("register", request.config.uniqueName)) :
    (runScopedRequests s requests).state.owners key = s.owners key := by
  induction requests generalizing s with
  | nil => rfl
  | cons request rest ih =>
      have head := scoped_owner_frame request.scope request.config s key (other request (by simp))
      have tail : ∀ request ∈ rest, key ≠ ("register", request.config.uniqueName) := by
        intro request member
        exact other request (by simp [member])
      cases h : (modifyTopWithScope request.scope request.config s).error with
      | some error => simpa [runScopedRequests, h] using head
      | none =>
          simpa [runScopedRequests, h] using
            (ih (modifyTopWithScope request.scope request.config s).state tail).trans head

/-- Arbitrary future requests cannot overwrite any existing owner, even on failure. -/
theorem runScopedRequests_preserves_existing (s : ScopedState Reg Other)
    (requests : List ScopedRequest) (key : OwnerKey) (previous : String)
    (present : s.owners key = some previous) :
    (runScopedRequests s requests).state.owners key = some previous := by
  induction requests generalizing s with
  | nil => exact present
  | cons request rest ih =>
      have head := scoped_owner_preserves_existing request.scope request.config s key previous present
      cases h : (modifyTopWithScope request.scope request.config s).error with
      | some error => simpa [runScopedRequests, h] using head
      | none =>
          simpa [runScopedRequests, h] using
            ih (modifyTopWithScope request.scope request.config s).state head

/-- Every finite scoped execution preserves the entire original descriptor prefix. -/
theorem runScopedRequests_prefix (s : ScopedState Reg Other) (requests : List ScopedRequest) :
    ∃ appended : List (Device Reg),
      (runScopedRequests s requests).state.registry.devices = s.registry.devices ++ appended ∧
      (runScopedRequests s requests).state.registry.count = s.registry.count + (appended.length : Int) := by
  induction requests generalizing s with
  | nil => exact ⟨[], by simp [runScopedRequests]⟩
  | cons request rest ih =>
      obtain ⟨first, firstRecords, firstCount⟩ := scoped_registry_prefix request.scope request.config s
      cases h : (modifyTopWithScope request.scope request.config s).error with
      | some error =>
          exact ⟨first, by simpa [runScopedRequests, h] using firstRecords,
            by simpa [runScopedRequests, h] using firstCount⟩
      | none =>
          obtain ⟨later, laterRecords, laterCount⟩ := ih (modifyTopWithScope request.scope request.config s).state
          refine ⟨first ++ later, ?_, ?_⟩
          · simp only [runScopedRequests, h]
            rw [laterRecords, firstRecords, List.append_assoc]
          · simp only [runScopedRequests, h]
            rw [laterCount, firstCount, List.length_append, Int.natCast_add, Int.add_assoc]

theorem runScopedRequests_count_consistency (s : ScopedState Reg Other)
    (requests : List ScopedRequest) (consistent : s.registry.count = (s.registry.devices.length : Int)) :
    (runScopedRequests s requests).state.registry.count =
      ((runScopedRequests s requests).state.registry.devices.length : Int) := by
  obtain ⟨appended, records, count⟩ := runScopedRequests_prefix s requests
  rw [records, count, consistent, List.length_append, Int.natCast_add]

/-- The unchanged flattening collision now has explicit path-aware failures.
The first result exercises xil_device's duplicate diagnostic after preflight;
the second exercises an active ownership conflict before duplicate lookup. -/
theorem nested_underscore_collision (instanceId : Nat) (other : Other) :
    let first : Config := { defaultConfig "a_b" with fullPath := "model/a/b" }
    let second : Config := { defaultConfig "a_b" with fullPath := "model/a_b" }
    let initial : Registry Reg Other := ⟨[], 0, other⟩
    resolveNames instanceId (some ["model", "a", "b"]) =
      resolveNames instanceId (some ["model", "a_b"]) ∧
    (["model", "a", "b"] : List String) ≠ ["model", "a_b"] ∧
    runRequests initial [first, second] =
      ⟨{ initial with devices := [registeredDevice first], count := 1 },
        some (.duplicateName "a_b" "model/a/b" "model/a_b")⟩ ∧
    (runScopedRequests ⟨initial, fun _ => none⟩
      [⟨first, some ⟨"a_b", "model/a/b"⟩⟩,
       ⟨second, some ⟨"a_b", "model/a_b"⟩⟩]).error =
        some (.ownership (.conflict "a_b" "model/a/b" "model/a_b")) := by
  simp [resolveNames, joinUnderscores, runRequests, runScopedRequests,
    modifyTopWithScope, modifyTop, addInterface, claimRegister, ClaimApplies,
    firstRegistration, duplicateError, registrationOrigin, setOriginAt, setBaseAt,
    setDevtypeAt, defaultConfig, draftDevice, registeredDevice]

/-- Public complete-path contract for every context, registry, owner map and scoped history. -/
theorem scoped_family_contract (scope : Option ClaimContext) (c : Config)
    (s : ScopedState Reg Other) (requests : List ScopedRequest) :
    ScopedBackendSpec scope c s (modifyTopWithScope scope c s) ∧
    ScopedBatchSpec s requests (runScopedRequests s requests) ∧
    (modifyTopWithScope scope c s).state.registry.untouched = s.registry.untouched ∧
    (runScopedRequests s requests).state.registry.untouched = s.registry.untouched ∧
    (∃ appended : List (Device Reg),
      (runScopedRequests s requests).state.registry.devices = s.registry.devices ++ appended ∧
      (runScopedRequests s requests).state.registry.count = s.registry.count + (appended.length : Int)) := by
  exact ⟨scoped_backend_contract scope c s, scoped_trace_contract s requests,
    scoped_registry_frame scope c s, runScopedRequests_frame s requests,
    runScopedRequests_prefix s requests⟩

end Casper.Blocks.XilDevice

namespace Casper.Blocks.XilDevice
namespace Simulink

def platform : Casper.Simulink.PlatformBlock where
  family := "xil_device"
  kind := "device registry"
  notes := "Register memory-mapped devices and track ordered requests."

theorem contract (c : Config) (s : Registry Reg Other) (cs : List Config) :
    BackendSpec c s (modifyTop c s) ∧
    BatchSpec s cs (runRequests s cs) ∧
    (modifyTop c s).state.untouched = s.untouched ∧
    generatedConstraints c = [] ∧ generatedChildren c = [] ∧
    generatedSources c = [] ∧ generatedIPs c = [] :=
  family_contract c s cs

end Simulink
end Casper.Blocks.XilDevice
