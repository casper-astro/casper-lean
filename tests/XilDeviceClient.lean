import CasperLean.Candidates

namespace XilDeviceClient

open Casper.Blocks.XilDevice

/-- The post-preflight core remains available through the public family import. -/
example (c : Config) (s : Registry Reg Other) (cs : List Config) :
    BackendSpec c s (modifyTop c s) ∧ BatchSpec s cs (runRequests s cs) := by
  exact ⟨(family_contract c s cs).1, (family_contract c s cs).2.1⟩

example (name fullPath : String) (address bytes : Int) (kind : Kind) :
    (modifyTop ⟨name, address, bytes, kind, fullPath⟩
      (⟨[], 0, ()⟩ : Registry Unit Unit)).error = none := by
  exact (parameterized_success (Reg := Unit) name fullPath address bytes kind ()).1

example (c : Config) (s : Registry Reg Other)
    (duplicate : c.uniqueName ∈ s.devices.map (fun d => d.regname)) :
    modifyTop c s = ⟨s, some (duplicateError c s.devices)⟩ := by
  exact duplicate_failure c s duplicate

/-- A first-match witness determines the new error, including both origins. -/
example (c : Config) (s : Registry Reg Other) (previous : Device Reg)
    (first : FirstRegistration c.uniqueName s.devices previous) :
    modifyTop c s =
      ⟨s, some (.duplicateName c.uniqueName
        (previous.origin.getD "<direct registration>") c.fullPath)⟩ :=
  duplicate_from_first c s previous first

example (c : Config) (s : Registry Reg Other)
    (fresh : c.uniqueName ∉ s.devices.map (fun d => d.regname)) :
    ((modifyTop c s).state.devices.drop s.devices.length).map
      (fun d => (d.origin, d.devtype)) = [(some c.fullPath, some (kindText c.kind))] :=
  fresh_metadata_delivery c s fresh

/-- The public complete-path contract accounts for every per-request context. -/
example (scope : Option ClaimContext) (c : Config) (s : ScopedState Reg Other)
    (requests : List ScopedRequest) :
    ScopedBackendSpec scope c s (modifyTopWithScope scope c s) ∧
    ScopedBatchSpec s requests (runScopedRequests s requests) :=
  ⟨(scoped_family_contract scope c s requests).1,
    (scoped_family_contract scope c s requests).2.1⟩

example (context : ClaimContext) (c : Config) (s : ScopedState Reg Other)
    (applies : ClaimApplies context c.uniqueName)
    (absent : s.owners ("register", c.uniqueName) = none)
    (duplicate : c.uniqueName ∈ s.registry.devices.map (fun d => d.regname)) :
    (modifyTopWithScope (some context) c s).state.registry = s.registry ∧
    (modifyTopWithScope (some context) c s).state.owners ("register", c.uniqueName) = some context.sourcePath ∧
    (modifyTopWithScope (some context) c s).error = some (duplicateError c s.registry.devices) :=
  scoped_duplicate_keeps_new_owner context c s applies absent duplicate

example (context : ClaimContext) (c : Config) (s : ScopedState Reg Other)
    (previous : String) (applies : ClaimApplies context c.uniqueName)
    (present : s.owners ("register", c.uniqueName) = some previous)
    (different : previous ≠ context.sourcePath) :
    modifyTopWithScope (some context) c s =
      ⟨s, some (.ownership (.conflict c.uniqueName previous context.sourcePath))⟩ :=
  scoped_ownership_priority context c s previous applies present different

example (s : ScopedState Reg Other) (requests : List ScopedRequest) :
    ∃ appended : List (Device Reg),
      (runScopedRequests s requests).state.registry.devices = s.registry.devices ++ appended ∧
      (runScopedRequests s requests).state.registry.count = s.registry.count + (appended.length : Int) :=
  runScopedRequests_prefix s requests

example (s : ScopedState Reg Other) (requests : List ScopedRequest) (key : OwnerKey)
    (previous : String) (present : s.owners key = some previous) :
    (runScopedRequests s requests).state.owners key = some previous :=
  runScopedRequests_preserves_existing s requests key previous present

example (s : ScopedState Reg Other) (before after : List ScopedRequest)
    (failed : (runScopedRequests s before).error ≠ none) :
    runScopedRequests s (before ++ after) = runScopedRequests s before :=
  runScopedRequests_append_failure s before after failed

example (c : Config) (history : Nat → SimulationInput) (t : Nat) :
    simulateTrace c history t = emptyOutput := by
  exact (zero_port_contract c).2.2.2.2 history t

#check Casper.Blocks.XilDevice.nested_underscore_collision
#check Casper.Blocks.XilDevice.devtype_distinguishes_fresh
#check Casper.Blocks.XilDevice.ownership_contract

end XilDeviceClient
