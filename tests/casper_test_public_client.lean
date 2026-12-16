import CasperLean.Candidates

namespace CasperTestPublicClient

open CasperLean.Blocks.CasperTest

example (c : Config) (s : Session) (mask : String) (external : Responses) :
    InitializerContract c s mask external (runInitializer c s mask external) :=
  initializer_contract c s mask external

example [DecidableEq α] (c : Config) (s : Session) (mask : String) (external : Responses)
    (file : Runner.FileInput α) :
    FamilyContract c s mask external file (runFamily c s mask external file) :=
  family_contract c s mask external file

example : signalInputs = [] ∧ signalOutputs = [] ∧ signalChildren = [] :=
  ⟨complete_interface.1, complete_interface.2.1, complete_interface.2.2.1⟩

example [DecidableEq α] (v : α) :
    Runner.compareData ⟨[1], "double", [none], [some v]⟩
      ⟨[1], "double", [some v], [some v]⟩ = false :=
  (Runner.nan_distinct v [] [some v] [1] "double").1

example (m args : Pairs) (k : String) (h : ∀ p ∈ args, k ≠ p.1) :
    (maskValues m args).lookup k = m.lookup k :=
  omitted_mask_preserved m args k h

example [DecidableEq α] (o : Runner.Options) (f : Runner.FileInput α) :
    (Runner.run o f).releases.input =
      if f.opened = true ∧ f.faultAt ≠ some 0 then some f.fileName else none :=
  Runner.file_cleanup_all_exits o f

example (s : Runner.State α) (e : Runner.Event α) (f : Option Nat) :
    Runner.throwsAt f s e = true ↔ f = some s.externalCalls ∧ Runner.callCost e = 1 :=
  Runner.fault_eligibility f s e

example (events : List (Runner.Event α)) (s : Runner.State α) (f : Option Nat) :
    let r := Runner.execute f events s
    r.state.externalCalls + r.fault.isSome.toNat = s.externalCalls + (r.observed.map Runner.callCost).sum :=
  (Runner.execution_call_count events s f).1

example [DecidableEq α] (o : Runner.Options) (f : Runner.FileInput α)
    (ho : f.opened = true) (libs : List Runner.Library) (hl : f.libraries = some libs)
    (h0 : f.faultAt ≠ some 0) (h1 : f.faultAt ≠ some 1) (h2 : f.faultAt ≠ some 2)
    (later : List String) (order : Runner.eligibleLibraries f = "A" :: "B" :: later)
    (fail : f.libraryCloseFails "A" = true) :
    (Runner.run o f).releases.libraries = ["A"] ∧
    (Runner.run o f).releases.libraryFault = some "A" :=
  Runner.library_cleanup_aborts o f ho libs hl h0 h1 h2 [] "A" ("B" :: later) order (by simp) fail

example (r : SuiteRow) (hr : r ∈ revisedRows) (hm : r.model = "mixer_test")
    (m : Pairs) (v : String) (h : m.lookup "mult_latency" = some v) :
    (maskValues m r.parameters).lookup "mult_latency" = some "3" :=
  revised_mixer_applied r hr hm m v h

end CasperTestPublicClient
