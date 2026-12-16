import CasperLean.Blocks.CasperTest
import CasperLean.Blocks.CasperTestRunner
import CasperLean.Core.Ports

namespace CasperLean.Blocks.CasperTest

def runnerOptions (c : Config) : Runner.Options :=
  ⟨c.testType, c.subsection, c.block, c.stopFirstFail⟩

theorem configuration_partition (c : Config) :
    c.testType = "all" ∨ c.testType = "section" ∨
    c.testType = "section from block" ∨ c.testType = "unit" ∨
    (c.testType ≠ "all" ∧ c.testType ≠ "section" ∧
      c.testType ≠ "section from block" ∧ c.testType ≠ "unit") := by
  by_cases ha : c.testType = "all"
  · exact Or.inl ha
  by_cases hs : c.testType = "section"
  · exact Or.inr (Or.inl hs)
  by_cases hf : c.testType = "section from block"
  · exact Or.inr (Or.inr (Or.inl hf))
  by_cases hu : c.testType = "unit"
  · exact Or.inr (Or.inr (Or.inr (Or.inl hu)))
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, hs, hf, hu⟩)))

theorem callback_order (c : Config) :
    parameterNames = ["tests_location", "tests_file", "test_type", "subsection", "block",
      "stop_first_fail"] ∧
    callbackArgs c = [("tests_location", c.testsLocation), ("tests_file", c.testsFile),
      ("test_type", c.testType), ("subsection", c.subsection), ("block", c.block),
      ("stop_first_fail", c.stopFirstFail)] ∧
    (callbackArgs c).map Prod.fst = parameterNames ∧ runnerArgs c = (callbackArgs c).tail ∧
    maskDefaults = ⟨"/opt/casper_git_devel/casper_library/Tests", "tester_input.txt",
      "section from block", "Downconverter", "lo_osc", "on"⟩ ∧
    initializerDefaults = ⟨"/opt/casper_git_devel/casper_library/Tests", "tester_input.txt",
      "unit", "Misc", "adder_tree", "on"⟩ := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def boundFile (c : Config) (file : Runner.FileInput α) : Runner.FileInput α :=
  { file with fileName := c.testsFile }

def forwarded (c : Config) := resolveArgs (runnerArgs (resolveArgs (callbackArgs c)))

theorem call_parameters_bound (c : Config) (file : Runner.FileInput α) :
    runnerOptions (forwarded c) = ⟨c.testType, c.subsection, c.block, c.stopFirstFail⟩ ∧
    boundFile (forwarded c) file = { file with fileName := c.testsFile } := ⟨rfl, rfl⟩

inductive ChildExit where
  | returned
  | externalException (callOrdinal : Nat)
  | dirtyLibrary (name : String)
  deriving DecidableEq

def childExit (result : Runner.Result α) : ChildExit :=
  match result.execution.fault with
  | some n => .externalException n
  | none =>
    match result.plannedFinish with
    | .dirtyLibrary name => .dirtyLibrary name
    | _ => .returned

structure FamilyResult (α : Type) where
  guardTrace : Trace
  before : Option Trace
  child : Option (Runner.Result α)
  after : Option Trace
  cleanup : Option Restoration

def runFamily [DecidableEq α] (c : Config) (s : Session) (actualMask : String)
    (external : Responses) (file : Runner.FileInput α) : FamilyResult α :=
  let ext := checkedResponses actualMask external
  let g := runCommands ext 0 (guardCommands (resolveArgs (callbackArgs c)) s)
  if g.exception.isSome then ⟨g, none, none, none, none⟩
  else
    let b := runCommands ext g.events.length (preCommands c s)
    let n := g.events.length + b.events.length
    if b.exception.isSome then ⟨g, some b, none, none, some (restoreSession s external n)⟩
    else
      let child := Runner.run (runnerOptions (forwarded c)) (boundFile (forwarded c) file)
      if childExit child = .returned then
        let a := runCommands ext (n + 1) postCommands
        ⟨g, some b, some child, some a, some (restoreSession s external (n + 1 + a.events.length))⟩
      else ⟨g, some b, some child, none, some (restoreSession s external (n + 1))⟩

inductive FamilyContract [DecidableEq α] (c : Config) (s : Session) (actualMask : String)
    (external : Responses) (file : Runner.FileInput α) : FamilyResult α → Prop where
  | refused (g)
      (hg : Executes (checkedResponses actualMask external) 0 (SourceGuard c s) g)
      (he : g.exception.isSome = true) :
      FamilyContract c s actualMask external file ⟨g, none, none, none, none⟩
  | beforeFailure (g b r)
      (hg : Executes (checkedResponses actualMask external) 0 (SourceGuard c s) g)
      (he : g.exception.isSome = false)
      (hb : Executes (checkedResponses actualMask external) g.events.length (SourcePrelude c s) b)
      (hf : b.exception.isSome = true)
      (hr : RestoreContract s external (g.events.length + b.events.length) r) :
      FamilyContract c s actualMask external file ⟨g, some b, none, none, some r⟩
  | childFailure (g b child r)
      (hg : Executes (checkedResponses actualMask external) 0 (SourceGuard c s) g)
      (he : g.exception.isSome = false)
      (hb : Executes (checkedResponses actualMask external) g.events.length (SourcePrelude c s) b)
      (hf : b.exception.isSome = false)
      (hc : Runner.RunContract ⟨c.testType, c.subsection, c.block, c.stopFirstFail⟩
        { file with fileName := c.testsFile } child)
      (hx : childExit child ≠ .returned)
      (hr : RestoreContract s external (g.events.length + b.events.length + 1) r) :
      FamilyContract c s actualMask external file ⟨g, some b, some child, none, some r⟩
  | afterChild (g b child a r)
      (hg : Executes (checkedResponses actualMask external) 0 (SourceGuard c s) g)
      (he : g.exception.isSome = false)
      (hb : Executes (checkedResponses actualMask external) g.events.length (SourcePrelude c s) b)
      (hf : b.exception.isSome = false)
      (hc : Runner.RunContract ⟨c.testType, c.subsection, c.block, c.stopFirstFail⟩
        { file with fileName := c.testsFile } child)
      (hx : childExit child = .returned)
      (ha : Executes (checkedResponses actualMask external) (g.events.length + b.events.length + 1)
        (SourcePostlude) a)
      (hr : RestoreContract s external (g.events.length + b.events.length + 1 + a.events.length) r) :
      FamilyContract c s actualMask external file ⟨g, some b, some child, some a, some r⟩

theorem family_contract [DecidableEq α] (c : Config) (s : Session) (actualMask : String)
    (external : Responses) (file : Runner.FileInput α) :
    FamilyContract c s actualMask external file (runFamily c s actualMask external file) := by
  unfold runFamily
  dsimp only
  rw [(forwarding_contract c).1, (script_shape c s).1, (script_shape c s).2.1,
    (call_parameters_bound c file).1, (call_parameters_bound c file).2]
  split
  · exact .refused _ (runCommands_contract _ _ _) (by assumption)
  · rename_i hg
    have he := Bool.eq_false_iff.mpr hg
    split
    · exact .beforeFailure _ _ _ (runCommands_contract _ _ _) he
        (runCommands_contract _ _ _) (by assumption) (restore_contract _ _ _)
    · rename_i hb
      have hf := Bool.eq_false_iff.mpr hb
      split
      · exact .afterChild _ _ _ _ _ (runCommands_contract _ _ _) he
          (runCommands_contract _ _ _) hf (Runner.run_contract _ _) (by assumption)
          (runCommands_contract _ _ _) (restore_contract _ _ _)
      · exact .childFailure _ _ _ _ (runCommands_contract _ _ _) he
          (runCommands_contract _ _ _) hf (Runner.run_contract _ _) (by assumption)
          (restore_contract _ _ _)

theorem armed_cleanup [DecidableEq α] (c : Config) (s : Session) (actualMask : String)
    (external : Responses) (file : Runner.FileInput α) :
    let r := runFamily c s actualMask external file
    r.guardTrace.exception = none →
      ∃ u, r.cleanup = some u ∧ u.path.events.map Event.command = [.setPath s.originalPath] := by
  unfold runFamily
  dsimp only
  split
  · rename_i h
    intro e
    change (runCommands (checkedResponses actualMask external) 0
      (guardCommands (resolveArgs (callbackArgs c)) s)).exception = none at e
    simp [e] at h
  · split
    · exact fun _ => ⟨_, rfl, path_attempted _ _ _⟩
    · split <;> exact fun _ => ⟨_, rfl, path_attempted _ _ _⟩

theorem child_exception_restores [DecidableEq α] (c : Config) (s : Session) (actualMask : String)
    (external : Responses) (file : Runner.FileInput α) (child : Runner.Result α)
    (h : (runFamily c s actualMask external file).child = some child)
    (hx : childExit child ≠ .returned) :
    (runFamily c s actualMask external file).after = none ∧
    ∃ n u, (runFamily c s actualMask external file).cleanup = some u ∧
      RestoreContract s external n u := by
  have hc := family_contract c s actualMask external file
  generalize runFamily c s actualMask external file = r at *
  cases hc with
  | refused => cases h
  | beforeFailure => cases h
  | childFailure _ _ _ _ _ _ _ _ _ _ hr => exact ⟨rfl, _, _, rfl, hr⟩
  | afterChild _ _ _ _ _ _ _ _ _ _ he _ _ => cases h; contradiction

def witnessConfig : Config := ⟨"test-path", "tests.txt", "all", "S", "B", "on"⟩
def witnessData : Runner.Data Int := ⟨[1, 1], "double", [some 7], [some 0]⟩
def witnessFile : Runner.FileInput Int :=
  { fileName := "replaced-by-bound-file", lines := [Runner.successfulLine witnessData] }

theorem family_productive_witness :
    (runFamily witnessConfig {} "test" returning witnessFile).child.map
      (fun r => r.execution.state.counts.passed) = some 1 ∧
    (runFamily witnessConfig {} "test" returning witnessFile).after.isSome = true := by
  decide +kernel

def failingFile : Runner.FileInput Int := { witnessFile with lines := [Runner.mismatchLine] }

theorem reported_failure_still_runs_postlude :
    (runFamily witnessConfig {} "test" returning failingFile).child.map
      (fun r => r.execution.state.counts.failed) = some 1 ∧
    (runFamily witnessConfig {} "test" returning failingFile).after.isSome = true := by
  decide +kernel

theorem child_exception_prevents_postlude :
    let r := runFamily witnessConfig {} "test" returning { witnessFile with faultAt := some 0 }
    r.child.map childExit = some (.externalException 0) ∧
    r.after.isNone = true ∧ r.cleanup.isSome = true := by
  decide +kernel

theorem simulation_fault_skips_postlude :
    let r := runFamily witnessConfig {} "test" returning { witnessFile with faultAt := some 6 }
    r.child.map childExit = some (.externalException 6) ∧
    r.child.bind (fun x => x.execution.errorClose) = some "H" ∧
    r.child.map (fun x => x.execution.state.counts.passed) = some 0 ∧
    r.after.isNone = true ∧ r.cleanup.isSome = true := by
  decide +kernel

theorem child_exit_contract (r : Runner.Result α) :
    childExit r = .returned ↔
    r.execution.fault = none ∧ ∀ name, r.plannedFinish ≠ .dirtyLibrary name := by
  cases hf : r.execution.fault <;> cases hp : r.plannedFinish <;> simp [childExit, hf, hp]

/-- Even if names repeat, every unmentioned slot keeps its original value. -/
theorem omitted_slot (args before after : Pairs) (k v : String)
    (h : ∀ p ∈ args, k ≠ p.1) :
    ∃ left right, maskValues (before ++ (k,v) :: after) args = left ++ (k,v) :: right ∧
      left.map Prod.fst = before.map Prod.fst := by
  induction args generalizing before after with
  | nil => exact ⟨before, after, rfl, rfl⟩
  | cons p ps ih =>
    obtain ⟨q,w⟩ := p
    have hn : q ≠ k := Ne.symm (h (q,w) (by simp))
    have step : ∃ left right, writeFirst q w (before ++ (k,v) :: after) = left ++ (k,v) :: right ∧
        left.map Prod.fst = before.map Prod.fst := by
      induction before with
      | nil => exact ⟨[], writeFirst q w after, by simp [writeFirst, hn], rfl⟩
      | cons p rest hr =>
        obtain ⟨name,old⟩ := p
        by_cases e : q = name
        · exact ⟨(name,w) :: rest, after, by simp [writeFirst, e], rfl⟩
        · obtain ⟨left, right, he, hm⟩ := hr
          exact ⟨(name,old)::left, right, by simp [writeFirst, e, he], by simp [hm]⟩
    obtain ⟨left, right, he, hm⟩ := step
    obtain ⟨l, r, hval, hnames⟩ := ih left right (fun p hp => h p (by simp [hp]))
    exact ⟨l, r, by simpa only [maskValues, List.foldl_cons, he] using hval, hnames.trans hm⟩

/-- In a direct helper call the nontext branch invokes the supplied MATLAB
    rendering, whereas every runner token is already character data. -/
def maskArguments (mat2str : β → String) (args : List (String × Sum String β)) : Pairs :=
  args.map (fun p => (p.1, p.2.elim id mat2str))

theorem mask_conversion (mat2str : β → String) (key text : String) (other : β)
    (tail : List (String × Sum String β)) :
    maskArguments mat2str ((key, .inl text) :: tail) = (key, text) :: maskArguments mat2str tail ∧
    maskArguments mat2str ((key, .inr other) :: tail) =
      (key, mat2str other) :: maskArguments mat2str tail := ⟨rfl,rfl⟩

structure SuiteRow where
  model : String
  parameters : Pairs
  latencyKey : String
  latencyValue : String

/-- Resolved overrides on the nine changed rows, in source order. -/
def revisedRows : List SuiteRow :=
  [⟨"adder_tree_test",
     [("n_inputs", "5"), ("csp_latency", "3"), ("adder_imp", "Fabric"), ("first_stage_hdl", "on")],
     "csp_latency", "3"⟩,
   ⟨"convert_of_test",
     [("bit_width_i", "8"), ("binary_point_i", "4"), ("bit_width_o", "6"), ("binary_point_o", "3"), ("csp_latency", "0"), ("overflow", "Wrap"), ("quantization", "Truncate")],
     "csp_latency", "0"⟩,
   ⟨"rcmult_test",
     [("mult_latency", "2")],
     "mult_latency", "2"⟩,
   ⟨"lo_osc_small_counter_test",
     [("n_bits", "8"), ("counter_step", "1"), ("counter_start", "2"), ("counter_width", "2"), ("csp_latency", "2")],
     "csp_latency", "2"⟩,
   ⟨"lo_osc_normal_counter_test",
     [("n_bits", "10"), ("counter_step", "4"), ("counter_start", "3"), ("counter_width", "8"), ("csp_latency", "3")],
     "csp_latency", "3"⟩,
   ⟨"dds_osc_test",
     [("freq_div", "4"), ("freq", "1"), ("num_lo", "2"), ("n_bits", "8"), ("csp_latency", "3")],
     "csp_latency", "3"⟩,
   ⟨"dds_const_test",
     [("freq_div", "4"), ("freq", "2"), ("num_lo", "4"), ("n_bits", "10"), ("csp_latency", "1")],
     "csp_latency", "1"⟩,
   ⟨"mixer_test",
     [("freq_div", "8"), ("freq", "1"), ("nstreams", "4"), ("n_bits", "10"), ("bram_latency", "2"), ("mult_latency", "3")],
     "bram_latency", "2"⟩,
   ⟨"fir_tap_test",
     [("csp_latency", "2"), ("factor", "0.12345"), ("coeff_bit_width", "18"), ("coeff_bin_pt", "17")],
     "csp_latency", "2"⟩]

theorem revised_rows_contract :
    revisedRows.map (fun r => (r.model, r.latencyKey, r.latencyValue)) =
      [("adder_tree_test", "csp_latency", "3"), ("convert_of_test", "csp_latency", "0"),
       ("rcmult_test", "mult_latency", "2"), ("lo_osc_small_counter_test", "csp_latency", "2"),
       ("lo_osc_normal_counter_test", "csp_latency", "3"), ("dds_osc_test", "csp_latency", "3"),
       ("dds_const_test", "csp_latency", "1"), ("mixer_test", "bram_latency", "2"),
       ("fir_tap_test", "csp_latency", "2")] ∧
    revisedRows.all (fun r => (r.parameters.lookup "latency").isNone &&
      r.parameters.reverse.lookup r.latencyKey == some r.latencyValue) = true ∧
    revisedRows.all (fun r => r.model != "mixer_test" ||
      r.parameters.reverse.lookup "mult_latency" == some "3") = true := by
  decide +kernel

theorem revised_override_applied (r : SuiteRow) (hr : r ∈ revisedRows)
    (m : Pairs) (v : String) (h : m.lookup r.latencyKey = some v) :
    (maskValues m r.parameters).lookup r.latencyKey = some r.latencyValue := by
  have hp := Bool.and_eq_true_iff.mp (List.all_eq_true.mp revised_rows_contract.2.1 r hr)
  rw [(mask_values_contract _ _ _).2, h, beq_iff_eq.mp hp.2]
  rfl

theorem revised_mixer_applied (r : SuiteRow) (hr : r ∈ revisedRows) (hm : r.model = "mixer_test")
    (m : Pairs) (v : String) (h : m.lookup "mult_latency" = some v) :
    (maskValues m r.parameters).lookup "mult_latency" = some "3" := by
  have hp := List.all_eq_true.mp revised_rows_contract.2.2 r hr
  have hv : r.parameters.reverse.lookup "mult_latency" = some "3" := by simpa [hm] using hp
  rw [(mask_values_contract _ _ _).2, h, hv]
  rfl

namespace Runner

theorem interrupted_counts (events : List (Event α)) (s : State α) (fault : Option Nat) :
    (execute fault events s).state.counts =
      ((execute fault events s).observed.foldl applyEvent s).counts := by
  induction events generalizing s with
  | nil => rfl
  | cons e es ih =>
    unfold execute
    split
    · rename_i h
      cases e <;> first | rfl | simp [throwsAt, interruptible] at h
    · exact ih _

theorem observed_counts [DecidableEq α] (opts : Options) (file : FileInput α) :
    let e := (run opts file).execution
    e.state.counts = ⟨countRecorded .passed e.observed, countRecorded .failed e.observed,
      countRecorded .ignored e.observed⟩ := by
  dsimp only [run]
  rw [interrupted_counts, fold_counts]
  simp

theorem add_failure_cleanup [DecidableEq α] (o : Options) (ws : Workspace α) (n : Nat)
    (l : Line α) (h : l.responses.addBlockSucceeded = false) :
    (trial o ws n l).verdict = .ignored ∧
    closedModels (trial o ws n l).events = (closeHandle l).toList := by
  have hv : (trial o ws n l).verdict = .ignored := by
    simp [trial, compareTrial, loadingReached, simulationReached, configureReached, h]
  simp [trial_close_exact, hv]

theorem partial_load_recovery (l : Line α) (handle : String)
    (hs : SourceReady l = true) (hl : l.responses.loadedHandle = none)
    (hp : l.responses.partialHandle = some handle) :
    owned l = some handle ∧
    (closeHandle l = some handle ↔ l.responses.liveHandle = some handle) := by
  have hr : sourceReady l = true := hs
  have ho : owned l = some handle := by simp [owned, hr, hl, hp]
  simp [ho, ownership_iff]

end Runner

end CasperLean.Blocks.CasperTest

namespace CasperLean.Blocks.CasperTest.Simulink

def platform : Casper.Simulink.PlatformBlock :=
  ⟨"casper_test", "test runner", "Selects and runs library tests from a file."⟩

theorem contract [DecidableEq α] (c : Config) (s : Session) (actualMask : String)
    (external : Responses) (file : Runner.FileInput α) :
    FamilyContract c s actualMask external file (runFamily c s actualMask external file) :=
  family_contract c s actualMask external file

end CasperLean.Blocks.CasperTest.Simulink
