import CasperLean.Blocks.DelayTreeResolvedFamily

namespace Casper.Blocks.DelayTree.Resolved
open Casper.HW

/-- The resolved expression results for the documented near-integer alias:
three register columns, two groups, and rounded destination names 1,2,3,4.
The external MATLAB-to-plan evaluation is not asserted by this definition. -/
def nearAliasPlan : Plan where
  columns := [⟨"1",["1"]⟩,⟨"2",["1","2"]⟩,⟨"3",["1","2","3","4"]⟩]
  groups := 2
  destination := fun _ row group => toString ((row-1)*2+group)
  finalColumn := "3"
  terminals := [⟨"1",true,1⟩,⟨"2",true,2⟩,⟨"3",true,3⟩,⟨"4",false,4⟩]

def nearAliasParams : Params := ⟨3,2 + 1 / (2:ℚ)^51⟩

def nearAliasGraph : Netlist Node where
  blocks := [(.input,.inport 1),
    (.reg "1" "1",.delay 1 true),
    (.reg "2" "1",.delay 1 true),(.reg "2" "2",.delay 1 true),
    (.reg "3" "1",.delay 1 true),(.reg "3" "2",.delay 1 true),
    (.reg "3" "3",.delay 1 true),(.reg "3" "4",.delay 1 true),
    (.output "1",.outport 1),(.output "2",.outport 2),(.output "3",.outport 3),
    (.terminator "4",.sink "built-in/terminator" [])]
  wires := [⟨.input,1,.reg "1" "1",1⟩,
    ⟨.reg "1" "1",1,.reg "2" "1",1⟩,⟨.reg "1" "1",1,.reg "2" "2",1⟩,
    ⟨.reg "2" "1",1,.reg "3" "1",1⟩,⟨.reg "2" "1",1,.reg "3" "2",1⟩,
    ⟨.reg "2" "2",1,.reg "3" "3",1⟩,⟨.reg "2" "2",1,.reg "3" "4",1⟩,
    ⟨.reg "3" "1",1,.output "1",1⟩,⟨.reg "3" "2",1,.output "2",1⟩,
    ⟨.reg "3" "3",1,.output "3",1⟩,⟨.reg "3" "4",1,.terminator "4",1⟩]
  name := nodeName

/-- This concrete resolved source execution succeeds, even though the earlier
exact-name specialization reports a fractional destination obstruction. -/
theorem near_alias_construct : construct empty nearAliasPlan = .constructed nearAliasGraph := by
  rfl

theorem near_alias_construction :
    initializeResolved false nearAliasParams empty nearAliasPlan = .constructed nearAliasGraph := by
  norm_num [initializeResolved,nearAliasParams]
  exact near_alias_construct

theorem near_alias_distinguishes_exact_names :
    resolve nearAliasParams = .error .fractionalDestination ∧
      initializeResolved false nearAliasParams empty nearAliasPlan = .constructed nearAliasGraph := by
  constructor
  · have hf : ⌊nearAliasParams.bfac⌋₊ = 2 :=
      (Nat.floor_eq_iff (by norm_num [nearAliasParams])).mpr (by norm_num [nearAliasParams])
    have hi : nearAliasParams.bfac ≠ (⌊nearAliasParams.bfac⌋₊ : ℚ) := by
      rw [hf]
      norm_num [nearAliasParams]
    exact resolution_exact (.fractionalBroken nearAliasParams
      (by norm_num [nearAliasParams]) (by norm_num [nearAliasParams]) hi)
  · exact near_alias_construction

theorem near_alias_wellFormed : WellFormed nearAliasGraph := by
  have h := initialize_wellFormed false nearAliasParams empty nearAliasPlan empty_wellFormed
  simpa only [near_alias_construction,Outcome.graph] using h

theorem near_alias_interface : outputPorts nearAliasGraph =
    #[(.output "1",1),(.output "2",2),(.output "3",3)] := by rfl

theorem near_alias_latency_witness :
    sample nearAliasGraph (fun _ => some ⟨{w:=1},1⟩) 3 0 2 = some ⟨{w:=1},0⟩ ∧
    sample nearAliasGraph (fun _ => some ⟨{w:=1},1⟩) 3 0 3 = some ⟨{w:=1},1⟩ ∧
    sample nearAliasGraph (fun _ => some ⟨{w:=1},1⟩) 3 2 3 = some ⟨{w:=1},1⟩ := by decide

/-- The initialized graph is structurally rooted on every public lane. -/
theorem near_alias_paths (r : ℕ) (hr : r < 3) :
    RootPath nearAliasGraph (outputNode nearAliasGraph ⟨r,by simpa [near_alias_interface] using hr⟩) 4 := by
  have input : RootPath nearAliasGraph .input 0 := .input rfl
  have root : RootPath nearAliasGraph (.reg "1" "1") 1 := .reg rfl rfl rfl input
  have left : RootPath nearAliasGraph (.reg "2" "1") 2 := .reg rfl rfl rfl root
  have right : RootPath nearAliasGraph (.reg "2" "2") 2 := .reg rfl rfl rfl root
  have cases : r=0 ∨ r=1 ∨ r=2 := by omega
  rcases cases with rfl | rfl | rfl
  · exact .output rfl rfl rfl (.reg rfl rfl rfl left)
  · exact .output rfl rfl rfl (.reg rfl rfl rfl left)
  · exact .output rfl rfl rfl (.reg rfl rfl rfl right)

theorem near_alias_origins (r : ℕ) (hr : r < (outputPorts nearAliasGraph).size) :
    origin nearAliasGraph (outputNode nearAliasGraph ⟨r,hr⟩) = some 3 := by
  apply (origin_some_iff _ _ _).mpr
  have hr' : r < 3 := by simpa [near_alias_interface] using hr
  refine ⟨4,near_alias_paths r hr',?_⟩
  have cases : r=0 ∨ r=1 ∨ r=2 := by omega
  rcases cases with rfl | rfl | rfl <;> rfl

/-- Parameterized productive operation for the alias class, all clocks and
all lanes, with exact value and metadata and no assumed child correctness. -/
theorem near_alias_delivery (x : ℕ → Option TV) (T r k : ℕ)
    (hr : r < 3) (ht : k+3 ≤ T)
    (service : ∀ j, k ≤ j → j ≤ k+3 → (x j).isSome = true) :
    sample nearAliasGraph x T r (k+3) = x k := by
  have hr' : r < (outputPorts nearAliasGraph).size := by simpa [near_alias_interface] using hr
  exact delivery nearAliasGraph near_alias_wellFormed x T r k 3 hr' ht
    (near_alias_origins r hr') service

/-- Repeated creation names really reuse one block; they do not silently create
two identities or reset the previous block's list position. -/
theorem reuse_witness :
    (upsert (upsert empty (.reg "1" "1") (.delay 1 false)) (.reg "1" "1") (.delay 1 true)).blocks =
      [(.reg "1" "1",.delay 1 true)] := by rfl

def noColumnsPlan : Plan where
  columns := []
  groups := 0
  destination := fun _ _ _ => ""
  finalColumn := "1"
  terminals := []

/-- Zero resolved loop sizes fail at the fixed root request, before branch,
terminal or cleanup operations can run; the new input remains in the graph. -/
theorem empty_loops_failure :
    construct empty noColumnsPlan = .constructionFailed
      ⟨.root,0,.missingDestination (.reg "1" "1"),upsert empty .input (.inport 1)⟩ := by rfl

/-- Cache has priority even over simultaneous invalid parameters and an invalid
plan; early validation itself precedes destructive line removal. -/
theorem priority_witness (old : Netlist Node) :
    initializeResolved true ⟨-1,-1⟩ old noColumnsPlan = .cached old ∧
    initializeResolved false ⟨-1,-1⟩ old noColumnsPlan = .earlyRejected .fanoutBelowOne old ∧
    initializeResolved false ⟨1,1⟩ old noColumnsPlan = .earlyRejected .branchingBelowTwo old ∧
    initializeResolved false ⟨1,2⟩ old noColumnsPlan = .earlyRejected .branchingExceedsFanout old := by
  constructor
  · exact cached_before_validation _ _ _
  · constructor
    · rfl
    · constructor <;> rfl

/-- A compact observable failure record; full partial graphs remain available
through Outcome.graph and the general first-failure theorem. -/
def failureView : Outcome → Option (SourcePhase × ℕ × OperationError × ℕ × ℕ)
  | .constructionFailed f =>
      some (f.phase,f.requestIndex,f.error,f.graph.blocks.length,f.graph.wires.length)
  | _ => none

def fractionalMissingPlan : Plan where
  columns := [⟨"1",["1"]⟩,⟨"2",["1","2"]⟩,⟨"3",["1","2","3","4","5","6"]⟩]
  groups := 2
  destination := fun _ row group =>
    if row=1 then toString group else if group=1 then "3.5" else "4.5"
  finalColumn := "3"
  terminals := [⟨"1",true,1⟩,⟨"2",true,2⟩,⟨"3",true,3⟩,
    ⟨"4",false,4⟩,⟨"5",false,5⟩,⟨"6",false,6⟩]

/-- The exact 2.5-branching name case stops at the fifth branch request after
five wires have been installed. A later cleanup or rollback is not invented. -/
theorem fractional_missing_witness :
    failureView (initializeResolved false ⟨3,5/2⟩ empty fractionalMissingPlan) =
      some (.branch,4,.missingDestination (.reg "3" "3.5"),16,5) := by
  have hi : initializeResolved false ⟨3,5/2⟩ empty fractionalMissingPlan =
      construct empty fractionalMissingPlan := by norm_num [initializeResolved]
  rw [hi]
  decide

def duplicateDestinationPlan : Plan :=
  { nearAliasPlan with destination := fun _ _ _ => "1" }

/-- Aliases can also cause a duplicate-driver failure. Reuse of a block name
does not grant permission to wire its input twice. -/
theorem duplicate_destination_witness :
    failureView (construct empty duplicateDestinationPlan) =
      some (.branch,1,.occupiedDestination (.reg "2" "1"),12,2) := by decide

def emptyInterfacePlan : Plan where
  columns := [⟨"1",["1"]⟩]
  groups := 0
  destination := fun _ _ _ => "1"
  finalColumn := "1"
  terminals := []

def rootOnlyGraph : Netlist Node where
  blocks := [(.input,.inport 1),(.reg "1" "1",.delay 1 true)]
  wires := [⟨.input,1,.reg "1" "1",1⟩]
  name := nodeName

/-- The total resolved-plan domain includes successful empty public interfaces;
these are distinct from failed empty creation loops. This stress plan is not
claimed to be the raw numeric frontend result of a legal positive bfac. -/
theorem empty_interface_construction :
    construct empty emptyInterfacePlan = .constructed rootOnlyGraph ∧
      ∀ x T, execute rootOnlyGraph x T = #[] := by
  constructor
  · rfl
  · intros; rfl

def pruningPlan : Plan where
  columns := [⟨"1",["1","2"]⟩]
  groups := 0
  destination := fun _ _ _ => "1"
  finalColumn := "1"
  terminals := [⟨"1",true,1⟩,⟨"2",true,2⟩]

def prunedGraph : Netlist Node where
  blocks := [(.input,.inport 1),(.reg "1" "1",.delay 1 true),(.output "1",.outport 1)]
  wires := [⟨.input,1,.reg "1" "1",1⟩,⟨.reg "1" "1",1,.output "1",1⟩]
  name := nodeName

/-- Cleanup removes an undriven register and then its now-undriven output in
the default source order. The surviving public interface is derived afterward. -/
theorem pruning_construction : construct empty pruningPlan = .constructed prunedGraph := by rfl

def reorderedPruningPlan : Plan :=
  { pruningPlan with cleanupOrder := some [.input,.reg "1" "1",.output "1",.output "2",.reg "1" "2"] }

def reorderedPrunedGraph : Netlist Node where
  blocks := [(.input,.inport 1),(.reg "1" "1",.delay 1 true),
    (.output "1",.outport 1),(.output "2",.outport 2)]
  wires := [⟨.input,1,.reg "1" "1",1⟩,⟨.reg "1" "1",1,.output "1",1⟩]
  name := nodeName

/-- Single-pass cleanup is order-sensitive. Checking an output before removing
its undriven source leaves that output present but disconnected afterward. -/
theorem cleanup_order_witness :
    construct empty reorderedPruningPlan = .constructed reorderedPrunedGraph ∧
      (outputPorts prunedGraph).size = 1 ∧ (outputPorts reorderedPrunedGraph).size = 2 ∧
      sample reorderedPrunedGraph (fun _ => some ⟨{w:=1},1⟩) 1 0 1 = some ⟨{w:=1},1⟩ ∧
      sample reorderedPrunedGraph (fun _ => some ⟨{w:=1},1⟩) 1 1 1 = none := by
  constructor
  · rfl
  · decide

theorem invalid_cleanup_witness :
    failureView (construct empty { emptyInterfacePlan with cleanupOrder := some [] }) =
      some (.cleanup,0,.invalidCleanupOrder,2,1) := by decide

/-- Old canonical blocks survive delete_lines and may satisfy a later name
request even when the new creation loops do not create that block. -/
def retainedRootGraph : Netlist Node where
  blocks := [(.reg "1" "1",.delay 1 false),(.input,.inport 1)]
  wires := [⟨.input,1,.reg "1" "1",1⟩]
  name := nodeName

theorem old_block_reuse_witness :
    construct (upsert empty (.reg "1" "1") (.delay 1 false)) noColumnsPlan =
      .constructed retainedRootGraph := by rfl

/-- A resolved alias stress plan with a successful disconnected self-cycle.
It tests the generic model; no MATLAB numerical-expression witness is claimed. -/
def cyclePlan : Plan where
  columns := [⟨"1",["1"]⟩,⟨"2",["2"]⟩,⟨"2",["1","2"]⟩]
  groups := 1
  destination := fun c _ _ => if c=1 then "1" else "2"
  finalColumn := "2"
  terminals := [⟨"2",true,1⟩]

def cycleGraph : Netlist Node where
  blocks := [(.input,.inport 1),(.reg "1" "1",.delay 1 true),
    (.reg "2" "2",.delay 1 true),(.reg "2" "1",.delay 1 true),(.output "2",.outport 1)]
  wires := [⟨.input,1,.reg "1" "1",1⟩,⟨.reg "1" "1",1,.reg "2" "1",1⟩,
    ⟨.reg "2" "2",1,.reg "2" "2",1⟩,⟨.reg "2" "2",1,.output "2",1⟩]
  name := nodeName

theorem cycle_construction : construct empty cyclePlan = .constructed cycleGraph := by rfl

theorem cycle_not_rooted : ¬ ∃ k, RootPath cycleGraph (.reg "2" "2") k := by
  rintro ⟨k,h⟩
  cases h with
  | reg hp hd hs path =>
      have he : _ = (Node.reg "2" "2",(1:ℕ)) := Option.some.inj hd.symm
      cases (Prod.mk.inj he).1
      have hsame := rootPath_unique path (RootPath.reg hp hd hs path)
      omega

theorem cycle_output_not_rooted : ¬ ∃ k, RootPath cycleGraph (.output "2") k := by
  rintro ⟨k,h⟩
  cases h with
  | output hp hd hs path =>
      have he : _ = (Node.reg "2" "2",(1:ℕ)) := Option.some.inj hd.symm
      cases (Prod.mk.inj he).1
      exact cycle_not_rooted ⟨_,path⟩

/-- This obstruction holds at every clock and every fuel. It describes the
repository's guarded recursive primitive, not a physical feedback register. -/
theorem cycle_never_produces (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) :
    cycleGraph.eval inp fuel t (.output "2") 1 = none := by
  have wf : WellFormed cycleGraph := by
    have h := construct_wellFormed empty cyclePlan empty_wellFormed
    simpa only [cycle_construction,Outcome.graph] using h
  exact eval_none_of_no_path cycleGraph wf inp (.output "2") cycle_output_not_rooted fuel t

end Casper.Blocks.DelayTree.Resolved
