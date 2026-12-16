import CasperLean.Blocks.DecFirAsyncComposition
import CasperLean.Blocks.DecFirAsyncHistory

/-!
# Whole-parent arithmetic provenance and productive delivery

The term below distinguishes outer-tree startup, column-tree startup, tap
startup, and every (column, lane, clock) arithmetic contribution. Its value
interpreter contains no arithmetic execution function: leaf data is obtained
from the independent service-history transport specification, and internal
nodes apply the resolved arithmetic policies directly. The parent interpreter
is connected to this term by the accepted tree and column origin theorems.

Continuous service removes every arithmetic startup term after a finite
latency. A further explicit transport fill bound gives original public input
clocks for every contribution. The order includes the reverse lane on the reflected path.
-/

namespace CasperLean.DecFirAsync

open CasperLean.FirTapAsync CasperLean.FirColAsync

structure Contribution where
  column : Nat
  lane : Nat
  clock : Nat
  deriving DecidableEq, Repr

inductive ParentTerm where
  | input (event : Contribution)
  | tapInitial (column lane slot : Nat)
  | columnInitial (column : Nat) (site : TreeSite) (slot : Nat)
  | outerInitial (site : TreeSite) (slot : Nat)
  | columnAdd (column : Nat) (site : TreeSite) (left right : ParentTerm)
  | outerAdd (site : TreeSite) (left right : ParentTerm)
  deriving DecidableEq, Repr

def expandColumnTerm (j : Nat) : ColumnTerm → ParentTerm
  | .input i t => .input ⟨j, i, t⟩
  | .tapInitial i k => .tapInitial j i k
  | .treeInitial site k => .columnInitial j site k
  | .combine site left right =>
      .columnAdd j site (expandColumnTerm j left) (expandColumnTerm j right)

def expandOuterTerm (c : Config) (dv : Nat → Bool) : SourceTerm → ParentTerm
  | .input j t => expandColumnTerm j (columnOrigins (columnConfig c j) dv t)
  | .initial site k => .outerInitial site k
  | .combine site left right =>
      .outerAdd site (expandOuterTerm c dv left) (expandOuterTerm c dv right)

def parentOrigins (c : Config) (dv : Nat → Bool) (t : Nat) : ParentTerm :=
  expandOuterTerm c dv
    (treeOrigins c.addLatency (activeEnable c dv) (makeTree c.columnCount) t)

def interpretParentTerm (c : Config) (initial : FamilyInitial) (dv : Nat → Bool)
    (input : Nat → Input) : ParentTerm → Pair
  | .input e => columnEventProduct (columnConfig c e.column)
      (columnSignalSpec c initial dv input e.column e.clock) e.lane
  | .tapInitial j i k =>
      combinedInitial (columnTapConfig (columnConfig c j) i)
        ((columnInitial c initial j).taps i) k
  | .columnInitial j site k => initial.columnTrees j site k
  | .outerInitial site k => initial.outerTree site k
  | .columnAdd j site left right =>
      sumPair (columnConfig c j) site
        (interpretParentTerm c initial dv input left)
        (interpretParentTerm c initial dv input right)
  | .outerAdd site left right =>
      sumPair (outerTreeConfig c) site
        (interpretParentTerm c initial dv input left)
        (interpretParentTerm c initial dv input right)

theorem expanded_column_value (c : Config) (initial : FamilyInitial)
    (dv : Nat → Bool) (input : Nat → Input) (j : Nat) (term : ColumnTerm) :
    interpretParentTerm c initial dv input (expandColumnTerm j term) =
      interpretColumnTerm (columnConfig c j) (columnInitial c initial j)
        (columnSignalSpec c initial dv input j) term := by
  induction term with
  | input i t => rfl
  | tapInitial i k => rfl
  | treeInitial site k => rfl
  | combine site left right ihl ihr =>
      simp only [expandColumnTerm, interpretParentTerm, interpretColumnTerm, ihl, ihr]

theorem parent_column_source_identity (c : Config) (initial : FamilyInitial)
    (dv : Nat → Bool) (input : Nat → Input) (j t : Nat) :
    (executeColumns c initial dv input j t).sum =
      interpretParentTerm c initial dv input
        (expandColumnTerm j (columnOrigins (columnConfig c j) dv t)) := by
  simp only [expanded_column_value, executeColumns, column_source_identity,
    column_signal_contract]

theorem expanded_outer_value (c : Config) (initial : FamilyInitial)
    (dv : Nat → Bool) (input : Nat → Input) (term : SourceTerm) :
    interpretTerm initial.outerTree (sumPair (outerTreeConfig c))
      (fun j t => (executeColumns c initial dv input j t).sum) term =
      interpretParentTerm c initial dv input (expandOuterTerm c dv term) := by
  induction term with
  | input j t => exact parent_column_source_identity c initial dv input j t
  | initial site k => rfl
  | combine site left right ihl ihr =>
      simp only [interpretTerm, expandOuterTerm, interpretParentTerm, ihl, ihr]

/-- Every arithmetic value, including stalls and startup,
has an exact expression whose leaves identify column, lane, and input clock.
There is no assumed child correctness or assumed output agreement. -/
theorem whole_parent_source_identity (c : Config) (initial : FamilyInitial)
    (dv : Nat → Bool) (input : Nat → Input) (t : Nat) :
    executeSum c initial dv input t =
      interpretParentTerm c initial dv input (parentOrigins c dv t) := by
  rw [executeSum, treeOrigins_value]
  exact expanded_outer_value c initial dv input _

def ParentTerm.events : ParentTerm → List Contribution
  | .input e => [e]
  | .tapInitial _ _ _ => []
  | .columnInitial _ _ _ => []
  | .outerInitial _ _ => []
  | .columnAdd _ _ left right => left.events ++ right.events
  | .outerAdd _ left right => left.events ++ right.events

def columnTermEvents : ColumnTerm → List (Nat × Nat)
  | .input i t => [(i, t)]
  | .tapInitial _ _ => []
  | .treeInitial _ _ => []
  | .combine _ left right => columnTermEvents left ++ columnTermEvents right

def outerTermEvents : SourceTerm → List (Nat × Nat)
  | .input j t => [(j, t)]
  | .initial _ _ => []
  | .combine _ left right => outerTermEvents left ++ outerTermEvents right

theorem column_event_lane_projection (term : ColumnTerm) :
    (columnTermEvents term).map Prod.fst = term.lanes := by
  induction term with
  | input i t => rfl
  | tapInitial i k => rfl
  | treeInitial site k => rfl
  | combine site left right ihl ihr =>
      simp only [columnTermEvents, ColumnTerm.lanes, List.map_append, ihl, ihr]

theorem outer_event_column_projection (term : SourceTerm) :
    (outerTermEvents term).map Prod.fst = term.lanes := by
  induction term with
  | input j t => rfl
  | initial site k => rfl
  | combine site left right ihl ihr =>
      simp only [outerTermEvents, SourceTerm.lanes, List.map_append, ihl, ihr]

theorem expanded_column_events (j : Nat) (term : ColumnTerm) :
    (expandColumnTerm j term).events =
      (columnTermEvents term).map (fun e => Contribution.mk j e.1 e.2) := by
  induction term with
  | input i t => rfl
  | tapInitial i k => rfl
  | treeInitial site k => rfl
  | combine site left right ihl ihr =>
      simp only [expandColumnTerm, ParentTerm.events, columnTermEvents,
        List.map_append, ihl, ihr]

/-- Exact concatenation order of the arithmetic support. Startup contributes
its explicit initial term instead of inventing an admitted event. -/
theorem expanded_parent_events (c : Config) (dv : Nat → Bool) (term : SourceTerm) :
    (expandOuterTerm c dv term).events =
      (outerTermEvents term).flatMap (fun e =>
        (columnTermEvents (columnOrigins (columnConfig c e.1) dv e.2)).map
          (fun x => Contribution.mk e.1 x.1 x.2)) := by
  induction term with
  | input j t =>
      simp only [expandOuterTerm, outerTermEvents, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, expanded_column_events]
  | initial site k => rfl
  | combine site left right ihl ihr =>
      simp only [expandOuterTerm, ParentTerm.events, outerTermEvents,
        List.flatMap_append, ihl, ihr]

/-- The outer column sequence and every inner lane sequence are ordered
sublists. Together with `expanded_parent_events`, this describes the exact
ordered support for arbitrary stalls, without inferring identity from values. -/
theorem whole_parent_origin_order (c : Config) (hc : 0 < c.columnCount)
    (hn : ∀ j, j < c.columnCount → 0 < (columnConfig c j).size)
    (dv : Nat → Bool) (t : Nat) :
    ((outerTermEvents
      (treeOrigins c.addLatency (activeEnable c dv) (makeTree c.columnCount) t)).map
        Prod.fst).Sublist (List.range c.columnCount) ∧
    ∀ j, j < c.columnCount → ∀ u,
      ((columnTermEvents (columnOrigins (columnConfig c j) dv u)).map
        Prod.fst).Sublist (List.range (columnConfig c j).size) := by
  constructor
  · rw [outer_event_column_projection]
    exact generatedTree_origin_order c.columnCount c.addLatency hc (activeEnable c dv) t
  · intro j hj u
    rw [column_event_lane_projection]
    exact column_origin_order (columnConfig c j) (hn j hj) dv u

structure ContributionOrigins where
  event : Contribution
  forward : Option Nat
  backward : Option (Option Nat)
  deriving DecidableEq, Repr

/-- Outer `none` means an unfolded tap has no backward contribution; inner
`none` identifies transport startup in an applicable folded backward path. -/
def contributionOrigins (c : Config) (dv : Nat → Bool) (e : Contribution) :
    ContributionOrigins :=
  ⟨e, pipeOrigin e.column (activeEnable c dv) e.clock,
    if c.folded then some (pipeOrigin (backwardStage c e.column)
      (activeEnable c dv) e.clock) else none⟩

theorem contribution_origin_contract (c : Config) (initial : FamilyInitial)
    (dv : Nat → Bool) (input : Nat → Input) (e : Contribution) :
    (contributionOrigins c dv e).forward =
      (wirePort c initial.transport dv input e.column e.clock).origin ∧
    (contributionOrigins c dv e).backward =
      if c.folded then some
        (wirePort c initial.transport dv input (backwardStage c e.column) e.clock).origin
      else none := by
  constructor
  · exact (wire_origin_contract c initial.transport dv input e.column e.clock).symm
  · simp only [contributionOrigins, wire_origin_contract]

/-- The scalar numerical leaf refers to the identified original public lanes,
including the source's backward lane reversal. Startup remains in the general
term contract; this lemma only unfolds leaves with actual source identities. -/
theorem scalar_contribution_original_values (c : Config) (initial : FamilyInitial)
    (dv : Nat → Bool) (input : Nat → Input) (j i t front back : Nat)
    (hb : c.busInput = false)
    (hf : pipeOrigin j (activeEnable c dv) t = some front)
    (hr : pipeOrigin (backwardStage c j) (activeEnable c dv) t = some back) :
    interpretParentTerm c initial dv input (.input ⟨j, i, t⟩) =
      mulPair (columnTapConfig (columnConfig c j) i)
        (foldedInput (columnTapConfig (columnConfig c j) i)
          ⟨((input front).lanes i).real, ((input front).lanes i).imag,
            ((input back).lanes (reverseLane (columnConfig c j).size i)).real,
            ((input back).lanes (reverseLane (columnConfig c j).size i)).imag⟩) := by
  have hfront := scalar_wire_value_of_origin c initial.transport dv input j t front hb
    (by rw [wire_origin_contract]; exact hf)
  have hback := scalar_wire_value_of_origin c initial.transport dv input
    (backwardStage c j) t back hb (by rw [wire_origin_contract]; exact hr)
  have hsig := column_signal_contract c initial dv input
  have hbus : (columnConfig c j).busInput = false := hb
  simp only [interpretParentTerm]
  rw [← hsig]
  simp only [columnEventProduct, tapInput, inputPair, hbus, Bool.false_eq_true,
    ↓reduceIte, columnSignals, toColumnInput, hfront, hback]

def parentColumnLatency (c : Config) : Nat :=
  (if c.folded then c.addLatency else 0) + c.multLatency +
    (makeTree c.nInputs).height * c.addLatency

def parentArithmeticLatency (c : Config) : Nat :=
  parentColumnLatency c + outerTreeLatency c

theorem parent_column_latency (c : Config) (j : Nat)
    (hs : (columnConfig c j).size = c.nInputs) :
    columnSumLatency (columnConfig c j) = parentColumnLatency c := by
  unfold columnSumLatency columnArithmeticLatency
  rw [hs]
  rfl

def continuousParentTerm (c : Config) (n : Nat) : ParentTerm :=
  foldTree ParentTerm.outerAdd (fun j => expandColumnTerm j
    (foldTree ColumnTerm.combine (fun i => ColumnTerm.input i n)
      (makeTree (columnConfig c j).size))) (makeTree c.columnCount)

theorem provenance_fold_congr {α : Type} (op : TreeSite → α → α → α)
    (f g : Nat → α) (tree : ReductionTree)
    (h : ∀ i, i ∈ tree.leaves → f i = g i) :
    foldTree op f tree = foldTree op g tree := by
  induction tree with
  | leaf i => exact h i (by simp [ReductionTree.leaves])
  | delay site child ih => exact ih h
  | add site left right ihl ihr =>
      simp only [foldTree]
      rw [ihl (fun i hi => h i (List.mem_append.mpr (Or.inl hi))),
        ihr (fun i hi => h i (List.mem_append.mpr (Or.inr hi)))]

theorem expanded_outer_fold (c : Config) (dv : Nat → Bool)
    (leaf : Nat → SourceTerm) (tree : ReductionTree) :
    expandOuterTerm c dv (foldTree SourceTerm.combine leaf tree) =
      foldTree ParentTerm.outerAdd (fun j => expandOuterTerm c dv (leaf j)) tree := by
  induction tree with
  | leaf i => rfl
  | delay site child ih => exact ih
  | add site left right ihl ihr =>
      simp only [foldTree, expandOuterTerm, ihl, ihr]

/-- Every column and every arithmetic lane is delivered after the explicit
column-plus-outer-tree fill time, for arbitrary initial registers. -/
theorem whole_parent_continuous_origins (c : Config) (hn : 0 < c.nInputs)
    (hc : 0 < c.columnCount)
    (hs : ∀ j, j < c.columnCount → (columnConfig c j).size = c.nInputs)
    (n : Nat) :
    parentOrigins c (fun _ => true) (n + parentArithmeticLatency c) =
      continuousParentTerm c n := by
  have ht := generatedTree_all_true c.columnCount c.addLatency hc
    SourceTerm.initial SourceTerm.combine SourceTerm.input (n + parentColumnLatency c)
  unfold parentOrigins
  rw [activeEnable_continuous]
  simp only [parentArithmeticLatency, outerTreeLatency, ← Nat.add_assoc]
  rw [treeOrigins, ht, expanded_outer_fold]
  apply provenance_fold_congr
  intro j hj
  have hj' : j < c.columnCount := by
    rw [makeTree_leaves c.columnCount hc] at hj
    exact List.mem_range.mp hj
  have hp : 0 < (columnConfig c j).size := by rw [hs j hj']; exact hn
  change expandColumnTerm j
    (columnOrigins (columnConfig c j) (fun _ => true) (n + parentColumnLatency c)) = _
  rw [← parent_column_latency c j (hs j hj'), column_origin_always_delivery _ hp n]

theorem whole_parent_continuous_value (c : Config) (hn : 0 < c.nInputs)
    (hc : 0 < c.columnCount)
    (hs : ∀ j, j < c.columnCount → (columnConfig c j).size = c.nInputs)
    (initial : FamilyInitial) (input : Nat → Input) (n : Nat) :
    executeSum c initial (fun _ => true) input (n + parentArithmeticLatency c) =
      interpretParentTerm c initial (fun _ => true) input (continuousParentTerm c n) := by
  rw [whole_parent_source_identity, whole_parent_continuous_origins c hn hc hs n]

theorem parent_fold_events (leaf : Nat → ParentTerm) (tree : ReductionTree) :
    (foldTree ParentTerm.outerAdd leaf tree).events =
      tree.leaves.flatMap (fun j => (leaf j).events) := by
  induction tree with
  | leaf i => simp [foldTree, ReductionTree.leaves]
  | delay site child ih => exact ih
  | add site left right ihl ihr =>
      simp only [foldTree, ParentTerm.events, ReductionTree.leaves,
        List.flatMap_append, ihl, ihr]

theorem expanded_column_fold_events (j n : Nat) (tree : ReductionTree) :
    (expandColumnTerm j
      (foldTree ColumnTerm.combine (fun i => ColumnTerm.input i n) tree)).events =
      tree.leaves.map (fun i => Contribution.mk j i n) := by
  induction tree with
  | leaf i => rfl
  | delay site child ih => exact ih
  | add site left right ihl ihr =>
      simp only [foldTree, expandColumnTerm, ParentTerm.events, ReductionTree.leaves,
        List.map_append, ihl, ihr]

theorem provenance_flatMap_congr {α β : Type} (xs : List α) (f g : α → List β)
    (h : ∀ a, a ∈ xs → f a = g a) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      simp only [List.flatMap_cons]
      rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

/-- Exact complete ordered support: every represented column/lane occurs
once, with the common arithmetic read clock, after continuous-service fill.
Transport source timestamps are separately resolved by `contributionOrigins`.
-/
theorem whole_parent_complete_event_delivery (c : Config) (hn : 0 < c.nInputs)
    (hc : 0 < c.columnCount)
    (hs : ∀ j, j < c.columnCount → (columnConfig c j).size = c.nInputs)
    (n : Nat) :
    (parentOrigins c (fun _ => true) (n + parentArithmeticLatency c)).events =
      (List.range c.columnCount).flatMap (fun j =>
        (List.range c.nInputs).map (fun i => Contribution.mk j i n)) := by
  rw [whole_parent_continuous_origins c hn hc hs n]
  simp only [continuousParentTerm, parent_fold_events, makeTree_leaves c.columnCount hc]
  apply provenance_flatMap_congr
  intro j hj
  have hj' := List.mem_range.mp hj
  rw [expanded_column_fold_events, hs j hj', makeTree_leaves c.nInputs hn]

theorem parent_pipe_origin_continuous_at (stage t : Nat) (h : stage ≤ t) :
    pipeOrigin stage (fun _ => true) t = some (t - stage) := by
  have ht : t = (t - stage) + stage := by omega
  calc
    pipeOrigin stage (fun _ => true) t =
        pipeOrigin stage (fun _ => true) ((t - stage) + stage) := congrArg _ ht
    _ = some (t - stage) := pipeOrigin_always_exact stage (t - stage)

/-- A finite, input-side transport fill bound removes every source-ancestry
startup marker for all contributions, including reflected folded paths. -/
theorem continuous_contribution_public_origins (c : Config) (j i n : Nat)
    (hj : j < c.columnCount) :
    contributionOrigins c (fun _ => true) ⟨j, i, n + 2 * c.columnCount⟩ =
      ⟨⟨j, i, n + 2 * c.columnCount⟩,
        some (n + 2 * c.columnCount - j),
        if c.folded then
          some (some (n + 2 * c.columnCount - backwardStage c j)) else none⟩ := by
  have hf : j ≤ n + 2 * c.columnCount := by omega
  have hb : backwardStage c j ≤ n + 2 * c.columnCount := by
    unfold backwardStage
    omega
  simp only [contributionOrigins, activeEnable_continuous,
    parent_pipe_origin_continuous_at j _ hf,
    parent_pipe_origin_continuous_at (backwardStage c j) _ hb]

/-- The actual output converter acts on the independently interpreted full
parent expression. The theorem includes all histories and every initial state.
-/
theorem parent_output_numerical_identity (c : Config) (p : OutputPolicies)
    (initial : FamilyInitial) (input : Nat → Input) (n : Nat) :
    let dv := fun t => (input t).dv
    let value := interpretParentTerm c initial dv input (parentOrigins c dv n)
    (executeNamed c p initial input (n + c.convLatency)).data.real =
      ⟨specConvertedOutputCode (outputConfig c) p.realShiftPrecision value.real,
        c.outputFormat.point⟩ ∧
    (executeNamed c p initial input (n + c.convLatency)).data.imag =
      ⟨specConvertedOutputCode (outputConfig c) p.imagShiftPrecision value.imag,
        c.outputFormat.point⟩ := by
  have h := output_data_delivery (outputConfig c) p initial.output
    (executeSum c initial (fun t => (input t).dv) input) n
  rw [whole_parent_source_identity] at h
  exact h

theorem parent_output_flag_identity (c : Config) (p : OutputPolicies)
    (initial : FamilyInitial) (input : Nat → Input) (n : Nat) :
    let dv := fun t => (input t).dv
    let value := interpretParentTerm c initial dv input (parentOrigins c dv n)
    (executeNamed c p initial input (n + c.convLatency)).data.overflow =
      (outputDetector (outputConfig c) (shiftOutputSample p.realShiftPrecision c.lshift value.real) ||
       outputDetector (outputConfig c) (shiftOutputSample p.imagShiftPrecision c.lshift value.imag)) := by
  have h := output_flag_delivery (outputConfig c) p initial.output
    (executeSum c initial (fun t => (input t).dv) input) n
  rw [whole_parent_source_identity] at h
  exact h

/-- General productive output delivery, not a singleton witness. The only
service premise is the input-side fact that every public dv is asserted.
Shape premises follow from either resolved configuration adapter. -/
theorem whole_parent_output_delivery (c : Config) (hn : 0 < c.nInputs)
    (hc : 0 < c.columnCount)
    (hs : ∀ j, j < c.columnCount → (columnConfig c j).size = c.nInputs)
    (p : OutputPolicies) (initial : FamilyInitial) (input : Nat → Input)
    (hservice : ∀ t, (input t).dv = true) (n : Nat) :
    let value := interpretParentTerm c initial (fun _ => true) input (continuousParentTerm c n)
    (executeNamed c p initial input
      (n + parentArithmeticLatency c + c.convLatency)).data.real =
      ⟨specConvertedOutputCode (outputConfig c) p.realShiftPrecision value.real,
        c.outputFormat.point⟩ ∧
    (executeNamed c p initial input
      (n + parentArithmeticLatency c + c.convLatency)).data.imag =
      ⟨specConvertedOutputCode (outputConfig c) p.imagShiftPrecision value.imag,
        c.outputFormat.point⟩ := by
  have he : (fun t => (input t).dv) = (fun _ => true) := funext hservice
  have h := parent_output_numerical_identity c p initial input (n + parentArithmeticLatency c)
  dsimp only at h
  rw [he, whole_parent_continuous_origins c hn hc hs n] at h
  exact h

theorem resolved_parent_complete_event_delivery (maskType : String) (params : Params)
    (resolution : Resolution) (columns : Nat → ColumnPolicies)
    (outer : TreeSite → SumPolicies) (c : Config)
    (h : resolvePolicies maskType params resolution columns outer = .ok (.active c))
    (n : Nat) :
    (parentOrigins c (fun _ => true) (n + parentArithmeticLatency c)).events =
      (List.range c.columnCount).flatMap (fun j =>
        (List.range c.nInputs).map (fun i => Contribution.mk j i n)) := by
  rcases independently_resolved_policy_shape maskType params resolution columns outer c h with
    ⟨hn, hc, hs⟩
  exact whole_parent_complete_event_delivery c hn hc hs n

theorem tap_depth (c : Config) :
    syncInputLatency c = parentColumnLatency c := by
  unfold syncInputLatency parentColumnLatency
  omega

theorem arithmetic_depth (c : Config) :
    arithmeticLatency c = c.multLatency +
      (ceilLog2 c.nInputs + (if c.folded then 1 else 0)) * c.addLatency +
      ceilLog2 c.columnCount * c.addLatency := by
  rw [arithmeticLatency, syncInputLatency_ceilLog2, outerTreeLatency_ceilLog2, Nat.add_mul]
  cases c.folded <;> simp [Nat.add_assoc]

/-- A common service origin removes all arithmetic startup leaves, including
    every odd carry on both reduction levels. -/
theorem parent_service_origins (c : Config) (hn : 0 < c.nInputs)
    (hc : 0 < c.columnCount)
    (hs : ∀ j, j < c.columnCount → (columnConfig c j).size = c.nInputs)
    (dv : Nat → Bool) (t n : Nat)
    (h : pipeOrigin (arithmeticLatency c) (activeEnable c dv) t = some n) :
    parentOrigins c dv t = continuousParentTerm c n := by
  obtain ⟨u, hout, hin⟩ := origin_split (syncInputLatency c) (outerTreeLatency c) _ _ _ h
  have ht := tree_uniform_service c.addLatency 0 SourceTerm.initial SourceTerm.combine
    (activeEnable c dv) SourceTerm.input SourceTerm.input (by
      intro j s m hm
      rw [pipeOrigin_zero, Option.some.injEq] at hm
      rw [hm]) (makeTree_uniform c.columnCount hc) t u (by simpa [outerTreeLatency] using hout)
  rw [parentOrigins, treeOrigins, ht, expanded_outer_fold, continuousParentTerm]
  apply provenance_fold_congr
  intro j hj
  rw [makeTree_leaves _ hc, List.mem_range] at hj
  have hp : 0 < (columnConfig c j).size := by rw [hs j hj]; exact hn
  have hv := complete_service_delivery (columnConfig c j) hp columnZeroInitial dv
    (fun _ => nonzeroScalarInput) u n (by
      rw [parent_column_latency _ _ (hs _ hj), ← tap_depth]
      exact hin)
  exact congrArg (expandColumnTerm j) hv.2

theorem ready_zero_depth (c : Config) (i : FamilyInitial) (dv : Nat → Bool)
    (h : arithmeticLatency c = 0) : convertValid c i dv = dv := by
  funext t
  simp [convertValid, h]

theorem ready_after_edge (c : Config) (i : FamilyInitial) (dv : Nat → Bool)
    (d t : Nat) (h : arithmeticLatency c = d+1) :
    convertValid c i dv (t+1) = (pipeOut (d+1) i.filled dv dv (t+1) && dv t) := by
  simp only [convertValid, h, Nat.succ_ne_zero, ↓reduceIte, output_pipe_delivery]

theorem fill_criterion (c : Config) (i : FamilyInitial) (dv : Nat → Bool)
    (d t : Nat) (h : arithmeticLatency c = d+1) (hi : ∀ k, i.filled k = false) :
    convertValid c i dv (t+1) = true ↔ d < serviceCount dv (t+1) ∧ dv t = true := by
  rw [ready_after_edge c i dv d t h]
  cases ho : pipeOrigin (d+1) dv (t+1) with
  | none =>
    have hl := (pipeOrigin_startup_iff d dv (t+1)).mp ho
    rw [pipeOut_startup _ _ _ _ _ hl, hi]
    simp [Nat.not_lt.mpr hl]
  | some n =>
    obtain ⟨hen, _, hs⟩ := pipeOrigin_identity _ _ _ _ ho
    rw [pipeOut_origin _ _ _ _ _ n ho, hen]
    simp [show d < serviceCount dv (t+1) by omega]

theorem gap_suppresses_repeats (c : Config) (p : OutputPolicies) (i : FamilyInitial)
    (x : Nat → Input) (t d : Nat) (ha : c.asyncOps = true)
    (hd : arithmeticLatency c = d+1) (gap : (x t).dv = false) :
    let y := executeNamed c p i x (t + 1 + c.convLatency)
    y.valid = some false ∧ y.sync = false := by
  have h := ready_after_edge c i (fun u => (x u).dv) d t hd
  simp only [executeNamed, executeSync, output_pipe_delivery, marker, ha, ↓reduceIte, h, gap]
  simp

/-- The edge condition is on the immediately preceding clock, so the last
    accepted sample before a gap still releases its data and marker. -/
theorem enabled_release (c : Config) (p : OutputPolicies) (i : FamilyInitial)
    (x : Nat → Input) (t n d : Nat) (ha : c.asyncOps = true)
    (hd : arithmeticLatency c = d+1) (he : (x n).dv = true) (hlt : n < t+1)
    (edge : (x t).dv = true)
    (count : serviceCount (fun u => (x u).dv) (t+1) =
      serviceCount (fun u => (x u).dv) n + (d+1)) :
    let dv := fun u => (x u).dv
    let y := executeNamed c p i x (t+1+c.convLatency)
    y.valid = some true ∧ y.sync = (x n).sync ∧
    pipeOrigin (arithmeticLatency c) (activeEnable c dv) (t+1) = some n := by
  let dv := fun u => (x u).dv
  have h := pipeOrigin_progress d dv n (t+1) he hlt count
  have hv : convertValid c i dv (t+1) = true := by
    rw [ready_after_edge c i dv d t hd, pipeOut_origin _ _ _ _ _ n h]
    exact Bool.and_eq_true _ _ |>.mpr ⟨he, edge⟩
  have en : activeEnable c dv = dv := by funext u; simp [activeEnable, ha]
  have hm : marker c i dv x (t+1) = (x n).sync := by
    simp only [marker, hv, Bool.or_true, Bool.and_true, en, pipeOut_compose]
    apply pipe_at_origin _ _ _ _ _ n
    rw [← arithmeticLatency, hd]
    exact h
  change (executeNamed c p i x _).valid = _ ∧ executeSync c i dv x _ = _ ∧
    pipeOrigin _ (activeEnable c dv) _ = _
  rw [validity_exact_delivery _ _ _ _ _ ha, executeSync, output_pipe_delivery, hm, en, hd]
  exact ⟨congrArg some hv, rfl, h⟩

theorem aligned_services (c : Config) (hn : 0 < c.nInputs) (hc : 0 < c.columnCount)
    (hs : ∀ j, j < c.columnCount → (columnConfig c j).size = c.nInputs)
    (p : OutputPolicies) (i : FamilyInitial) (x : Nat → Input) (t n : Nat)
    (h : pipeOrigin (arithmeticLatency c) (activeEnable c (fun u => (x u).dv)) t = some n) :
    let v := interpretParentTerm c i (fun u => (x u).dv) x (continuousParentTerm c n)
    let y := (executeNamed c p i x (t+c.convLatency)).data
    y.real = ⟨specConvertedOutputCode (outputConfig c) p.realShiftPrecision v.real,c.outputFormat.point⟩ ∧
    y.imag = ⟨specConvertedOutputCode (outputConfig c) p.imagShiftPrecision v.imag,c.outputFormat.point⟩ ∧
    y.overflow = (outputDetector (outputConfig c) (shiftOutputSample p.realShiftPrecision c.lshift v.real) ||
      outputDetector (outputConfig c) (shiftOutputSample p.imagShiftPrecision c.lshift v.imag)) := by
  have hv := parent_output_numerical_identity c p i x t
  have hf := parent_output_flag_identity c p i x t
  have ho := parent_service_origins c hn hc hs _ t n h
  dsimp only at hv hf
  rw [ho] at hv hf
  exact ⟨hv.1, hv.2, hf⟩

theorem inputPort_equation (input : Nat → Input) (t : Nat) :
    inputPort input t =
    (
    ⟨(input t).lanes, (input t).bits, some t⟩) := rfl

theorem activeEnable_equation (c : Config) (dv : Nat → Bool) (t : Nat) :
    activeEnable c dv t =
    (
    !c.asyncOps || dv t) := rfl

theorem decodePort_equation (c : ColumnConfig) (port : WirePort) :
    decodePort c port =
    (
    ⟨fun i => inputPair c (toColumnInput port port) false i, port.origin⟩) := rfl

theorem encodePort_equation (c : ColumnConfig) (sample : WireSample) :
    encodePort c sample =
    (
    ⟨sample.lanes,
      packedPairs c.inputFormat ((List.range c.size).map sample.lanes), sample.origin⟩) := rfl

theorem stageColumn_equation (c : Config) (stage : Nat) :
    stageColumn c stage =
    (
    if stage < c.columnCount then stage else 2 * c.columnCount - 1 - stage) := rfl

theorem backwardStage_equation (c : Config) (j : Nat) :
    backwardStage c j =
    (
    2 * c.columnCount - 1 - j) := rfl

theorem columnInitial_equation (c : Config) (initial : FamilyInitial) (j : Nat) :
    columnInitial c initial j =
    (
    { taps := fun i =>
        { bypass := fun k =>
            let front := initial.transport j k i
            let back := initial.transport (backwardStage c j) k
              (reverseLane (columnConfig c j).size i)
            ⟨front.real, front.imag, back.real, back.imag⟩
          adder := initial.adders j i
          multiplier := initial.multipliers j i }
      tree := initial.columnTrees j }) := rfl

theorem columnSignals_equation (c : Config) (initial : FamilyInitial) (dv : Nat → Bool) (input : Nat → Input) (j t : Nat) :
    columnSignals c initial dv input j t =
    (
    toColumnInput (wirePort c initial.transport dv input j t)
      (wirePort c initial.transport dv input (backwardStage c j) t)) := rfl

theorem executeColumns_equation (c : Config) (initial : FamilyInitial) (dv : Nat → Bool) (input : Nat → Input) (j t : Nat) :
    executeColumns c initial dv input j t =
    (
    executeColumn (columnConfig c j) (columnInitial c initial j) dv
      (columnSignals c initial dv input j) t) := rfl

theorem executeSum_equation (c : Config) (initial : FamilyInitial) (dv : Nat → Bool) (input : Nat → Input) (t : Nat) :
    executeSum c initial dv input t =
    (
    executeTree c.addLatency initial.outerTree (sumPair (outerTreeConfig c))
      (activeEnable c dv) (fun j u => (executeColumns c initial dv input j u).sum)
      (makeTree c.columnCount) t) := rfl

theorem outputConfig_equation (c : Config) :
    outputConfig c =
    (
    ⟨c.outputFormat.width, c.outputFormat.point, c.lshift, c.convLatency, c.menu.mode⟩) := rfl

theorem convertValid_equation (c : Config) (i : FamilyInitial) (dv : Nat → Bool) (t : Nat) :
    convertValid c i dv t =
    (
    if arithmeticLatency c = 0 then dv t
    else pipeOut (arithmeticLatency c) i.filled dv dv t &&
      pipeOut 1 i.advance (fun _ => true) dv t) := rfl

theorem marker_equation (c : Config) (i : FamilyInitial) (dv : Nat → Bool) (x : Nat → Input) (t : Nat) :
    marker c i dv x t =
    (
    let en := activeEnable c dv
    let held := pipeOut (outerTreeLatency c) i.syncTree en
      (pipeOut (syncInputLatency c) i.syncFirst en (fun u => (x u).sync)) t
    held && (!c.asyncOps || convertValid c i dv t)) := rfl

theorem executeSync_equation (c : Config) (i : FamilyInitial) (dv : Nat → Bool) (x : Nat → Input) (t : Nat) :
    executeSync c i dv x t =
    (
    pipeOut c.convLatency i.syncConvert (fun _ => true) (marker c i dv x) t) := rfl

theorem executeNamed_equation (c : Config) (p : OutputPolicies) (initial : FamilyInitial) (input : Nat → Input) (t : Nat) :
    executeNamed c p initial input t =
    (
    { sync := executeSync c initial (fun u => (input u).dv) input t
      data := executeOutput (outputConfig c) p initial.output
        (executeSum c initial (fun u => (input u).dv) input) t
      valid := if c.asyncOps then some
        (pipeOut c.convLatency initial.validity (fun _ => true)
          (convertValid c initial (fun u => (input u).dv)) t) else none }) := rfl

theorem executeState_equation (c : Config) (p : OutputPolicies) (initial : FamilyInitial) (input : Nat → Input) (t : Nat) :
    executeState c p initial input t =
    (
    { transport := (List.range (transportCount c)).map fun k =>
        transportState c initial (fun u => (input u).dv) input k t
      columns := (List.range c.columnCount).map fun j =>
        columnState (columnConfig c j) (columnInitial c initial j)
          (fun u => (input u).dv) (columnSignals c initial (fun u => (input u).dv) input j) t
      outer := (makeTree c.columnCount).internalNodes.map fun tree =>
        nodeState c.addLatency initial.outerTree (sumPair (outerTreeConfig c))
          (activeEnable c (fun u => (input u).dv))
          (fun j u => (executeColumns c initial (fun v => (input v).dv) input j u).sum) tree t
      syncFirst := pipeState initial.syncFirst (activeEnable c (fun u => (input u).dv))
        (fun u => (input u).sync) t
      syncTree := pipeState initial.syncTree (activeEnable c (fun u => (input u).dv))
        (pipeOut (syncInputLatency c) initial.syncFirst (activeEnable c (fun u => (input u).dv))
          (fun u => (input u).sync)) t
      syncConvert := pipeState initial.syncConvert (fun _ => true)
        (marker c initial (fun u => (input u).dv) input) t
      fillStages := if c.asyncOps && arithmeticLatency c > 0 then some
        (pipeState initial.filled (fun u => (input u).dv) (fun u => (input u).dv) t,
         pipeState initial.advance (fun _ => true) (fun u => (input u).dv) t) else none
      validity := if c.asyncOps then some
        (pipeState initial.validity (fun _ => true) (convertValid c initial (fun u => (input u).dv)) t) else none
      output := executeOutputState (outputConfig c) p initial.output
        (executeSum c initial (fun u => (input u).dv) input) t }) := rfl

theorem outputFormat_equation (c : OutputConfig) :
    outputFormat c =
    (
    ⟨c.width, c.point, true⟩) := rfl

theorem shiftOutputSample_equation (precision : Precision) (shift : Nat) (x : Fixed) :
    shiftOutputSample precision shift x =
    (
    mul precision x ⟨powerTwo shift, 0⟩) := rfl

theorem convertedOutputCode_equation (c : OutputConfig) (precision : Precision) (x : Fixed) :
    convertedOutputCode c precision x =
    (
    (applyPrecision (.quantized (outputFormat c) c.mode .wrap)
      (shiftOutputSample precision c.shift x)).code) := rfl

theorem limitExp_equation (c : OutputConfig) :
    limitExp c =
    (
    c.width - c.point - 1) := rfl

theorem compareSide_equation (c : OutputConfig) (upper : Bool) (x : Fixed) :
    compareSide c upper x =
    (
    if upper then decide (limitCode c x ≤ scaledCode c x)
    else decide (-limitCode c x > scaledCode c x)) := rfl

theorem outputDetector_equation (c : OutputConfig) (x : Fixed) :
    outputDetector c x =
    (
    compareSide c false x || compareSide c true x) := rfl

theorem executeOutputCode_equation (c : OutputConfig) (precision : Precision) (initial : OutputLaneInitial) (input : Nat → Fixed) (t : Nat) :
    executeOutputCode c precision initial input t =
    (
    pipeOut c.convLatency (outputInitialCode c initial) (fun _ => true)
      (fun n => convertedOutputCode c precision (input n)) t) := rfl

theorem outputAssemble_equation (c : OutputConfig) (realCode imagCode : Int) (overflow : Bool) :
    outputAssemble c realCode imagCode overflow =
    (
    let real : Fixed := ⟨realCode, c.point⟩
    let imag : Fixed := ⟨imagCode, c.point⟩
    ⟨real, imag, packBus c.width [encodeField (outputFormat c) real,
      encodeField (outputFormat c) imag], 2 * c.width, overflow⟩) := rfl

theorem flagInput_equation (c : OutputConfig) (pr : Precision) (input : Nat → Fixed) (upper : Bool) :
    flagInput c pr input upper =
    (
    fun n =>
    compareSide c upper (shiftOutputSample pr c.shift (input n))) := rfl

theorem executeFlags_equation (c : OutputConfig) (pr : Precision) (init : OutputLaneInitial) (input : Nat → Fixed) (t : Nat) :
    executeFlags c pr init input t =
    (
    let bit := fun b => pipeOut c.convLatency (init.flags b) (fun _ => true) (flagInput c pr input b) t
    bit false || bit true) := rfl

theorem executeOutputLogical_equation (c : OutputConfig) (p : OutputPolicies) (i : OutputInitial) (x : Nat → Pair) (t : Nat) :
    executeOutputLogical c p i x t =
    (
    executeFlags c p.realShiftPrecision i.realLane (fun u => (x u).real) t ||
      executeFlags c p.imagShiftPrecision i.imagLane (fun u => (x u).imag) t) := rfl

theorem executeOutput_equation (c : OutputConfig) (p : OutputPolicies) (initial : OutputInitial) (input : Nat → Pair) (t : Nat) :
    executeOutput c p initial input t =
    (
    outputAssemble c
      (executeOutputCode c p.realShiftPrecision initial.realLane (fun k => (input k).real) t)
      (executeOutputCode c p.imagShiftPrecision initial.imagLane (fun k => (input k).imag) t)
      (executeOutputLogical c p initial input t)) := rfl

theorem laneState_equation (c : OutputConfig) (pr : Precision) (i : OutputLaneInitial) (x : Nat → Fixed) (t : Nat) :
    laneState c pr i x t =
    (
    ⟨pipeState (outputInitialCode c i) (fun _ => true) (fun n => convertedOutputCode c pr (x n)) t,
     fun b => pipeState (i.flags b) (fun _ => true) (flagInput c pr x b) t⟩) := rfl

theorem executeOutputState_equation (c : OutputConfig) (p : OutputPolicies) (i : OutputInitial) (x : Nat → Pair) (t : Nat) :
    executeOutputState c p i x t =
    (
    (laneState c p.realShiftPrecision i.realLane (fun n => (x n).real) t,
     laneState c p.imagShiftPrecision i.imagLane (fun n => (x n).imag) t)) := rfl

end CasperLean.DecFirAsync
