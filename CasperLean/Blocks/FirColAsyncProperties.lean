import CasperLean.Blocks.FirColAsync
import CasperLean.Core.Ports

/-!
# Complete resolved FIR-column contract

The principal `column_contract` connects the executable tap/tree composition to
the independent numerical and history specification for arbitrary histories.
The provenance contract identifies actual input events and startup slots rather
than inferring identity from equal payloads. Continuous-service progress applies
to every positive size, both doubling modes, both interfaces, all enable modes,
all resolved arithmetic policies, and all natural stage latencies.
-/

namespace CasperLean.FirColAsync

open CasperLean.FirTapAsync

theorem tapOutputs_contract (c : ColumnConfig) (initial : ColumnInitial)
    (dv : Nat → Bool) (input : Nat → ColumnInput) :
    tapOutputs c initial dv input = tapSpecs c initial dv input := by
  funext i t
  exact execute_eq_spec (columnTapConfig c i) (initial.taps i) dv
    (fun u => tapInput c (input u) i) t

/-- Every public output, including bypass outputs and the sum, is
specified for every finite prefix of any unbounded input/control history. -/
theorem column_contract (c : ColumnConfig) (initial : ColumnInitial)
    (dv : Nat → Bool) (input : Nat → ColumnInput) (t : Nat) :
    executeColumn c initial dv input t = specColumn c initial dv input t := by
  simp only [executeColumn, specColumn, tapOutputs_contract,
    executeTree_contract, sumPair_eq_spec]

theorem family_contract (resolved : ColumnResolved) (initial : ColumnInitial)
    (dv : Nat → Bool) (input : Nat → ColumnInput) (t : Nat) :
    runColumnFamily resolved initial dv input t =
      columnFamilySpec resolved initial dv input t := by
  cases resolved <;> simp only [runColumnFamily, columnFamilySpec, column_contract]

def ReductionTree.internalNodes : ReductionTree → List ReductionTree
  | .leaf _ => []
  | .delay site child => .delay site child :: child.internalNodes
  | .add site left right => .add site left right :: (left.internalNodes ++ right.internalNodes)

theorem internal_nodes_leaf (lane : Nat) :
    (ReductionTree.leaf lane).internalNodes = [] := rfl

/-- The recorded delay evaluates its complete child, including any nested delays. -/
theorem internal_nodes_delay (site : TreeSite) (child : ReductionTree) :
    (ReductionTree.delay site child).internalNodes =
      .delay site child :: child.internalNodes := rfl

/-- The recorded adder keeps both original operands in their original order. -/
theorem internal_nodes_add (site : TreeSite) (left right : ReductionTree) :
    (ReductionTree.add site left right).internalNodes =
      .add site left right :: (left.internalNodes ++ right.internalNodes) := rfl

/-- The state inventory and the independently generated control endpoints
    agree in order, site, kind and port. Mapping to options preserves every
    position, so even an extra leaf would violate the correspondence. -/
theorem internal_nodes_stage_enables (tree : ReductionTree) :
    tree.internalNodes.map (fun node => match node with
      | .leaf _ => none
      | .delay site _ => some (TreeSink.delay site 2)
      | .add site _ _ => some (TreeSink.adder site 3)) =
    (stageEnables tree).map some := by
  induction tree with
  | leaf i => rfl
  | delay site child ih =>
    simp only [ReductionTree.internalNodes, stageEnables, List.map_cons, ih]
  | add site left right ihl ihr =>
    simp only [ReductionTree.internalNodes, stageEnables, List.map_cons, List.map_append, ihl, ihr]

theorem three_lane_internal_nodes :
    (makeTree 3).internalNodes =
      [.add (1, 0) (.add (0, 0) (.leaf 0) (.leaf 1)) (.delay (0, 1) (.leaf 2)),
       .add (0, 0) (.leaf 0) (.leaf 1), .delay (0, 1) (.leaf 2)] := by
  decide

/-- Round one delays the sum of lanes 4 and 5. Both the delay and the
    adder feeding it occupy positions in the state inventory. -/
theorem six_lane_internal_nodes :
    let a := ReductionTree.add (0, 0) (.leaf 0) (.leaf 1)
    let b := ReductionTree.add (0, 1) (.leaf 2) (.leaf 3)
    let c := ReductionTree.add (0, 2) (.leaf 4) (.leaf 5)
    let left := ReductionTree.add (1, 0) a b
    let right := ReductionTree.delay (1, 1) c
    (makeTree 6).internalNodes = [.add (2, 0) left right, left, a, b, right, c] := by
  decide

structure ColumnState where
  taps : List ExecutionState
  treeNodes : List (Nat → Option Pair)

/-- State inventory of all instantiated taps and internal reduction nodes.
Only slots below the corresponding register depth are physically observable. -/
def columnState (c : ColumnConfig) (initial : ColumnInitial) (dv : Nat → Bool)
    (input : Nat → ColumnInput) (t : Nat) : ColumnState :=
  { taps := (List.range c.size).map fun i =>
      stateAt (columnTapConfig c i) (initial.taps i) dv
        (fun u => tapInput c (input u) i) t
    treeNodes := (makeTree c.size).internalNodes.map fun tree =>
      nodeState c.addLatency initial.tree (sumPair c) (columnTreeEnable c dv)
        (fun i u => (tapOutputs c initial dv input i u).arithmetic) tree t }

def columnStateSpec (c : ColumnConfig) (initial : ColumnInitial) (dv : Nat → Bool)
    (input : Nat → ColumnInput) (t : Nat) : ColumnState :=
  { taps := (List.range c.size).map fun i =>
      stateSpec (columnTapConfig c i) (initial.taps i) dv
        (fun u => tapInput c (input u) i) t
    treeNodes := (makeTree c.size).internalNodes.map fun tree =>
      nodeStateSpec c.addLatency initial.tree (specSumPair c) (columnTreeEnable c dv)
        (fun i u => (tapSpecs c initial dv input i u).arithmetic) tree t }

theorem column_state_contract (c : ColumnConfig) (initial : ColumnInitial)
    (dv : Nat → Bool) (input : Nat → ColumnInput) (t : Nat) :
    columnState c initial dv input t = columnStateSpec c initial dv input t := by
  have hs (tree : ReductionTree) :
      nodeState c.addLatency initial.tree (sumPair c) (columnTreeEnable c dv)
          (fun i u => (tapOutputs c initial dv input i u).arithmetic) tree t =
        nodeStateSpec c.addLatency initial.tree (specSumPair c) (columnTreeEnable c dv)
          (fun i u => (tapSpecs c initial dv input i u).arithmetic) tree t := by
    funext k
    simp only [nodeState_contract, tapOutputs_contract, sumPair_eq_spec]
  simp only [columnState, columnStateSpec, stateAt_contract, hs]

theorem ColumnOutput.ext_fields (x y : ColumnOutput)
    (hf : x.front = y.front) (hb : x.back = y.back) (hs : x.sum = y.sum) : x = y := by
  cases x
  cases y
  simp_all

theorem tapOutputs_prefix (c : ColumnConfig) (initial : ColumnInitial)
    (dv dv' : Nat → Bool) (input input' : Nat → ColumnInput) (i t : Nat)
    (he : ∀ u, u < t → dv u = dv' u)
    (hx : ∀ u, u ≤ t → input u = input' u) :
    tapOutputs c initial dv input i t = tapOutputs c initial dv' input' i t := by
  apply execute_prefix
  · exact he
  · intro u hu
    rw [hx u hu]

theorem column_prefix (c : ColumnConfig) (initial : ColumnInitial)
    (dv dv' : Nat → Bool) (input input' : Nat → ColumnInput) (t : Nat)
    (he : ∀ u, u < t → dv u = dv' u)
    (hx : ∀ u, u ≤ t → input u = input' u) :
    executeColumn c initial dv input t = executeColumn c initial dv' input' t := by
  have ht (i u : Nat) (hu : u ≤ t) :
      tapOutputs c initial dv input i u = tapOutputs c initial dv' input' i u :=
    tapOutputs_prefix c initial dv dv' input input' i u
      (fun v hv => he v (by omega)) (fun v hv => hx v (by omega))
  apply ColumnOutput.ext_fields
  · simp only [executeColumn]
    apply List.map_congr_left
    intro i hi
    rw [ht i t (Nat.le_refl _)]
  · simp only [executeColumn]
    split
    · apply List.map_congr_left
      intro i hi
      rw [ht (reverseLane c.size i) t (Nat.le_refl _)]
    · rfl
  · apply executeTree_prefix
    · intro u hu
      simp [columnTreeEnable, he u hu]
    · intro i u hu
      rw [ht i u hu]

theorem runColumnFamily_prefix (resolved : ColumnResolved) (initial : ColumnInitial)
    (dv dv' : Nat → Bool) (input input' : Nat → ColumnInput) (t : Nat)
    (he : ∀ u, u < t → dv u = dv' u)
    (hx : ∀ u, u ≤ t → input u = input' u) :
    runColumnFamily resolved initial dv input t =
      runColumnFamily resolved initial dv' input' t := by
  cases resolved with
  | empty => rfl
  | active c => simp only [runColumnFamily, column_prefix c initial dv dv' input input' t he hx]

theorem column_output_shape (c : ColumnConfig) (initial : ColumnInitial)
    (dv : Nat → Bool) (input : Nat → ColumnInput) (t : Nat) :
    (executeColumn c initial dv input t).front.length = c.size ∧
    (executeColumn c initial dv input t).back.length = if c.doubled then c.size else 0 := by
  cases h : c.doubled <;> simp [executeColumn, h]

theorem flatMap_two_length (xs : List α) (f g : α → β) :
    (xs.flatMap (fun x => [f x, g x])).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
      omega

theorem laneNames_length (n : Nat) (realName imagName : String) :
    (laneNames n realName imagName).length = 2 * n := by
  simpa [laneNames] using flatMap_two_length (List.range n)
    (fun i => realName ++ toString (i + 1)) (fun i => imagName ++ toString (i + 1))

/-- Exact scalar/packed public shape, with data-valid present only as an input. -/
theorem column_public_shape (c : ColumnConfig) (initial : ColumnInitial)
    (dv : Nat → Bool) (input : Nat → ColumnInput) (t : Nat) :
    (columnPublicValues c (executeColumn c initial dv input t)).length =
      (if c.busInput then (if c.doubled then 4 else 3)
       else if c.doubled then 4 * c.size + 2 else 2 * c.size + 2) ∧
    (columnOutputPorts c).length =
      (columnPublicValues c (executeColumn c initial dv input t)).length ∧
    (columnInputPorts c).length =
      (if c.busInput then (if c.doubled then 2 else 1)
       else if c.doubled then 4 * c.size else 2 * c.size) +
        (if c.asyncOps then 1 else 0) := by
  cases hb : c.busInput <;> cases hd : c.doubled <;> cases ha : c.asyncOps <;>
    simp [columnPublicValues, executeColumn, columnInputPorts, columnOutputPorts,
      pairFields_length, laneNames_length, hb, hd, ha] <;> omega

theorem column_graph_ports_and_children (c : ColumnConfig) :
    (columnGraph c).inputs = columnInputPorts c ∧
    (columnGraph c).outputs = columnOutputPorts c ∧
    (tapNodes c).length = c.size := by
  simp [columnGraph, tapNodes]

theorem empty_column_family (initial : ColumnInitial) (dv : Nat → Bool)
    (input : Nat → ColumnInput) (t : Nat) :
    runColumnFamily .empty initial dv input t = [] := rfl

def columnArithmeticLatency (c : ColumnConfig) : Nat :=
  (if c.doubled then c.addLatency else 0) + c.multLatency

def columnSumLatency (c : ColumnConfig) : Nat :=
  columnArithmeticLatency c + (makeTree c.size).height * c.addLatency

theorem column_tap_latency (c : ColumnConfig) (i : Nat) :
    arithmeticDelay (columnTapConfig c i) = columnArithmeticLatency c := by
  cases h : c.doubled <;> simp [arithmeticDelay, columnTapConfig, makeConfig, tapRequest, columnArithmeticLatency, h]

theorem column_tree_continuous_enable (c : ColumnConfig) :
    columnTreeEnable c (fun _ => true) = (fun _ => true) := by
  funext t
  simp [columnTreeEnable]

inductive ColumnTerm where
  | input (lane clock : Nat)
  | tapInitial (lane slot : Nat)
  | treeInitial (site : TreeSite) (slot : Nat)
  | combine (site : TreeSite) (left right : ColumnTerm)
  deriving DecidableEq, Repr

def columnEventProduct (c : ColumnConfig) (x : ColumnInput) (i : Nat) : Pair :=
  mulPair (columnTapConfig c i) (foldedInput (columnTapConfig c i) (tapInput c x i))

def interpretColumnTerm (c : ColumnConfig) (initial : ColumnInitial)
    (input : Nat → ColumnInput) : ColumnTerm → Pair
  | .input i t => columnEventProduct c (input t) i
  | .tapInitial i k => combinedInitial (columnTapConfig c i) (initial.taps i) k
  | .treeInitial site k => initial.tree site k
  | .combine site left right =>
      sumPair c site (interpretColumnTerm c initial input left)
        (interpretColumnTerm c initial input right)

/-- Ghost event identifiers traverse the same enabled-event depth as a tap's
arithmetic path. Initial slots are kept distinguishable from input events. -/
def tapTerm (c : ColumnConfig) (dv : Nat → Bool) (i t : Nat) : ColumnTerm :=
  pipeOut (columnArithmeticLatency c) (ColumnTerm.tapInitial i) (columnTapEnable c dv)
    (ColumnTerm.input i) t

def columnOrigins (c : ColumnConfig) (dv : Nat → Bool) (t : Nat) : ColumnTerm :=
  executeTree c.addLatency ColumnTerm.treeInitial ColumnTerm.combine (columnTreeEnable c dv)
    (tapTerm c dv) (makeTree c.size) t

theorem tapTerm_value (c : ColumnConfig) (initial : ColumnInitial)
    (dv : Nat → Bool) (input : Nat → ColumnInput) (i t : Nat) :
    (tapOutputs c initial dv input i t).arithmetic =
      interpretColumnTerm c initial input (tapTerm c dv i t) := by
  simp only [tapOutputs, execute_arithmetic_flatten, column_tap_latency,
    tap_enable_matches_child]
  exact pipeOut_map (interpretColumnTerm c initial input) (columnArithmeticLatency c)
    (ColumnTerm.tapInitial i) (columnTapEnable c dv) (ColumnTerm.input i) t

/-- Exact full-column input-event and startup provenance. There is no
assumption of desired numerical behavior or a child refinement hypothesis. -/
theorem column_source_identity (c : ColumnConfig) (initial : ColumnInitial)
    (dv : Nat → Bool) (input : Nat → ColumnInput) (t : Nat) :
    (executeColumn c initial dv input t).sum =
      interpretColumnTerm c initial input (columnOrigins c dv t) := by
  have hmap := executeTree_map (interpretColumnTerm c initial input) c.addLatency
    ColumnTerm.treeInitial ColumnTerm.combine (sumPair c) (fun _ _ _ => rfl)
    (columnTreeEnable c dv) (tapTerm c dv) (makeTree c.size) t
  have hinput :
      (fun i u => interpretColumnTerm c initial input (tapTerm c dv i u)) =
        (fun i u => (tapOutputs c initial dv input i u).arithmetic) := by
    funext i u
    exact (tapTerm_value c initial dv input i u).symm
  rw [hinput] at hmap
  exact hmap

def ColumnTerm.lanes : ColumnTerm → List Nat
  | .input i _ => [i]
  | .tapInitial _ _ => []
  | .treeInitial _ _ => []
  | .combine _ left right => left.lanes ++ right.lanes

theorem tapTerm_lane (c : ColumnConfig) (dv : Nat → Bool) (i t : Nat) :
    (tapTerm c dv i t).lanes.Sublist [i] := by
  apply pipeOut_preserves (fun x : ColumnTerm => x.lanes.Sublist [i])
  · intro k; exact List.nil_sublist _
  · intro u; exact List.Sublist.refl _

theorem columnOriginTree_order (c : ColumnConfig) (dv : Nat → Bool)
    (tree : ReductionTree) (t : Nat) :
    (executeTree c.addLatency ColumnTerm.treeInitial ColumnTerm.combine
      (columnTreeEnable c dv) (tapTerm c dv) tree t).lanes.Sublist tree.leaves := by
  induction tree generalizing t with
  | leaf i => exact tapTerm_lane c dv i t
  | delay site child ih =>
      apply pipeOut_preserves (fun x : ColumnTerm => x.lanes.Sublist child.leaves)
      · intro k; exact List.nil_sublist _
      · exact ih
  | add site left right ihl ihr =>
      simp only [executeTree, ReductionTree.leaves]
      apply pipeOut_preserves
        (fun x : ColumnTerm => x.lanes.Sublist (left.leaves ++ right.leaves))
      · intro k; exact List.nil_sublist _
      · intro u; exact List.Sublist.append (ihl u) (ihr u)

theorem column_origin_order (c : ColumnConfig) (hn : 0 < c.size)
    (dv : Nat → Bool) (t : Nat) :
    (columnOrigins c dv t).lanes.Sublist (List.range c.size) := by
  rw [← makeTree_leaves c.size hn]
  exact columnOriginTree_order c dv (makeTree c.size) t

theorem column_tap_always_delivery (c : ColumnConfig) (initial : ColumnInitial)
    (input : Nat → ColumnInput) (i n : Nat) :
    (tapOutputs c initial (fun _ => true) input i
      (n + columnArithmeticLatency c)).arithmetic = columnEventProduct c (input n) i := by
  simpa only [tapOutputs, column_tap_latency, columnEventProduct] using
    (arithmetic_always_delivery (columnTapConfig c i) (initial.taps i)
      (fun u => tapInput c (input u) i) n).2

theorem column_bypass_always_delivery (c : ColumnConfig) (initial : ColumnInitial)
    (input : Nat → ColumnInput) (i n : Nat) :
    (tapOutputs c initial (fun _ => true) input i (n + 1)).bypass =
      tapInput c (input n) i :=
  (bypass_always_delivery (columnTapConfig c i) (initial.taps i)
    (fun u => tapInput c (input u) i) n).2

/-- Every positive-size configuration delivers every clock's full reduction
under continuous service. This is an input-side service witness, independent
of the desired output value, and includes zero latencies and all interfaces. -/
theorem column_sum_always_delivery (c : ColumnConfig) (hn : 0 < c.size)
    (initial : ColumnInitial) (input : Nat → ColumnInput) (n : Nat) :
    (executeColumn c initial (fun _ => true) input (n + columnSumLatency c)).sum =
      foldTree (sumPair c) (columnEventProduct c (input n)) (makeTree c.size) := by
  have h := generatedTree_all_true c.size c.addLatency hn initial.tree (sumPair c)
    (fun i u => (tapOutputs c initial (fun _ => true) input i u).arithmetic)
    (n + columnArithmeticLatency c)
  simp only [column_tap_always_delivery] at h
  simpa only [executeColumn, columnSumLatency, Nat.add_assoc,
    column_tree_continuous_enable] using h

/-- Back-port reversal is undone at the bypass output. Every original input
lane therefore appears at the same public lane after one enabled event. -/
theorem column_bypass_lane_order (c : ColumnConfig) (initial : ColumnInitial)
    (input : Nat → ColumnInput) (n : Nat) :
    (executeColumn c initial (fun _ => true) input (n + 1)).front =
      (List.range c.size).map (inputPair c (input n) false) ∧
    (executeColumn c initial (fun _ => true) input (n + 1)).back =
      if c.doubled then (List.range c.size).map (inputPair c (input n) true) else [] := by
  constructor
  · simp only [executeColumn]
    apply List.map_congr_left
    intro i hi
    rw [column_bypass_always_delivery]
    rfl
  · simp only [executeColumn]
    split
    · apply List.map_congr_left
      intro j hj
      rw [column_bypass_always_delivery]
      have hj' : j < c.size := List.mem_range.mp hj
      simp [tapInput, reverse_lane_involution c.size j hj']
    · rfl

theorem column_productive_all_sizes (c : ColumnConfig) (hn : 0 < c.size)
    (initial : ColumnInitial) (input : Nat → ColumnInput) (n : Nat) :
    (executeColumn c initial (fun _ => true) input (n + columnSumLatency c)).sum =
      foldTree (sumPair c) (columnEventProduct c (input n)) (makeTree c.size) ∧
    (executeColumn c initial (fun _ => true) input (n + 1)).front =
      (List.range c.size).map (inputPair c (input n) false) ∧
    (executeColumn c initial (fun _ => true) input (n + 1)).back =
      (if c.doubled then (List.range c.size).map (inputPair c (input n) true) else []) :=
  ⟨column_sum_always_delivery c hn initial input n,
    column_bypass_lane_order c initial input n⟩

theorem tapTerm_always_delivery (c : ColumnConfig) (i n : Nat) :
    tapTerm c (fun _ => true) i (n + columnArithmeticLatency c) = .input i n := by
  have he : columnTapEnable c (fun _ => true) = (fun _ => true) := by
    funext u
    simp [columnTapEnable]
  simp only [tapTerm, he]
  exact pipeOut_always_exact _ _ _ n

/-- Complete original-event delivery, independent of numerical payloads.
Every leaf names the same admitted source clock after continuous-service fill. -/
theorem column_origin_always_delivery (c : ColumnConfig) (hn : 0 < c.size) (n : Nat) :
    columnOrigins c (fun _ => true) (n + columnSumLatency c) =
      foldTree ColumnTerm.combine (fun i => ColumnTerm.input i n) (makeTree c.size) := by
  have h := generatedTree_all_true c.size c.addLatency hn ColumnTerm.treeInitial
    ColumnTerm.combine (tapTerm c (fun _ => true)) (n + columnArithmeticLatency c)
  simp only [tapTerm_always_delivery] at h
  simpa only [columnOrigins, columnSumLatency, Nat.add_assoc,
    column_tree_continuous_enable] using h

theorem folded_origin_lanes (tree : ReductionTree) (n : Nat) :
    (foldTree ColumnTerm.combine (fun i => ColumnTerm.input i n) tree).lanes =
      tree.leaves := by
  induction tree with
  | leaf i => rfl
  | delay site child ih => exact ih
  | add site left right ihl ihr =>
      simp only [foldTree, ColumnTerm.lanes, ReductionTree.leaves, ihl, ihr]

/-- No source lane is lost, duplicated, or reordered in continuously serviced
outputs; the preceding theorem also fixes every contributing event clock. -/
theorem column_complete_event_delivery (c : ColumnConfig) (hn : 0 < c.size) (n : Nat) :
    (columnOrigins c (fun _ => true) (n + columnSumLatency c)).lanes =
      List.range c.size := by
  rw [column_origin_always_delivery c hn n, folded_origin_lanes, makeTree_leaves c.size hn]

theorem column_tap_event_identity (c : ColumnConfig) (dv : Nat → Bool)
    (i d t n : Nat) (hd : columnArithmeticLatency c = d + 1)
    (ho : (origins (columnTapConfig c i) dv t).arithmetic = some n) :
    columnTapEnable c dv n = true ∧ n < t ∧
    serviceCount (columnTapEnable c dv) t =
      serviceCount (columnTapEnable c dv) n + (d + 1) := by
  simpa only [tap_enable_matches_child] using
    arithmetic_identity (columnTapConfig c i) dv d t n
      (by rw [column_tap_latency]; exact hd) ho

theorem column_tap_input_service_progress (c : ColumnConfig) (initial : ColumnInitial)
    (dv : Nat → Bool) (input : Nat → ColumnInput) (i d n t : Nat)
    (hd : columnArithmeticLatency c = d + 1) (he : columnTapEnable c dv n = true)
    (hnt : n < t) (hc : serviceCount (columnTapEnable c dv) t =
      serviceCount (columnTapEnable c dv) n + (d + 1)) :
    (origins (columnTapConfig c i) dv t).arithmetic = some n ∧
    (tapOutputs c initial dv input i t).arithmetic = columnEventProduct c (input n) i := by
  rw [← tap_enable_matches_child c dv i] at he hc
  exact arithmetic_progress (columnTapConfig c i) (initial.taps i) dv
    (fun u => tapInput c (input u) i) d n t
    (by rw [column_tap_latency]; exact hd) he hnt hc

theorem column_tap_startup (c : ColumnConfig) (initial : ColumnInitial)
    (dv : Nat → Bool) (input : Nat → ColumnInput) (i d t : Nat)
    (hd : columnArithmeticLatency c = d + 1)
    (hc : serviceCount (columnTapEnable c dv) t ≤ d) :
    (origins (columnTapConfig c i) dv t).arithmetic = none ∧
    (tapOutputs c initial dv input i t).arithmetic =
      combinedInitial (columnTapConfig c i) (initial.taps i)
        (d - serviceCount (columnTapEnable c dv) t) := by
  rw [← tap_enable_matches_child c dv i] at hc ⊢
  exact arithmetic_startup (columnTapConfig c i) (initial.taps i) dv
    (fun u => tapInput c (input u) i) d t (by rw [column_tap_latency]; exact hd) hc

theorem column_tap_hold (c : ColumnConfig) (initial : ColumnInitial)
    (dv : Nat → Bool) (input : Nat → ColumnInput) (i d t : Nat)
    (hd : columnArithmeticLatency c = d + 1) (he : columnTapEnable c dv t = false) :
    (tapOutputs c initial dv input i (t + 1)).arithmetic =
      (tapOutputs c initial dv input i t).arithmetic ∧
    (tapOutputs c initial dv input i (t + 1)).bypass =
      (tapOutputs c initial dv input i t).bypass := by
  rw [← tap_enable_matches_child c dv i] at he
  exact ⟨arithmetic_hold (columnTapConfig c i) (initial.taps i) dv
    (fun u => tapInput c (input u) i) d t (by rw [column_tap_latency]; exact hd) he,
    bypass_hold (columnTapConfig c i) (initial.taps i) dv
      (fun u => tapInput c (input u) i) t he⟩

def witnessColumnParams (n : Nat) (doubled asynchronous bus : Bool) (a m : Nat) :
    ColumnParams :=
  { nInputs := n
    coefficients := List.replicate n ⟨1, 0⟩
    addLatency := a, multLatency := m, coeffBitWidth := 8, coeffBinPt := 0
    firstStageHdl := "off", adderImplementation := "Fabric"
    asyncSetting := if asynchronous then "on" else "off"
    busSetting := if bus then "on" else "off"
    doubleSetting := if doubled then "on" else "off"
    inputWidth := 8, inputBinPt := 0, inputType := "Signed" }

def witnessColumnConfig (n : Nat) (doubled asynchronous bus : Bool) (a m : Nat) :
    ColumnConfig := makeColumnConfig (witnessColumnParams n doubled asynchronous bus a m)
      exactColumnPolicies

theorem witness_column_size (n : Nat) (doubled asynchronous bus : Bool) (a m : Nat) :
    (witnessColumnConfig n doubled asynchronous bus a m).size = n := by
  simp [witnessColumnConfig, makeColumnConfig, ColumnConfig.size, witnessColumnParams]

/-- Satisfiable legal configurations for every positive size and every public
mode combination. There is no restriction to powers of two or positive latency. -/
theorem legal_productive_configurations (n : Nat) (hn : 0 < n)
    (doubled asynchronous bus : Bool) (a m : Nat)
    (hb : bus = true → 16 * n ≤ 9007199254740992)
    (ht : 1 < n → n ≤ 9007199254740992 ∧ a ≤ 9007199254740992) :
    resolveColumn "fir_col_async" (witnessColumnParams n doubled asynchronous bus a m)
      exactColumnPolicies =
      .ok (.active (witnessColumnConfig n doubled asynchronous bus a m)) ∧
    ∀ (initial : ColumnInitial) (input : Nat → ColumnInput) (clock : Nat),
      (executeColumn (witnessColumnConfig n doubled asynchronous bus a m) initial
        (fun _ => true) input
        (clock + columnSumLatency (witnessColumnConfig n doubled asynchronous bus a m))).sum =
      foldTree (sumPair (witnessColumnConfig n doubled asynchronous bus a m))
        (columnEventProduct (witnessColumnConfig n doubled asynchronous bus a m) (input clock))
        (makeTree n) := by
  constructor
  · have hc : beforeCache "fir_col_async" (witnessColumnParams n doubled asynchronous bus a m) = none := by
      simp [beforeCache, invalidCount, witnessColumnParams, Nat.ne_of_gt hn,
        activeError, hasWide, columnFactor, needsWords]
      exact decide_eq_false (by omega : ¬(n : Int) < 0)
    rw [configuration_partition, hc]
    simp only [witnessColumnParams, resolveColumnBody, witnessColumnConfig]
    have hn0 : n ≠ 0 := by omega
    have ha : ¬ (a : Int) < 0 := by omega
    have hm : ¬ (m : Int) < 0 := by omega
    have ht0 : ¬ (1 < (n : Int) ∧ ((n : Int) > 9007199254740992 ∨ (a : Int) > 9007199254740992)) := by omega
    cases bus
    · simp [hn0, ha, hm, ht0]
    · have hb0 : ¬2 * (n : Int) * 8 > 9007199254740992 := by specialize hb rfl; omega
      simp [hn0, ha, hm, ht0, hb0]
  · intro initial input clock
    have hs := witness_column_size n doubled asynchronous bus a m
    simpa only [hs] using
      column_sum_always_delivery (witnessColumnConfig n doubled asynchronous bus a m)
        (by rw [hs]; exact hn) initial input clock

def pairAtZero (real imag : Int) : Pair := ⟨⟨real, 0⟩, ⟨imag, 0⟩⟩

def nonzeroScalarInput : ColumnInput :=
  ⟨fun _ => pairAtZero 1 0, fun _ => pairAtZero 0 0, 0, 0⟩

theorem witness_one_coefficient :
    applyPrecision (.quantized ⟨8, 0, true⟩ .nearestEven .saturate) ⟨1, 0⟩ =
      ⟨1, 0⟩ := by decide

theorem witness_tap_config (n : Nat) (doubled asynchronous bus : Bool) (a m i : Nat)
    (hi : i < n) :
    columnTapConfig (witnessColumnConfig n doubled asynchronous bus a m) i =
      { asyncOps := asynchronous, doubled := doubled,
        addLatency := if doubled then a else 0, multLatency := m,
        coeffFormat := ⟨8, 0, true⟩, coefficient := ⟨1, 0⟩, policies := exactPolicies } := by
  cases doubled <;> cases asynchronous <;> cases bus <;>
    simp [columnTapConfig, makeConfig, tapRequest, laneFactor, columnFactor, driveFor,
      needsWords, setting, factorValue, witnessColumnConfig, makeColumnConfig, witnessColumnParams,
      exactColumnPolicies, exactPolicies, hi, witness_one_coefficient]

theorem witness_scalar_product (n : Nat) (doubled asynchronous : Bool) (a m i : Nat)
    (hi : i < n) :
    columnEventProduct (witnessColumnConfig n doubled asynchronous false a m)
      nonzeroScalarInput i = pairAtZero 1 0 := by
  have hx : tapInput (witnessColumnConfig n doubled asynchronous false a m)
      nonzeroScalarInput i = ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩ := by
    simp [tapInput, inputPair, witnessColumnConfig, makeColumnConfig,
      witnessColumnParams, nonzeroScalarInput, pairAtZero]
  unfold columnEventProduct
  rw [witness_tap_config n doubled asynchronous false a m i hi, hx]
  cases doubled <;> rfl

theorem witness_sum_pair (n : Nat) (doubled asynchronous bus : Bool) (a m : Nat)
    (site : TreeSite) (x y z w : Int) :
    sumPair (witnessColumnConfig n doubled asynchronous bus a m) site
      (pairAtZero x y) (pairAtZero z w) = pairAtZero (x + z) (y + w) := by
  simp [sumPair, sumLane, sumOperand, witnessColumnConfig, makeColumnConfig,
    exactColumnPolicies, fullSumPolicies, pairAtZero, add, addExact, applyPrecision, powerTwo]

theorem foldTree_congr_leaves (op : TreeSite → α → α → α)
    (input input' : Nat → α) (tree : ReductionTree)
    (h : ∀ i ∈ tree.leaves, input i = input' i) :
    foldTree op input tree = foldTree op input' tree := by
  induction tree with
  | leaf i => exact h i (by simp [ReductionTree.leaves])
  | delay site child ih => exact ih h
  | add site left right ihl ihr =>
      simp only [foldTree]
      rw [ihl (fun i hi => h i (by simp [ReductionTree.leaves, hi])),
        ihr (fun i hi => h i (by simp [ReductionTree.leaves, hi]))]

theorem witness_fold_nonzero (n : Nat) (doubled asynchronous bus : Bool) (a m : Nat)
    (tree : ReductionTree) :
    foldTree (sumPair (witnessColumnConfig n doubled asynchronous bus a m))
      (fun _ => pairAtZero 1 0) tree = pairAtZero tree.leaves.length 0 := by
  induction tree with
  | leaf i => rfl
  | delay site child ih => exact ih
  | add site left right ihl ihr =>
      simp only [foldTree, ihl, ihr, witness_sum_pair, ReductionTree.leaves,
        List.length_append, Int.natCast_add, Int.add_zero]

/-- Every positive lane count has a nonzero productive scalar witness in both
doubling and enable modes, at every add/mult latency and arbitrarily late clock. -/
theorem nonzero_scalar_all_sizes (n : Nat) (hn : 0 < n)
    (doubled asynchronous : Bool) (a m clock : Nat) (initial : ColumnInitial) :
    let c := witnessColumnConfig n doubled asynchronous false a m
    (executeColumn c initial (fun _ => true) (fun _ => nonzeroScalarInput)
      (clock + columnSumLatency c)).sum = pairAtZero n 0 ∧
    (executeColumn c initial (fun _ => true) (fun _ => nonzeroScalarInput)
      (clock + columnSumLatency c)).sum.real.code ≠ 0 := by
  dsimp only
  let c := witnessColumnConfig n doubled asynchronous false a m
  have hs : c.size = n := witness_column_size n doubled asynchronous false a m
  have hp : 0 < c.size := by rw [hs]; exact hn
  have hvalue :
      (executeColumn c initial (fun _ => true) (fun _ => nonzeroScalarInput)
        (clock + columnSumLatency c)).sum = pairAtZero n 0 := by
    rw [column_sum_always_delivery c hp initial (fun _ => nonzeroScalarInput) clock]
    have hc := foldTree_congr_leaves (sumPair c) (columnEventProduct c nonzeroScalarInput)
      (fun _ => pairAtZero 1 0) (makeTree c.size) (by
        intro i hi
        have hil : i < n := by
          rw [makeTree_leaves c.size hp] at hi
          simpa only [hs] using List.mem_range.mp hi
        exact witness_scalar_product n doubled asynchronous a m i hil)
    rw [hc, witness_fold_nonzero, makeTree_leaf_count c.size hp, hs]
  refine ⟨hvalue, ?_⟩
  rw [hvalue]
  simp only [pairAtZero]
  omega

def columnZeroInitial : ColumnInitial :=
  ⟨fun _ => zeroInitial, fun _ _ => ⟨zeroAt 0, zeroAt 0⟩⟩

/-- A unit impulse on lane 4 at clock zero reaches the inner delay, the
    outer delay and the root in successive observations of the actual state. -/
theorem five_lane_nested_delay_impulse :
    let c := witnessColumnConfig 5 false true false 1 0
    let input := fun t : Nat => (⟨fun i => pairAtZero (if i = 4 ∧ t = 0 then 1 else 0) 0,
      fun _ => pairAtZero 0 0, 0, 0⟩ : ColumnInput)
    let slots := fun t => (columnState c columnZeroInitial (fun _ => true) input t).treeNodes.map
      (fun node => node 0)
    let z := some (pairAtZero 0 0)
    let u := some (pairAtZero 1 0)
    slots 1 = [z, z, z, z, z, u] ∧
    slots 2 = [z, z, z, z, u, z] ∧
    slots 3 = [u, z, z, z, z, z] ∧
    (makeTree 5).internalNodes.drop 4 =
      [.delay (1, 1) (.delay (0, 2) (.leaf 4)), .delay (0, 2) (.leaf 4)] := by
  decide

def mixedColumnInput (t : Nat) : ColumnInput :=
  { front := fun i => ⟨⟨if i = 0 then (if t = 1 then 1 else 0)
      else if i = 2 then (if t = 2 then 1 else 0) else 0, 0⟩, zeroAt 0⟩
    back := fun _ => ⟨zeroAt 0, zeroAt 0⟩
    frontBus := 0, backBus := 0 }

def mixedColumnEnable (t : Nat) : Bool := decide (t ≠ 3)

theorem regression_stall_schedule (t : Nat) : mixedColumnEnable t = false ↔ t = 3 := by
  simp [mixedColumnEnable]

/-- At clock 3 the lane-2 product is one, but its delay must hold zero.
    The next addition sees one from the pair and zero from the held lane.
    Advancing just the odd delay on that clock would instead supply one. -/
theorem odd_delay_stall_separation :
    let c := witnessColumnConfig 3 true true false 1 0
    let taps := tapOutputs c columnZeroInitial mixedColumnEnable mixedColumnInput
    let slots := fun t => (columnState c columnZeroInitial mixedColumnEnable mixedColumnInput t).treeNodes
      |>.map (fun node => node 0)
    let ungated := pipeOut 1 (columnZeroInitial.tree (0, 1)) (fun _ => true)
      (fun u => (taps 2 u).arithmetic) 4
    mixedColumnEnable 3 = false ∧ mixedColumnEnable 4 = true ∧
    (taps 2 3).arithmetic = pairAtZero 1 0 ∧
    slots 3 = [some (pairAtZero 0 0), some (pairAtZero 1 0), some (pairAtZero 0 0)] ∧
    slots 4 = slots 3 ∧ ungated = pairAtZero 1 0 ∧
    sumPair c (1, 0) (pairAtZero 1 0) ungated = pairAtZero 2 0 ∧
    (executeColumn c columnZeroInitial mixedColumnEnable mixedColumnInput 5).sum = pairAtZero 1 0 := by
  decide

/-- Regression with different payloads on two successive services. -/
theorem doubled_async_column_aligned_identity :
    columnOrigins (witnessColumnConfig 3 true true false 1 0) mixedColumnEnable 5 =
      .combine (1, 0)
        (.combine (0, 0) (.input 0 1) (.input 1 1)) (.input 2 1) := by
  decide

theorem doubled_async_column_aligned_value :
    (executeColumn (witnessColumnConfig 3 true true false 1 0) columnZeroInitial
      mixedColumnEnable mixedColumnInput 5).sum = ⟨⟨1, 0⟩, ⟨0, 0⟩⟩ := by
  decide

theorem one_lane_packed_signed_witness :
    let c := witnessColumnConfig 1 false false true 0 0
    let input : ColumnInput :=
      ⟨fun _ => ⟨zeroAt 0, zeroAt 0⟩, fun _ => ⟨zeroAt 0, zeroAt 0⟩, 65282, 0⟩
    (executeColumn c columnZeroInitial (fun _ => false) (fun _ => input) 1).front =
      [⟨⟨-1, 0⟩, ⟨2, 0⟩⟩] ∧
    (executeColumn c columnZeroInitial (fun _ => false) (fun _ => input) 1).sum =
      ⟨⟨-1, 0⟩, ⟨2, 0⟩⟩ ∧
    columnPublicValues c
      (executeColumn c columnZeroInitial (fun _ => false) (fun _ => input) 1) =
      [.packed 16 65282, .scalar ⟨-1, 0⟩, .scalar ⟨2, 0⟩] := by
  decide

/-- Independent input bytes pin both lane pairs, the bypass and the sum. -/
theorem two_lane_packed_witness :
    let c := witnessColumnConfig 2 false false true 0 0
    let input : ColumnInput :=
      ⟨fun _ => pairAtZero 0 0, fun _ => pairAtZero 0 0, 0x01020304, 0⟩
    let output := executeColumn c columnZeroInitial (fun _ => true) (fun _ => input) 1
    [0, 1, 2, 3].map (c.policies.sliceOffsets 4 8) = [24, 16, 8, 0] ∧
    inputPair c input false 0 = ⟨⟨1, 0⟩, ⟨2, 0⟩⟩ ∧
    inputPair c input false 1 = ⟨⟨3, 0⟩, ⟨4, 0⟩⟩ ∧
    output.front = [⟨⟨1, 0⟩, ⟨2, 0⟩⟩, ⟨⟨3, 0⟩, ⟨4, 0⟩⟩] ∧
    output.sum = ⟨⟨4, 0⟩, ⟨6, 0⟩⟩ ∧
    columnPublicValues c output =
      [.packed 32 0x01020304, .scalar ⟨4, 0⟩, .scalar ⟨6, 0⟩] := by
  decide


theorem complete_service_delivery (c : ColumnConfig) (hn : 0 < c.size)
    (initial : ColumnInitial) (dv : Nat → Bool) (input : Nat → ColumnInput)
    (t n : Nat) (h : pipeOrigin (columnSumLatency c) (columnTapEnable c dv) t = some n) :
    (executeColumn c initial dv input t).sum =
      foldTree (sumPair c) (columnEventProduct c (input n)) (makeTree c.size) ∧
    columnOrigins c dv t =
      foldTree ColumnTerm.combine (fun i => .input i n) (makeTree c.size) := by
  constructor
  · simp only [executeColumn, (all_tree_common_enable c dv).1]
    apply tree_uniform_service c.addLatency (columnArithmeticLatency c) _ _ _ _
      (fun i u => columnEventProduct c (input u) i) _ (makeTree_uniform _ hn) _ n h
    intro i u v hv
    apply arithmetic_origin_value
    rw [origins_arithmetic, column_tap_latency, tap_enable_matches_child]
    exact hv
  · rw [columnOrigins, (all_tree_common_enable c dv).1]
    apply tree_uniform_service c.addLatency (columnArithmeticLatency c) _ _ _ _
      ColumnTerm.input _ (makeTree_uniform _ hn) _ n h
    intro i u v hv
    exact pipe_at_origin _ _ _ _ _ _ hv

theorem column_service_progress (c : ColumnConfig) (hn : 0 < c.size)
    (initial : ColumnInitial) (dv : Nat → Bool) (input : Nat → ColumnInput)
    (d n t : Nat) (hd : columnSumLatency c = d+1) (he : columnTapEnable c dv n)
    (hlt : n < t) (hc : serviceCount (columnTapEnable c dv) t =
       serviceCount (columnTapEnable c dv) n + (d+1)) :
    (executeColumn c initial dv input t).sum =
      foldTree (sumPair c) (columnEventProduct c (input n)) (makeTree c.size) ∧
    columnOrigins c dv t =
      foldTree ColumnTerm.combine (fun i => .input i n) (makeTree c.size) :=
  complete_service_delivery c hn initial dv input t n (by
    rw [hd]; exact pipeOrigin_progress d _ n t he hlt hc)

theorem combinational_column (c : ColumnConfig) (hn : 0 < c.size)
    (initial : ColumnInitial) (dv : Nat → Bool) (input : Nat → ColumnInput)
    (t : Nat) (hd : columnSumLatency c = 0) :
    (executeColumn c initial dv input t).sum =
      foldTree (sumPair c) (columnEventProduct c (input t)) (makeTree c.size) :=
  (complete_service_delivery c hn initial dv input t t (by rw [hd, pipeOrigin_zero])).1

theorem latency_contract (c : ColumnConfig) :
    columnArithmeticLatency c = (if c.doubled then c.addLatency else 0) + c.multLatency ∧
    columnSumLatency c = (if c.doubled then c.addLatency else 0) + c.multLatency +
      (makeTree c.size).height * c.addLatency := ⟨rfl, rfl⟩

theorem sync_service (c : ColumnConfig) (init : Nat → Bool) (dv sync : Nat → Bool) (t : Nat) :
    treeSync c init dv sync t =
      pipeSpec ((makeTree c.size).height * c.addLatency) init
        (if c.asyncOps then dv else fun _ => true) sync t := by
  rw [treeSync, (all_tree_common_enable c dv).2, pipeOut_contract]

theorem tree_control_contract (c : ColumnConfig) :
    childTree c =
      if 1 < c.size then some
        ⟨(if c.asyncOps then ["dv_in"] else []) ++ ["sync"] ++
          (List.range c.size).map (fun i => "din" ++ toString (i+1)),
         ["sync_out", "dout"], makeTree c.size, c.addLatency, (makeTree c.size).height * c.addLatency,
         (if c.asyncOps then
            if (makeTree c.size).height * c.addLatency = 0 then [.terminate]
            else .sync 2 :: stageEnables (makeTree c.size)
          else []),
         (if c.adderImplementation = "on" then "on" else c.firstStageHdl),
         (c.adderImplementation == "Behavioral"),
         (if c.adderImplementation = "Behavioral" then "Fabric" else c.adderImplementation)⟩
      else none := by
  cases h : c.asyncOps <;> simp [childTree, treeInputs, dvSinks, effectiveFirstStageHdl,
    laterBehavioral, treeHardware, h]

theorem stage_enable_ports (site : TreeSite) (x y : ReductionTree) (i : Nat) :
    stageEnables (.leaf i) = [] ∧
    stageEnables (.delay site x) = .delay site 2 :: stageEnables x ∧
    stageEnables (.add site x y) = .adder site 3 :: (stageEnables x ++ stageEnables y) :=
  ⟨rfl, rfl, rfl⟩

theorem distinct_tree_inputs (n i : Nat) (hi : i < n) :
    (treeInputs n true)[0]? = some "dv_in" ∧
    (treeInputs n true)[1]? = some "sync" ∧
    (treeInputs n true)[i+2]? = some ("din" ++ toString (i+1)) ∧
    (treeInputs n false)[0]? = some "sync" ∧
    (treeInputs n false)[i+1]? = some ("din" ++ toString (i+1)) := by
  simp [treeInputs, hi]

theorem rebuild_inputs (existing names : List String) :
    (inputEdits existing names).1 = existing.filter (fun x => !names.contains x) ∧
    (∀ i, (inputEdits existing names).2[i]? = names[i]?.map (fun x => (x, 1+i))) := by
  refine ⟨rfl, ?_⟩
  intro i
  simp [inputEdits, List.getElem?_zipIdx, Nat.add_comm]

theorem column_dispatch_fields (p : ColumnParams) (q : ColumnPolicies) :
    makeColumnConfig p q =
    { coefficients := p.coefficients
      addLatency := p.addLatency.toNat, multLatency := p.multLatency.toNat
      coeffFormat := ⟨p.coeffBitWidth.toNat, p.coeffBinPt, true⟩
      asyncOps := p.asyncSetting == "on", busInput := p.busSetting == "on"
      doubled := p.doubleSetting == "on"
      inputFormat := ⟨p.inputWidth.toNat, p.inputBinPt, p.inputType == "Signed"⟩
      firstStageHdl := p.firstStageHdl, adderImplementation := p.adderImplementation
      policies := q, coeffClass := p.tags.coeff, requestedAdd := some p.addLatency } := rfl

theorem tap_forwarding (c : ColumnConfig) (i : Nat) :
    tapRequest c i =
    { factor := columnFactor c.coeffClass (c.coefficients[i]?.getD (zeroAt c.coeffFormat.point))
      tags := {factor := if c.coeffClass = "int64" ∨ c.coeffClass = "uint64" then c.coeffClass else "double"}
      addLatency := if c.doubled then c.addLatency else c.requestedAdd.getD c.addLatency
      multLatency := c.multLatency, coeffBitWidth := c.coeffFormat.width
      coeffBinPt := c.coeffFormat.point
      asyncSetting := if c.asyncOps then "on" else "off"
      dblSetting := if c.doubled then "on" else "off" } ∧
    columnTapConfig c i = makeConfig (tapRequest c i) c.policies.tap c.doubled := ⟨rfl, rfl⟩

theorem forwarded_coefficient (c : ColumnConfig) (i : Nat) (x : Fixed)
    (hi : c.coefficients[i]? = some x) (hw : 0 < c.coeffFormat.width) :
    let f := columnFactor c.coeffClass x
    let fmt : WordFormat := ⟨c.coeffFormat.width, c.coeffFormat.point, true⟩
    coeffText (tapRequest c i) = expressionFor c.coeffClass x ∧
    (columnTapConfig c i).coefficient =
      (if needsWords f then applyPrecision (.quantized fmt .nearestAway .saturate) (factorValue f)
       else applyPrecision (.quantized fmt c.policies.tap.coeffRounding c.policies.tap.coeffOverflow)
         (factorValue f)) := by
  dsimp only
  rw [columnTapConfig, coefficient_conversion, coefficient_key_text]
  have hz := Nat.ne_of_gt hw
  simp [tapRequest, laneFactor, hi, hz]
  by_cases hs : c.coeffClass = "int64"
  · simp [expressionFor, columnFactor, hs]
  · by_cases hu : c.coeffClass = "uint64" <;> simp [expressionFor, columnFactor, hs, hu]

theorem selection_contract (ctx : ChildContext) (name : String) :
    let handles := ((ctx.searches name).filter (fun h => h.block && h.parent == ctx.parent)).map SearchHit.handle
    let path := ctx.parent ++ "/" ++ name.replace "/" "//"
    selectChild ctx name =
      match handles.eraseDups with
      | [] => .create path
      | [id] => if ctx.compatible id || (ctx.forceExists && ctx.forceValue) then .configure id
                else .replace id path
      | _ => .multiple := rfl

theorem child_cache_dispatch (ctx : ChildContext) (hash : TapHash) (c : ColumnConfig) (i : Nat) :
    requestTap ctx hash c i =
      match selectChild ctx (tapName i) with
      | .multiple => none
      | .configure id => some (resolveFrontend "fir_tap_async" hash (ctx.cache id) (ctx.existing id)
          (tapRequest c i) c.policies.tap)
      | .create _ | .replace .. => some (resolveFrontend "fir_tap_async" hash {} .empty
          (tapRequest c i) c.policies.tap) := by
  unfold requestTap
  cases selectChild ctx (tapName i) <;> rfl

theorem column_initialization (m : String) (hash : ColumnHash) (old : ColumnCache)
    (existing : ColumnResolved) (p : ColumnParams) (q : ColumnPolicies) (lib done : Bool) :
    initializeColumn m hash old existing p q lib done =
      match planColumn m hash old p with
      | .reject e => ⟨.error e, old, []⟩
      | .retain => ⟨.ok existing, old, []⟩
      | .clear => ⟨.ok .empty, saveColumn hash lib p, [.munge, .invalidate, .deleteLines, .clean, .save]⟩
      | .rebuild d _ =>
        let edits := (if d then [Edit.munge, .delegate] else [.munge]) ++ [.invalidate, .deleteLines, .draw]
        match (if d then resolveDoubleColumn p q else resolveColumnBody p q) with
        | .error e => ⟨.error e, expireColumn old, edits⟩
        | .ok r => if done then ⟨.ok r, saveColumn hash lib p, edits ++ [.clean, .save]⟩
          else ⟨.error .childFailure, expireColumn old, edits⟩ := by
  unfold initializeColumn
  cases planColumn m hash old p with
  | rebuild d args => cases d <;> rfl
  | _ => rfl

theorem clear_stale_column (hash : ColumnHash) (old : ColumnCache) (existing : ColumnResolved)
    (p : ColumnParams) (q : ColumnPolicies) (lib done : Bool)
    (hn : p.nInputs = 0) (he : p.evaluated) (hc : p.countAttributes) (hs : p.emptyChecks)
    (miss : columnHit hash old p = false) :
    initializeColumn "fir_col_async" hash old existing p q lib done =
      ⟨.ok .empty, saveColumn hash lib p, [.munge, .invalidate, .deleteLines, .clean, .save]⟩ ∧
    renderedColumn .empty = ⟨[], [], [], []⟩ := by
  simp [initializeColumn, planColumn, beforeCache, invalidCount, hn, he, hc, hs, miss, drawColumn,
    renderedColumn]

/-- The direct helper never owns a second cache. A validated tap has
    its own independent cache, including on forced template reuse. -/
theorem tap_instance_outcome (ctx : ChildContext) (hash : TapHash) (c : ColumnConfig) (i id : Nat)
    (sel : selectChild ctx (tapName i) = .configure id) :
    let p := tapRequest c i
    let old := ctx.cache id
    requestTap ctx hash c i = some
      (match wordError p with
       | some e => .error e
       | none => if cacheHit hash old p then .ok (ctx.existing id) else resolve p c.policies.tap) := by
  rw [child_cache_dispatch, sel]
  dsimp only
  cases hv : wordError (tapRequest c i) with
  | some e => rw [(validation_precedes_cache hash _ _ _ _ e hv).1]
  | none =>
    cases hh : cacheHit hash (ctx.cache id) (tapRequest c i) with
    | false => rw [(frontend_rebuild hash _ _ _ _ hh).1]; rfl
    | true => rw [(frontend_cache_preserves_existing hash _ _ _ _ hv hh).1]; rfl

theorem new_tap_outcome (ctx : ChildContext) (hash : TapHash) (c : ColumnConfig) (i : Nat)
    (path : String) (id : Nat) (sel : selectChild ctx (tapName i) = .create path ∨
      selectChild ctx (tapName i) = .replace id path) :
    requestTap ctx hash c i = some (resolve (tapRequest c i) c.policies.tap) := by
  have h := (frontend_rebuild hash {} .empty (tapRequest c i) c.policies.tap (by rfl)).1
  rcases sel with hsel | hsel <;> rw [child_cache_dispatch, hsel] <;> exact congrArg some h

theorem positive_width_tap (c : ColumnConfig) (i : Nat) (hw : 0 < c.coeffFormat.width)
    (hv : wordError (tapRequest c i) = none) :
    resolve (tapRequest c i) c.policies.tap = .ok (.active (columnTapConfig c i)) := by
  have hw' : 0 < (tapRequest c i).coeffBitWidth := by simp [tapRequest, hw]
  have hm : ¬(tapRequest c i).multLatency < 0 := by simp [tapRequest]
  have ha : c.doubled → ¬(tapRequest c i).addLatency < 0 := by
    intro hd
    simp [tapRequest, hd]
  have hd : (tapRequest c i).dblSetting = (if c.doubled then "on" else "off") := rfl
  cases h : c.doubled <;>
    simp [resolve, resolveDouble, columnTapConfig, hv, hd, h, resolveBody, hm,
      show (tapRequest c i).coeffBitWidth ≠ 0 by omega,
      show ¬(tapRequest c i).coeffBitWidth < 0 by omega]
  exact Int.le_of_not_gt (ha h)

theorem column_no_stale_hit (hash : ColumnHash) (old : ColumnCache) (p : ColumnParams)
    (stale : old.snapshot ≠ some (columnKey p)) :
    columnHit hash old p = false := (column_miss_iff hash old p).mpr (.inr (.inr (.inl stale)))

theorem clear_after_active_save (hash : ColumnHash) (old next : ColumnParams)
    (ha : old.nInputs ≠ 0) (hz : next.nInputs = 0) :
    columnHit hash (saveColumn hash false old) next = false := by
  apply column_no_stale_hit
  intro eq
  have key : columnKey old = columnKey next := Option.some.inj eq
  have first := congrArg (fun k : ColumnKey => k[2]?) key
  simp [columnKey, callbackArgs, hz] at first
  exact ha first.2


/-- Parent vector validation implies that every actual scalar tap can
    instantiate the accepted Level 0 arithmetic, including split words. -/
theorem validated_tap_active (p : ColumnParams) (q : ColumnPolicies) (i : Nat) (x : Fixed)
    (h : activeError p = none) (hi : p.coefficients[i]? = some x) :
    let c := makeColumnConfig p q
    resolve (tapRequest c i) q.tap = .ok (.active (columnTapConfig c i)) := by
  dsimp only
  rw [active_validation] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  next hwide =>
    have hp : 0 < p.coeffBitWidth := by omega
    apply positive_width_tap
    · simp only [makeColumnConfig]; omega
    by_cases loss : needsWords (columnFactor p.tags.coeff x) = true
    · have ha := (wide_selection p).mpr ⟨x, List.mem_of_getElem? hi, loss⟩
      have bound : p.coeffBitWidth ≤ 4096 := Int.le_of_not_gt (fun hgt => hwide ⟨ha, hgt⟩)
      simp [wordError, tapRequest, laneFactor, makeColumnConfig, hi, loss,
        Int.toNat_of_nonneg (by omega : 0 ≤ p.coeffBitWidth), Int.not_lt.mpr bound,
        show ¬p.coeffBitWidth < 1 by omega]
    · simp [wordError, tapRequest, laneFactor, makeColumnConfig, hi, loss]

theorem redraw_outcome (m : String) (hash : ColumnHash) (old : ColumnCache)
    (existing : ColumnResolved) (p : ColumnParams) (q : ColumnPolicies) (lib : Bool)
    (miss : columnHit hash old p = false) :
    (initializeColumn m hash old existing p q lib true).result = resolveColumn m p q := by
  unfold initializeColumn planColumn resolveColumn
  cases beforeCache m p with
  | some e => rfl
  | none =>
    cases hs : p.emptyChecks
    · rfl
    by_cases hn : p.nInputs = 0
    · simp [miss, hn, drawColumn, onMiss]
    by_cases hd : p.doubleSetting = "on"
    · cases h : resolveDoubleColumn p q <;> simp [miss, hn, hd, drawColumn, onMiss, h]
    · cases h : resolveColumnBody p q <;> simp [miss, hn, hd, drawColumn, onMiss, h]

theorem reuse_outcome (m : String) (hash : ColumnHash) (old : ColumnCache)
    (existing : ColumnResolved) (p : ColumnParams) (q : ColumnPolicies) (lib done : Bool)
    (ok : beforeCache m p = none) (hs : p.emptyChecks) (hit : columnHit hash old p = true) :
    initializeColumn m hash old existing p q lib done = ⟨.ok existing, old, []⟩ := by
  simp [initializeColumn, planColumn, ok, hs, hit, drawColumn]

theorem failed_rebuild_misses (hash nextHash : ColumnHash) (old : ColumnCache) (existing : ColumnResolved)
    (p next : ColumnParams) (q : ColumnPolicies) (lib d : Bool) (args : Args) :
    columnHit nextHash (drawColumn hash old existing p q lib false (.rebuild d args)).cache next = false := by
  simp only [drawColumn]
  split <;> exact (expired_column_misses nextHash old next).2

theorem aligned_service_order (c : ColumnConfig) (dv : Nat → Bool) (s t n m d : Nat)
    (depth : columnSumLatency c = d+1)
    (a : pipeOrigin (columnSumLatency c) (columnTapEnable c dv) s = some n)
    (b : pipeOrigin (columnSumLatency c) (columnTapEnable c dv) t = some m)
    (later : serviceCount (columnTapEnable c dv) s < serviceCount (columnTapEnable c dv) t) :
    n < m := by
  rw [depth] at a b
  exact pipeOrigin_order d _ s t n m a b later

end CasperLean.FirColAsync

namespace CasperLean.FirColAsync
namespace Simulink
open Casper.Simulink

open CasperLean.FirTapAsync

def sideCount (c : ColumnConfig) : Nat := if c.busInput then 1 else 2 * c.size
def count (c : ColumnConfig) : Nat := sideCount c * (if c.doubled then 2 else 1)

def dataTy (c : ColumnConfig) : Casper.HW.Ty :=
  if c.busInput then packed (2 * c.size * c.inputFormat.width)
  else CasperLean.FirTapAsync.Simulink.pin c.inputFormat

def inputs (c : ColumnConfig) : Ports :=
  join (bus (Fin (count c)) (dataTy c)) (bus (Fin c.asyncOps.toNat) flagTy)

def outputs (c : ColumnConfig) (result : WordFormat) : Ports :=
  ⟨Fin (count c + 2), fun i => if i.val < count c then dataTy c
    else CasperLean.FirTapAsync.Simulink.pin result, true⟩

def dv {c : ColumnConfig} (x : Stream (inputs c)) (t : Nat) : Bool :=
  if h : c.asyncOps then ((x t).data (.inr ⟨0, by simp [h]⟩)).getLsbD 0 else true

def encode {c : ColumnConfig} (x : Stream (inputs c)) (t : Nat) : ColumnInput :=
  let raw := fun i => if h : i < count c then ((x t).data (.inl ⟨i, h⟩)).toNat else 0
  let field := fun i => decodeField c.inputFormat (raw i)
  let pair := fun start i => (⟨field (start + 2*i), field (start + 2*i + 1)⟩ : Pair)
  ⟨pair 0, pair (sideCount c), raw 0, raw (sideCount c)⟩

/-- Forward pins precede the sum pair, whose marker advances on the
same enabled clocks as the taps and tree. -/
def frame (c : ColumnConfig) (result : WordFormat) (y : List PublicValue) (pulse : Bool) :
    PortFrame (outputs c result) :=
  ⟨fun i => match y[i.val]? with
    | some (.scalar v) => BitVec.ofInt _ (rescaleCode .truncate v ((outputs c result).ty i).bp)
    | some (.packed _ bits) => BitVec.ofNat _ bits
    | none => 0, pulse⟩

def block (c : ColumnConfig) (init : ColumnInitial) (result : WordFormat) :
    SimulinkBlock (inputs c) (outputs c result) :=
  ⟨fun x t => frame c result (runColumnFamily (.active c) init (dv x) (encode x) t)
    (pipeOut (columnSumLatency c) (fun _ => false) (columnTapEnable c (dv x)) (pulses x) t)⟩

theorem spec (c : ColumnConfig) (init : ColumnInitial) (result : WordFormat) :
    Spec (block c init result) (fun x t =>
      frame c result (columnFamilySpec (.active c) init (dv x) (encode x) t)
        (pipeSpec (columnSumLatency c) (fun _ => false) (columnTapEnable c (dv x)) (pulses x) t)) := by
  intro x
  funext t
  simp only [block, family_contract, pipeOut_contract]

theorem sync (c : ColumnConfig) (init : ColumnInitial) (result : WordFormat)
    (h : c.asyncOps = false) : SyncContract (block c init result) (columnSumLatency c) := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  change pipeOut _ _ (columnTapEnable c (dv x)) (pulses x) = _
  rw [show columnTapEnable c (dv x) = fun _ => true by funext t; simp [columnTapEnable, h]]
  exact CasperLean.FirTapAsync.Simulink.pipe_shift _ _

end Simulink
end CasperLean.FirColAsync
