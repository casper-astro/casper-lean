import CasperLean.Blocks.FirTapAsyncProperties

/-!
# FIR-column pairwise reduction

This module models the fixed-point child topology in `adder_tree_init.m`: each
round pairs adjacent inputs and carries an odd final input through an enabled
delay. Adders and odd delays share the same service history. A
site identifies its zero-based round and position within that round. Arithmetic
is an explicit executable primitive parameter; the column instantiates it with
the fully resolved fixed-point operation, including its precision policy.

The executable evaluator uses clock-recursive shift registers. Its independent
specification uses input-side service histories. The symbolic evaluator retains
the identity of every contributing input clock, even when payloads coincide.
-/

namespace CasperLean.FirColAsync

open CasperLean.FirTapAsync

universe u v

abbrev TreeSite := Nat × Nat

inductive ReductionTree where
  | leaf (lane : Nat)
  | delay (site : TreeSite) (child : ReductionTree)
  | add (site : TreeSite) (left right : ReductionTree)
  deriving DecidableEq, Repr

def ReductionTree.leaves : ReductionTree → List Nat
  | .leaf i => [i]
  | .delay _ child => child.leaves
  | .add _ left right => left.leaves ++ right.leaves

def ReductionTree.height : ReductionTree → Nat
  | .leaf _ => 0
  | .delay _ child => child.height + 1
  | .add _ left right => max left.height right.height + 1

def ReductionTree.addCount : ReductionTree → Nat
  | .leaf _ => 0
  | .delay _ child => child.addCount
  | .add _ left right => left.addCount + right.addCount + 1

def forestLeaves (forest : List ReductionTree) : List Nat :=
  forest.flatMap ReductionTree.leaves

/-- The literal adjacent-pair/odd-tail loop of the fixed-point initializer. -/
def pairRound (stage index : Nat) : List ReductionTree → List ReductionTree
  | [] => []
  | [a] => [.delay (stage, index) a]
  | a :: b :: rest => .add (stage, index) a b :: pairRound stage (index + 1) rest

theorem pairRound_length_le (stage index : Nat) (xs : List ReductionTree) :
    (pairRound stage index xs).length ≤ xs.length := by
  match xs with
  | [] => simp [pairRound]
  | [a] => simp [pairRound]
  | a :: b :: rest =>
      have ih := pairRound_length_le stage (index + 1) rest
      simp only [pairRound, List.length_cons]
      omega
termination_by xs.length

theorem pairRound_length_lt (stage index : Nat) (xs : List ReductionTree)
    (h : 1 < xs.length) : (pairRound stage index xs).length < xs.length := by
  match xs with
  | [] => simp at h
  | [a] => simp at h
  | a :: b :: rest =>
      have ih := pairRound_length_le stage (index + 1) rest
      simp only [pairRound, List.length_cons]
      omega

theorem pairRound_nonempty (stage index : Nat) (xs : List ReductionTree)
    (h : xs ≠ []) : pairRound stage index xs ≠ [] := by
  match xs with
  | [] => exact False.elim (h rfl)
  | [a] => simp [pairRound]
  | a :: b :: rest => simp [pairRound]

theorem pairRound_leaves (stage index : Nat) (xs : List ReductionTree) :
    forestLeaves (pairRound stage index xs) = forestLeaves xs := by
  match xs with
  | [] => rfl
  | [a] => simp [pairRound, forestLeaves, ReductionTree.leaves]
  | a :: b :: rest =>
      have ih := pairRound_leaves stage (index + 1) rest
      simp only [pairRound, forestLeaves, List.flatMap_cons,
        ReductionTree.leaves] at ih ⊢
      rw [ih, List.append_assoc]
termination_by xs.length

/-- Fuel is only a structural recursion bound. Each nonterminal round strictly
reduces the forest length, so `n` rounds suffice for every `n`-lane column. -/
def reduceForest : Nat → Nat → List ReductionTree → List ReductionTree
  | 0, _, xs => xs
  | fuel + 1, stage, xs =>
      if xs.length ≤ 1 then xs
      else reduceForest fuel (stage + 1) (pairRound stage 0 xs)

theorem reduceForest_leaves (fuel stage : Nat) (xs : List ReductionTree) :
    forestLeaves (reduceForest fuel stage xs) = forestLeaves xs := by
  induction fuel generalizing stage xs with
  | zero => rfl
  | succ fuel ih =>
      simp only [reduceForest]
      split
      · rfl
      · rw [ih, pairRound_leaves]

theorem reduceForest_length_le_one (fuel stage : Nat) (xs : List ReductionTree)
    (h : xs.length ≤ fuel + 1) : (reduceForest fuel stage xs).length ≤ 1 := by
  induction fuel generalizing stage xs with
  | zero => simpa [reduceForest] using h
  | succ fuel ih =>
      by_cases hs : xs.length ≤ 1
      · simp [reduceForest, hs]
      · have hr := pairRound_length_lt stage 0 xs (by omega)
        simpa [reduceForest, hs] using
          ih (stage + 1) (pairRound stage 0 xs) (by omega)

theorem reduceForest_nonempty (fuel stage : Nat) (xs : List ReductionTree)
    (h : xs ≠ []) : reduceForest fuel stage xs ≠ [] := by
  induction fuel generalizing stage xs with
  | zero => exact h
  | succ fuel ih =>
      simp only [reduceForest]
      split
      · exact h
      · exact ih _ _ (pairRound_nonempty _ _ _ h)

def generatedForest (n : Nat) : List ReductionTree :=
  reduceForest n 0 ((List.range n).map ReductionTree.leaf)

def generatedTree (n : Nat) : Option ReductionTree := (generatedForest n).head?

/-- A convenient total accessor. The zero-input family is handled separately
by the column resolver; no zero-input behavior is asserted for this accessor. -/
def makeTree (n : Nat) : ReductionTree := (generatedTree n).getD (.leaf 0)

theorem generatedForest_leaves (n : Nat) :
    forestLeaves (generatedForest n) = List.range n := by
  rw [generatedForest, reduceForest_leaves]
  simp [forestLeaves, List.flatMap_map, ReductionTree.leaves]

theorem generatedForest_singleton (n : Nat) (hn : 0 < n) :
    ∃ tree, generatedForest n = [tree] ∧ tree.leaves = List.range n := by
  have hb : (generatedForest n).length ≤ 1 := by
    apply reduceForest_length_le_one
    simp
  have hne : generatedForest n ≠ [] := by
    apply reduceForest_nonempty
    intro he
    have hl := congrArg List.length he
    simp at hl
    omega
  have ho := generatedForest_leaves n
  cases hf : generatedForest n with
  | nil => simp_all
  | cons tree rest =>
      have hr : rest = [] := by
        cases rest with
        | nil => rfl
        | cons a tail => simp [hf] at hb
      subst rest
      refine ⟨tree, by simp, ?_⟩
      simpa [hf, forestLeaves] using ho

theorem generatedTree_complete (n : Nat) (hn : 0 < n) :
    ∃ tree, generatedTree n = some tree ∧ tree.leaves = List.range n := by
  obtain ⟨tree, ht, hl⟩ := generatedForest_singleton n hn
  exact ⟨tree, by simp [generatedTree, ht], hl⟩

theorem makeTree_leaves (n : Nat) (hn : 0 < n) :
    (makeTree n).leaves = List.range n := by
  obtain ⟨tree, ht, hl⟩ := generatedTree_complete n hn
  simpa [makeTree, ht] using hl

theorem makeTree_leaf_count (n : Nat) (hn : 0 < n) :
    (makeTree n).leaves.length = n := by
  simp [makeTree_leaves n hn]

theorem ReductionTree.addCount_leaves (tree : ReductionTree) :
    tree.addCount + 1 = tree.leaves.length := by
  induction tree with
  | leaf i => rfl
  | delay site child ih => exact ih
  | add site left right ihl ihr =>
      simp only [addCount, leaves, List.length_append]
      omega

theorem makeTree_adder_count (n : Nat) (hn : 0 < n) :
    (makeTree n).addCount = n - 1 := by
  have h := ReductionTree.addCount_leaves (makeTree n)
  rw [makeTree_leaf_count n hn] at h
  omega

/-- Odd-tail delays keep all root-to-leaf paths at the same number of rounds. -/
inductive UniformTree : Nat → ReductionTree → Prop where
  | leaf (lane : Nat) : UniformTree 0 (.leaf lane)
  | delay (site : TreeSite) {k : Nat} {child : ReductionTree} :
      UniformTree k child → UniformTree (k + 1) (.delay site child)
  | add (site : TreeSite) {k : Nat} {left right : ReductionTree} :
      UniformTree k left → UniformTree k right → UniformTree (k + 1) (.add site left right)

theorem UniformTree.height_eq {k : Nat} {tree : ReductionTree}
    (h : UniformTree k tree) : tree.height = k := by
  induction h with
  | leaf i => rfl
  | delay site hc ih => simp [ReductionTree.height, ih]
  | add site hl hr ihl ihr => simp [ReductionTree.height, ihl, ihr]

theorem pairRound_uniform (stage index k : Nat) (xs : List ReductionTree)
    (h : ∀ x ∈ xs, UniformTree k x) :
    ∀ x ∈ pairRound stage index xs, UniformTree (k + 1) x := by
  match xs with
  | [] => simp [pairRound]
  | [a] =>
      intro x hx
      have he : x = .delay (stage, index) a := by simpa [pairRound] using hx
      subst x
      exact .delay _ (h a (by simp))
  | a :: b :: rest =>
      intro x hx
      have hh : x = .add (stage, index) a b ∨ x ∈ pairRound stage (index + 1) rest := by
        simpa [pairRound] using hx
      rcases hh with rfl | hr
      · exact .add _ (h a (by simp)) (h b (by simp))
      · exact pairRound_uniform stage (index + 1) k rest
          (fun y hy => h y (by simp [hy])) x hr
termination_by xs.length

theorem reduceForest_uniform (fuel stage k : Nat) (xs : List ReductionTree)
    (h : ∀ x ∈ xs, UniformTree k x) :
    ∃ level, ∀ x ∈ reduceForest fuel stage xs, UniformTree level x := by
  induction fuel generalizing stage k xs with
  | zero => exact ⟨k, h⟩
  | succ fuel ih =>
      by_cases hs : xs.length ≤ 1
      · exact ⟨k, by simpa [reduceForest, hs] using h⟩
      · simpa [reduceForest, hs] using
          ih (stage + 1) (k + 1) (pairRound stage 0 xs) (pairRound_uniform stage 0 k xs h)

theorem makeTree_uniform (n : Nat) (hn : 0 < n) :
    UniformTree (makeTree n).height (makeTree n) := by
  obtain ⟨tree, hf, _⟩ := generatedForest_singleton n hn
  have hm : makeTree n = tree := by simp [makeTree, generatedTree, hf]
  obtain ⟨level, hl⟩ := reduceForest_uniform n 0 0
    ((List.range n).map ReductionTree.leaf) (by
      intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact .leaf i)
  have hu : UniformTree level tree := by
    apply hl tree
    change tree ∈ generatedForest n
    simp [hf]
  rw [hm, hu.height_eq]
  exact hu

/-- Actual recursive circuit evaluation: `pipeOut` executes clock-indexed
register transitions; all node state and zero-latency cases are retained. -/
def executeTree (latency : Nat) (initial : TreeSite → Nat → α)
    (op : TreeSite → α → α → α) (enable : Nat → Bool)
    (input : Nat → Nat → α) : ReductionTree → Nat → α
  | .leaf i, t => input i t
  | .delay site child, t =>
      pipeOut latency (initial site) enable
        (executeTree latency initial op enable input child) t
  | .add site left right, t =>
      pipeOut latency (initial site) enable
        (fun u => op site (executeTree latency initial op enable input left u)
          (executeTree latency initial op enable input right u)) t

/-- Independent input-side history specification. No call to `executeTree`
or to `pipeOut` occurs in this definition. -/
def treeSpec (latency : Nat) (initial : TreeSite → Nat → α)
    (op : TreeSite → α → α → α) (enable : Nat → Bool)
    (input : Nat → Nat → α) : ReductionTree → Nat → α
  | .leaf i, t => input i t
  | .delay site child, t =>
      pipeSpec latency (initial site) enable
        (treeSpec latency initial op enable input child) t
  | .add site left right, t =>
      pipeSpec latency (initial site) enable
        (fun u => op site (treeSpec latency initial op enable input left u)
          (treeSpec latency initial op enable input right u)) t

theorem executeTree_contract (latency : Nat) (initial : TreeSite → Nat → α)
    (op : TreeSite → α → α → α) (enable : Nat → Bool)
    (input : Nat → Nat → α) (tree : ReductionTree) (t : Nat) :
    executeTree latency initial op enable input tree t =
      treeSpec latency initial op enable input tree t := by
  induction tree generalizing t with
  | leaf i => rfl
  | delay site child ih =>
      have hc : executeTree latency initial op enable input child =
          treeSpec latency initial op enable input child := funext ih
      simp only [executeTree, treeSpec, pipeOut_contract, hc]
  | add site left right ihl ihr =>
      simp only [executeTree, treeSpec, pipeOut_contract, ihl, ihr]

theorem generatedTree_contract (n latency : Nat) (initial : TreeSite → Nat → α)
    (op : TreeSite → α → α → α) (enable : Nat → Bool)
    (input : Nat → Nat → α) (t : Nat) :
    executeTree latency initial op enable input (makeTree n) t =
      treeSpec latency initial op enable input (makeTree n) t :=
  executeTree_contract latency initial op enable input (makeTree n) t

/-- Every internal register, including startup slots beyond the current
pipeline fill, has an input-history description. -/
def nodeState (latency : Nat) (initial : TreeSite → Nat → α)
    (op : TreeSite → α → α → α) (enable : Nat → Bool)
    (input : Nat → Nat → α) : ReductionTree → Nat → Nat → Option α
  | .leaf _, _, _ => none
  | .delay site child, t, k => some
      (pipeState (initial site) enable
        (executeTree latency initial op enable input child) t k)
  | .add site left right, t, k => some
      (pipeState (initial site) enable
        (fun u => op site (executeTree latency initial op enable input left u)
          (executeTree latency initial op enable input right u)) t k)

def nodeStateSpec (latency : Nat) (initial : TreeSite → Nat → α)
    (op : TreeSite → α → α → α) (enable : Nat → Bool)
    (input : Nat → Nat → α) : ReductionTree → Nat → Nat → Option α
  | .leaf _, _, _ => none
  | .delay site child, t, k => some
      (historyRead (initial site) (treeSpec latency initial op enable input child)
        (serviceHistory enable t) k)
  | .add site left right, t, k => some
      (historyRead (initial site)
        (fun u => op site (treeSpec latency initial op enable input left u)
          (treeSpec latency initial op enable input right u))
        (serviceHistory enable t) k)

theorem nodeState_contract (latency : Nat) (initial : TreeSite → Nat → α)
    (op : TreeSite → α → α → α) (enable : Nat → Bool)
    (input : Nat → Nat → α) (tree : ReductionTree) (t k : Nat) :
    nodeState latency initial op enable input tree t k =
      nodeStateSpec latency initial op enable input tree t k := by
  have hc : executeTree latency initial op enable input =
      treeSpec latency initial op enable input := by
    funext child u
    exact executeTree_contract latency initial op enable input child u
  cases tree <;>
    simp only [nodeState, nodeStateSpec, pipeState_contract, hc]

theorem executeTree_prefix (latency : Nat) (initial : TreeSite → Nat → α)
    (op : TreeSite → α → α → α) (enable enable' : Nat → Bool)
    (input input' : Nat → Nat → α) (tree : ReductionTree) (t : Nat)
    (he : ∀ u, u < t → enable u = enable' u)
    (hx : ∀ i u, u ≤ t → input i u = input' i u) :
    executeTree latency initial op enable input tree t =
      executeTree latency initial op enable' input' tree t := by
  induction tree generalizing t with
  | leaf i => exact hx i t (Nat.le_refl _)
  | delay site child ih =>
      apply pipeOut_prefix
      · exact he
      · intro u hu
        exact ih u (fun v hv => he v (by omega)) (fun i v hv => hx i v (by omega))
  | add site left right ihl ihr =>
      apply pipeOut_prefix
      · exact he
      · intro u hu
        rw [ihl u (fun v hv => he v (by omega)) (fun i v hv => hx i v (by omega)),
          ihr u (fun v hv => he v (by omega)) (fun i v hv => hx i v (by omega))]

def foldTree (op : TreeSite → α → α → α) (input : Nat → α) : ReductionTree → α
  | .leaf i => input i
  | .delay _ child => foldTree op input child
  | .add site left right => op site (foldTree op input left) (foldTree op input right)

/-- On continuous service, every leaf of a levelled tree is from exactly the
same input clock; this is stronger than an equality of summed payloads. -/
theorem executeTree_uniform_all_true (latency : Nat) (initial : TreeSite → Nat → α)
    (op : TreeSite → α → α → α) (input : Nat → Nat → α)
    {level : Nat} {tree : ReductionTree} (h : UniformTree level tree) (t : Nat) :
    executeTree latency initial op (fun _ => true) input tree (t + level * latency) =
      foldTree op (fun i => input i t) tree := by
  induction h with
  | leaf i => simp [executeTree, foldTree]
  | @delay site k child hc ih =>
      simp only [executeTree, foldTree, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
      rw [pipeOut_always_exact]
      exact ih
  | @add site k left right hl hr ihl ihr =>
      simp only [executeTree, foldTree, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
      rw [pipeOut_always_exact, ihl, ihr]

theorem generatedTree_all_true (n latency : Nat) (hn : 0 < n)
    (initial : TreeSite → Nat → α) (op : TreeSite → α → α → α)
    (input : Nat → Nat → α) (t : Nat) :
    executeTree latency initial op (fun _ => true) input (makeTree n)
      (t + (makeTree n).height * latency) =
      foldTree op (fun i => input i t) (makeTree n) :=
  executeTree_uniform_all_true latency initial op input (makeTree_uniform n hn) t

theorem pipeOut_always_at (latency : Nat) (initial : Nat → α)
    (input : Nat → α) (t : Nat) (h : latency ≤ t) :
    pipeOut latency initial (fun _ => true) input t = input (t - latency) := by
  have he : t = (t - latency) + latency := by omega
  calc
    pipeOut latency initial (fun _ => true) input t =
        pipeOut latency initial (fun _ => true) input ((t - latency) + latency) :=
      congrArg (fun u => pipeOut latency initial (fun _ => true) input u) he
    _ = input (t - latency) := pipeOut_always_exact latency initial input (t - latency)

/-- Continuous service is a useful, satisfiable witness for every topology and
latency: arbitrary initialization is flushed after `height * latency` clocks. -/
theorem executeTree_constant_progress (latency : Nat) (initial : TreeSite → Nat → α)
    (op : TreeSite → α → α → α) (payload : Nat → α)
    (tree : ReductionTree) (t : Nat) (ht : tree.height * latency ≤ t) :
    executeTree latency initial op (fun _ => true) (fun i _ => payload i) tree t =
      foldTree op payload tree := by
  induction tree generalizing t with
  | leaf i => rfl
  | delay site child ih =>
      have hb : child.height * latency + latency ≤ t := by
        simpa [ReductionTree.height, Nat.add_mul] using ht
      simp only [executeTree, foldTree]
      rw [pipeOut_always_at latency _ _ t (by omega)]
      exact ih (t - latency) (by omega)
  | add site left right ihl ihr =>
      have hb : max left.height right.height * latency + latency ≤ t := by
        simpa [ReductionTree.height, Nat.add_mul] using ht
      have hl := Nat.mul_le_mul_right latency (Nat.le_max_left left.height right.height)
      have hr := Nat.mul_le_mul_right latency (Nat.le_max_right left.height right.height)
      simp only [executeTree, foldTree]
      rw [pipeOut_always_at latency _ _ t (by omega),
        ihl (t - latency) (by omega), ihr (t - latency) (by omega)]

theorem executeTree_map (f : α → β) (latency : Nat)
    (initial : TreeSite → Nat → α) (op : TreeSite → α → α → α)
    (mappedOp : TreeSite → β → β → β)
    (hm : ∀ site a b, mappedOp site (f a) (f b) = f (op site a b))
    (enable : Nat → Bool) (input : Nat → Nat → α)
    (tree : ReductionTree) (t : Nat) :
    executeTree latency (fun site k => f (initial site k)) mappedOp enable
      (fun i u => f (input i u)) tree t =
      f (executeTree latency initial op enable input tree t) := by
  induction tree generalizing t with
  | leaf i => rfl
  | delay site child ih =>
      have hc :
          executeTree latency (fun site k => f (initial site k)) mappedOp enable
            (fun i u => f (input i u)) child =
          fun u => f (executeTree latency initial op enable input child u) := funext ih
      simp only [executeTree, hc, pipeOut_map]
  | add site left right ihl ihr =>
      simp only [executeTree, ihl, ihr, hm, pipeOut_map]

inductive SourceTerm where
  | input (lane clock : Nat)
  | initial (site : TreeSite) (slot : Nat)
  | combine (site : TreeSite) (left right : SourceTerm)
  deriving DecidableEq, Repr

def interpretTerm (initial : TreeSite → Nat → α)
    (op : TreeSite → α → α → α) (input : Nat → Nat → α) : SourceTerm → α
  | .input i t => input i t
  | .initial site k => initial site k
  | .combine site left right =>
      op site (interpretTerm initial op input left) (interpretTerm initial op input right)

/-- Executable provenance has unique lane/clock labels, not payload equality. -/
def treeOrigins (latency : Nat) (enable : Nat → Bool)
    (tree : ReductionTree) (t : Nat) : SourceTerm :=
  executeTree latency SourceTerm.initial SourceTerm.combine enable SourceTerm.input tree t

/-- Exact numerical and initialization provenance for every finite history.
This includes held outputs and incomplete pipeline fill. -/
theorem treeOrigins_value (latency : Nat) (initial : TreeSite → Nat → α)
    (op : TreeSite → α → α → α) (enable : Nat → Bool)
    (input : Nat → Nat → α) (tree : ReductionTree) (t : Nat) :
    executeTree latency initial op enable input tree t =
      interpretTerm initial op input (treeOrigins latency enable tree t) := by
  exact executeTree_map (interpretTerm initial op input) latency SourceTerm.initial
    SourceTerm.combine op (fun _ _ _ => rfl) enable SourceTerm.input tree t

def SourceTerm.lanes : SourceTerm → List Nat
  | .input i _ => [i]
  | .initial _ _ => []
  | .combine _ left right => left.lanes ++ right.lanes

theorem historyRead_preserves (P : α → Prop) (initial : Nat → α)
    (input : Nat → α) (hinit : ∀ k, P (initial k)) (hin : ∀ t, P (input t))
    (history : List Nat) (k : Nat) : P (historyRead initial input history k) := by
  induction history generalizing k with
  | nil => exact hinit k
  | cons t rest ih =>
      cases k with
      | zero => exact hin t
      | succ k => exact ih k

theorem pipeOut_preserves (P : α → Prop) (latency : Nat) (initial : Nat → α)
    (enable : Nat → Bool) (input : Nat → α)
    (hinit : ∀ k, P (initial k)) (hin : ∀ t, P (input t)) (t : Nat) :
    P (pipeOut latency initial enable input t) := by
  rw [pipeOut_contract]
  cases latency with
  | zero => exact hin t
  | succ d => exact historyRead_preserves P initial input hinit hin _ d

/-- At every clock, startup may replace contributions by initial state, but
input lanes cannot be duplicated or reordered by any enable history. -/
theorem treeOrigins_lanes_sublist (latency : Nat) (enable : Nat → Bool)
    (tree : ReductionTree) (t : Nat) :
    (treeOrigins latency enable tree t).lanes.Sublist tree.leaves := by
  induction tree generalizing t with
  | leaf i => exact List.Sublist.refl _
  | delay site child ih =>
      apply pipeOut_preserves (fun x : SourceTerm => x.lanes.Sublist child.leaves)
      · intro k; exact List.nil_sublist _
      · exact ih
  | add site left right ihl ihr =>
      change (pipeOut latency (SourceTerm.initial site) enable
        (fun u => SourceTerm.combine site (treeOrigins latency enable left u)
          (treeOrigins latency enable right u)) t).lanes.Sublist
        (left.leaves ++ right.leaves)
      apply pipeOut_preserves
        (fun x : SourceTerm => x.lanes.Sublist (left.leaves ++ right.leaves))
      · intro k; exact List.nil_sublist _
      · intro u
        exact List.Sublist.append (ihl u) (ihr u)

theorem generatedTree_origin_order (n latency : Nat) (hn : 0 < n)
    (enable : Nat → Bool) (t : Nat) :
    (treeOrigins latency enable (makeTree n) t).lanes.Sublist (List.range n) := by
  rw [← makeTree_leaves n hn]
  exact treeOrigins_lanes_sublist latency enable (makeTree n) t

def threeLaneStall (t : Nat) : Bool := decide (t ≠ 1)

/-- Source topology of the smallest odd tree: two enabled additions and one
enabled delay. -/
theorem generated_three_topology : makeTree 3 =
    .add (1, 0) (.add (0, 0) (.leaf 0) (.leaf 1)) (.delay (0, 1) (.leaf 2)) := by
  decide

/-- One stalled clock holds the odd lane with both paired lanes. -/
theorem three_lane_aligned_clocks :
    treeOrigins 1 threeLaneStall (makeTree 3) 3 =
      .combine (1, 0)
        (.combine (0, 0) (.input 0 0) (.input 1 0)) (.input 2 0) := by
  decide

/-- The ungated tree uses a uniform input clock despite the unused stall input. -/
theorem three_lane_continuous_clocks :
    treeOrigins 1 (fun _ => true) (makeTree 3) 3 =
      .combine (1, 0)
        (.combine (0, 0) (.input 0 1) (.input 1 1)) (.input 2 1) := by
  decide

/-- Zero-latency adders and odd-tail delays are combinational, even when their
enable is low. -/
theorem executeTree_zero_latency (initial : TreeSite → Nat → α)
    (op : TreeSite → α → α → α) (enable : Nat → Bool)
    (input : Nat → Nat → α) (tree : ReductionTree) (t : Nat) :
    executeTree 0 initial op enable input tree t = foldTree op (fun i => input i t) tree := by
  induction tree with
  | leaf i => rfl
  | delay site child ih => exact ih
  | add site left right ihl ihr => simp only [executeTree, pipeOut, foldTree, ihl, ihr]


theorem pairing_inventory (stage i : Nat) (a b : ReductionTree) (xs : List ReductionTree) :
    pairRound stage i [] = [] ∧
    pairRound stage i [a] = [.delay (stage, i) a] ∧
    pairRound stage i (a :: b :: xs) =
      .add (stage, i) a b :: pairRound stage (i+1) xs := by simp [pairRound]

theorem pairRound_count (stage i : Nat) (xs : List ReductionTree) :
    (pairRound stage i xs).length = (xs.length + 1) / 2 := by
  match xs with
  | [] => rfl
  | [a] => simp [pairRound]
  | a :: b :: rest =>
    simp only [pairRound, List.length_cons, pairRound_count stage (i+1) rest]
    omega
termination_by xs.length

/-- Characterize nextpow2 by its least-exponent property. -/
theorem forest_depth (fuel stage k : Nat) (xs : List ReductionTree)
    (_hs : 0 < xs.length) (hb : xs.length ≤ fuel + 1)
    (hu : ∀ x ∈ xs, UniformTree k x)
    (tree : ReductionTree) (ht : reduceForest fuel stage xs = [tree]) (d : Nat) :
    k ≤ tree.height ∧ (tree.height ≤ k + d ↔ xs.length ≤ 2 ^ d) := by
  by_cases small : xs.length ≤ 1
  · have eq : xs = [tree] := by cases fuel <;> simpa [reduceForest, small] using ht
    rw [(hu _ (by simp [eq] : tree ∈ xs)).height_eq]
    refine ⟨Nat.le_refl _, ?_⟩
    exact iff_of_true (by omega) (Nat.le_trans small (Nat.pow_pos (by decide)))
  cases fuel with
  | zero => omega
  | succ f =>
    simp only [reduceForest, ite_eq_right small] at ht
    have r := forest_depth f (stage+1) (k+1) (pairRound stage 0 xs)
      (by rw [pairRound_count]; omega) (by rw [pairRound_count]; omega)
      (pairRound_uniform stage 0 k xs hu) tree ht
    have lower := (r 0).1
    refine ⟨by omega, ?_⟩
    cases d with
    | zero => simp only [Nat.pow_zero]; omega
    | succ d =>
      rw [Nat.pow_succ]
      have h := (r d).2
      rw [pairRound_count] at h
      omega
termination_by fuel

theorem tree_depth_nextpow2 (n : Nat) (hn : 0 < n) (d : Nat) :
    (makeTree n).height ≤ d ↔ n ≤ 2 ^ d := by
  obtain ⟨tree, hf, _⟩ := generatedForest_singleton n hn
  have hm : makeTree n = tree := by simp [makeTree, generatedTree, hf]
  rw [hm]
  simpa using (forest_depth n 0 0 ((List.range n).map ReductionTree.leaf)
    (by simpa using hn) (by simp) (by
      intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact .leaf i) tree hf d).2

theorem pipe_at_origin (depth : Nat) (init : Nat → α) (en : Nat → Bool)
    (input : Nat → α) (t n : Nat) (h : pipeOrigin depth en t = some n) :
    pipeOut depth init en input t = input n := by
  cases depth with
  | zero => rw [pipeOrigin_zero, Option.some.injEq] at h; subst t; rfl
  | succ d => exact pipeOut_origin d init en input t n h

theorem origin_split (a b : Nat) (en : Nat → Bool) (t n : Nat)
    (h : pipeOrigin (a + b) en t = some n) :
    ∃ u, pipeOrigin b en t = some u ∧ pipeOrigin a en u = some n := by
  have hc : pipeOut b (fun _ => none) en (pipeOrigin a en) t = some n := by
    unfold pipeOrigin at *
    rw [pipeOut_compose, pipeConcatInit_constant, h]
  cases he : pipeOrigin b en t with
  | some u =>
    rw [pipe_at_origin _ _ _ _ _ _ he] at hc
    exact ⟨u, rfl, hc⟩
  | none =>
    cases b with
    | zero => simp [pipeOrigin_zero] at he
    | succ b =>
      rw [pipeOut_startup _ _ _ _ _ ((pipeOrigin_startup_iff _ _ _).mp he)] at hc
      contradiction

/-- Include arbitrary common pipeline depth before the tree, in particular
    the tap pre-adder and multiplier. Even symbolic identities obey this law. -/
theorem tree_uniform_service (latency pre : Nat) (initial : TreeSite → Nat → α)
    (op : TreeSite → α → α → α) (en : Nat → Bool) (input : Nat → Nat → α)
    (payload : Nat → Nat → α)
    (leaf : ∀ i t n, pipeOrigin pre en t = some n → input i t = payload i n)
    {k : Nat} {tree : ReductionTree} (hu : UniformTree k tree) (t n : Nat)
    (h : pipeOrigin (pre + k * latency) en t = some n) :
    executeTree latency initial op en input tree t =
      foldTree op (fun i => payload i n) tree := by
  induction hu generalizing t with
  | leaf i => exact leaf i t n (by simpa using h)
  | delay site hc ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc] at h
    obtain ⟨u, hout, hin⟩ := origin_split _ _ _ _ _ h
    rw [executeTree, pipe_at_origin _ _ _ _ _ _ hout]
    exact ih u hin
  | add site hl hr ihl ihr =>
    rw [Nat.succ_mul, ← Nat.add_assoc] at h
    obtain ⟨u, hout, hin⟩ := origin_split _ _ _ _ _ h
    rw [executeTree, pipe_at_origin _ _ _ _ _ _ hout, foldTree, ihl u hin, ihr u hin]

end CasperLean.FirColAsync
