import CasperLean.Blocks.FirColContract
import CasperLean.Blocks.FirTapHistory
import CasperLean.Blocks.AdderTreeSource

/-!
# fir_col finite state and ordered event histories

Each tap pipeline, full-precision Add, and odd-tail Delay has an explicit finite
shift state. Their composition refines the actual hierarchical evaluator.
The instrumentation below accompanies that same drawn pairwise reduction: Add
concatenates its left and right event lists; Delay preserves their order. Every
primitive retains the evaluator's current-presence and historical-presence
guards. Present startup zeros carry an empty event list.

An event identifies an input index, real/imaginary lane, and input clock; its
identity is independent of its numeric payload and coefficient. No extra
physical valid, reset, enable, or provenance port is asserted.
-/

namespace Casper.FirCol

open Casper.HW Casper.Fixed Casper.Blocks
open Casper.Blocks.AdderTreeFamily

/-! ## Explicit finite register states -/

def cellState {α : Type} (capacity : Nat) (input : Nat → Option α)
    (clock : Nat) : FirTap.PipelineState α :=
  FirTap.pipelineState capacity input clock

theorem cell_initial {α : Type} (capacity : Nat) (input : Nat → Option α)
    (cell : Nat) : cellState capacity input 0 cell = none := rfl

theorem cell_transition {α : Type} (capacity : Nat) (input : Nat → Option α)
    (clock : Nat) : cellState capacity input (clock + 1) =
      FirTap.pipelineStep capacity (input clock) (cellState capacity input clock) := rfl

theorem cell_history {α : Type} (capacity : Nat) (input : Nat → Option α)
    (clock cell : Nat) : cellState capacity input clock cell =
      if cell < capacity ∧ cell < clock then input (clock - 1 - cell) else none :=
  FirTap.pipeline_state_contract capacity input clock cell

theorem cell_capacity {α : Type} (capacity : Nat) (input : Nat → Option α)
    (clock cell : Nat) (h : capacity ≤ cell) :
    cellState capacity input clock cell = none :=
  FirTap.pipeline_capacity capacity input clock cell h

theorem cell_prefix_consistency {α : Type} (capacity : Nat)
    (input other : Nat → Option α) (clock : Nat)
    (h : ∀ t < clock, input t = other t) :
    cellState capacity input clock = cellState capacity other clock :=
  FirTap.pipeline_prefix_consistent capacity input other clock h

/-- The combinational result entering one drawn full-precision Add pipeline. -/
def addInput (left right : Stream) (t : Nat) : Option TV := do
  let a ← left t
  let b ← right t
  pure (Prim.addFullEval false a b)

def statefulAdd (latency : Nat) (left right : Stream) : Stream :=
  FirTap.pipelineOutput latency id (addInput left right)

def statefulDelay (latency : Nat) (input : Stream) : Stream :=
  FirTap.pipelineOutput latency id input

def statefulProduct (c : Config) (r : TapInheritance) (x : Inputs)
    (i : Nat) (lane : FirTap.Lane) : Stream :=
  FirTap.pipelineOutput c.multLatency (productWord c r i lane) (x i lane)

theorem stateful_add_correct (latency : Nat) (left right : Stream) :
    statefulAdd latency left right = optAddStep latency left right := by
  funext t
  rw [statefulAdd, FirTap.pipeline_output_contract]
  by_cases hz : latency = 0
  · subst latency
    cases ha : left t <;> cases hb : right t <;>
      simp [FirTap.delaySpec, addInput, optAddStep, ha, hb]
  · by_cases ht : latency ≤ t
    · cases ha : left t <;> cases hb : right t <;>
        cases hp : left (t - latency) <;> cases hq : right (t - latency) <;>
        simp [FirTap.delaySpec, addInput, optAddStep, hz, ht, ha, hb, hp, hq]
    · cases ha : left t <;> cases hb : right t <;>
        simp [FirTap.delaySpec, addInput, optAddStep, hz, ht, ha, hb]

theorem stateful_delay_correct (latency : Nat) (input : Stream) :
    statefulDelay latency input = optDelayStep latency input := by
  funext t
  rw [statefulDelay, FirTap.pipeline_output_contract]
  by_cases ht : latency ≤ t <;> cases input t <;>
    simp [FirTap.delaySpec, optDelayStep, ht]

theorem stateful_product_correct (c : Config) (r : TapInheritance) (x : Inputs)
    (i : Nat) (lane : FirTap.Lane) :
    statefulProduct c r x i lane = productSpec c r x i lane := by
  funext t
  exact FirTap.pipeline_output_contract _ _ _ _

theorem product_state_bridge (c : Config) (r : TapInheritance) (x : Inputs)
    (i : Nat) (lane : FirTap.Lane) (t : Nat) :
    productExecute c r x i lane t = statefulProduct c r x i lane t := by
  rw [productExecute_correct, stateful_product_correct]

theorem forward_state_bridge (c : Config) (r : TapInheritance) (x : Inputs)
    (i : Nat) (lane : FirTap.Lane) (t : Nat) :
    forwardExecute c r x i lane t = FirTap.pipelineOutput 1 id (x i lane) t := by
  rw [forwardExecute_correct, FirTap.pipeline_output_contract]
  rfl

/-- A finite composition of finite-capacity primitive queues; both Add and
odd-tail Delay advance one stage on each recursion of the actual pairing tree. -/
def statefulSum (c : Config) (r : TapInheritance) (x : Inputs)
    (lane : FirTap.Lane) : Stream :=
  pairTree (statefulAdd c.addLatency) (statefulDelay c.addLatency) (fun _ => none)
    ((List.range c.nInputs).map fun i => statefulProduct c r x i lane)

theorem stateful_sum_correct (c : Config) (r : TapInheritance) (x : Inputs)
    (lane : FirTap.Lane) : statefulSum c r x lane = sumSpec c r x lane := by
  have ha : statefulAdd c.addLatency = optAddStep c.addLatency := by
    funext left right
    exact stateful_add_correct c.addLatency left right
  have hd : statefulDelay c.addLatency = optDelayStep c.addLatency := by
    funext input
    exact stateful_delay_correct c.addLatency input
  simp only [statefulSum, ha, hd,
    stateful_product_correct, sumSpec, evalOptFixedTree]

theorem sum_state_bridge (c : Config) (r : TapInheritance) (x : Inputs)
    (sync : FirTap.Lane → Stream) (lane : FirTap.Lane) (t : Nat) :
    execute c r x sync (.sum lane) t = statefulSum c r x lane t := by
  rw [execute_correct, stateful_sum_correct]
  rfl

/-! ## Instrumenting the same primitive queues -/

structure Origin where
  index : Nat
  lane : FirTap.Lane
  clock : Nat
  deriving DecidableEq, Repr

abbrev OriginStream := Nat → Option (List Origin)

def inputOrigins (x : Inputs) (i : Nat) (lane : FirTap.Lane) : OriginStream :=
  fun t => (x i lane t).map fun _ => [⟨i, lane, t⟩]

/-- Source tags traverse the ordinary finite shift transition. The empty list
is a present startup word with no originating public input event. -/
def originPipeline (latency : Nat) (input : OriginStream) (t : Nat) :
    Option (List Origin) :=
  (input t).bind fun now =>
    if latency = 0 then some now
    else if t < latency then some []
    else cellState latency input t (latency - 1)

/-- Independent primitive history formula, including the current-sample gate. -/
def originDelay (latency : Nat) (input : OriginStream) (t : Nat) :
    Option (List Origin) :=
  (input t).bind fun _ => if latency ≤ t then input (t - latency) else some []

theorem origin_pipeline_correct (latency : Nat) (input : OriginStream) (t : Nat) :
    originPipeline latency input t = originDelay latency input t := by
  by_cases hz : latency = 0
  · cases hi : input t <;> simp [originPipeline, originDelay, hz, hi]
  · by_cases ht : t < latency
    · simp [originPipeline, originDelay, hz, ht, show ¬ latency ≤ t by omega]
    · have hd : latency ≤ t := by omega
      have hj : latency - 1 < latency := by omega
      have hjt : latency - 1 < t := by omega
      have heq : t - 1 - (latency - 1) = t - latency := by omega
      simp [originPipeline, originDelay, hz, ht, hd, cell_history, hj, hjt, heq]

def originJoin (left right : OriginStream) (t : Nat) : Option (List Origin) := do
  let a ← left t
  let b ← right t
  pure (a ++ b)

def originAdd (latency : Nat) (left right : OriginStream) : OriginStream :=
  originPipeline latency (originJoin left right)

theorem origin_pipeline_presence (latency : Nat) (input : OriginStream) (t : Nat) :
    (originPipeline latency input t).isSome ↔
      (input t).isSome ∧ (latency ≤ t → (input (t - latency)).isSome) := by
  rw [origin_pipeline_correct]
  unfold originDelay
  cases input t <;> by_cases ht : latency ≤ t <;> simp [ht]

theorem origin_join_presence (left right : OriginStream) (t : Nat) :
    (originJoin left right t).isSome ↔ (left t).isSome ∧ (right t).isSome := by
  cases ha : left t <;> cases hb : right t <;> simp [originJoin, ha, hb]

structure TracedLane where
  values : Stream
  lanes : List Nat
  origins : OriginStream

def tracedEmpty : TracedLane := ⟨fun _ => none, [], fun _ => none⟩

def tracedProduct (c : Config) (r : TapInheritance) (x : Inputs)
    (i : Nat) (lane : FirTap.Lane) : TracedLane :=
  ⟨productSpec c r x i lane, [i],
    originPipeline c.multLatency (inputOrigins x i lane)⟩

def tracedAdd (latency : Nat) (left right : TracedLane) : TracedLane :=
  ⟨optAddStep latency left.values right.values, left.lanes ++ right.lanes,
    originAdd latency left.origins right.origins⟩

def tracedDelay (latency : Nat) (input : TracedLane) : TracedLane :=
  ⟨optDelayStep latency input.values, input.lanes,
    originPipeline latency input.origins⟩

def tracedTree (latency : Nat) (xs : List TracedLane) : TracedLane :=
  pairTree (tracedAdd latency) (tracedDelay latency) tracedEmpty xs

def tracedSum (c : Config) (r : TapInheritance) (x : Inputs)
    (lane : FirTap.Lane) : TracedLane :=
  tracedTree c.addLatency
    ((List.range c.nInputs).map fun i => tracedProduct c r x i lane)

theorem traced_tree_values (latency : Nat) (xs : List TracedLane) :
    (tracedTree latency xs).values = evalOptFixedTree latency (xs.map TracedLane.values) :=
  pairTree_map (tracedAdd latency) (tracedDelay latency)
    (optAddStep latency) (optDelayStep latency) TracedLane.values
    (fun _ _ => rfl) (fun _ => rfl) tracedEmpty (fun _ => none) rfl xs

theorem traced_sum_values (c : Config) (r : TapInheritance) (x : Inputs)
    (lane : FirTap.Lane) : (tracedSum c r x lane).values = sumSpec c r x lane := by
  rw [tracedSum, traced_tree_values]
  simp only [List.map_map, tracedProduct, sumSpec, Function.comp_def]

theorem instrumentation_refines_execute (c : Config) (r : TapInheritance)
    (x : Inputs) (sync : FirTap.Lane → Stream) (lane : FirTap.Lane) (t : Nat) :
    (tracedSum c r x lane).values t = execute c r x sync (.sum lane) t := by
  rw [traced_sum_values, execute_correct]
  rfl

/-- Optional tags and numeric values are present together, even through bubbles. -/
def TracePresence (x : TracedLane) : Prop :=
  ∀ t, (x.values t).isSome ↔ (x.origins t).isSome

theorem traced_product_presence (c : Config) (r : TapInheritance) (x : Inputs)
    (i : Nat) (lane : FirTap.Lane) : TracePresence (tracedProduct c r x i lane) := by
  intro t
  simp only [tracedProduct, product_presence, origin_pipeline_presence,
    inputOrigins, Option.isSome_map]

theorem traced_add_presence (latency : Nat) (left right : TracedLane)
    (hl : TracePresence left) (hr : TracePresence right) :
    TracePresence (tracedAdd latency left right) := by
  intro t
  simp only [tracedAdd, optAddStep_isSome, originAdd, origin_pipeline_presence,
    origin_join_presence]
  rw [hl t, hr t, hl (t - latency), hr (t - latency)]

theorem traced_delay_presence (latency : Nat) (input : TracedLane)
    (h : TracePresence input) : TracePresence (tracedDelay latency input) := by
  intro t
  simp only [tracedDelay, optDelayStep_isSome, origin_pipeline_presence]
  rw [h t, h (t - latency)]

theorem traced_sum_presence (c : Config) (r : TapInheritance) (x : Inputs)
    (lane : FirTap.Lane) (hn : 0 < c.nInputs) : TracePresence (tracedSum c r x lane) := by
  apply pairTree_forall (tracedAdd c.addLatency) (tracedDelay c.addLatency)
    tracedEmpty TracePresence
    (traced_add_presence c.addLatency) (traced_delay_presence c.addLatency)
    ((List.range c.nInputs).map fun i => tracedProduct c r x i lane)
    (by simpa using hn)
  intro z hz
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
  exact traced_product_presence c r x i lane

/-! ## Source order and balanced latency -/

theorem pairMap_flatMap {α β : Type} (f : α → α → α) (g : α → α)
    (labels : α → List β) (hf : ∀ a b, labels (f a b) = labels a ++ labels b)
    (hg : ∀ a, labels (g a) = labels a) (xs : List α) :
    (pairMap f g xs).flatMap labels = xs.flatMap labels := by
  match xs with
  | a :: b :: rest =>
      simp [pairMap, hf, pairMap_flatMap f g labels hf hg rest, List.append_assoc]
  | [a] => simp [pairMap, hg]
  | [] => simp [pairMap]
termination_by xs.length

theorem pairTree_flatMap {α β : Type} (f : α → α → α) (g : α → α)
    (empty : α) (labels : α → List β)
    (hf : ∀ a b, labels (f a b) = labels a ++ labels b)
    (hg : ∀ a, labels (g a) = labels a) (he : labels empty = []) (xs : List α) :
    labels (pairTree f g empty xs) = xs.flatMap labels := by
  by_cases h : 1 < xs.length
  · rw [pairTree_step f g empty xs h,
      pairTree_flatMap f g empty labels hf hg he (pairMap f g xs),
      pairMap_flatMap f g labels hf hg xs]
  · rw [pairTree_of_not f g empty xs h]
    cases xs with
    | nil => simpa using he
    | cons a rest =>
      have hr : rest = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at h; omega)
      subst rest
      simp
termination_by xs.length
decreasing_by
  rw [pairMap_length]
  exact adderStageCount_lt _ h

theorem traced_sum_lanes (c : Config) (r : TapInheritance) (x : Inputs)
    (lane : FirTap.Lane) : (tracedSum c r x lane).lanes = List.range c.nInputs := by
  unfold tracedSum tracedTree
  rw [pairTree_flatMap (tracedAdd c.addLatency) (tracedDelay c.addLatency)
    tracedEmpty TracedLane.lanes (fun _ _ => rfl) (fun _ => rfl) rfl]
  simp [List.flatMap_map, tracedProduct]

/-- The fixed, disabled-enable source configuration selected by a fresh or
compatibly retained parent-generated adder tree. -/
def sourceTreeConfig (c : Config) : SourceConfig :=
  { nInputs := c.nInputs, latency := c.addLatency, firstStageHdl := c.firstStageHdl,
    adderImp := c.adderImp, dvalidEn := false, floatingPoint := false }

theorem source_generated_order (c : Config) (r : TapInheritance) (x : Inputs)
    (lane : FirTap.Lane) (hn : 0 < c.nInputs) :
    ∃ tree, dataSource (sourceTreeConfig c) c.nInputs = some tree ∧
      tree.lanes = (tracedSum c r x lane).lanes := by
  obtain ⟨tree, ht, hl⟩ := dataSource_lanes (sourceTreeConfig c) c.nInputs hn
  exact ⟨tree, ht, by rw [hl, traced_sum_lanes]⟩

def originFrame (indices : List Nat) (lane : FirTap.Lane) (clock : Nat) : List Origin :=
  indices.map fun i => ⟨i, lane, clock⟩

/-- The shape theorem is conditional only on presence. It allows arbitrary
optional histories and proves empty startup tags without inventing events. -/
def OriginShape (delay : Nat) (indices : List Nat) (lane : FirTap.Lane)
    (input : OriginStream) : Prop :=
  ∀ t events, input t = some events →
    events = if delay ≤ t then originFrame indices lane (t - delay) else []

theorem input_origin_shape (x : Inputs) (i : Nat) (lane : FirTap.Lane) :
    OriginShape 0 [i] lane (inputOrigins x i lane) := by
  intro t events he
  cases hv : x i lane t with
  | none => simp [inputOrigins, hv] at he
  | some v =>
      simp [inputOrigins, hv] at he
      simpa [originFrame] using he.symm

theorem origin_join_shape (delay : Nat) (leftIndices rightIndices : List Nat)
    (lane : FirTap.Lane) (left right : OriginStream)
    (hl : OriginShape delay leftIndices lane left)
    (hr : OriginShape delay rightIndices lane right) :
    OriginShape delay (leftIndices ++ rightIndices) lane (originJoin left right) := by
  intro t events he
  cases ha : left t with
  | none => simp [originJoin, ha] at he
  | some a =>
      cases hb : right t with
      | none => simp [originJoin, ha, hb] at he
      | some b =>
          simp [originJoin, ha, hb] at he
          rw [← he, hl t a ha, hr t b hb]
          by_cases ht : delay ≤ t <;> simp [ht, originFrame, List.map_append]

theorem origin_pipeline_shape (delay latency : Nat) (indices : List Nat)
    (lane : FirTap.Lane) (input : OriginStream)
    (h : OriginShape delay indices lane input) :
    OriginShape (delay + latency) indices lane (originPipeline latency input) := by
  intro t events he
  rw [origin_pipeline_correct] at he
  cases hc : input t with
  | none => simp [originDelay, hc] at he
  | some current =>
      by_cases ht : latency ≤ t
      · simp [originDelay, hc, ht] at he
        rw [h (t - latency) events he]
        have hiff : delay ≤ t - latency ↔ delay + latency ≤ t := by omega
        have htime : t - latency - delay = t - (delay + latency) := by omega
        simp [hiff, htime]
      · simp [originDelay, hc, ht] at he
        simp [← he, show ¬ delay + latency ≤ t by omega]

def TraceShape (delay : Nat) (lane : FirTap.Lane) (x : TracedLane) : Prop :=
  OriginShape delay x.lanes lane x.origins

theorem traced_product_shape (c : Config) (r : TapInheritance) (x : Inputs)
    (i : Nat) (lane : FirTap.Lane) :
    TraceShape c.multLatency lane (tracedProduct c r x i lane) := by
  simpa only [TraceShape, tracedProduct, Nat.zero_add] using
    origin_pipeline_shape 0 c.multLatency [i] lane (inputOrigins x i lane)
    (input_origin_shape x i lane)

theorem traced_add_shape (delay latency : Nat) (lane : FirTap.Lane)
    (left right : TracedLane) (hl : TraceShape delay lane left)
    (hr : TraceShape delay lane right) :
    TraceShape (delay + latency) lane (tracedAdd latency left right) := by
  exact origin_pipeline_shape delay latency (left.lanes ++ right.lanes) lane
    (originJoin left.origins right.origins)
    (origin_join_shape delay left.lanes right.lanes lane left.origins right.origins hl hr)

theorem traced_delay_shape (delay latency : Nat) (lane : FirTap.Lane)
    (input : TracedLane) (h : TraceShape delay lane input) :
    TraceShape (delay + latency) lane (tracedDelay latency input) :=
  origin_pipeline_shape delay latency input.lanes lane input.origins h

theorem traced_tree_shape (latency : Nat) (lane : FirTap.Lane)
    (xs : List TracedLane) (hn : 0 < xs.length) (delay : Nat)
    (h : ∀ x ∈ xs, TraceShape delay lane x) :
    TraceShape (delay + ceilLog2 xs.length * latency) lane (tracedTree latency xs) := by
  by_cases h1 : 1 < xs.length
  · have hst := pairTree_step (tracedAdd latency) (tracedDelay latency) tracedEmpty xs h1
    have ih := traced_tree_shape latency lane
      (pairMap (tracedAdd latency) (tracedDelay latency) xs)
      (by rw [pairMap_length]; exact adderStageCount_pos _ hn) (delay + latency)
      (pairMap_forall (tracedAdd latency) (tracedDelay latency)
        (TraceShape delay lane) (TraceShape (delay + latency) lane)
        (traced_add_shape delay latency lane) (traced_delay_shape delay latency lane) xs h)
    unfold tracedTree at ih ⊢
    rw [hst, ceilLog2_half _ h1]
    rw [pairMap_length] at ih
    have e : delay + (ceilLog2 (xs.length / 2 + xs.length % 2) + 1) * latency =
        delay + latency + ceilLog2 (adderStageCount xs.length) * latency := by
      simp only [adderStageCount]
      ring
    rw [e]
    exact ih
  · obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp (by omega : xs.length = 1)
    simpa [tracedTree, pairTree_single, ceilLog2] using h z (by simp)
termination_by xs.length
decreasing_by
  rw [pairMap_length]
  exact adderStageCount_lt _ h1

theorem traced_sum_shape (c : Config) (r : TapInheritance) (x : Inputs)
    (lane : FirTap.Lane) (hn : 0 < c.nInputs) :
    OriginShape (sumLatency c) (List.range c.nInputs) lane (tracedSum c r x lane).origins := by
  have h := traced_tree_shape c.addLatency lane
    ((List.range c.nInputs).map fun i => tracedProduct c r x i lane)
    (by simpa using hn) c.multLatency (by
      intro z hz
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
      exact traced_product_shape c r x i lane)
  change OriginShape (c.multLatency + ceilLog2 _ * c.addLatency)
    (tracedSum c r x lane).lanes lane (tracedSum c r x lane).origins at h
  simpa only [List.length_map, List.length_range, traced_sum_lanes, sumLatency] using h

/-! ## End-to-end identity, progress, and order -/

/-- Every observed numeric result has exactly the originating lane/frame list.
This is an arbitrary-history theorem; service is the independently proved
input-side presence condition in FirColContract. -/
theorem sum_identity (c : Config) (r : TapInheritance) (x : Inputs)
    (sync : FirTap.Lane → Stream) (lane : FirTap.Lane) (t : Nat) (v : TV)
    (hn : 0 < c.nInputs) (hv : execute c r x sync (.sum lane) t = some v) :
    (tracedSum c r x lane).origins t =
      some (if sumLatency c ≤ t then originFrame (List.range c.nInputs) lane (t - sumLatency c)
        else []) := by
  have hp : ((tracedSum c r x lane).values t).isSome := by
    rw [instrumentation_refines_execute c r x sync, hv]
    rfl
  have ho := (traced_sum_presence c r x lane hn t).mp hp
  cases he : (tracedSum c r x lane).origins t with
  | none => simp [he] at ho
  | some events =>
      have hs := traced_sum_shape c r x lane hn t events he
      simp only [hs]

theorem sum_startup_has_no_origin (c : Config) (r : TapInheritance) (x : Inputs)
    (sync : FirTap.Lane → Stream) (lane : FirTap.Lane) (t : Nat) (v : TV)
    (hn : 0 < c.nInputs) (ht : t < sumLatency c)
    (hv : execute c r x sync (.sum lane) t = some v) :
    (tracedSum c r x lane).origins t = some [] := by
  simpa [show ¬ sumLatency c ≤ t by omega] using sum_identity c r x sync lane t v hn hv

/-- Useful delivery for every positive size, every frame, and every latency,
including all zero-latency configurations. The hypothesis is input-side only. -/
theorem sum_delivery_with_identity (c : Config) (r : TapInheritance) (x : Inputs)
    (sync : FirTap.Lane → Stream) (lane : FirTap.Lane) (s : Nat)
    (hn : 0 < c.nInputs) (hx : TotalInputs c x) :
    ∃ v, execute c r x sync (.sum lane) (s + sumLatency c) = some v ∧
      (tracedSum c r x lane).origins (s + sumLatency c) =
        some (originFrame (List.range c.nInputs) lane s) := by
  obtain ⟨v, hv⟩ := sum_progress c r x sync hx hn lane (s + sumLatency c)
  refine ⟨v, hv, ?_⟩
  simpa using sum_identity c r x sync lane (s + sumLatency c) v hn hv

theorem origin_frame_length (indices : List Nat) (lane : FirTap.Lane) (s : Nat) :
    (originFrame indices lane s).length = indices.length := by simp [originFrame]

theorem origin_frame_nodup (n : Nat) (lane : FirTap.Lane) (s : Nat) :
    (originFrame (List.range n) lane s).Nodup :=
  List.Nodup.map (fun _ _ h => congrArg Origin.index h) List.nodup_range

theorem origin_frame_index (n : Nat) (lane : FirTap.Lane) (s i : Nat) (hi : i < n) :
    (originFrame (List.range n) lane s)[i]? = some ⟨i, lane, s⟩ := by
  simp [originFrame, hi]

theorem origin_frame_membership (n : Nat) (lane : FirTap.Lane) (s : Nat) (e : Origin) :
    e ∈ originFrame (List.range n) lane s ↔ e.index < n ∧ e.lane = lane ∧ e.clock = s := by
  constructor
  · intro he
    obtain ⟨i, hi, h⟩ := List.mem_map.mp he
    have hindex := congrArg Origin.index h
    have hlane := congrArg Origin.lane h
    have hclock := congrArg Origin.clock h
    exact ⟨by simpa [← hindex] using List.mem_range.mp hi, hlane.symm, hclock.symm⟩
  · rintro ⟨hi, hl, ht⟩
    apply List.mem_map.mpr
    refine ⟨e.index, List.mem_range.mpr hi, ?_⟩
    cases e with
    | mk i l t => simp_all

theorem no_loss_duplicate_or_lane_reordering (c : Config) (r : TapInheritance)
    (x : Inputs) (sync : FirTap.Lane → Stream) (lane : FirTap.Lane) (t : Nat)
    (v : TV) (events : List Origin) (hn : 0 < c.nInputs)
    (ht : sumLatency c ≤ t) (hv : execute c r x sync (.sum lane) t = some v)
    (he : (tracedSum c r x lane).origins t = some events) :
    events.length = c.nInputs ∧ events.Nodup ∧
      ∀ i < c.nInputs, events[i]? = some ⟨i, lane, t - sumLatency c⟩ := by
  have hs := sum_identity c r x sync lane t v hn hv
  rw [he] at hs
  have heq : events = originFrame (List.range c.nInputs) lane (t - sumLatency c) := by
    simpa [ht] using hs
  subst events
  exact ⟨by simp [originFrame], origin_frame_nodup _ _ _, origin_frame_index _ _ _⟩

theorem origin_occurrence (c : Config) (r : TapInheritance) (x : Inputs)
    (lane : FirTap.Lane) (t : Nat) (events : List Origin) (e : Origin)
    (hn : 0 < c.nInputs) (he : (tracedSum c r x lane).origins t = some events) :
    e ∈ events ↔ sumLatency c ≤ t ∧ e.index < c.nInputs ∧
      e.lane = lane ∧ e.clock = t - sumLatency c := by
  rw [traced_sum_shape c r x lane hn t events he]
  by_cases ht : sumLatency c ≤ t
  · simp [ht, origin_frame_membership]
  · simp [ht]

theorem no_duplicate_delivery_clock (c : Config) (r : TapInheritance) (x : Inputs)
    (lane : FirTap.Lane) (t u : Nat) (left right : List Origin) (e : Origin)
    (hn : 0 < c.nInputs)
    (hl : (tracedSum c r x lane).origins t = some left)
    (hr : (tracedSum c r x lane).origins u = some right)
    (hel : e ∈ left) (her : e ∈ right) : t = u := by
  have a := (origin_occurrence c r x lane t left e hn hl).mp hel
  have b := (origin_occurrence c r x lane u right e hn hr).mp her
  omega

theorem no_frame_reordering (c : Config) (r : TapInheritance) (x : Inputs)
    (lane : FirTap.Lane) (t u : Nat) (left right : List Origin) (a b : Origin)
    (hn : 0 < c.nInputs)
    (hl : (tracedSum c r x lane).origins t = some left)
    (hr : (tracedSum c r x lane).origins u = some right)
    (ha : a ∈ left) (hb : b ∈ right) (hab : a.clock < b.clock) : t < u := by
  have hta := (origin_occurrence c r x lane t left a hn hl).mp ha
  have htb := (origin_occurrence c r x lane u right b hn hr).mp hb
  omega

def forwardOrigins (x : Inputs) (i : Nat) (lane : FirTap.Lane) : OriginStream :=
  originPipeline 1 (inputOrigins x i lane)

/-- Every present public forwarding result is instrumented at every clock,
including startup and arbitrary optional input histories. -/
theorem forward_identity (c : Config) (r : TapInheritance) (x : Inputs)
    (sync : FirTap.Lane → Stream) (i : Nat) (lane : FirTap.Lane) (t : Nat)
    (v : TV) (hi : i < c.nInputs)
    (hv : execute c r x sync (.forward i lane) t = some v) :
    forwardOrigins x i lane t =
      some (if 1 ≤ t then [⟨i, lane, t - 1⟩] else []) := by
  rw [execute_correct] at hv
  simp only [spec, hi, ↓reduceIte, forwardSpec, FirTap.delaySpec] at hv
  rw [forwardOrigins, origin_pipeline_correct]
  by_cases ht : 1 ≤ t
  · cases hc : x i lane t <;> cases hp : x i lane (t - 1) <;>
      simp_all [originDelay, inputOrigins]
  · cases hc : x i lane t <;> simp_all [originDelay, inputOrigins]

theorem forward_startup_has_no_origin (c : Config) (r : TapInheritance)
    (x : Inputs) (sync : FirTap.Lane → Stream) (i : Nat) (lane : FirTap.Lane)
    (v : TV) (hi : i < c.nInputs)
    (hv : execute c r x sync (.forward i lane) 0 = some v) :
    forwardOrigins x i lane 0 = some [] := by
  simpa using forward_identity c r x sync i lane 0 v hi hv

theorem forward_delivery_with_identity (c : Config) (r : TapInheritance)
    (x : Inputs) (sync : FirTap.Lane → Stream) (i : Nat) (lane : FirTap.Lane)
    (s : Nat) (hi : i < c.nInputs) (v now : TV)
    (hv : x i lane s = some v) (hn : x i lane (s + 1) = some now) :
    execute c r x sync (.forward i lane) (s + 1) = some v ∧
      forwardOrigins x i lane (s + 1) = some [⟨i, lane, s⟩] := by
  refine ⟨forward_delivery c r x sync i lane s hi v now hv hn, ?_⟩
  rw [forwardOrigins, origin_pipeline_correct]
  simp [originDelay, inputOrigins, hv, hn]

/-! ## Arithmetic cannot erase event identities -/

theorem traced_sum_origins (c : Config) (r : TapInheritance) (x : Inputs)
    (lane : FirTap.Lane) :
    (tracedSum c r x lane).origins =
      pairTree (originAdd c.addLatency) (originPipeline c.addLatency) (fun _ => none)
        ((List.range c.nInputs).map fun i => originPipeline c.multLatency (inputOrigins x i lane)) := by
  unfold tracedSum tracedTree
  rw [pairTree_map (tracedAdd c.addLatency) (tracedDelay c.addLatency)
    (originAdd c.addLatency) (originPipeline c.addLatency) TracedLane.origins
    (fun _ _ => rfl) (fun _ => rfl) tracedEmpty (fun _ => none) rfl]
  simp only [List.map_map, tracedProduct, Function.comp_def]

theorem identity_independent_of_arithmetic (c d : Config) (r q : TapInheritance)
    (x : Inputs) (lane : FirTap.Lane) (hn : c.nInputs = d.nInputs)
    (hm : c.multLatency = d.multLatency) (ha : c.addLatency = d.addLatency) :
    (tracedSum c r x lane).origins = (tracedSum d q x lane).origins := by
  rw [traced_sum_origins, traced_sum_origins, hn, hm, ha]

def zeroCoefficients (c : Config) : Config :=
  { c with coeffCodes := c.coeffCodes.map fun _ => 0 }

theorem zero_coefficient_preserves_identity (c : Config) (r q : TapInheritance)
    (x : Inputs) (lane : FirTap.Lane) :
    (tracedSum (zeroCoefficients c) q x lane).origins = (tracedSum c r x lane).origins := by
  apply identity_independent_of_arithmetic
  · simp [zeroCoefficients, Config.nInputs]
  · rfl
  · rfl

/-- A nonvacuous witness: every lane may carry the same word at every clock,
while every delivered source index and source clock remains distinct. -/
theorem equal_payloads_keep_every_identity (c : Config) (r : TapInheritance)
    (sync : FirTap.Lane → Stream) (v : TV) (lane : FirTap.Lane) (s : Nat)
    (hn : 0 < c.nInputs) :
    ∃ result, execute c r (fun _ _ _ => some v) sync (.sum lane)
        (s + sumLatency c) = some result ∧
      (tracedSum c r (fun _ _ _ => some v) lane).origins (s + sumLatency c) =
        some (originFrame (List.range c.nInputs) lane s) :=
  sum_delivery_with_identity c r (fun _ _ _ => some v) sync lane s hn
    (productive_witness c (fun _ _ => v))

/-- Zero coefficients and identical input words still produce a numeric result
and preserve every distinct originating input index and frame. -/
theorem productive_zero_coefficient_witness (c : Config) (r : TapInheritance)
    (sync : FirTap.Lane → Stream) (v : TV) (lane : FirTap.Lane) (s : Nat)
    (hn : 0 < c.nInputs) :
    ∃ result, execute (zeroCoefficients c) r (fun _ _ _ => some v) sync (.sum lane)
        (s + sumLatency c) = some result ∧
      (tracedSum (zeroCoefficients c) r (fun _ _ _ => some v) lane).origins
        (s + sumLatency c) = some (originFrame (List.range c.nInputs) lane s) := by
  have hn' : 0 < (zeroCoefficients c).nInputs := by
    simpa [zeroCoefficients, Config.nInputs] using hn
  have hcount : (zeroCoefficients c).nInputs = c.nInputs := by
    simp [zeroCoefficients, Config.nInputs]
  have hlatency : sumLatency (zeroCoefficients c) = sumLatency c := by
    simp [sumLatency, zeroCoefficients, Config.nInputs]
  simpa only [hcount, hlatency] using
    equal_payloads_keep_every_identity (zeroCoefficients c) r sync v lane s hn'

theorem distinct_indices_remain_distinct (i j s : Nat) (lane : FirTap.Lane)
    (h : i ≠ j) : (⟨i, lane, s⟩ : Origin) ≠ ⟨j, lane, s⟩ := by
  intro he
  exact h (congrArg Origin.index he)

end Casper.FirCol
