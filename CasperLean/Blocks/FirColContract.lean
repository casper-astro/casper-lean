import CasperLean.Blocks.FirColModel
import CasperLean.Blocks.AdderTreeContract
import CasperLean.Core.Ports
import CasperLean.Core.NetlistPorts

/-! Exact optional-history contract for the executable hierarchical parent. -/
namespace Casper.FirCol

open Casper.HW Casper.Fixed Casper.Blocks
open Casper.Blocks.AdderTreeFamily

def AgreeThrough (T : Nat) (x y : Stream) : Prop := ∀ t ≤ T, x t = y t

theorem optDelay_congr (L T : Nat) (x y : Stream) (h : AgreeThrough T x y) :
    AgreeThrough T (optDelayStep L x) (optDelayStep L y) := by
  intro t ht
  simp only [optDelayStep, h t ht, h (t - L) (by omega)]

theorem optAdd_congr (L T : Nat) (a b x y : Stream)
    (ha : AgreeThrough T a x) (hb : AgreeThrough T b y) :
    AgreeThrough T (optAddStep L a b) (optAddStep L x y) := by
  intro t ht
  simp only [optAddStep, ha t ht, hb t ht,
    ha (t - L) (by omega), hb (t - L) (by omega)]

private theorem map_related {α β γ : Type} (R : β → γ → Prop)
    (f : α → β) (g : α → γ) (xs : List α) (h : ∀ a ∈ xs, R (f a) (g a)) :
    List.Forall₂ R (xs.map f) (xs.map g) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
      exact .cons (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

private theorem pairMap_related {α β : Type} (R : α → β → Prop)
    (f : α → α → α) (g : α → α) (f' : β → β → β) (g' : β → β)
    (hf : ∀ a b x y, R a x → R b y → R (f a b) (f' x y))
    (hg : ∀ a x, R a x → R (g a) (g' x)) :
    ∀ xs ys, List.Forall₂ R xs ys →
      List.Forall₂ R (pairMap f g xs) (pairMap f' g' ys) := by
  intro xs
  induction xs using List.twoStepInduction with
  | nil =>
      intro ys h
      cases h
      exact .nil
  | singleton a =>
      intro ys h
      cases h with
      | cons hax hnil =>
          cases hnil
          exact .cons (hg a _ hax) .nil
  | cons_cons a b rest ih =>
      intro ys h
      cases h with
      | cons hax htail =>
        cases htail with
        | cons hby hrest =>
          exact .cons (hf a b _ _ hax hby) (ih _ hrest)

/-- The source's balanced reduction never reads beyond the requested prefix.
This discharges the finite-array adapter obligation without assuming an
interpreter equivalence or any input/output contract. -/
theorem tree_prefix_congr (L T : Nat) (xs ys : List Stream)
    (h : List.Forall₂ (AgreeThrough T) xs ys) :
    AgreeThrough T (evalOptFixedTree L xs) (evalOptFixedTree L ys) := by
  have hlen := h.length_eq
  by_cases hn : 1 < xs.length
  · have hm : 1 < ys.length := by omega
    have hxs : evalOptFixedTree L xs =
        evalOptFixedTree L (pairMap (optAddStep L) (optDelayStep L) xs) :=
      pairTree_step _ _ _ xs hn
    have hys : evalOptFixedTree L ys =
        evalOptFixedTree L (pairMap (optAddStep L) (optDelayStep L) ys) :=
      pairTree_step _ _ _ ys hm
    rw [hxs, hys]
    exact tree_prefix_congr L T _ _
      (pairMap_related (AgreeThrough T) _ _ _ _
        (optAdd_congr L T) (optDelay_congr L T) xs ys h)
  · cases xs with
    | nil =>
      cases h
      intro t ht
      rfl
    | cons a xs =>
      cases xs with
      | nil =>
        cases h with
        | cons hax hrest =>
          cases hrest
          simpa [evalOptFixedTree, pairTree_single] using hax
      | cons b xs => simp at hn
termination_by xs.length
decreasing_by
  rw [pairMap_length]
  exact adderStageCount_lt _ hn

theorem productExecute_correct (c : Config) (r : TapInheritance) (x : Inputs)
    (i : Nat) (lane : FirTap.Lane) (t : Nat) :
    productExecute c r x i lane t = productSpec c r x i lane t := by
  cases lane <;>
    simp [productExecute, FirTap.execute_correct, FirTap.spec, productSpec,
      tapProductOutput, tapInput,
      FirTap.Output.delay, FirTap.Output.transform, FirTap.Output.lane,
      FirTap.Lane.port, tapConfig] <;> rfl

theorem forwardExecute_correct (c : Config) (r : TapInheritance) (x : Inputs)
    (i : Nat) (lane : FirTap.Lane) (t : Nat) :
    forwardExecute c r x i lane t = forwardSpec x i lane t := by
  cases lane <;>
    simp [forwardExecute, FirTap.execute_correct, FirTap.spec, forwardSpec,
      tapForwardOutput, tapInput, FirTap.Output.delay, FirTap.Output.transform,
      FirTap.Output.lane, FirTap.Lane.port]

theorem sample_get (x : Stream) (T t : Nat) (ht : t ≤ T) :
    (sample x T)[t]? = some (x t) := by
  simp [sample, show t < T + 1 by omega]

theorem treeInputs_lane (n T i t : Nat) (sync : Stream) (products : Nat → Stream)
    (hi : i < n) (ht : t ≤ T) :
    sampledLane (treeInputs n sync products T) i t = products i t := by
  simp [sampledLane, treeInputs, show i + 1 < n + 1 by omega,
    sample_get, ht]

theorem treeInputs_shape (n T : Nat) (sync : Stream) (products : Nat → Stream) :
    (treeInputs n sync products T).size = n + 1 ∧
      ∀ xs ∈ treeInputs n sync products T, xs.size = T + 1 := by
  simp [treeInputs, sample]

theorem sumSpec_empty (c : Config) (r : TapInheritance) (x : Inputs)
    (lane : FirTap.Lane) (hn : c.nInputs = 0) (t : Nat) :
    sumSpec c r x lane t = none := by
  simp [sumSpec, hn, evalOptFixedTree, pairTree]

theorem sumSpec_single (c : Config) (r : TapInheritance) (x : Inputs)
    (lane : FirTap.Lane) (hn : c.nInputs = 1) (t : Nat) :
    sumSpec c r x lane t = productSpec c r x 0 lane t := by
  simp [sumSpec, hn, evalOptFixedTree, pairTree_single, List.range_succ]

/-- Actual generated tree execution composes with actual tap execution.
The conclusion contains only independent input-history arithmetic. -/
theorem tree_composition (c : Config) (r : TapInheritance) (x : Inputs)
    (lane : FirTap.Lane) (sync : Stream) (T t : Nat)
    (hn : 0 < c.nInputs) (ht : t ≤ T) :
    treeExecute c (treeInputs c.nInputs sync (fun i => productExecute c r x i lane) T)
      T t = sumSpec c r x lane t := by
  have hc := (adderTree_sem_optional_exact c.nInputs c.addLatency c.firstStageHdl
    c.adderImp hn 0
    (treeInputs c.nInputs sync (fun i => productExecute c r x i lane) T) T t ht).1
  change treeExecute c _ T t = _ at hc
  rw [hc]
  apply tree_prefix_congr c.addLatency T _ _ ?_ t ht
  apply map_related
  intro i hi u hu
  rw [show (fun u =>
      ((treeInputs c.nInputs sync (fun i => productExecute c r x i lane) T)[i+1]?.bind
        (·[u]?)).getD none) u = productExecute c r x i lane u from
      treeInputs_lane c.nInputs T i u sync _ (List.mem_range.mp hi) hu]
  exact productExecute_correct c r x i lane u

/-- Principal all-output contract. Arbitrary optional values, changing types,
all nonnegative times, and every finite prefix are quantified. No child
correctness or output-behavior hypothesis appears in the statement. -/
theorem executePrefix_correct (c : Config) (r : TapInheritance) (x : Inputs)
    (sync : FirTap.Lane → Stream) (T : Nat) (o : Output) (t : Nat) (ht : t ≤ T) :
    executePrefix c r x sync T o t = spec c r x o t := by
  cases o with
  | forward i lane => simp [executePrefix, spec, forwardExecute_correct]
  | sum lane =>
    by_cases hz : c.nInputs = 0
    · simp [executePrefix, spec, hz, sumSpec_empty c r x lane hz t]
    · by_cases ho : c.nInputs = 1
      · simp [executePrefix, spec, ho, productExecute_correct,
          sumSpec_single c r x lane ho t]
      · simpa [executePrefix, spec, hz, ho] using
          tree_composition c r x lane (sync lane) T t (by omega) ht

theorem execute_correct (c : Config) (r : TapInheritance) (x : Inputs)
    (sync : FirTap.Lane → Stream) (o : Output) (t : Nat) :
    execute c r x sync o t = spec c r x o t :=
  executePrefix_correct c r x sync t o t le_rfl

theorem prefix_consistent (c : Config) (r : TapInheritance) (x : Inputs)
    (sync : FirTap.Lane → Stream) (o : Output) (T U t : Nat)
    (ht : t ≤ T) (hu : t ≤ U) :
    executePrefix c r x sync T o t = executePrefix c r x sync U o t := by
  rw [executePrefix_correct c r x sync T o t ht,
    executePrefix_correct c r x sync U o t hu]

theorem run_correct (c : Config) (r : TapInheritance) (x : Inputs)
    (sync : FirTap.Lane → Stream) (T : Nat) :
    run c r x sync T = (outputOrder c).toArray.map fun o =>
      Array.ofFn (fun t : Fin (T + 1) => spec c r x o t) := by
  unfold run
  congr 1
  funext o
  congr 1
  funext t
  exact executePrefix_correct c r x sync T o t (by omega)

theorem forwarding_order_length (n : Nat) :
    ((List.range n).flatMap (fun i => [Output.forward i .a, .forward i .b])).length =
      2 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp [List.range_succ, List.flatMap_append, ih, Nat.mul_add]

theorem output_order_length (c : Config) :
    (outputOrder c).length = if c.nInputs = 0 then 0 else 2 * c.nInputs + 2 := by
  by_cases h : c.nInputs = 0 <;>
    simp [outputOrder, h, Nat.mul_comm]

/-- The array interface contains exactly the source's public data outputs,
each with the complete finite clock horizon. -/
theorem run_shape (c : Config) (r : TapInheritance) (x : Inputs)
    (sync : FirTap.Lane → Stream) (T : Nat) :
    (run c r x sync T).size = (if c.nInputs = 0 then 0 else 2 * c.nInputs + 2) ∧
      ∀ row ∈ run c r x sync T, row.size = T + 1 := by
  simp [run, output_order_length]

theorem output_order_membership (c : Config) (o : Output) :
    o ∈ outputOrder c ↔ o.present c := by
  by_cases hz : c.nInputs = 0
  · cases o <;> simp [outputOrder, Output.present, hz]
  · cases o with
    | forward i lane => cases lane <;>
        simp [outputOrder, Output.present, hz, List.mem_flatMap]
    | sum lane => cases lane <;>
        simp [outputOrder, Output.present, hz, List.mem_flatMap]
        <;> omega

/-- Every public input is exactly one of the named real/imaginary scalar
data channels. No control or sideband input is present in the drawing. -/
theorem no_control_ports (c : Config) (node : Node) :
    (node, Component.inport) ∈ (drawing c).blocks ↔
      ∃ i < c.nInputs, node = .input i .real ∨ node = .input i .imag := by
  by_cases hz : c.nInputs = 0
  · simp [drawing, hz, emptyDrawing]
  · by_cases hm : 1 < c.nInputs <;>
      simp [drawing, hz, hm, List.mem_flatMap, laneBlocks, sumBlocks, treeBlocks]

/-- All internal sync histories are irrelevant to all public outputs. -/
theorem internal_sync_irrelevant (c : Config) (r : TapInheritance) (x : Inputs)
    (sync₁ sync₂ : FirTap.Lane → Stream) (o : Output) (t : Nat) :
    execute c r x sync₁ o t = execute c r x sync₂ o t := by
  rw [execute_correct, execute_correct]

theorem resolved_contract (p : RawParams) (r : TapInheritance) (x : Inputs)
    (sync : FirTap.Lane → Stream) (o : Output) (t : Nat) :
    resolvedExecute p r x sync o t =
      (resolve p).map fun cfg => cfg.bind fun c => spec c r x o t := by
  simp [resolvedExecute, execute_correct]

theorem product_presence (c : Config) (r : TapInheritance) (x : Inputs)
    (i : Nat) (lane : FirTap.Lane) (t : Nat) :
    (productSpec c r x i lane t).isSome ↔
      (x i lane t).isSome ∧
        (c.multLatency ≤ t → (x i lane (t - c.multLatency)).isSome) := by
  unfold productSpec FirTap.delaySpec
  cases x i lane t <;> by_cases h : c.multLatency ≤ t <;> simp [h]

def SumService (c : Config) (x : Inputs) (lane : FirTap.Lane) (t : Nat) : Prop :=
  ∀ i < c.nInputs, ∀ k ≤ ceilLog2 c.nInputs, k * c.addLatency ≤ t →
    (x i lane (t - k * c.addLatency)).isSome ∧
      (c.multLatency ≤ t - k * c.addLatency →
        (x i lane (t - k * c.addLatency - c.multLatency)).isSome)

/-- Exact input-side service condition, including all intermediate current
guards. There is no physical valid/enable port in fir_col. -/
theorem sum_presence_iff (c : Config) (r : TapInheritance) (x : Inputs)
    (sync : FirTap.Lane → Stream) (lane : FirTap.Lane) (t : Nat)
    (hn : 0 < c.nInputs) :
    (execute c r x sync (.sum lane) t).isSome ↔ SumService c x lane t := by
  rw [execute_correct]
  change (sumSpec c r x lane t).isSome ↔ _
  unfold sumSpec
  rw [evalOptFixedTree_isSome c.addLatency _ (by simpa using hn)]
  simp [SumService, product_presence]

def TotalInputs (c : Config) (x : Inputs) : Prop :=
  ∀ i < c.nInputs, ∀ lane t, ∃ v, x i lane t = some v

theorem total_service (c : Config) (x : Inputs) (h : TotalInputs c x)
    (lane : FirTap.Lane) (t : Nat) : SumService c x lane t := by
  intro i hi k hk hkt
  obtain ⟨v, hv⟩ := h i hi lane (t - k * c.addLatency)
  refine ⟨by simp [hv], ?_⟩
  intro hm
  obtain ⟨w, hw⟩ := h i hi lane (t - k * c.addLatency - c.multLatency)
  simp [hw]

/-- Useful operation is guaranteed from inputs alone, for every positive size
and every clock, including present startup zeros. -/
theorem sum_progress (c : Config) (r : TapInheritance) (x : Inputs)
    (sync : FirTap.Lane → Stream) (h : TotalInputs c x)
    (hn : 0 < c.nInputs) (lane : FirTap.Lane) (t : Nat) :
    ∃ v, execute c r x sync (.sum lane) t = some v := by
  have hp := (sum_presence_iff c r x sync lane t hn).mpr (total_service c x h lane t)
  cases he : execute c r x sync (.sum lane) t with
  | none => simp [he] at hp
  | some v => exact ⟨v, rfl⟩

theorem productive_witness (c : Config) (v : Nat → FirTap.Lane → TV) :
    TotalInputs c (fun i lane _ => some (v i lane)) := by
  intro i hi lane t
  exact ⟨v i lane, rfl⟩

theorem forward_delivery (c : Config) (r : TapInheritance) (x : Inputs)
    (sync : FirTap.Lane → Stream) (i : Nat) (lane : FirTap.Lane) (s : Nat)
    (hi : i < c.nInputs) (v now : TV)
    (hv : x i lane s = some v) (hn : x i lane (s + 1) = some now) :
    execute c r x sync (.forward i lane) (s + 1) = some v := by
  rw [execute_correct]
  simp only [spec, hi, ↓reduceIte, forwardSpec]
  exact FirTap.delay_delivery 1 id (x i lane) s v now hv hn


theorem forwarding_order_lookup (n i : Nat) (lane : FirTap.Lane) (hi : i < n) :
    ((List.range n).flatMap (fun j => [Output.forward j .a, .forward j .b]))[2 * i + (lane.port - 1)]? = some (.forward i lane) := by
  have hoff : lane.port - 1 < 2 := by cases lane <;> simp [FirTap.Lane.port]
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
      rw [List.range_succ, List.flatMap_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      by_cases hin : i < n
      · rw [List.getElem?_append_left (by rw [forwarding_order_length]; omega)]
        exact ih i hin
      · have hin' : i = n := by omega
        subst i
        rw [List.getElem?_append_right (by rw [forwarding_order_length]; omega),
          forwarding_order_length]
        cases lane <;> simp [FirTap.Lane.port]

theorem forward_port_index (c : Config) (i : Nat) (lane : FirTap.Lane) :
    Output.port c (.forward i lane) - 1 = 2 * i + (lane.port - 1) := by
  cases lane <;> simp [Output.port, FirTap.Lane.port]

theorem sum_port_index (c : Config) (lane : FirTap.Lane) :
    Output.port c (.sum lane) - 1 = 2 * c.nInputs + (lane.port - 1) := by
  cases lane <;> simp [Output.port, FirTap.Lane.port]

/-- Each valid source-assigned physical output number selects that named
output, using the array's zero-based row index. -/
theorem output_order_lookup (c : Config) (o : Output) (ho : o.present c) :
    (outputOrder c)[Output.port c o - 1]? = some o := by
  cases o with
  | forward i lane =>
      have hi : i < c.nInputs := ho
      have hz : c.nInputs ≠ 0 := by omega
      have hoff : lane.port - 1 < 2 := by cases lane <;> simp [FirTap.Lane.port]
      simp only [outputOrder, hz, ↓reduceIte]
      rw [forward_port_index,
        List.getElem?_append_left (by rw [forwarding_order_length]; omega)]
      exact forwarding_order_lookup c.nInputs i lane hi
  | sum lane =>
      have hn : 0 < c.nInputs := ho
      have hz : c.nInputs ≠ 0 := by omega
      simp only [outputOrder, hz, ↓reduceIte]
      rw [sum_port_index,
        List.getElem?_append_right (by rw [forwarding_order_length]; omega),
        forwarding_order_length]
      cases lane <;> simp [FirTap.Lane.port]

theorem output_port_injective (c : Config) (a b : Output)
    (ha : a.present c) (hb : b.present c) (h : Output.port c a = Output.port c b) : a = b := by
  apply Option.some.inj
  calc
    some a = (outputOrder c)[Output.port c a - 1]? := (output_order_lookup c a ha).symm
    _ = (outputOrder c)[Output.port c b - 1]? := by rw [h]
    _ = some b := output_order_lookup c b hb

/-- Forwarded scalar outputs occupy ports 1 through 2*n in source order. -/
theorem forwarding_order_ports (c : Config) (n : Nat) :
    (((List.range n).flatMap (fun i => [Output.forward i .a, .forward i .b])).map
      (Output.port c)) = (List.range (2 * n)).map (fun j => j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.map_append, ih]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_cons, List.map_nil, Output.port]
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
      simp [List.range_succ, List.map_append, List.append_assoc, Nat.add_assoc]

/-- The public array is in strictly ascending physical-port order with no gaps.
The map-of-range form is exactly the list 1,...,output_count. -/
theorem output_order_ports (c : Config) :
    (outputOrder c).map (Output.port c) =
      (List.range (if c.nInputs = 0 then 0 else 2 * c.nInputs + 2)).map
        (fun j => j + 1) := by
  by_cases hz : c.nInputs = 0
  · simp [outputOrder, hz]
  · simp only [outputOrder, hz, ↓reduceIte, List.map_append,
      forwarding_order_ports, List.map_cons, List.map_nil, Output.port]
    rw [show 2 * c.nInputs + 2 = (2 * c.nInputs + 1) + 1 by omega]
    simp [List.range_succ, List.map_append, List.append_assoc, Nat.add_assoc]

theorem output_order_nodup (c : Config) : (outputOrder c).Nodup := by
  apply List.Nodup.of_map (Output.port c)
  rw [output_order_ports]
  exact List.Nodup.map (fun _ _ h => Nat.add_right_cancel h) List.nodup_range

/-- Exact physical-port array sample. The outer `some` also proves that both
the requested row and clock cell exist, even when the data itself is `none`. -/
theorem run_sample_optional (c : Config) (r : TapInheritance) (x : Inputs)
    (sync : FirTap.Lane → Stream) (T : Nat) (o : Output) (t : Nat)
    (ho : o.present c) (ht : t ≤ T) :
    ((run c r x sync T)[Output.port c o - 1]?.bind (·[t]?)) =
      some (spec c r x o t) := by
  simp only [run, Array.getElem?_map, List.getElem?_toArray,
    output_order_lookup c o ho, Option.map_some, Option.bind_some]
  simp [show t < T + 1 by omega, executePrefix_correct c r x sync T o t ht]

theorem run_sample (c : Config) (r : TapInheritance) (x : Inputs)
    (sync : FirTap.Lane → Stream) (T : Nat) (o : Output) (t : Nat)
    (ho : o.present c) (ht : t ≤ T) :
    ((run c r x sync T)[Output.port c o - 1]?.bind (·[t]?)).getD none =
      spec c r x o t := by
  rw [run_sample_optional c r x sync T o t ho ht]
  rfl

/-- The same represented value is present at clocks zero and two only. -/
def bubbleInputs (v : TV) : Inputs :=
  fun _ _ t => if t = 0 ∨ t = 2 then some v else none

theorem bubble_inputs_endpoints (v : TV) (i : Nat) (lane : FirTap.Lane) :
    bubbleInputs v i lane 0 = some v ∧
      bubbleInputs v i lane 1 = none ∧
      bubbleInputs v i lane 2 = some v := by
  simp [bubbleInputs]

theorem bubble_sum_latency (c : Config) (hn : c.nInputs = 2)
    (hm : c.multLatency = 1) (ha : c.addLatency = 1) :
    sumLatency c = 2 := by
  simp [sumLatency, hn, hm, ha, ceilLog2]

/-- Checking only the current input and the nominal contributing frame would
accept every input lane here. Actual execution is absent: the current product
at clock two also requires the missing multiplier input at clock one. -/
theorem optional_bubble_counterexample (c : Config) (r : TapInheritance)
    (sync : FirTap.Lane → Stream) (v : TV) (lane : FirTap.Lane)
    (hn : c.nInputs = 2) (hm : c.multLatency = 1)
    (ha : c.addLatency = 1) :
    sumLatency c = 2 ∧
      (∀ i < c.nInputs,
        (bubbleInputs v i lane 2).isSome ∧
        (bubbleInputs v i lane (2 - sumLatency c)).isSome) ∧
      execute c r (bubbleInputs v) sync (.sum lane) 2 = none := by
  have hL : sumLatency c = 2 := bubble_sum_latency c hn hm ha
  refine ⟨hL, ?_, ?_⟩
  · intro i hi
    simp [bubbleInputs, hL]
  · rw [← Option.not_isSome_iff_eq_none]
    intro hsome
    have hservice :=
      (sum_presence_iff c r (bubbleInputs v) sync lane 2 (by omega)).mp hsome
    have hcurrent := hservice 0 (by omega) 0 (Nat.zero_le _) (by simp)
    have hmissing := hcurrent.2 (by simp [hm])
    simp [bubbleInputs, hm] at hmissing
end Casper.FirCol

namespace Casper.FirCol
open Casper.HW Casper.Fixed Casper.Blocks
open Casper.Blocks.AdderTreeFamily

theorem tree_callback_exact (c : Config) :
    treeArguments c = [("n_inputs",toString c.nInputs), ("csp_latency",toString c.addLatency),
      ("first_stage_hdl",if c.firstStageHdl then "on" else "off"), ("adder_imp",c.adderImp)] ∧
    treeCallback c =
      [("n_inputs", .number "double" c.nInputs), ("csp_latency", .number "double" c.addLatency),
       ("adder_imp", .text c.adderImp), ("dvalid_en", .number "double" 0),
       ("floating_point", .number "double" 0),
       ("float_type", .number "double" 1), ("exp_width", .number "double" 0),
       ("frac_width", .number "double" 0), ("first_stage_hdl", .text (if c.firstStageHdl then "on" else "off"))] ∧
    treeConfig c = ⟨c.nInputs, c.addLatency, c.firstStageHdl, c.adderImp, false, false, 1, 0, 0⟩ := by
  refine ⟨rfl,rfl,?_⟩
  unfold treeConfig treeCallback
  cases c.firstStageHdl <;> rfl

theorem tree_limits (c : Config) :
    validation (treeConfig c) = none ↔
      0 < c.nInputs ∧ c.nInputs ≤ 2^53 ∧ c.addLatency ≤ 2^53 := by
  rw [validation_exact, (tree_callback_exact c).2.2]
  simp
  omega

theorem tree_pair_and_tail (c : Config) (first : Bool) (x y : SourceTree) (xs : List SourceTree) :
    sourceStage (treeConfig c) first (x::y::xs) =
      .add ⟨c.addLatency, false,
        if first then (if c.adderImp = "on" then true else c.firstStageHdl)
        else decide (c.adderImp = "Behavioral"),
        if c.adderImp = "Behavioral" then "Fabric" else c.adderImp⟩ x y ::
        sourceStage (treeConfig c) first xs ∧
    sourceStage (treeConfig c) first [x] = [.delay c.addLatency false x] := by
  rw [sourceStage, sourceStage, settings_exact, (tree_callback_exact c).2.2]
  simp [firstInput, gate]

theorem odd_delays_and_order (c : Config) (hn : 1 < c.nInputs) :
    ∃ tree, dataSource (treeConfig c) c.nInputs = some tree ∧
      tree.lanes = List.range c.nInputs ∧ (tree.hasDelay = false ↔ ∃ k, c.nInputs = 2 ^ k) := by
  obtain ⟨t,ht,hl⟩ := dataSource_lanes (treeConfig c) c.nInputs (by omega)
  exact ⟨t,ht,hl,dataSource_no_delay_iff_pow2 _ _ _ ht⟩

theorem column_timing (c : Config) (i : Nat) (lane : FirTap.Lane) :
    outputLatency c (.forward i lane) = 1 ∧
    outputLatency c (.sum lane) = c.multLatency + Nat.clog 2 c.nInputs * c.addLatency ∧
    syncDelayLatency (treeConfig c) = (Nat.clog 2 c.nInputs : Int) * c.addLatency := by
  rw [total_latency_exact, (tree_callback_exact c).2.2]
  simp [outputLatency, sumLatency, ceilLog2_eq_clog]

def signedTaps (r : TapInheritance) : TapInheritance :=
  fun i => {r i with coeffArith := .signed, coeffBool := false}

def syncOne : Stream := fun _ => some ⟨⟨1,.unsigned,0,false⟩,1⟩

def laneRoute (xs : List FirTap.Edit) (i : Nat) : FirTap.Route :=
  (xs[i]?.map fun x => FirTap.selectRoute (parsedFactor x)).getD (.direct false)

/-- Expanded high/low Constant, Concat, Reinterpret and Convert stages run
inside each wide tap. The execution bridge also covers the direct Constant. -/
def expandedTap (c : Config) (xs : List FirTap.Edit) (r : TapInheritance)
    (x : Inputs) (i : Nat) (o : FirTap.Output) : Stream :=
  FirTap.sourceExecute (tapConfig c r i) (laneRoute xs i) (tapInput x i) o

theorem expanded_tap_execution (d : DirectCode) (xs : List FirTap.Edit)
    (w : Nat) (bp : Int) (m l : Nat) (h imp : String)
    (r : TapInheritance) (x : Inputs) (i : Nat) (o : FirTap.Output)
    (hr : FirTap.InRange (laneRoute xs i)) :
    let c := assemble d xs w bp m l h imp
    expandedTap c xs r x i o =
      FirTap.execute (tapConfig c (signedTaps r) i) (tapInput x i) o := by
  intro c
  funext t
  unfold expandedTap
  rw [FirTap.source_execution _ _ _ _ _ hr]
  have hf : FirTap.folded (tapConfig c r i) (laneRoute xs i) = tapConfig c (signedTaps r) i := by
    unfold c assemble laneRoute tapConfig Config.coefficient
    simp only [List.getElem?_map]
    cases xs[i]? with
    | none => rfl
    | some a =>
      simp only [Option.map_some, Option.getD_some, FirTap.folded, laneCode]
      cases FirTap.selectRoute (parsedFactor a) <;> rfl
  rw [hf]

def expandedColumn (c : Config) (xs : List FirTap.Edit) (r : TapInheritance)
    (x : Inputs) (o : Output) (t : Nat) : Option TV :=
  match o with
  | .forward i lane =>
    if i < c.nInputs then expandedTap c xs r x i (tapForwardOutput lane) t else none
  | .sum lane =>
    let products := fun i => expandedTap c xs r x i (tapProductOutput lane)
    if c.nInputs = 0 then none
    else if c.nInputs = 1 then products 0 t
    else treeExecute c (treeInputs c.nInputs syncOne products t) t t

theorem expanded_column_correct (d : DirectCode) (xs : List FirTap.Edit)
    (w : Nat) (bp : Int) (m l : Nat) (h imp : String)
    (r : TapInheritance) (x : Inputs) (o : Output) (t : Nat)
    (hr : ∀ i, FirTap.InRange (laneRoute xs i)) :
    let c := assemble d xs w bp m l h imp
    expandedColumn c xs r x o t = spec c (signedTaps r) x o t := by
  intro c
  have he (i : Nat) (out : FirTap.Output) :=
    expanded_tap_execution d xs w bp m l h imp r x i out (hr i)
  rw [← execute_correct c _ _ (fun _ => syncOne)]
  unfold c
  cases o <;> simp only [expandedColumn, execute, executePrefix, he, productExecute, forwardExecute]

theorem child_ports (c : Config) (r : TapInheritance) (x : Inputs) (i t : Nat) :
    tapInput x i 1 t = x i .a t ∧ tapInput x i 2 t = x i .b t ∧
    (∀ p, p ≠ 1 → p ≠ 2 → tapInput x i p t = none) ∧
    tapConfig c (signedTaps r) i =
      ⟨c.coeffWidth, c.coeffBP, c.coeffCodes[i]?.getD 0, c.multLatency,
       {r i with coeffArith := .signed, coeffBool := false}⟩ ∧
    [tapForwardOutput .a, tapForwardOutput .b, tapProductOutput .a, tapProductOutput .b].map
      FirTap.Output.port = [1,2,3,4] ∧
    syncOne t = some ⟨⟨1,.unsigned,0,false⟩,1⟩ ∧
    canonicalInputPorts i .a = 2*i+1 ∧ canonicalInputPorts i .b = 2*i+2 := by
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl⟩
  intro p hp hq
  simp [tapInput,hp,hq]

theorem generated_tree_execution (c : Config) (ins : Array (Array (Option TV))) (T t : Nat) :
    treeExecute c ins T t =
      ((Netlist.sem 0 (adderTree ⟨c.nInputs,c.addLatency,c.firstStageHdl,c.adderImp,false,false⟩)
        ins T)[1]?.bind (·[t]?)).getD none := rfl

end Casper.FirCol

namespace Casper.FirCol
open Casper.HW Casper.Blocks
open Casper.Blocks.AdderTreeFamily

theorem tree_sync_path (c : Config) :
    let delay := (Nat.clog 2 c.nInputs : Int) * c.addLatency
    syncDraw (treeConfig c) =
      if delay = 0 then [⟨"sync_out", .output 1, ["sync"]⟩]
      else [⟨"sync_delay", .delay delay true false, ["sync"]⟩,
            ⟨"sync_out", .output 1, ["sync_delay"]⟩] := by
  rw [sync_draw_exact, (tree_callback_exact c).2.2]
  simp

theorem lane_selection (xs : List FirTap.Edit) (i : Nat) :
    laneRoute xs i = match xs[i]? with
      | some x => FirTap.selectRoute (parsedFactor x)
      | none => .direct false := by
  unfold laneRoute
  cases xs[i]? <;> rfl

/-- Child states are independent. Lookup is by the actual retained handle.
A legacy tree is removed before reuse_block searches for that name. -/
structure Children where
  workspace : FirTap.Workspace
  tapEnv : Nat → FirTap.Environment
  tapSaved : Nat → FirTap.Saved
  tapOld : Nat → Netlist FirTap.Node
  treeHash : Side → StateKey → Nat
  treeOld : Nat → Option Cache
  ports : Nat → List PortId
  treeLibrary : Side → Bool
  treeEditError : Side → Option DrawError
  treeFault : Side → Option DrawError

def reuseChild (w : FirTap.Workspace) (node : Node) (ref : String) (removed : Bool) :=
  FirTap.reuse w.parent node.name (if removed then [] else w.found node.name)
    (w.sameReference ref) w.force true

/-- Interpret the last saved coeff_text field against an ASCII expression.
The tap's raw numeric arrays carry the canonical mat2str(double(v),17)
token and full dimensions. A string scalar carries its character content. -/
def tapTextEqual (s : String) : FirTap.Edit → Bool
  | .chars t => textEqual s (.chars t)
  | .integral k z => textEqual s (.numeric k 1 1 [.integer z])
  | .raw k ds t =>
    let shape := [if s.isEmpty then 0 else 1, s.length]
    if k == "string" then ds == [1,1] && textEqual s (.stringScalar t)
    else if k == "char" then ds == shape && textEqual s (.chars t)
    else ["double","single","int8","uint8","int16","uint16","int32","uint32",
          "int64","uint64","logical"].contains k && ds == shape &&
      t == vectorText false (s.toList.map fun ch => toString ch.toNat)
  | .decimal .. | .defaults => false

def retainedTapHit (s : FirTap.Saved) (hash : FirTap.Hash) (a : FirTap.Args) : Bool :=
  let m := FirTap.readMask a
  let text := FirTap.coeffText (m.width.int? != some 0) m.factor
  FirTap.typedMatch s hash (FirTap.stateArgs a) &&
    (s.parameters.bind fun p => p.reverse.lookup "coeff_text").any (tapTextEqual text)

/-- Only the final parameter comparison uses isequal. The version, hash and
ordered snapshot are tested before it. A hit returns the original record. -/
def initializeRetainedTap (e : FirTap.Environment) (s : FirTap.Saved)
    (old : Netlist FirTap.Node) (a : FirTap.Args) : FirTap.DrawResult :=
  if e.mask != "fir_tap" then .failure .mask s
  else if let some err := FirTap.validateWords (FirTap.readMask a) then .failure err s
  else if let some err := e.emptyFault then .failure err s
  else if retainedTapHit s e.hash a then .hit old s
  else FirTap.redraw e s a

theorem tap_text_comparison (s t k : String) (z : Int) :
    (tapTextEqual s (.integral k z) = true ↔
      s.length = 1 ∧ [Atom.integer z] = s.toList.map (fun ch => Atom.integer ch.toNat)) ∧
    (tapTextEqual s (.chars t) = true ↔ s = t) ∧
    (tapTextEqual s (.raw "string" [1,1] t) = true ↔ s = t) ∧
    tapTextEqual "12" (.raw "double" [1,2] "[49 50]") = true ∧
    tapTextEqual "12" (.raw "double" [2,1] "[49 50]") = false ∧
    tapTextEqual "" (.raw "uint8" [0,0] "[]") = true ∧
    tapTextEqual "" (.raw "double" [1,0] "[]") = false := by
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · by_cases h : s = ""
    · simp [tapTextEqual, textEqual, h]
    · simp [tapTextEqual, textEqual, h, eq_comm (a := (1 : Nat))]
  · simp [tapTextEqual, textEqual]
  · simp [tapTextEqual, textEqual]

/-- The complete raw comparison. A string scalar has its own dimensions.
Character rows and numeric codes use the shape of the expression, including
the 0-by-0 empty character array. The numeric token lists codes in order. -/
theorem tap_raw_text_iff (s k t : String) (ds : List Nat) :
    let shape := [if s = "" then 0 else 1, s.length]
    let codes := s.toList.map fun ch => toString ch.toNat
    tapTextEqual s (.raw k ds t) = true ↔
      (k = "string" ∧ ds = [1,1] ∧ s = t) ∨
      (k = "char" ∧ ds = shape ∧ s = t) ∨
      (k ∈ ["double","single","int8","uint8","int16","uint16","int32","uint32",
            "int64","uint64","logical"] ∧ ds = shape ∧
        t = match codes with
            | [code] => code
            | _ => "[" ++ String.intercalate " " codes ++ "]") := by
  by_cases hs : k = "string"
  · subst k
    simp [tapTextEqual, textEqual]
  by_cases hc : k = "char"
  · subst k
    simp [tapTextEqual, textEqual, String.isEmpty_iff]
  simp [tapTextEqual, hs, hc, String.isEmpty_iff, and_assoc, vectorText]
  intro _ _
  generalize s.toList.map (fun ch => ch.toNat.repr) = codes
  rcases codes with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl

theorem tap_text_exclusions (s k t : String) :
    tapTextEqual s (.decimal k t) = false ∧ tapTextEqual s .defaults = false :=
  ⟨rfl, rfl⟩

theorem tap_text_regressions :
    tapTextEqual "12" (.raw "char" [1,2] "12") = true ∧
    tapTextEqual "12" (.raw "char" [2,1] "12") = false ∧
    tapTextEqual "12" (.raw "char" [1,2] "13") = false ∧
    tapTextEqual "12" (.raw "string" [1,1] "12") = true ∧
    tapTextEqual "12" (.raw "string" [1,2] "12") = false ∧
    tapTextEqual "12" (.raw "string" [1,1] "13") = false ∧
    tapTextEqual "12" (.raw "uint16" [1,2] "[49 50]") = true ∧
    tapTextEqual "12" (.raw "uint16" [1,2] "[49 51]") = false ∧
    tapTextEqual "12" (.raw "double" [1,2] "[49 51]") = false ∧
    tapTextEqual "12" (.raw "cell" [1,2] "[49 50]") = false ∧
    tapTextEqual "1" (.decimal "double" "0.125") = false := by decide

theorem retained_tap_hit_iff (s : FirTap.Saved) (hash : FirTap.Hash) (a : FirTap.Args) :
    retainedTapHit s hash a = true ↔
      s.scalarStruct = true ∧ s.version = some 3 ∧
      s.hash = some (hash (FirTap.stateArgs a)) ∧ s.snapshot = some (FirTap.stateArgs a) ∧
      (s.parameters.bind fun p => p.reverse.lookup "coeff_text").any
        (tapTextEqual (FirTap.coeffText ((FirTap.readMask a).width.int? != some 0)
          (FirTap.readMask a).factor)) = true := by
  simp only [retainedTapHit, FirTap.typedMatch, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem retained_tap_order (e : FirTap.Environment) (s : FirTap.Saved)
    (g : Netlist FirTap.Node) (a : FirTap.Args) :
    initializeRetainedTap e s g a =
      if e.mask = "fir_tap" then
        match FirTap.validateWords (FirTap.readMask a), e.emptyFault with
        | some err,_ => .failure err s
        | none,some err => .failure err s
        | none,none => if retainedTapHit s e.hash a then .hit g s else FirTap.redraw e s a
      else .failure .mask s := by
  cases h : FirTap.validateWords (FirTap.readMask a) <;> cases k : e.emptyFault <;>
    by_cases hm : e.mask = "fir_tap" <;> simp [initializeRetainedTap,h,k,hm]

theorem retained_tap_regression (e : FirTap.Environment) (g : Netlist FirTap.Node)
    (hm : e.mask = "fir_tap") (he : e.emptyFault = none) :
    let a := tapCallback ⟨[1],25,24,3,0,false,"Fabric"⟩ (.integral "double" 1)
    let key := FirTap.stateArgs a
    let other := FirTap.stateArgs (FirTap.callback (.integral "single" 1)
      (.integral "double" 3) (.integral "double" 25) (.integral "double" 24))
    let good : FirTap.Saved := ⟨true,some 3,some (e.hash key),some key,
      some [("coeff_text",.chars "stale"),("coeff_text",.integral "double" 49)],true⟩
    let bad := {good with parameters := some [("coeff_text",.integral "double" 50)]}
    let changed := {good with snapshot := some other}
    key.reverse.lookup "coeff_text" = some (.chars "1") ∧
    retainedTapHit good e.hash a = true ∧ retainedTapHit bad e.hash a = false ∧
    retainedTapHit changed e.hash a = false ∧
    initializeRetainedTap e good g a = .hit g good ∧
    initializeRetainedTap e bad g a = FirTap.redraw e bad a ∧
    initializeRetainedTap e changed g a = FirTap.redraw e changed a := by
  intro a key other good bad changed
  have hv : FirTap.validateWords (FirTap.readMask a) = none := rfl
  have hg : retainedTapHit good e.hash a = true := by
    rw [retained_tap_hit_iff]
    refine ⟨rfl,rfl,rfl,rfl,?_⟩
    change tapTextEqual "1" (.integral "double" 49) = true
    decide
  have hb : retainedTapHit bad e.hash a = false := by
    change (FirTap.typedMatch bad e.hash key && tapTextEqual "1" (.integral "double" 50)) = false
    rw [show tapTextEqual "1" (.integral "double" 50) = false by decide, Bool.and_false]
  have hc : retainedTapHit changed e.hash a = false := by
    rw [Bool.eq_false_iff, Ne, retained_tap_hit_iff]
    intro h
    have hn : other ≠ key := by decide
    exact hn (Option.some.inj h.2.2.2.1)
  refine ⟨rfl,hg,hb,hc,?_,?_,?_⟩ <;> rw [retained_tap_order] <;>
    simp only [hm, ite_true, hv, he, hg, hb, hc, Bool.false_eq_true, ite_false]

def tapDraw (ch : Children) (i : Nat) (c : Config) (x : FirTap.Edit) : Option FirTap.DrawResult :=
  let args := tapCallback c x
  match reuseChild ch.workspace (.tap i) "casper_library_downconverter/fir_tap" false with
  | .duplicate => none
  | .retain handle _ =>
    some (initializeRetainedTap (ch.tapEnv i) (ch.tapSaved handle) (ch.tapOld handle) args)
  | _ => some (FirTap.initializeTap (ch.tapEnv i) ⟨true,none,none,none,none,false⟩ FirTap.empty args)

def treeDraw (ch : Children) (removed : List Side) (side : Side) (c : Config) :
    Option AdderTreeFamily.Result :=
  let draw := fun cache ports => initializeTree "adder_tree" (treeCallback c)
    (ch.treeHash side) cache ports (ch.treeLibrary side) (ch.treeEditError side) (ch.treeFault side)
  match reuseChild ch.workspace (.tree side) "casper_library_misc/adder_tree" (removed.contains side) with
  | .duplicate => none
  | .retain handle _ => some (draw (ch.treeOld handle) (ch.ports handle))
  | _ => some (draw none libraryTemplateInports)

/-- Replay the child requests of a completed plan, separating host outcomes
from the parent projection. No requests are issued by a cached parent. -/
def delegated (ch : Children) (a : Args) : Casper.FirCol.Result →
    List (Option FirTap.DrawResult) × List (Option AdderTreeFamily.Result)
  | .drawn p _ =>
    match p.resolved with
    | none => ([],[])
    | some c =>
      (((readFields a).coeff.edits.zipIdx.map fun xi => tapDraw ch xi.2 c xi.1),
       if 1 < c.nInputs then [.real,.imag].map (fun side => treeDraw ch p.removeTrees side c) else [])
  | _ => ([],[])

theorem delegated_order (ch : Children) (a : Args) (e : Environment) (s : Saved) (c : Config)
    (g : Drawing) :
    delegated ch a (.cached g s) = ([],[]) ∧
    delegated ch a (.drawn ⟨none, emptyDrawing, [], [], []⟩ s) = ([],[]) ∧
    delegated ch a (.drawn (makePlan e (readFields a) c) s) =
      (((readFields a).coeff.edits.zipIdx.map fun xi => tapDraw ch xi.2 c xi.1),
        if 1 < c.nInputs then
          [treeDraw ch (staleTrees e.existingTrees c.nInputs) .real c,
           treeDraw ch (staleTrees e.existingTrees c.nInputs) .imag c] else []) := ⟨rfl,rfl,rfl⟩

theorem reuse_policy (w : FirTap.Workspace) (node : Node) (ref : String) (removed : Bool) :
    reuseChild w node ref removed =
      match FirTap.directHandles w.parent (if removed then [] else w.found node.name) with
      | [] => .add (w.parent ++ "/" ++ node.name.replace "/" "//")
      | [h] =>
        if w.sameReference ref h = true ∨ w.force = true then .retain h true
        else .replace h (w.parent ++ "/" ++ node.name.replace "/" "//")
      | _ => .duplicate := by
  unfold reuseChild
  rw [FirTap.reuse_control]
  simp [FirTap.directHandles]
  rfl

theorem tap_cache_policy (ch : Children) (i : Nat) (c : Config) (x : FirTap.Edit) :
    tapDraw ch i c x =
      match reuseChild ch.workspace (.tap i) "casper_library_downconverter/fir_tap" false with
      | .duplicate => none
      | .retain handle _ =>
        some (initializeRetainedTap (ch.tapEnv i) (ch.tapSaved handle) (ch.tapOld handle) (tapCallback c x))
      | _ => some (FirTap.initializeTap (ch.tapEnv i) ⟨true,none,none,none,none,false⟩
        FirTap.empty (tapCallback c x)) := rfl

theorem tree_cache_policy (ch : Children) (removed : List Side) (side : Side) (c : Config) :
    treeDraw ch removed side c =
      match reuseChild ch.workspace (.tree side) "casper_library_misc/adder_tree" (removed.contains side) with
      | .duplicate => none
      | .retain h _ => some (initializeTree "adder_tree" (treeCallback c) (ch.treeHash side)
          (ch.treeOld h) (ch.ports h) (ch.treeLibrary side) (ch.treeEditError side) (ch.treeFault side))
      | _ => some (initializeTree "adder_tree" (treeCallback c) (ch.treeHash side)
          none libraryTemplateInports (ch.treeLibrary side) (ch.treeEditError side) (ch.treeFault side)) := rfl

theorem legacy_tree_recreated (ch : Children) (removed : List Side) (side : Side) (c : Config)
    (h : side ∈ removed) :
    treeDraw ch removed side c = some (initializeTree "adder_tree" (treeCallback c) (ch.treeHash side)
      none libraryTemplateInports (ch.treeLibrary side) (ch.treeEditError side) (ch.treeFault side)) := by
  rw [tree_cache_policy, show removed.contains side = true by simp [h]]
  rfl

theorem child_state_keys (c : Config) (x : FirTap.Edit) (hw : 0 < c.coeffWidth) :
    FirTap.stateArgs (tapCallback c x) =
      [("defaults",.defaults), ("factor",parsedFactor x), ("csp_latency",.integral "double" c.multLatency),
       ("coeff_bit_width",.integral "double" c.coeffWidth), ("coeff_bin_pt",.integral "double" c.coeffBP),
       ("coeff_text",.chars (FirTap.coeffText true (parsedFactor x)))] ∧
    AdderTreeFamily.stateArgs (treeCallback c) =
      (("defaults",AdderTreeFamily.directDefaults),
       ("adder_tree_draw_version", .number "double" 5) ::
       ("draw_version", .number "double" 3) :: treeCallback c) := by
  refine ⟨?_,rfl⟩
  rw [FirTap.stateArgs, tapCallback, (FirTap.callback_fields _ _ _ _).2]
  simp only [FirTap.Edit.int?]
  rw [bne_iff_ne.mpr (by simp; omega)]
  rfl

end Casper.FirCol

namespace Casper.FirCol

def executePlan (p : Plan) (f : Fields) (r : TapInheritance) (x : Inputs)
    (o : Output) (t : Nat) : Option HW.TV :=
  p.resolved.bind fun c => expandedColumn c f.coeff.edits r x o t

theorem plan_execution (e : Environment) (f : Fields) (r : TapInheritance)
    (x : Inputs) (o : Output) (t : Nat) (c : Config)
    (hp : prepare e.direct f = .ok c) (hr : ∀ i, FirTap.InRange (laneRoute f.coeff.edits i)) :
    executePlan (makePlan e f c) f r x o t = spec c (signedTaps r) x o t := by
  unfold prepare at hp
  dsimp only at hp
  split at hp
  · split_ifs at hp
    rw [← Except.ok.inj hp]
    exact expanded_column_correct _ _ _ _ _ _ _ _ _ _ _ _ hr
  · contradiction

theorem default_resolution (d : DirectCode) :
    validate (readFields libraryCall) = none ∧ keyText libraryCall = "" ∧
    validate (readFields []) = none ∧ keyText [] = "0.10000000000000001" ∧
    prepare d (readFields []) =
      .ok ⟨[d "0.10000000000000001" 25 24],25,24,3,0,false,"Fabric"⟩ := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem validation_edges (f : Fields) :
    validate {f with count := number 0} = none ∧
    validate {f with count := number 2, width := number 0} = some .width ∧
    validate {f with count := number 1, width := number 4097, coeff := .numeric "int64" 1 1 [.integer 9007199254740993]} = some .wordWidth ∧
    validate {f with count := number 1, width := number 4096, point := .chars "bad", coeff := .numeric "uint64" 1 1 [.integer 18446744073709551615]} = some .wordPoint ∧
    validate {f with count := number 1, width := number 4097, point := .chars "bad", coeff := .numeric "int64" 1 1 [.integer 9007199254740992]} = none := by
  refine ⟨rfl,rfl,?_,?_,?_⟩ <;> rfl

end Casper.FirCol

namespace Casper.FirCol
namespace Simulink
open Casper.Simulink

open Casper.HW Casper.Blocks.AdderTreeFamily

abbrev Types (c : Config) := Fin c.nInputs → FirTap.Lane → Ty

def inputs (c : Config) (ty : Types c) : Ports :=
  ⟨Fin c.nInputs × FirTap.Lane, fun i => ty i.1 i.2, true⟩

def outputs (c : Config) (r : TapInheritance) (ty : Types c) : Ports :=
  let pin : Output → Ty
    | .forward i l => if h : i < c.nInputs then ty ⟨i, h⟩ l else packed 0
    | .sum l => treeFixedTy (fun i : Fin c.nInputs => (productWord c r i l ⟨ty i l, 0⟩).ty)
  ⟨{o : Output // o.present c}, fun o => pin o.val, true⟩

def encode {c : Config} {ty : Types c} (x : Casper.Simulink.Stream (inputs c ty)) :
    Inputs := fun i l t =>
  if h : i < c.nInputs then some ((x t).tv (⟨i, h⟩, l)) else none

/-- Forwarded samples have a separate one-clock delay. The alignment
pulse follows the two sums, independently of the terminated tree sync. -/
def frame (c : Config) (r : TapInheritance) (ty : Types c) (y : Output → Option TV)
    (pulse : Bool) : PortFrame (outputs c r ty) :=
  ⟨fun o => Bridge.unpack ((outputs c r ty).ty o) (y o.val), pulse⟩

def block (c : Config) (r : TapInheritance) (ty : Types c) :
    SimulinkBlock (inputs c ty) (outputs c r ty) :=
  ⟨fun x t => frame c r ty (fun o => execute c r (encode x) (fun _ _ => none) o t)
    (shift (sumLatency c) false (pulses x) t)⟩

theorem spec (c : Config) (r : TapInheritance) (ty : Types c) :
    Spec (block c r ty) (fun x t =>
      frame c r ty (fun o => Casper.FirCol.spec c r (encode x) o t)
        (shift (sumLatency c) false (pulses x) t)) := by
  intro x
  funext t
  simp only [block, execute_correct]

theorem sync (c : Config) (r : TapInheritance) (ty : Types c) :
    SyncContract (block c r ty) (sumLatency c) :=
  ⟨rfl, rfl, fun _ => rfl⟩

end Simulink
end Casper.FirCol
