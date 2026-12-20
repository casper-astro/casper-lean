/- Public sync_gen contract assembled from the independently defined history
   specification, the actual drawing refinement, and the resolved frontend. -/
import CasperLean.Blocks.SyncGenCircuit
import CasperLean.Blocks.SyncGenHistory
import CasperLean.Blocks.SyncGenInit
import CasperLean.Core.Ports

namespace Casper.Blocks.SyncGen

open Casper.HW

@[simp] theorem bit_eq_iff (a b : Bool) : bit a = bit b ↔ a = b := by
  cases a <;> cases b <;> simp [bit]

theorem execute_eq_bit_iff (c : CoreConfig) (xs : Nat → Inputs) (t : Nat) (b : Bool) :
    execute c xs t = some (bit b) ↔ specPulse c.rawConstant xs t = b := by
  rw [execute_complete]
  simp only [Option.some.injEq, bit_eq_iff]

/-- Observe actual executable high outputs, rather than an assumed event trace. -/
def outputPulse (c : CoreConfig) (xs : Nat → Inputs) (t : Nat) : Bool :=
  decide (execute c xs t = some (bit true))

@[simp] theorem outputPulse_eq_spec (c : CoreConfig) (xs : Nat → Inputs) (t : Nat) :
    outputPulse c xs t = specPulse c.rawConstant xs t := by
  cases h : specPulse c.rawConstant xs t <;>
    simp [outputPulse, execute_complete, h]

/-- Event identities in the half-open clock interval [0,T), in clock order. -/
def observedEvents (c : CoreConfig) (xs : Nat → Inputs) (T : Nat) : List Nat :=
  (List.range T).filter (fun t => outputPulse c xs t)

def specifiedEvents (raw : Int) (xs : Nat → Inputs) (T : Nat) : List Nat :=
  (List.range T).filter (fun t => specPulse raw xs t)

def eventCount (c : CoreConfig) (xs : Nat → Inputs) (T : Nat) : Nat :=
  countBefore (outputPulse c xs) T

theorem observed_events_exact (c : CoreConfig) (xs : Nat → Inputs) (T : Nat) :
    observedEvents c xs T = specifiedEvents c.rawConstant xs T := by
  simp only [observedEvents, specifiedEvents, outputPulse_eq_spec]

theorem observed_event_mem (c : CoreConfig) (xs : Nat → Inputs) (T t : Nat) :
    t ∈ observedEvents c xs T ↔ t < T ∧ execute c xs t = some (bit true) := by
  simp [observedEvents, outputPulse, execute_eq_bit_iff]

theorem observed_events_nodup (c : CoreConfig) (xs : Nat → Inputs) (T : Nat) :
    (observedEvents c xs T).Nodup :=
  List.Nodup.filter (fun t => outputPulse c xs t) (List.nodup_range (n := T))

theorem observed_events_ordered (c : CoreConfig) (xs : Nat → Inputs) (T : Nat) :
    (observedEvents c xs T).Pairwise (· < ·) :=
  List.Pairwise.filter (fun t => outputPulse c xs t) (List.pairwise_lt_range (n := T))

theorem countBefore_filter_length (p : Nat → Bool) (T : Nat) :
    countBefore p T = ((List.range T).filter p).length := by
  induction T with
  | zero => rfl
  | succ T ih =>
      rw [countBefore, List.range_succ, List.filter_append, List.length_append, ← ih]
      cases h : p T <;> simp [h]

theorem event_count_length (c : CoreConfig) (xs : Nat → Inputs) (T : Nat) :
    eventCount c xs T = (observedEvents c xs T).length :=
  countBefore_filter_length _ _

theorem event_count_exact (c : CoreConfig) (xs : Nat → Inputs) (T : Nat) :
    eventCount c xs T = countBefore (specPulse c.rawConstant xs) T := by
  have same : outputPulse c xs = specPulse c.rawConstant xs :=
    funext (outputPulse_eq_spec c xs)
  simp only [eventCount, same]

/-- A run includes its final clock, so its exact event count uses [0,T+1). -/
theorem run_event_count (c : CoreConfig) (xs : Nat → Inputs) (T : Nat) :
    ((((run c xs T)[0]!).toList).filter (fun value => decide (value = some (bit true)))).length =
      eventCount c xs (T + 1) := by
  rw [event_count_length]
  simp [run, observedEvents, outputPulse, List.filter_map, Function.comp_def,
    execute_eq_bit_iff]

theorem run_prefix (c : CoreConfig) (xs : Nat → Inputs) (A B : Nat) (earlier : A ≤ B) :
    (((run c xs B)[0]!).toList).take (A + 1) = ((run c xs A)[0]!).toList := by
  simp [run, ← List.map_take, List.take_range,
    Nat.min_eq_left (Nat.add_le_add_right earlier 1)]

/-- Current high outputs are exactly starts of high runs of the combined cause. -/
theorem event_identity (c : CoreConfig) (xs : Nat → Inputs) (t : Nat) :
    execute c xs t = some (bit true) ↔
      specReset c.rawConstant xs t = true ∧
        previous (specReset c.rawConstant xs) t = false := by
  rw [execute_eq_bit_iff]
  exact pulse_iff _ _ _

theorem successor_event_origin (c : CoreConfig) (xs : Nat → Inputs) (t : Nat) :
    execute c xs (t + 1) = some (bit true) ↔
      ((threshold c.rawConstant (xs t) ≤ ((specRegs c.rawConstant xs t).q : Int)) ∨
        manualEdges xs (t + 1) = true) ∧ specReset c.rawConstant xs t = false := by
  rw [execute_eq_bit_iff]
  exact pulse_origin _ _ _

theorem initial_event (c : CoreConfig) (xs : Nat → Inputs) :
    execute c xs 0 = some (bit (lsb (xs 0).sync)) := by
  rw [execute_complete, spec_initial_pulse]

/-- Full trace contract, with the independently defined specification on the
right-hand side and no internal correctness premise. -/
def publicContract (c : CoreConfig) (xs : Nat → Inputs) : Prop :=
  (∀ t, cells c xs t = representedCells (specRegs c.rawConstant xs t)
    (previousSync xs t) (previous (specReset c.rawConstant xs) t)) ∧
  (∀ t, execute c xs t = some (bit (specPulse c.rawConstant xs t))) ∧
  (∀ T, run c xs T = #[(List.range (T + 1)).toArray.map
    (fun t => some (bit (specPulse c.rawConstant xs t)))]) ∧
  (∀ T, (run c xs T).size = 1 ∧ ((run c xs T)[0]!).size = T + 1) ∧
  (∀ T, observedEvents c xs T = specifiedEvents c.rawConstant xs T)

theorem main_complete (c : CoreConfig) (xs : Nat → Inputs) : publicContract c xs :=
  ⟨state_complete c xs, execute_complete c xs, run_contract c xs,
    run_shape c xs, observed_events_exact c xs⟩

theorem counter_bound (c : CoreConfig) (xs : Nat → Inputs) (t : Nat) :
    ∃ q, cells c xs t .counter = some (countTV q) ∧ q < modulus := by
  refine ⟨(specRegs c.rawConstant xs t).q, ?_, spec_counter_bound _ _ _⟩
  rw [state_complete]
  rfl

theorem comparison_latency (c : CoreConfig) (xs : Nat → Inputs) (t : Nat) :
    cells c xs (t + 1) .comparison =
      some (bit (!(specReset c.rawConstant xs t &&
        decide (threshold c.rawConstant (xs t) < ((specRegs c.rawConstant xs t).q : Int))) &&
        decide (threshold c.rawConstant (xs t) ≤
          ((specRegs c.rawConstant xs t).q : Int)))) := by
  rw [state_complete]
  rfl

theorem counter_reset_priority (c : CoreConfig) (xs : Nat → Inputs) (t : Nat)
    (reset : specReset c.rawConstant xs t = true) :
    cells c xs (t + 1) .counter = some (countTV 0) := by
  rw [state_complete]
  change some (countTV ((regs (thresholds c.rawConstant xs) (manualEdges xs) (t + 1)).q)) = _
  rw [reset_priority _ _ t reset]

theorem manual_priority (c : CoreConfig) (xs : Nat → Inputs) (t : Nat)
    (manual : manualEdges xs t = true) :
    cells c xs (t + 1) .counter = some (countTV 0) := by
  apply counter_reset_priority
  simp [specReset, resetAt, manual]

theorem counter_step_no_reset (c : CoreConfig) (xs : Nat → Inputs) (t : Nat)
    (reset : specReset c.rawConstant xs t = false) :
    cells c xs (t + 1) .counter =
      some (countTV (((specRegs c.rawConstant xs t).q + 1) % modulus)) := by
  rw [state_complete]
  change some (countTV ((regs (thresholds c.rawConstant xs) (manualEdges xs) (t + 1)).q)) = _
  change resetAt (thresholds c.rawConstant xs) (manualEdges xs) t = false at reset
  rw [q_succ, reset]
  rfl

theorem counter_wrap (c : CoreConfig) (xs : Nat → Inputs) (t : Nat)
    (reset : specReset c.rawConstant xs t = false)
    (maximum : (specRegs c.rawConstant xs t).q = modulus - 1) :
    cells c xs (t + 1) .counter = some (countTV 0) := by
  rw [counter_step_no_reset c xs t reset, maximum]
  have successor : modulus - 1 + 1 = modulus := Nat.sub_add_cancel (by have h := modulus_pos; omega)
  rw [successor, Nat.mod_self]

theorem no_adjacent_outputs (c : CoreConfig) (xs : Nat → Inputs) (t : Nat)
    (high : execute c xs t = some (bit true)) :
    execute c xs (t + 1) = some (bit false) := by
  apply (execute_eq_bit_iff c xs (t + 1) false).mpr
  exact no_consecutive_pulses _ _ t ((execute_eq_bit_iff c xs t true).mp high)

theorem adjacent_causes_coalesce (c : CoreConfig) (xs : Nat → Inputs) (t : Nat)
    (earlier : specReset c.rawConstant xs t = true) :
    execute c xs (t + 1) = some (bit false) := by
  apply (execute_eq_bit_iff c xs (t + 1) false).mpr
  exact merged_cause_not_duplicate _ _ t earlier

theorem separated_manual_delivery (c : CoreConfig) (xs : Nat → Inputs) (t : Nat)
    (manual : manualEdges xs t = true)
    (separate : previous (specReset c.rawConstant xs) t = false) :
    execute c xs t = some (bit true) := by
  apply (execute_eq_bit_iff c xs t true).mpr
  exact manual_delivery _ _ t manual separate

/-- Equality of effective input controls suffices; equality of raw register
words is not required. Current thresholds cannot bypass the registered comparator. -/
theorem effective_control_irrelevance (c d : CoreConfig) (xs ys : Nat → Inputs) (t : Nat)
    (sameThreshold : ∀ u < t, thresholds c.rawConstant xs u = thresholds d.rawConstant ys u)
    (sameManual : ∀ u ≤ t, manualEdges xs u = manualEdges ys u) :
    execute c xs t = execute d ys t := by
  rw [execute_complete, execute_complete]
  apply congrArg (fun b => some (bit b))
  exact pulse_prefix _ _ _ _ t sameThreshold sameManual

theorem execute_prefix_irrelevance (c : CoreConfig) (xs ys : Nat → Inputs) (t : Nat)
    (same : ∀ u ≤ t, xs u = ys u) : execute c xs t = execute c ys t := by
  apply effective_control_irrelevance
  · intro u hu
    simp only [thresholds, same u (by omega)]
  · intro u hu
    apply rise_prefix
    intro v hv
    rw [same v (by omega)]

theorem run_prefix_inputs (c : CoreConfig) (xs ys : Nat → Inputs) (T : Nat)
    (same : ∀ u ≤ T, xs u = ys u) : run c xs T = run c ys T := by
  unfold run
  apply congrArg (fun stream : Array (Option TV) => #[stream])
  apply Array.map_congr_left
  intro t ht
  have within : t < T + 1 := List.mem_range.mp (List.mem_toArray.mp ht)
  apply execute_prefix_irrelevance
  intro u hu
  exact same u (by omega)

theorem quiet_variable_contract (c : CoreConfig) (k : Word) (t : Nat) :
    execute c (variableQuiet k) t =
      some (bit (decide (t % (k.val + 2) = k.val + 1))) := by
  rw [execute_complete, variableQuiet_spec, quiet_pulse_closed k.val k.isLt]
  rfl

theorem quiet_variable_unique_event (c : CoreConfig) (k : Word) (t : Nat) :
    execute c (variableQuiet k) t = some (bit true) ↔
      ∃! n, t = pulsePos k.val n := by
  rw [execute_eq_bit_iff, variableQuiet_spec]
  exact quiet_pulse_unique_identity k.val k.isLt t

theorem quiet_variable_at_event (c : CoreConfig) (k : Word) (n : Nat) :
    execute c (variableQuiet k) (pulsePos k.val n) = some (bit true) := by
  apply (execute_eq_bit_iff _ _ _ _).mpr
  rw [variableQuiet_spec]
  exact quiet_pulse_at_identity k.val k.isLt n

theorem quiet_variable_ordered_events (c : CoreConfig) (k : Word) (n m : Nat) :
    execute c (variableQuiet k) (pulsePos k.val n) = some (bit true) ∧
    execute c (variableQuiet k) (pulsePos k.val m) = some (bit true) ∧
    (pulsePos k.val n < pulsePos k.val m ↔ n < m) :=
  ⟨quiet_variable_at_event c k n, quiet_variable_at_event c k m,
    pulsePos_order k.val n m⟩

theorem quiet_variable_first (c : CoreConfig) (k : Word) :
    execute c (variableQuiet k) (k.val + 1) = some (bit true) ∧
    ∀ t, t < k.val + 1 → execute c (variableQuiet k) t = some (bit false) := by
  constructor
  · simpa [pulsePos] using quiet_variable_at_event c k 0
  · intro t ht
    rw [quiet_variable_contract, Nat.mod_eq_of_lt (show t < k.val + 2 by omega)]
    simp [show t ≠ k.val + 1 by omega]

theorem quiet_variable_count (c : CoreConfig) (k : Word) (T : Nat) :
    eventCount c (variableQuiet k) T = T / (k.val + 2) := by
  rw [event_count_exact]
  have same : specPulse c.rawConstant (variableQuiet k) = quietPulse k.val :=
    funext (variableQuiet_spec c.rawConstant k)
  rw [same]
  exact quiet_count k.val k.isLt T

theorem quiet_variable_events_length (c : CoreConfig) (k : Word) (T : Nat) :
    (observedEvents c (variableQuiet k) T).length = T / (k.val + 2) := by
  rw [← event_count_length, quiet_variable_count]

theorem quiet_variable_delivery_after (c : CoreConfig) (k : Word) (start : Nat) :
    ∃ t, start < t ∧ t ≤ start + (k.val + 2) ∧
      execute c (variableQuiet k) t = some (bit true) := by
  obtain ⟨t, later, bound, high⟩ := quiet_delivery_after k.val k.isLt start
  refine ⟨t, later, bound, ?_⟩
  apply (execute_eq_bit_iff _ _ _ _).mpr
  rw [variableQuiet_spec]
  exact high

theorem quiet_variable_unbounded (c : CoreConfig) (k : Word) :
    ∀ start, ∃ t, start < t ∧ execute c (variableQuiet k) t = some (bit true) := by
  intro start
  obtain ⟨t, later, _, high⟩ := quiet_variable_delivery_after c k start
  exact ⟨t, later, high⟩

/-- Constant selection with all delivered register words initially and always zero. -/
def constantQuiet : Nat → Inputs := fun _ =>
  { sync := ⟨0, modulus_pos⟩
    syncPeriodSel := ⟨0, modulus_pos⟩
    syncPeriodVar := ⟨0, modulus_pos⟩ }

theorem constantQuiet_spec (raw : Int) (k : Nat)
    (constant : saturate32 raw = (k : Int)) (t : Nat) :
    specPulse raw constantQuiet t = quietPulse k t := by
  have ht : thresholds raw constantQuiet = fun _ => (k : Int) := by
    funext u
    simp [thresholds, threshold, constantQuiet, lsb, constant]
  have hm : manualEdges constantQuiet = fun _ => false := by
    funext u
    simp [manualEdges, rise, constantQuiet, lsb]
  simp only [specPulse, ht, hm, quietPulse]

theorem quiet_constant_contract (c : CoreConfig) (k : Nat) (legal : k < modulus)
    (constant : saturate32 c.rawConstant = (k : Int)) (t : Nat) :
    execute c constantQuiet t = some (bit (decide (t % (k + 2) = k + 1))) := by
  rw [execute_complete, constantQuiet_spec c.rawConstant k constant,
    quiet_pulse_closed k legal]
  rfl

theorem quiet_constant_unique_event (c : CoreConfig) (k : Nat) (legal : k < modulus)
    (constant : saturate32 c.rawConstant = (k : Int)) (t : Nat) :
    execute c constantQuiet t = some (bit true) ↔ ∃! n, t = pulsePos k n := by
  rw [execute_eq_bit_iff, constantQuiet_spec c.rawConstant k constant]
  exact quiet_pulse_unique_identity k legal t

theorem quiet_constant_at_event (c : CoreConfig) (k : Nat) (legal : k < modulus)
    (constant : saturate32 c.rawConstant = (k : Int)) (n : Nat) :
    execute c constantQuiet (pulsePos k n) = some (bit true) := by
  apply (execute_eq_bit_iff _ _ _ _).mpr
  rw [constantQuiet_spec c.rawConstant k constant]
  exact quiet_pulse_at_identity k legal n

theorem quiet_constant_ordered_events (c : CoreConfig) (k : Nat) (legal : k < modulus)
    (constant : saturate32 c.rawConstant = (k : Int)) (n m : Nat) :
    execute c constantQuiet (pulsePos k n) = some (bit true) ∧
    execute c constantQuiet (pulsePos k m) = some (bit true) ∧
    (pulsePos k n < pulsePos k m ↔ n < m) :=
  ⟨quiet_constant_at_event c k legal constant n,
    quiet_constant_at_event c k legal constant m, pulsePos_order k n m⟩

theorem quiet_constant_first (c : CoreConfig) (k : Nat) (legal : k < modulus)
    (constant : saturate32 c.rawConstant = (k : Int)) :
    execute c constantQuiet (k + 1) = some (bit true) ∧
    ∀ t, t < k + 1 → execute c constantQuiet t = some (bit false) := by
  constructor
  · simpa [pulsePos] using quiet_constant_at_event c k legal constant 0
  · intro t ht
    rw [quiet_constant_contract c k legal constant,
      Nat.mod_eq_of_lt (show t < k + 2 by omega)]
    simp [show t ≠ k + 1 by omega]

theorem quiet_constant_count (c : CoreConfig) (k : Nat) (legal : k < modulus)
    (constant : saturate32 c.rawConstant = (k : Int)) (T : Nat) :
    eventCount c constantQuiet T = T / (k + 2) := by
  rw [event_count_exact]
  have same : specPulse c.rawConstant constantQuiet = quietPulse k :=
    funext (constantQuiet_spec c.rawConstant k constant)
  rw [same]
  exact quiet_count k legal T

theorem quiet_constant_delivery_after (c : CoreConfig) (k : Nat) (legal : k < modulus)
    (constant : saturate32 c.rawConstant = (k : Int)) (start : Nat) :
    ∃ t, start < t ∧ t ≤ start + (k + 2) ∧ execute c constantQuiet t = some (bit true) := by
  obtain ⟨t, later, bound, high⟩ := quiet_delivery_after k legal start
  refine ⟨t, later, bound, ?_⟩
  apply (execute_eq_bit_iff _ _ _ _).mpr
  rw [constantQuiet_spec c.rawConstant k constant]
  exact high

theorem quiet_constant_unbounded (c : CoreConfig) (k : Nat) (legal : k < modulus)
    (constant : saturate32 c.rawConstant = (k : Int)) :
    ∀ start, ∃ t, start < t ∧ execute c constantQuiet t = some (bit true) := by
  intro start
  obtain ⟨t, later, _, high⟩ := quiet_constant_delivery_after c k legal constant start
  exact ⟨t, later, high⟩

/-- This witness uses all 32 variable bits, including values above signed32. -/
def maximumWord : Word := ⟨modulus - 1, by have h := modulus_pos; omega⟩

theorem maximum_variable_value : maximumWord.val = 4294967295 := by
  norm_num [maximumWord, modulus]

theorem maximum_variable_schedule (c : CoreConfig) (t : Nat) :
    execute c (variableQuiet maximumWord) t =
      some (bit (decide (t % (modulus + 1) = modulus))) := by
  have h := modulus_pos
  have period : modulus - 1 + 2 = modulus + 1 := by omega
  have first : modulus - 1 + 1 = modulus := by omega
  simpa only [maximumWord, period, first] using quiet_variable_contract c maximumWord t

theorem maximum_variable_productive (c : CoreConfig) :
    ∀ start, ∃ t, start < t ∧
      execute c (variableQuiet maximumWord) t = some (bit true) :=
  quiet_variable_unbounded c maximumWord

/-- All later controls may vary, provided the selected threshold stays zero. -/
theorem zero_threshold_initial_manual (c : CoreConfig) (xs : Nat → Inputs)
    (zero : ∀ t, thresholds c.rawConstant xs t = 0)
    (initialManual : lsb (xs 0).sync = true) (t : Nat) :
    execute c xs t = some (bit (decide (t = 0))) := by
  rw [execute_complete]
  have initial : manualEdges xs 0 = true := by simpa [manualEdges] using initialManual
  have same := zero_initial_manual_only_pulse (thresholds c.rawConstant xs)
    (manualEdges xs) zero initial t
  exact congrArg (fun b => some (bit b)) same

/-- Library simulation driving Constants, distinct from hardware register startup. -/
def simulationInputs : Nat → Inputs := fun _ =>
  { sync := ⟨1, modulus_gt_one⟩
    syncPeriodSel := ⟨0, modulus_pos⟩
    syncPeriodVar := ⟨0, modulus_pos⟩ }

theorem zero_latch_counterexample (t : Nat) :
    execute ⟨0⟩ simulationInputs t = some (bit (decide (t = 0))) := by
  apply zero_threshold_initial_manual
  · intro u
    simp [thresholds, threshold, simulationInputs, lsb, saturate32, unsignedMin, unsignedMax]
  · rfl

theorem every_config_productive (c : CoreConfig) :
    ∃ xs : Nat → Inputs, ∀ start, ∃ t, start < t ∧ execute c xs t = some (bit true) :=
  ⟨variableQuiet ⟨1, modulus_gt_one⟩, quiet_variable_unbounded c ⟨1, modulus_gt_one⟩⟩

/-- The installed Constant and the direct software register both implement
the requested quiet period when programmed with P-2. -/
theorem requested_period (p : Nat) (lo : 2 ≤ p) (hi : p ≤ 4294967297)
    (c : CoreConfig) (k : Word) (write : k.val = p - 2) (t : Nat) :
    execute c (variableQuiet k) t = some (bit (decide (t % p = p - 1))) ∧
    execute ⟨(p : Int) - 2⟩ constantQuiet t = some (bit (decide (t % p = p - 1))) ∧
    eventCount c (variableQuiet k) t = t / p ∧
    eventCount ⟨(p : Int) - 2⟩ constantQuiet t = t / p := by
  have eq : saturate32 ((p : Int) - 2) = (k.val : Int) := by
    rw [saturate32_exact _ (by unfold unsignedMin; omega) (by unfold unsignedMax; omega)]
    omega
  rw [quiet_variable_contract, quiet_constant_contract _ _ k.isLt eq,
    quiet_variable_count, quiet_constant_count _ _ k.isLt eq,
    show k.val + 2 = p by omega, show k.val + 1 = p - 1 by omega]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Arbitrary upper control bits, even changing mode every cycle. -/
theorem selected_schedule (c : CoreConfig) (xs : Nat → Inputs) (k : Word)
    (quiet : ∀ u, (xs u).sync.val % 2 = 0)
    (fixed : ∀ u, (xs u).syncPeriodSel.val % 2 = 0 → c.rawConstant = (k.val : Int))
    (variableMode : ∀ u, (xs u).syncPeriodSel.val % 2 = 1 → (xs u).syncPeriodVar = k)
    (t : Nat) :
    execute c xs t = some (bit (decide (t % (k.val + 2) = k.val + 1))) := by
  rw [← quiet_variable_contract c k t]
  apply effective_control_irrelevance
  · intro u _
    rcases Nat.mod_two_eq_zero_or_one (xs u).syncPeriodSel.val with h | h
    · have bound : k.val < 4294967296 := k.isLt
      have eq : saturate32 (k.val : Int) = k.val :=
        saturate32_exact _ (by unfold unsignedMin; omega) (by unfold unsignedMax; omega)
      simp [thresholds, threshold, lsb, h, fixed u h, eq, variableQuiet]
    · simp [thresholds, threshold, lsb, h, variableMode u h, variableQuiet]
  · intro u _
    simp [manualEdges, rise, lsb, quiet, variableQuiet]

theorem family_complete (c : CoreConfig) :
    (c.rawConstant < 0 ∨ c.rawConstant = 0 ∨
      (0 < c.rawConstant ∧ c.rawConstant ≤ 2147483647) ∨
      (2147483648 ≤ c.rawConstant ∧ c.rawConstant ≤ 4294967295) ∨
      4294967295 < c.rawConstant) ∧
    (∀ xs, publicContract c xs) ∧
    (∃ xs : Nat → Inputs, ∀ start, ∃ t, start < t ∧ execute c xs t = some (bit true)) :=
  ⟨Frontend.constant_partition c, main_complete c, every_config_productive c⟩

open Frontend hiding Hash

theorem frontend_integer_complete (hash : Frontend.Hash) (ctx : Context) (args : Pairs) (c : CoreConfig)
    (ok : installed (Frontend.initialize hash ctx args) = some c) :
    0 ≤ c.rawConstant ∧ c.rawConstant ≤ 4294967295 ∧
    (constantTV c.rawConstant).val = c.rawConstant ∧
    (∀ t, execute c constantQuiet t =
      some (bit (decide (t % (c.rawConstant.toNat + 2) = c.rawConstant.toNat + 1)))) ∧
    ∀ xs, publicContract c xs := by
  have r := (initializer_integer_contract hash ctx args (c.rawConstant + 2)).mp (by simpa using ok)
  obtain ⟨_, _, _, _, _, lo, hi⟩ := (numeric_iff _ _).mp r.1
  have exactVal := constant_in_range c (by omega) (by omega)
  refine ⟨by omega, by omega, (constantTV_value _).trans exactVal, ?_, main_complete c⟩
  exact quiet_constant_contract c _ (by unfold modulus; omega) (by rw [exactVal]; omega)

theorem frontend_every_config_productive (hash : Frontend.Hash) (c : CoreConfig)
    (lo : 0 ≤ c.rawConstant) (hi : c.rawConstant ≤ 4294967295) :
    installed (Frontend.initialize hash storedContext (supplied (integerParameters c.rawConstant))) =
      some c ∧
    ∃ xs : Nat → Inputs, ∀ start, ∃ t, start < t ∧ execute c xs t = some (bit true) :=
  ⟨every_config_reachable hash c lo hi, every_config_productive c⟩

/-- Immediate next-clock wrap when `sync_period_var` is dynamically lowered at or
below the running `Counter3` value during normal counting (`specReset = false`). -/
theorem execute_dynamic_reduction_immediate (c : CoreConfig) (xs : Nat → Inputs)
    (k : Word) (s : Nat)
    (selected : lsb (xs s).syncPeriodSel = true)
    (varEq : (xs s).syncPeriodVar = k)
    (belowCounter : k.val ≤ (specRegs c.rawConstant xs s).q)
    (noReset : specReset c.rawConstant xs s = false) :
    execute c xs (s + 1) = some (bit true) ∧
    cells c xs (s + 2) .counter = some (countTV 0) := by
  have hth : thresholds c.rawConstant xs s = (k.val : Int) := by
    simp [thresholds, threshold, selected, varEq]
  have himm := dynamic_reduction_immediate (thresholds c.rawConstant xs) (manualEdges xs) s
    noReset (by rw [hth]; exact_mod_cast belowCounter)
  refine ⟨(execute_eq_bit_iff c xs (s + 1) true).mpr himm.1, ?_⟩
  rw [state_complete]
  change some (countTV (regs (thresholds c.rawConstant xs) (manualEdges xs) (s + 2)).q) = _
  rw [himm.2]

/-- Bounded recovery for every positive threshold, from arbitrary prior history. -/
theorem execute_dynamic_variable_recovery (c : CoreConfig) (xs : Nat → Inputs)
    (k : Word) (s : Nat) (positive : 0 < k.val)
    (selected : ∀ t, s ≤ t → t ≤ s + k.val + 3 → lsb (xs t).syncPeriodSel = true)
    (stable : ∀ t, s ≤ t → t ≤ s + k.val + 3 → (xs t).syncPeriodVar = k)
    (quiet : ∀ t, s ≤ t → t ≤ s + k.val + 3 → lsb (xs t).sync = false) :
    ∃ t, s < t ∧ t ≤ s + k.val + 3 ∧ execute c xs t = some (bit true) := by
  obtain ⟨t, later, bound, high⟩ :=
    variable_dynamic_recovery c.rawConstant xs k s positive selected stable quiet
  exact ⟨t, later, bound, (execute_eq_bit_iff c xs t true).mpr high⟩

theorem execute_dynamic_bounded_recovery (c : CoreConfig) (xs : Nat → Inputs)
    (k s : Nat) (positive : 0 < k) (legal : k < modulus)
    (stable : ∀ t, s ≤ t → t ≤ s + k + 3 → thresholds c.rawConstant xs t = (k : Int))
    (quiet : ∀ t, s ≤ t → t ≤ s + k + 3 → lsb (xs t).sync = false) :
    ∃ t, s < t ∧ t ≤ s + k + 3 ∧ execute c xs t = some (bit true) := by
  obtain ⟨t, later, bound, high⟩ :=
    spec_dynamic_recovery c.rawConstant xs k s positive legal stable quiet
  exact ⟨t, later, bound, (execute_eq_bit_iff c xs t true).mpr high⟩

theorem execute_bounded_recovery (c : CoreConfig) (xs : Nat → Inputs) (k s : Nat)
    (positive : 0 < k) (legal : k < modulus)
    (stable : ∀ t, s ≤ t → t ≤ s + modulus + 2 →
      thresholds c.rawConstant xs t = (k : Int))
    (quiet : ∀ t, s ≤ t → t ≤ s + modulus + 2 → lsb (xs t).sync = false) :
    ∃ t, s < t ∧ t ≤ s + modulus + 2 ∧ execute c xs t = some (bit true) := by
  obtain ⟨t, later, bound, high⟩ :=
    spec_positive_recovery c.rawConstant xs k s positive legal stable quiet
  exact ⟨t, later, bound, (execute_eq_bit_iff c xs t true).mpr high⟩

theorem execute_fixed_recovery (c : CoreConfig) (xs : Nat → Inputs) (s : Nat)
    (positive : 0 < saturate32 c.rawConstant)
    (fixed : ∀ t, s ≤ t → t ≤ s + modulus + 2 → lsb (xs t).syncPeriodSel = false)
    (quiet : ∀ t, s ≤ t → t ≤ s + modulus + 2 → lsb (xs t).sync = false) :
    ∃ t, s < t ∧ t ≤ s + modulus + 2 ∧ execute c xs t = some (bit true) := by
  obtain ⟨t, later, bound, high⟩ := fixed_positive_recovery c.rawConstant xs s positive fixed quiet
  exact ⟨t, later, bound, (execute_eq_bit_iff c xs t true).mpr high⟩

theorem execute_variable_recovery (c : CoreConfig) (xs : Nat → Inputs) (k : Word) (s : Nat)
    (positive : 0 < k.val)
    (selected : ∀ t, s ≤ t → t ≤ s + modulus + 2 → lsb (xs t).syncPeriodSel = true)
    (stable : ∀ t, s ≤ t → t ≤ s + modulus + 2 → (xs t).syncPeriodVar = k)
    (quiet : ∀ t, s ≤ t → t ≤ s + modulus + 2 → lsb (xs t).sync = false) :
    ∃ t, s < t ∧ t ≤ s + modulus + 2 ∧ execute c xs t = some (bit true) := by
  obtain ⟨t, later, bound, high⟩ :=
    variable_positive_recovery c.rawConstant xs k s positive selected stable quiet
  exact ⟨t, later, bound, (execute_eq_bit_iff c xs t true).mpr high⟩

theorem execute_eventually_stable_unbounded (c : CoreConfig) (xs : Nat → Inputs) (k s : Nat)
    (positive : 0 < k) (legal : k < modulus)
    (stable : ∀ t, s ≤ t → thresholds c.rawConstant xs t = (k : Int))
    (quiet : ∀ t, s ≤ t → lsb (xs t).sync = false) :
    ∀ start, ∃ t, start < t ∧ execute c xs t = some (bit true) := by
  intro start
  obtain ⟨t, later, _, high⟩ := execute_bounded_recovery c xs k (max s start)
    positive legal
    (fun u lower _ => stable u (le_trans (Nat.le_max_left _ _) lower))
    (fun u lower _ => quiet u (le_trans (Nat.le_max_left _ _) lower))
  exact ⟨t, lt_of_le_of_lt (Nat.le_max_right _ _) later, high⟩

/-- Repeated input-side service windows suffice even when controls are arbitrary
between them. No output pulse or internal state is a premise. -/
theorem variable_service_progress (c : CoreConfig) (xs : Nat → Inputs) (k : Word)
    (positive : 0 < k.val)
    (service : ∀ start, ∃ s, start ≤ s ∧
      (∀ t, s ≤ t → t ≤ s + modulus + 2 → lsb (xs t).syncPeriodSel = true) ∧
      (∀ t, s ≤ t → t ≤ s + modulus + 2 → (xs t).syncPeriodVar = k) ∧
      (∀ t, s ≤ t → t ≤ s + modulus + 2 → lsb (xs t).sync = false)) :
    ∀ start, ∃ t, start < t ∧ execute c xs t = some (bit true) := by
  intro start
  obtain ⟨s, afterStart, selected, stable, quiet⟩ := service start
  obtain ⟨t, later, _, high⟩ := execute_variable_recovery c xs k s positive selected stable quiet
  exact ⟨t, lt_of_le_of_lt afterStart later, high⟩

theorem library_constant_value : saturate32 Frontend.libraryConfig.rawConstant = 8958 := by
  norm_num [Frontend.libraryConfig, saturate32, unsignedMin, unsignedMax]

theorem library_quiet_schedule (t : Nat) :
    execute Frontend.libraryConfig constantQuiet t =
      some (bit (decide (t % 8960 = 8959))) := by
  simpa using quiet_constant_contract Frontend.libraryConfig 8958
    (by norm_num [modulus]) library_constant_value t

theorem library_quiet_count (T : Nat) :
    eventCount Frontend.libraryConfig constantQuiet T = T / 8960 := by
  simpa using quiet_constant_count Frontend.libraryConfig 8958
    (by norm_num [modulus]) library_constant_value T

theorem library_simulation_spec (t : Nat) :
    specPulse Frontend.libraryConfig.rawConstant simulationInputs t = startupPulse 8958 t := by
  have ht : thresholds Frontend.libraryConfig.rawConstant simulationInputs =
      fun _ => (8958 : Int) := by
    funext u
    simp [thresholds, threshold, simulationInputs, lsb, library_constant_value]
  have hm : manualEdges simulationInputs = startupManual := by
    funext u
    cases u with
    | zero => rfl
    | succ u => simp [manualEdges, rise, previous, simulationInputs, lsb, startupManual]
  simp [specPulse, ht, hm, startupPulse]

/-- Unlike quiet initialization, the stored simulation sync=1 causes an output
at clock zero and shifts the positive-threshold train to multiples of 8960. -/
theorem library_simulation_schedule (t : Nat) :
    execute Frontend.libraryConfig simulationInputs t =
      some (bit (decide (t % 8960 = 0))) := by
  rw [execute_complete, library_simulation_spec,
    startup_pulse_closed 8958 (by decide) (by norm_num [modulus])]

theorem library_simulation_count (T : Nat) :
    eventCount Frontend.libraryConfig simulationInputs (T + 1) = 1 + T / 8960 := by
  rw [event_count_exact]
  have same : specPulse Frontend.libraryConfig.rawConstant simulationInputs = startupPulse 8958 :=
    funext library_simulation_spec
  rw [same]
  simpa using startup_count_through 8958 (by decide) (by norm_num [modulus]) T

/-- Validation through actual clocked output, for either numeric path, any
argument ordering and any cache, including matching and stale constants. -/
theorem mask_to_output (hash : Frontend.Hash) (ctx : Context) (args : Pairs)
    (p : Nat) (lo : 2 ≤ p) (hi : p ≤ 4294967297)
    (ht : ValidTaps (resolveArguments args)) (xs : List Int)
    (ho : orders (resolveArguments args).reorder = some xs) (fits : Fits xs)
    (clock : ClockSpec (parameters (resolveArguments args) xs)
      (isSingle (resolveArguments args).scale) p)
    (empty : ctx.emptyCheckFailed = false) (mask : ctx.correctMask = true) :
    installed (Frontend.initialize hash ctx args) = some ⟨(p : Int) - 2⟩ ∧
    (constantTV ((p : Int) - 2)).val = (p : Int) - 2 ∧
    ∀ t, execute ⟨(p : Int) - 2⟩ constantQuiet t =
      some (bit (decide (t % p = p - 1))) := by
  have ok := (initializer_integer_contract hash ctx args p).mpr
    ⟨(numeric_iff _ _).mpr ⟨ht,xs,ho,fits,clock,by omega,by omega⟩, empty, .inr mask⟩
  have result := frontend_integer_complete hash ctx args _ ok
  refine ⟨ok, result.2.2.1, fun t => ?_⟩
  have schedule := result.2.2.2.1 t
  change execute _ _ _ = some (bit (decide
    (t % (((p : Int) - 2).toNat + 2) = ((p : Int) - 2).toNat + 1))) at schedule
  rwa [show ((p : Int) - 2).toNat + 2 = p by omega,
       show ((p : Int) - 2).toNat + 1 = p - 1 by omega] at schedule

theorem mux_metadata (c : CoreConfig) (x : Inputs) (st : Cells) :
    muxTy = { w := 32, bp := 0, arith := .unsigned } ∧
    ∃ v, comb c x st evaluationFuel .mux = some v ∧ v.ty = muxTy ∧
      v.val = if x.syncPeriodSel.val % 2 = 1 then (x.syncPeriodVar.val : Int)
              else max 0 (min 4294967295 c.rawConstant) := by
  refine ⟨rfl, thresholdTV c.rawConstant x, comb_mux c x st 7, rfl, ?_⟩
  rw [thresholdTV_value]
  simp [threshold, lsb, saturate32, unsignedMin, unsignedMax]

end Casper.Blocks.SyncGen

namespace Casper.Blocks.SyncGen.Simulink
open Casper.Simulink

inductive Control | manual | selector | period

/-- The manual request is a software register. The generated pulse is sync_out. -/
def inputs : Ports := noSync (bus Control wordTy)
def outputs : Ports := syncOnly

def encode (x : Stream inputs) (t : Nat) : Inputs :=
  ⟨((x t).data .manual).toFin, ((x t).data .selector).toFin, ((x t).data .period).toFin⟩

def frame (pulse : Bool) : PortFrame outputs := ⟨(fun i => nomatch i), pulse⟩

def block (c : CoreConfig) : SimulinkBlock inputs outputs :=
  ⟨fun x t => frame (outputPulse c (encode x) t)⟩

theorem spec (c : CoreConfig) :
    Spec (block c) (fun x t => frame (specPulse c.rawConstant (encode x) t)) := by
  intro x
  funext t
  apply congrArg frame
  unfold outputPulse
  rw [(main_complete c (encode x)).2.1 t]
  simp [bit_eq_iff]

end Casper.Blocks.SyncGen.Simulink
