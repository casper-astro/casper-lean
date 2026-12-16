import CasperLean.Blocks.SampleAndHoldEval
import CasperLean.Blocks.SampleAndHoldSchedule

/-!
# Complete public history contract for sample_and_hold

The public specialization has arbitrary canonical Boolean sync histories and
arbitrary present typed data histories. No constant metadata or payload-fitting
hypothesis is needed: the enabled register copies an entire typed word.

The independent schedule is measured from the latest input sync and selects the
greatest completed capture request. The proofs below connect that schedule to
the actual shared-primitive recursive netlist interpreter through the total
optional-word bridge in `SampleAndHoldEval`.
-/

namespace Casper.SampleAndHold
open Casper.HW

theorem wordTriggerAt_bit (c : Config) (n : ℕ) (b : Bool) :
    wordTriggerAt c (some n) (some (bit b)) =
      some (b || decide (limit c ≤ n)) := by
  simp [wordTriggerAt]

theorem threshold_iff_final (c : Config) (n : ℕ) (hn : n < period c) :
    limit c ≤ n ↔ n = period c - 1 := by
  dsimp [period] at hn ⊢
  omega

/-- The actual optional counter recurrence is present and equals the age-based
phase for every configuration and every canonical Boolean sync history. -/
theorem wordCount_history (c : Config) (sync : ℕ → Bool) (t : ℕ) :
    wordCount c (fun s => some (bit (sync s))) t =
      some (phase (period c) sync t) := by
  induction t with
  | zero => simp [wordCount, phase_zero]
  | succ t ih =>
    rw [wordCount, ih, phase_succ]
    have hp := phase_lt (period c) (period_pos c) sync t
    cases hs : sync t
    · by_cases hfinal : phase (period c) sync t = limit c
      · rw [wordNextCount, wordTriggerAt_bit, hfinal]
        simp [period]
      · have hper : period c = limit c + 1 := rfl
        have hnot : ¬ limit c ≤ phase (period c) sync t := by omega
        have hstep : phase (period c) sync t + 1 < period c := by omega
        have hcap : phase (period c) sync t + 1 < 2 ^ c.width :=
          lt_of_lt_of_le hstep (period_le_capacity c)
        simp [wordNextCount, wordTriggerAt_bit, hs, hnot,
          Nat.mod_eq_of_lt hstep, Nat.mod_eq_of_lt hcap]
    · simp [wordNextCount, wordTriggerAt_bit, hs]

theorem wordTrigger_history (c : Config) (sync : ℕ → Bool) (t : ℕ) :
    wordTrigger c (fun s => some (bit (sync s))) t =
      some (trigger (period c) sync t) := by
  rw [wordTrigger, wordCount_history, wordTriggerAt_bit]
  have he := threshold_iff_final c (phase (period c) sync t)
    (phase_lt (period c) (period_pos c) sync t)
  simp only [trigger, he]

theorem wordEnable_history (c : Config) (sync : ℕ → Bool) (t : ℕ) :
    wordEnable c (fun s => some (bit (sync s))) t =
      some (if t = 0 then false else trigger (period c) sync (t - 1)) := by
  simp only [wordEnable, wordTrigger_history, Option.bind_some]
  by_cases ht : t = 0 <;> simp [ht]

theorem wordEnable_history_zero (c : Config) (sync : ℕ → Bool) :
    wordEnable c (fun s => some (bit (sync s))) 0 = some false := by
  simp [wordEnable_history]

theorem wordEnable_history_succ (c : Config) (sync : ℕ → Bool) (t : ℕ) :
    wordEnable c (fun s => some (bit (sync s))) (t + 1) =
      some (trigger (period c) sync t) := by
  simp [wordEnable_history]

/-- Exact complete held word, including both startup clocks. No premise states
counter, delay, child, recurrence, or desired-output correctness. -/
theorem wordHeld_history (c : Config) (sync : ℕ → Bool) (data : ℕ → TV) (t : ℕ) :
    wordHeld c (fun s => some (bit (sync s))) (fun s => some (data s)) t =
      some (holdSpec (zeroLike (data 0)) data (period c) sync t) := by
  induction t with
  | zero => simp [wordHeld, holdSpec_zero]
  | succ t ih =>
    rw [wordHeld, ih]
    cases t with
    | zero =>
      simp [wordNextHeld, wordEnable_history_zero, holdSpec_zero, holdSpec_one]
    | succ t =>
      rw [wordEnable_history_succ]
      simp [wordNextHeld]
      rw [holdSpec_step]

/-- The age-based phase, input event identity, delayed capture control, and
selected payload all describe the actual internal recursive-eval nodes. -/
theorem internal_history (c : Config) (sync : ℕ → Bool) (data : ℕ → TV)
    (t f : ℕ) (hf : fuel t ≤ f) :
    (drawing c).eval (inputs sync data) f t .counter 1 =
      some (countTV c (phase (period c) sync t)) ∧
    (drawing c).eval (inputs sync data) f t .gate 1 =
      some (bit (trigger (period c) sync t)) ∧
    (drawing c).eval (inputs sync data) f t .delay 1 =
      some (bit (if t = 0 then false else trigger (period c) sync (t - 1))) ∧
    (drawing c).eval (inputs sync data) f t .register 1 =
      some (holdSpec (zeroLike (data 0)) data (period c) sync t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [counter_contract c (inputs sync data) t f (by dsimp [fuel] at hf; omega)]
    change (wordCount c (fun s => some (bit (sync s))) t).map (countTV c) = _
    rw [wordCount_history]
    rfl
  · rw [trigger_contract c (inputs sync data) t f (by dsimp [fuel] at hf; omega)]
    change (wordTrigger c (fun s => some (bit (sync s))) t).map bit = _
    rw [wordTrigger_history]
    rfl
  · rw [delay_contract c (inputs sync data) t f (by dsimp [fuel] at hf; omega)]
    change (wordEnable c (fun s => some (bit (sync s))) t).map bit = _
    rw [wordEnable_history]
    rfl
  · rw [state_contract c (inputs sync data) t f (by dsimp [fuel] at hf; omega)]
    exact wordHeld_history c sync data t

/-- Principal public theorem: actual recursive netlist evaluation, with any
sufficient fuel, equals the independent greatest-event history contract. -/
theorem eval_history (c : Config) (sync : ℕ → Bool) (data : ℕ → TV)
    (t f : ℕ) (hf : fuel t ≤ f) :
    (drawing c).eval (inputs sync data) f t .out 1 =
      some (holdSpec (zeroLike (data 0)) data (period c) sync t) := by
  rw [family_contract c (inputs sync data) t f hf]
  exact wordHeld_history c sync data t

theorem execute_history (c : Config) (sync : ℕ → Bool) (data : ℕ → TV) (t : ℕ) :
    execute c (inputs sync data) t =
      some (holdSpec (zeroLike (data 0)) data (period c) sync t) :=
  eval_history c sync data t (fuel t) (Nat.le_refl _)

theorem run_history (c : Config) (sync : ℕ → Bool) (data : ℕ → TV) (T : ℕ) :
    run c (inputs sync data) T =
      #[(List.range (T + 1)).toArray.map
        (fun t => some (holdSpec (zeroLike (data 0)) data (period c) sync t))] := by
  have he : execute c (inputs sync data) =
      (fun t => some (holdSpec (zeroLike (data 0)) data (period c) sync t)) := by
    funext t
    exact execute_history c sync data t
  rw [run, he]

theorem run_history_sample (c : Config) (sync : ℕ → Bool) (data : ℕ → TV)
    (T t : ℕ) (ht : t ≤ T) :
    (((run c (inputs sync data) T)[0]?.bind (·[t]?)).getD none) =
      some (holdSpec (zeroLike (data 0)) data (period c) sync t) := by
  rw [run_contract c (inputs sync data) T t ht]
  exact wordHeld_history c sync data t

/-- Every successful resolved integer period retains that exact period in the
history contract; the separate resolution partition includes all error cases. -/
theorem resolved_execute_history (p : ℤ) (c : Config) (hc : resolve p = .ok c)
    (sync : ℕ → Bool) (data : ℕ → TV) (t : ℕ) :
    execute c (inputs sync data) t =
      some (holdSpec (zeroLike (data 0)) data p.toNat sync t) := by
  rw [execute_history, resolved_config_period p c hc]

theorem execute_initial (c : Config) (sync : ℕ → Bool) (data : ℕ → TV) :
    execute c (inputs sync data) 0 = some (zeroLike (data 0)) ∧
      execute c (inputs sync data) 1 = some (zeroLike (data 0)) := by
  simp [execute_history, holdSpec_zero, holdSpec_one]

theorem zeroLike_fields (v : TV) :
    (zeroLike v).ty = v.ty ∧ (zeroLike v).bits = 0 := ⟨rfl, rfl⟩

theorem zeroLike_value (v : TV) : (zeroLike v).val = 0 := by
  have hp : 0 < (2 : ℕ) ^ (v.ty.w - 1) := by positivity
  have hn : ¬ (2 : ℕ) ^ (v.ty.w - 1) ≤ 0 := by omega
  simp [zeroLike, TV.val, Casper.Fixed.ofBits, hn]

theorem execute_initial_numerical (c : Config) (sync : ℕ → Bool) (data : ℕ → TV) :
    (execute c (inputs sync data) 0).map (fun v => (v.ty, v.bits, v.val)) =
      some ((data 0).ty, 0, 0) ∧
    (execute c (inputs sync data) 1).map (fun v => (v.ty, v.bits, v.val)) =
      some ((data 0).ty, 0, 0) := by
  rw [(execute_initial c sync data).1, (execute_initial c sync data).2]
  simp only [Option.map_some, zeroLike_value]
  exact ⟨rfl, rfl⟩

theorem execute_step (c : Config) (sync : ℕ → Bool) (data : ℕ → TV) (t : ℕ) :
    execute c (inputs sync data) (t + 2) =
      if trigger (period c) sync t then some (data (t + 1))
      else execute c (inputs sync data) (t + 1) := by
  simp only [execute_history, holdSpec_step]
  cases ht : trigger (period c) sync t <;> simp

theorem execute_hold (c : Config) (sync : ℕ → Bool) (data : ℕ → TV) (t : ℕ)
    (h : trigger (period c) sync t = false) :
    execute c (inputs sync data) (t + 2) = execute c (inputs sync data) (t + 1) := by
  simp [execute_step, h]

/-- The public output is total on present typed data and canonical Boolean
sync, even when the period is one or the data metadata changes every clock. -/
theorem execute_present (c : Config) (sync : ℕ → Bool) (data : ℕ → TV) (t : ℕ) :
    ∃ v, execute c (inputs sync data) t = some v :=
  ⟨holdSpec (zeroLike (data 0)) data (period c) sync t, execute_history c sync data t⟩

/-- Well-formed raw bit bounds are preserved, even with independently varying
input widths and metadata. Typed-zero startup is well formed at every width. -/
theorem execute_width_preserved (c : Config) (sync : ℕ → Bool) (data : ℕ → TV)
    (hdata : ∀ s, (data s).bits < 2 ^ (data s).ty.w) (t : ℕ) :
    ∃ v, execute c (inputs sync data) t = some v ∧ v.bits < 2 ^ v.ty.w := by
  refine ⟨holdSpec (zeroLike (data 0)) data (period c) sync t,
    execute_history c sync data t, ?_⟩
  unfold holdSpec
  cases he : eventAt (period c) sync t with
  | none =>
    change 0 < 2 ^ (data 0).ty.w
    positivity
  | some s => exact hdata (s + 1)

theorem execute_selected (c : Config) (sync : ℕ → Bool) (data : ℕ → TV)
    (t s : ℕ) (h : eventAt (period c) sync t = some s) :
    execute c (inputs sync data) t = some (data (s + 1)) := by
  rw [execute_history, holdSpec_selected _ _ _ _ _ _ h]

/-- All type metadata, raw bits, signed integer interpretation, and rational
fixed-point decode are copied exactly from the identified input word. -/
theorem execute_numerical (c : Config) (sync : ℕ → Bool) (data : ℕ → TV)
    (t s : ℕ) (h : eventAt (period c) sync t = some s) :
    (execute c (inputs sync data) t).map
      (fun v => (v.ty, v.bits, v.val, (v.val : ℚ) / (2 : ℚ) ^ v.ty.bp)) =
      some ((data (s + 1)).ty, (data (s + 1)).bits, (data (s + 1)).val,
        ((data (s + 1)).val : ℚ) / (2 : ℚ) ^ (data (s + 1)).ty.bp) := by
  rw [execute_selected c sync data t s h]
  rfl

/-- Exact contributing event, not inferred by comparing payload values. -/
theorem execute_event_contract (c : Config) (sync : ℕ → Bool) (data : ℕ → TV)
    (t s : ℕ) :
    (eventAt (period c) sync t = some s ↔
      s + 2 ≤ t ∧ trigger (period c) sync s = true ∧
        ∀ j, s < j → j + 2 ≤ t → trigger (period c) sync j = false) ∧
    (eventAt (period c) sync t = some s →
      execute c (inputs sync data) t = some (data (s + 1))) :=
  ⟨eventAt_some_iff (period c) sync t s, execute_selected c sync data t s⟩

/-- Each trigger delivers its own event identity and exact captured word two
clocks later; the data sampled is from the intervening clock. -/
theorem execute_delivery (c : Config) (sync : ℕ → Bool) (data : ℕ → TV)
    (s : ℕ) (h : trigger (period c) sync s = true) :
    eventAt (period c) sync (s + 2) = some s ∧
      execute c (inputs sync data) (s + 2) = some (data (s + 1)) := by
  refine ⟨eventAt_delivery (period c) sync s h, ?_⟩
  rw [execute_history, holdSpec_delivery _ _ _ _ _ h]

theorem execute_sync_delivery (c : Config) (sync : ℕ → Bool) (data : ℕ → TV)
    (s : ℕ) (h : sync s = true) :
    eventAt (period c) sync (s + 2) = some s ∧
      execute c (inputs sync data) (s + 2) = some (data (s + 1)) :=
  execute_delivery c sync data s (trigger_of_sync (period c) sync s h)

theorem execute_prefix (c : Config) (a b : ℕ → Bool) (da db : ℕ → TV) (t : ℕ)
    (hc : ∀ s, s + 2 ≤ t → a s = b s)
    (hd : ∀ s, s < t → da s = db s) (hi : da 0 = db 0) :
    execute c (inputs a da) t = execute c (inputs b db) t := by
  rw [execute_history, execute_history, hi]
  exact congrArg some (holdSpec_congr (zeroLike (db 0)) da db (period c) a b t hc hd)

/-- A sync at the next clock cannot cancel the capture already requested.
This exposes the priority of the delayed capture independently of payloads. -/
theorem pending_capture_not_cancelled (c : Config) (sync : ℕ → Bool)
    (data : ℕ → TV) (s : ℕ) (h : trigger (period c) sync s = true) :
    execute c (inputs (fun j => if j = s + 1 then true else sync j) data) (s + 2) =
      some (data (s + 1)) := by
  have he : execute c (inputs (fun j => if j = s + 1 then true else sync j) data) (s + 2) =
      execute c (inputs sync data) (s + 2) := by
    apply execute_prefix
    · intro j hj
      have hn : j ≠ s + 1 := by omega
      simp [hn]
    · intro j hj
      rfl
    · rfl
  rw [he]
  exact (execute_delivery c sync data s h).2

theorem run_prefix_consistent (c : Config) (sync : ℕ → Bool) (data : ℕ → TV)
    (T U t : ℕ) (ht : t ≤ T) (hu : t ≤ U) :
    (((run c (inputs sync data) T)[0]?.bind (·[t]?)).getD none) =
      (((run c (inputs sync data) U)[0]?.bind (·[t]?)).getD none) := by
  rw [run_history_sample c sync data T t ht, run_history_sample c sync data U t hu]

/-- Bounded autonomous progress under arbitrary sync. There is no fairness,
output-valid, nonstall, or child-correctness premise. -/
theorem execute_progress (c : Config) (sync : ℕ → Bool) (data : ℕ → TV) (n : ℕ) :
    ∃ s, n ≤ s ∧ s < n + period c ∧ trigger (period c) sync s = true ∧
      eventAt (period c) sync (s + 2) = some s ∧
      execute c (inputs sync data) (s + 2) = some (data (s + 1)) := by
  obtain ⟨s, hns, hsp, ht, he, hv⟩ :=
    holdSpec_progress (zeroLike (data 0)) data (period c) (period_pos c) sync n
  refine ⟨s, hns, hsp, ht, he, ?_⟩
  rw [execute_history, hv]

/-- The selected event identities are ordered even when every payload is equal. -/
theorem event_identity_order (c : Config) (sync : ℕ → Bool) (m n a b : ℕ)
    (hmn : m ≤ n) (ha : eventAt (period c) sync m = some a)
    (hb : eventAt (period c) sync n = some b) : a ≤ b :=
  eventAt_mono (period c) sync m n a b hmn ha hb

theorem execute_no_sync_startup (c : Config) (data : ℕ → TV) (t : ℕ)
    (ht : t ≤ period c) :
    execute c (inputs (fun _ => false) data) t = some (zeroLike (data 0)) := by
  rw [execute_history, holdSpec_no_sync_startup _ _ _ (period_pos c) t ht]

theorem execute_no_sync_periodic (c : Config) (data : ℕ → TV) (k : ℕ) :
    execute c (inputs (fun _ => false) data) ((k + 1) * period c + 1) =
      some (data ((k + 1) * period c)) := by
  rw [execute_history, holdSpec_no_sync_periodic _ _ _ (period_pos c) k]

theorem execute_all_sync (c : Config) (data : ℕ → TV) (t : ℕ) :
    execute c (inputs (fun _ => true) data) (t + 2) = some (data (t + 1)) := by
  rw [execute_history, holdSpec_all_sync]

/-- Width zero has period one in the total model and remains productive after
startup. This does not assert that the vendor accepts a zero-width counter. -/
theorem execute_zero_width (c : Config) (hw : c.width = 0)
    (sync : ℕ → Bool) (data : ℕ → TV) (t : ℕ) :
    execute c (inputs sync data) (t + 2) = some (data (t + 1)) := by
  rw [execute_history, zero_width_period c hw, holdSpec_period_one]

theorem resolved_one_productive (sync : ℕ → Bool) (data : ℕ → TV) (t : ℕ) :
    resolve 1 = .ok ⟨0, 0⟩ ∧
      execute ⟨0, 0⟩ (inputs sync data) (t + 2) = some (data (t + 1)) :=
  ⟨resolve_one, execute_zero_width _ rfl sync data t⟩

/-- Parameterized nonzero productive witness for every resolved configuration. -/
theorem productive_witness (c : Config) (k : ℕ) :
    execute c (inputs (fun _ => false) (fun _ => bit true))
      ((k + 1) * period c + 1) = some (bit true) :=
  execute_no_sync_periodic c (fun _ => bit true) k

/-- Equal output payloads do not identify captures: consecutive sync requests
have distinct proven event identities even for constant data. -/
theorem equal_payload_distinct_events (c : Config) (v : TV) (t : ℕ) :
    eventAt (period c) (fun _ => true) (t + 2) = some t ∧
    eventAt (period c) (fun _ => true) (t + 3) = some (t + 1) ∧
    t ≠ t + 1 ∧
    execute c (inputs (fun _ => true) (fun _ => v)) (t + 2) = some v ∧
    execute c (inputs (fun _ => true) (fun _ => v)) (t + 3) = some v := by
  refine ⟨eventAt_all_sync (period c) t, ?_, by omega, execute_all_sync c (fun _ => v) t, ?_⟩
  · simpa only [Nat.add_assoc] using eventAt_all_sync (period c) (t + 1)
  · simpa only [Nat.add_assoc] using execute_all_sync c (fun _ => v) (t + 1)

/-- Counterexample to sampling the payload at the trigger clock: sync at zero
captures the changed clock-one payload, then presents it at clock two. -/
theorem delayed_control_counterexample (c : Config) :
    execute c (inputs (fun t => decide (t = 0)) (fun t => bit (decide (t = 1)))) 2 =
      some (bit true) ∧
    execute c (inputs (fun t => decide (t = 0)) (fun t => bit (decide (t = 1)))) 2 ≠
      some (bit false) := by
  have he := (execute_sync_delivery c (fun t => decide (t = 0))
    (fun t => bit (decide (t = 1))) 0 (by decide)).2
  have ht : execute c (inputs (fun t => decide (t = 0))
      (fun t => bit (decide (t = 1)))) 2 = some (bit true) := by
    simpa using he
  refine ⟨ht, ?_⟩
  rw [ht]
  decide

end Casper.SampleAndHold
