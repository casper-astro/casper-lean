import CasperLean.Blocks.Dsp48eBramVaccModel
import CasperLean.Blocks.Dsp48eBramVaccArithmetic
import CasperLean.Blocks.Dsp48eBramVaccPulse

namespace Casper.Dsp48eBramVacc

theorem queue_initial (c : Config) (i : Nat) : queueView c initial i = 0 := by
  simp [queueView, initial, Ring.view, Ring.initial, dspAlu, dspInitial, trunc]

theorem cursor_bound (c : Config) (xs : Nat → Input) (t : Nat) :
    (run c xs t).ram.cursor < c.ramPeriod := by
  cases t with
  | zero => have := ram_period_positive c; simp [run, initial, Ring.initial]; omega
  | succ t =>
    exact Ring.step_cursor_lt _ (by have := ram_period_positive c; omega) _ _

theorem run_pulse (c : Config) (xs : Nat → Input) (t : Nat) :
    (run c xs t).pulse = pulseRun c (fun t => (xs t).newAcc) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [run, step, pulseRun, ih]

theorem valid_contract (c : Config) (xs : Nat → Input) (t : Nat) :
    outputValid c (run c xs t) = specValid c (fun t => (xs t).newAcc) t := by
  rw [outputValid, run_pulse, pulseRun_valid]

/-- One physical circuit clock advances the complete logical feedback queue.
RAM, BRAM read registers and both DSP register stages are discharged here. -/
theorem queue_step (c : Config) (s : CircuitState) (x : Input)
    (hc : s.ram.cursor < c.ramPeriod) (i : Nat) (hi : i < c.length) :
    queueView c (step c s x) i =
      if i + 1 < c.length then queueView c s (i + 1)
      else combine c (queueView c s 0) (ingress x.numerator) (outputValid c s) := by
  have hk := ram_period_positive c
  have hl := feedback_latency c
  by_cases h0 : i = 0
  · subst i
    have hlen : 1 < c.length := by omega
    simp [queueView, step, hlen]
  by_cases h1 : i = 1
  · subst i
    have hlen : 2 < c.length := by omega
    have hram : 2 < c.ramPeriod + 2 := by omega
    simp [queueView, step, hlen, hram, Ring.read_eq_view_zero]
  have hi2 : 2 ≤ i := by omega
  by_cases hmem : i < c.ramPeriod + 2
  · have hlen : i + 1 < c.length := by omega
    have hio : i - 2 < c.ramPeriod := by omega
    have hshift := Ring.view_step c.ramPeriod (by omega) s.ram
      (trunc 32 s.p) (i - 2) hc hio
    by_cases hnext : i + 1 < c.ramPeriod + 2
    · have hnext' : i - 2 + 1 < c.ramPeriod := by omega
      have hneq0 : i + 1 ≠ 0 := by omega
      have hneq1 : i + 1 ≠ 1 := by omega
      have hoff : i - 2 + 1 = i + 1 - 2 := by omega
      rw [ite_eq_left hnext'] at hshift
      rw [hoff] at hshift
      simp only [ite_true, ite_false, queueView, step, h0, h1, hmem, hlen, hnext, hneq0, hneq1, hshift]
    · have hnext' : ¬ i - 2 + 1 < c.ramPeriod := by omega
      have hend : i + 1 = c.ramPeriod + 2 := by omega
      have hneq0 : i + 1 ≠ 0 := by omega
      have hneq1 : i + 1 ≠ 1 := by omega
      simp only [hnext', ite_false] at hshift
      simp only [ite_true, ite_false, queueView, step, h0, h1, hmem, hlen, hnext, hneq0, hneq1,
        ite_eq_left hend, hshift, bram_narrowing]
  by_cases hp : i = c.ramPeriod + 2
  · have hlen : i + 1 < c.length := by omega
    have hnext0 : i + 1 ≠ 0 := by omega
    have hnext1 : i + 1 ≠ 1 := by omega
    have hnextmem : ¬ i + 1 < c.ramPeriod + 2 := by omega
    have hnextp : i + 1 ≠ c.ramPeriod + 2 := by omega
    simp only [ite_true, ite_false, queueView, step, h0, h1, hmem, ite_eq_left hp,
      hlen, hnext0, hnext1, hnextmem, hnextp]
  · have hlen : ¬ i + 1 < c.length := by omega
    simp only [queueView, h0, h1, hmem, hp, ite_false, step]
    rw [dsp_arithmetic]
    simp [hlen, combine, outputBits, trunc_idempotent]

theorem run_queue_step (c : Config) (xs : Nat → Input) (t i : Nat)
    (hi : i < c.length) :
    queueView c (run c xs (t + 1)) i =
      if i + 1 < c.length then queueView c (run c xs t) (i + 1)
      else combine c (queueView c (run c xs t) 0) (ingress (xs t).numerator)
        (specValid c (fun t => (xs t).newAcc) t) := by
  rw [run_succ, queue_step c _ _ (cursor_bound c xs t) i hi, valid_contract]

theorem valid_exact_window (c : Config) (xs : Nat → Input) (t : Nat) :
    outputValid c (run c xs t) = true ↔
      t < c.length ∨ ∃ s, s < t ∧
        rising (fun t => (xs t).newAcc) s = true ∧ t ≤ s + c.length := by
  rw [valid_contract]
  exact pulse_window c _ t

end Casper.Dsp48eBramVacc
