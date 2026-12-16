import CasperLean.Blocks.Dsp48eBramVaccContract

/-!
# Physical event provenance

This instrumentation keeps the original, complete circuit state and attaches
clock identities to its DSP registers, RAM cells and RAM output registers.
The actual DSP OPMODE selects the contributing tags and the actual RAM cursor
selects every tag read/write address.  Erasing the instrumentation returns the
original runner, including its full-width intermediate values and inactive RAM
cells.  The identity refinement below uses list operations and physical clocks;
it does not infer identities from modular sums or assume payload injectivity.
-/

namespace Casper.Dsp48eBramVacc

/-- Ghost event tags attached to the actual registers and physical RAM cells.
The `data` field is exactly the original represented circuit state. -/
structure InstrumentedState where
  data : CircuitState
  abTags : List Nat
  cTags : List Nat
  pTags : List Nat
  read0Tags : List Nat
  read1Tags : List Nat
  ramTags : Nat → List Nat

def instrumentedInitial : InstrumentedState :=
  ⟨initial, [], [], [], [], [], fun _ => []⟩

/-- The tag RAM shares the physical machine's current read/write address. -/
def tagRam (s : InstrumentedState) : Ring (List Nat) :=
  ⟨s.ramTags, s.data.ram.cursor⟩

/-- Contributor selection is driven by the actual registered DSP OPMODE.
In particular, startup mode zero has no contributors. -/
def tagAlu (s : InstrumentedState) : List Nat :=
  if s.data.dsp.op = 12 then s.cTags
  else if s.data.dsp.op = 15 then s.abTags ++ s.cTags
  else []

/-- One simultaneous physical clock with unobservable event instrumentation.
Narrowing and reinterpretation retain an event's identity even when its value
becomes zero or collides with another value. -/
def instrumentedStep (c : Config) (s : InstrumentedState) (x : Input)
    (t : Nat) : InstrumentedState :=
  { data := step c s.data x
    abTags := s.read1Tags
    cTags := [t]
    pTags := tagAlu s
    read0Tags := Ring.read c.ramPeriod (tagRam s)
    read1Tags := s.read0Tags
    ramTags := (Ring.step c.ramPeriod (tagRam s) s.pTags).slots }

def instrumentedRun (c : Config) (xs : Nat → Input) : Nat → InstrumentedState
  | 0 => instrumentedInitial
  | t + 1 => instrumentedStep c (instrumentedRun c xs t) (xs t) t

/-- Erasing the tags preserves every component of the original physical
execution, not merely the visible low bits. -/
theorem instrumented_run_projection (c : Config) (xs : Nat → Input) (t : Nat) :
    (instrumentedRun c xs t).data = run c xs t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change step c (instrumentedRun c xs t).data (xs t) =
      step c (run c xs t) (xs t)
    rw [ih]

/-- The tag memory performs the same proved read-before-write ring update,
with the original machine supplying its cursor. -/
theorem tag_ram_step (c : Config) (s : InstrumentedState) (x : Input) (t : Nat) :
    tagRam (instrumentedStep c s x t) =
      Ring.step c.ramPeriod (tagRam s) s.pTags := rfl

theorem tag_alu_loaded (c : Config) (s : InstrumentedState) (x : Input) (t : Nat) :
    tagAlu (instrumentedStep c s x t) =
      (if outputValid c s.data then [] else s.read1Tags) ++ [t] := by
  cases hv : outputValid c s.data <;>
    simp [tagAlu, instrumentedStep, step, dspLoad, opmode, hv]

/-- Future-output positions are read from the actual instrumented pipeline:
two BRAM registers, the physical RAM, P, then the registered DSP ALU. -/
def tagQueueView (c : Config) (s : InstrumentedState) (i : Nat) : List Nat :=
  if i = 0 then s.read1Tags
  else if i = 1 then s.read0Tags
  else if i < c.ramPeriod + 2 then
    Ring.view c.ramPeriod (tagRam s) (i - 2)
  else if i = c.ramPeriod + 2 then s.pTags
  else tagAlu s

theorem tag_queue_initial (c : Config) (i : Nat) :
    tagQueueView c instrumentedInitial i = [] := by
  simp [tagQueueView, instrumentedInitial, tagRam, initial, Ring.view,
    Ring.initial, tagAlu, dspInitial]

/-- Exact physical propagation of event identities, before any evaluation
of payload values.  Both the RAM law and registered DSP control are proved. -/
theorem tag_queue_step (c : Config) (s : InstrumentedState) (x : Input)
    (t : Nat) (hc : s.data.ram.cursor < c.ramPeriod) (i : Nat)
    (hi : i < c.length) :
    tagQueueView c (instrumentedStep c s x t) i =
      if i + 1 < c.length then tagQueueView c s (i + 1)
      else (if outputValid c s.data then [] else tagQueueView c s 0) ++ [t] := by
  have hk := ram_period_positive c
  have hl := feedback_latency c
  by_cases h0 : i = 0
  · subst i
    have hlen : 1 < c.length := by omega
    simp [tagQueueView, instrumentedStep, hlen]
  by_cases h1 : i = 1
  · subst i
    have hlen : 2 < c.length := by omega
    have hram : 2 < c.ramPeriod + 2 := by omega
    simp [tagQueueView, instrumentedStep, hlen, hram, Ring.read_eq_view_zero]
  have hi2 : 2 ≤ i := by omega
  by_cases hmem : i < c.ramPeriod + 2
  · have hlen : i + 1 < c.length := by omega
    have hio : i - 2 < c.ramPeriod := by omega
    have hshift := Ring.view_step c.ramPeriod (by omega) (tagRam s)
      s.pTags (i - 2) hc hio
    by_cases hnext : i + 1 < c.ramPeriod + 2
    · have hnext' : i - 2 + 1 < c.ramPeriod := by omega
      have hoff : i - 2 + 1 = i + 1 - 2 := by omega
      rw [ite_eq_left hnext'] at hshift
      rw [hoff] at hshift
      simp [tagQueueView, tag_ram_step, h0, h1, hmem, hlen, hnext, hshift]
    · have hnext' : ¬ i - 2 + 1 < c.ramPeriod := by omega
      have hend : i + 1 = c.ramPeriod + 2 := by omega
      simp only [hnext', ite_false] at hshift
      simp [tagQueueView, tag_ram_step, h0, h1, hmem, hend, hshift] <;> omega
  by_cases hp : i = c.ramPeriod + 2
  · have hlen : i + 1 < c.length := by omega
    simp [tagQueueView, instrumentedStep, hp] <;> omega
  · have hlen : ¬ i + 1 < c.length := by omega
    simpa [tagQueueView, h0, h1, hmem, hp, hlen] using tag_alu_loaded c s x t

theorem instrumented_run_queue_step (c : Config) (xs : Nat → Input) (t i : Nat)
    (hi : i < c.length) :
    tagQueueView c (instrumentedRun c xs (t + 1)) i =
      if i + 1 < c.length then tagQueueView c (instrumentedRun c xs t) (i + 1)
      else (if specValid c (fun t => (xs t).newAcc) t then []
        else tagQueueView c (instrumentedRun c xs t) 0) ++ [t] := by
  have hc : (instrumentedRun c xs t).data.ram.cursor < c.ramPeriod := by
    rw [instrumented_run_projection]
    exact cursor_bound c xs t
  rw [instrumentedRun, tag_queue_step c _ _ t hc i hi,
    instrumented_run_projection, valid_contract]

/-- Every physical future-output position has exactly the independently
specified contributor identities.  No equality of payload sums is used. -/
theorem physical_event_identity (c : Config) (xs : Nat → Input) (t i : Nat)
    (hi : i < c.length) :
    tagQueueView c (instrumentedRun c xs t) i =
      histories c (fun t => (xs t).newAcc) t i := by
  induction t generalizing i with
  | zero => simp [instrumentedRun, tag_queue_initial, histories]
  | succ t ih =>
    rw [instrumented_run_queue_step c xs t i hi, histories]
    by_cases hnext : i + 1 < c.length
    · simp only [hnext, ite_true]
      exact ih (i + 1) hnext
    · simp only [hnext, ite_false]
      rw [ih 0 (by have := c.length_ge; omega)]

/-- The identities attached to the physical output register at clock `t`. -/
def physicalEvents (c : Config) (xs : Nat → Input) (t : Nat) : List Nat :=
  (instrumentedRun c xs t).read1Tags

theorem physical_output_identity (c : Config) (xs : Nat → Input) (t : Nat) :
    physicalEvents c xs t = histories c (fun t => (xs t).newAcc) t 0 := by
  exact physical_event_identity c xs t 0 (by have := c.length_ge; omega)

theorem physical_no_duplication (c : Config) (xs : Nat → Input) (t i : Nat)
    (hi : i < c.length) :
    (tagQueueView c (instrumentedRun c xs t) i).Nodup := by
  rw [physical_event_identity c xs t i hi]
  exact history_nodup c _ t i

theorem physical_ordered (c : Config) (xs : Nat → Input) (t i : Nat)
    (hi : i < c.length) :
    (tagQueueView c (instrumentedRun c xs t) i).Pairwise (· < ·) := by
  rw [physical_event_identity c xs t i hi]
  exact history_ordered c _ t i

theorem physical_lane (c : Config) (xs : Nat → Input) (t i e : Nat)
    (hi : i < c.length)
    (he : e ∈ tagQueueView c (instrumentedRun c xs t) i) :
    e % c.length = (t + i) % c.length := by
  rw [physical_event_identity c xs t i hi] at he
  exact history_lane c _ t i e hi he

/-- Every input event reaches the physical output after exactly one vector
latency, including equal-valued and zero-valued events and arbitrary controls. -/
theorem physical_delivery (c : Config) (xs : Nat → Input) (eventTime : Nat) :
    eventTime ∈ physicalEvents c xs (eventTime + c.length) := by
  rw [physical_output_identity]
  exact event_delivery c _ eventTime

theorem physical_no_early_delivery (c : Config) (xs : Nat → Input)
    (eventTime t : Nat) (ht : t < eventTime + c.length) :
    eventTime ∉ physicalEvents c xs t := by
  rw [physical_output_identity]
  exact no_early_delivery c _ eventTime t ht

/-- Clearing discards prior contributors at the actual DSP operation while
still admitting this clock's input; otherwise the prior list is retained. -/
theorem physical_feedback (c : Config) (xs : Nat → Input) (t : Nat) :
    physicalEvents c xs (t + c.length) =
      (if outputValid c (run c xs t) then [] else physicalEvents c xs t) ++ [t] := by
  rw [physical_output_identity, physical_output_identity, valid_contract]
  exact histories_feedback c _ t

end Casper.Dsp48eBramVacc
