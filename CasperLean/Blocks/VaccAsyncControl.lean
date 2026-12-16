import CasperLean.Blocks.VaccAsyncConfig

/-!
The represented control circuit follows SID 1212: enabled resettable counter,
the one-register OR/AND feedback, input-valid delay, three-register output AND,
and four-register synchronization delay. The independent public specification
counts accepted events after the newest accepted restart and describes the
flush interval by a bounded historical predicate.
-/

namespace Casper.VaccAsync

structure ControlInput where
  valid : Bool
  newAcc : Bool
  deriving DecidableEq, Repr

structure Control where
  counter : Nat
  flush : Bool
  deriving DecidableEq, Repr

def start (i : ControlInput) : Bool := i.valid && i.newAcc

def controlInit : Control := ⟨0, false⟩

def counterNext (c : Config) (s : Control) (i : ControlInput) : Nat :=
  if start i then 0
  else if i.valid then (s.counter + 1) % depth c
  else s.counter

def flushNext (c : Config) (s : Control) (i : ControlInput) : Bool :=
  start i || ((s.counter != depth c - 1) && s.flush)

def controlStep (c : Config) (s : Control) (i : ControlInput) : Control :=
  ⟨counterNext c s i, flushNext c s i⟩

def controlRun (c : Config) (input : Nat → ControlInput) : Nat → Control
  | 0 => controlInit
  | t + 1 => controlStep c (controlRun c input t) (input t)

/- The list contains accepted clock identities, newest first. -/
def acceptedEvents (input : Nat → ControlInput) (t : Nat) : List Nat :=
  (List.range t).reverse.filter (fun k => (input k).valid)

/- Count the accepted events newer than the latest accepted restart. -/
def epochCount (input : Nat → ControlInput) (t : Nat) : Nat :=
  ((acceptedEvents input t).takeWhile (fun k => !(input k).newAcc)).length

def FlushWindow (c : Config) (input : Nat → ControlInput) (t : Nat) : Prop :=
  ∃ s, s < t ∧ start (input s) = true ∧
    ∀ j, s < j → j < t → epochCount input j % depth c ≠ depth c - 1

def flushSpec (c : Config) (input : Nat → ControlInput) (t : Nat) : Bool :=
  (List.range t).any (fun s => start (input s) &&
    (List.range t).all (fun j =>
      if s < j then epochCount input j % depth c != depth c - 1 else true))

def controlSpec (c : Config) (input : Nat → ControlInput) (t : Nat) : Control :=
  ⟨epochCount input t % depth c, flushSpec c input t⟩

theorem flush_specification_iff (c : Config) (input : Nat → ControlInput) (t : Nat) :
    flushSpec c input t = true ↔ FlushWindow c input t := by
  simp only [flushSpec, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    List.all_eq_true]
  constructor
  · rintro ⟨s, hs, hr, h⟩
    refine ⟨s, hs, hr, ?_⟩
    intro j hsj hjt
    have hj := h j hjt
    simpa [hsj] using hj
  · rintro ⟨s, hs, hr, h⟩
    refine ⟨s, hs, hr, ?_⟩
    intro j hjt
    by_cases hsj : s < j
    · simp [hsj, h j hsj hjt]
    · simp [hsj]

theorem accepted_events_succ (input : Nat → ControlInput) (t : Nat) :
    acceptedEvents input (t + 1) =
      if (input t).valid then t :: acceptedEvents input t else acceptedEvents input t := by
  cases hv : (input t).valid <;>
    simp [acceptedEvents, List.range_succ, List.reverse_append, hv]

theorem epoch_count_succ (input : Nat → ControlInput) (t : Nat) :
    epochCount input (t + 1) =
      if start (input t) then 0
      else if (input t).valid then epochCount input t + 1
      else epochCount input t := by
  cases hv : (input t).valid <;> cases hn : (input t).newAcc <;>
    simp [epochCount, accepted_events_succ, start, hv, hn]

theorem counter_event_specification (c : Config) (input : Nat → ControlInput) (t : Nat) :
    (controlRun c input t).counter = epochCount input t % depth c := by
  induction t with
  | zero => simp [controlRun, controlInit, epochCount, acceptedEvents]
  | succ t ih =>
    rw [epoch_count_succ]
    cases hv : (input t).valid <;> cases hn : (input t).newAcc <;>
      simp [controlRun, controlStep, counterNext, start, hv, hn, ih, Nat.add_mod]

theorem counter_in_depth (c : Config) (input : Nat → ControlInput) (t : Nat) :
    (controlRun c input t).counter < depth c := by
  rw [counter_event_specification]
  exact Nat.mod_lt _ (depth_positive c)

theorem flush_window_zero (c : Config) (input : Nat → ControlInput) :
    ¬ FlushWindow c input 0 := by
  rintro ⟨s, hs, _⟩
  omega

theorem flush_window_succ (c : Config) (input : Nat → ControlInput) (t : Nat) :
    FlushWindow c input (t + 1) ↔
      start (input t) = true ∨
        (epochCount input t % depth c ≠ depth c - 1 ∧ FlushWindow c input t) := by
  constructor
  · rintro ⟨s, hs, hr, hw⟩
    by_cases hst : s = t
    · left
      simpa [hst] using hr
    · right
      have hlt : s < t := by omega
      refine ⟨hw t hlt (by omega), s, hlt, hr, ?_⟩
      intro j hj hjt
      exact hw j hj (by omega)
  · intro h
    rcases h with hr | ⟨hn, s, hs, hr, hw⟩
    · refine ⟨t, by omega, hr, ?_⟩
      intro j hj hjt
      omega
    · refine ⟨s, by omega, hr, ?_⟩
      intro j hj hjt
      by_cases hje : j = t
      · simpa [hje] using hn
      · exact hw j hj (by omega)

theorem flush_history_specification (c : Config) (input : Nat → ControlInput) (t : Nat) :
    (controlRun c input t).flush = true ↔ FlushWindow c input t := by
  induction t with
  | zero => simp [controlRun, controlInit, flush_window_zero]
  | succ t ih =>
    rw [flush_window_succ]
    simp [controlRun, controlStep, flushNext, ih, counter_event_specification]

theorem arbitrary_control_history (c : Config) (input : Nat → ControlInput) (t : Nat) :
    (controlRun c input t).counter = epochCount input t % depth c ∧
    ((controlRun c input t).flush = true ↔ FlushWindow c input t) ∧
    (controlRun c input t).counter < depth c :=
  ⟨counter_event_specification c input t, flush_history_specification c input t,
    counter_in_depth c input t⟩

theorem control_refinement (c : Config) (input : Nat → ControlInput) (t : Nat) :
    controlRun c input t = controlSpec c input t := by
  have hc := counter_event_specification c input t
  have hf : (controlRun c input t).flush = flushSpec c input t := by
    have he : ((controlRun c input t).flush = true) ↔ flushSpec c input t = true :=
      (flush_history_specification c input t).trans (flush_specification_iff c input t).symm
    cases hl : (controlRun c input t).flush <;> cases hr : flushSpec c input t <;>
      simp_all
  cases h : controlRun c input t with
  | mk counter flush =>
    simp [h] at hc hf
    simp [controlSpec, hc, hf]

theorem accepted_event_identity (input : Nat → ControlInput) (t k : Nat) :
    k ∈ acceptedEvents input t ↔ k < t ∧ (input k).valid = true := by
  simp [acceptedEvents]

theorem accepted_events_distinct (input : Nat → ControlInput) (t : Nat) :
    (acceptedEvents input t).Nodup := by
  induction t with
  | zero => simp [acceptedEvents]
  | succ t ih =>
    cases hv : (input t).valid <;>
      simp [accepted_events_succ, hv, ih, accepted_event_identity]

theorem accepted_events_reverse_order (input : Nat → ControlInput) (t : Nat) :
    (acceptedEvents input t).Pairwise (fun newer older => older < newer) := by
  induction t with
  | zero => simp [acceptedEvents]
  | succ t ih =>
    rw [accepted_events_succ]
    split
    · apply List.pairwise_cons.mpr
      exact ⟨fun k hk => ((accepted_event_identity input t k).mp hk).1, ih⟩
    · exact ih

theorem valid_restart_priority (c : Config) (s : Control) (i : ControlInput)
    (h : start i = true) : controlStep c s i = ⟨0, true⟩ := by
  simp [controlStep, counterNext, flushNext, h]

theorem ignored_invalid_restart (c : Config) (s : Control) :
    controlStep c s ⟨false, true⟩ = controlStep c s ⟨false, false⟩ := by
  simp [controlStep, counterNext, flushNext, start]

theorem stall_counter_hold (c : Config) (s : Control) (newAcc : Bool) :
    (controlStep c s ⟨false, newAcc⟩).counter = s.counter := by
  simp [controlStep, counterNext, start]

theorem stall_flush_rule (c : Config) (s : Control) (newAcc : Bool) :
    (controlStep c s ⟨false, newAcc⟩).flush =
      ((s.counter != depth c - 1) && s.flush) := by
  simp [controlStep, flushNext, start]

theorem terminal_stall_clears (c : Config) (s : Control) (newAcc : Bool)
    (h : s.counter = depth c - 1) :
    controlStep c s ⟨false, newAcc⟩ = ⟨s.counter, false⟩ := by
  simp [controlStep, counterNext, flushNext, start, h]

theorem nonterminal_stall_holds (c : Config) (s : Control) (newAcc : Bool)
    (h : s.counter ≠ depth c - 1) :
    controlStep c s ⟨false, newAcc⟩ = s := by
  cases s
  simp_all [controlStep, counterNext, flushNext, start]

theorem control_prefix_consistency (c : Config) (left right : Nat → ControlInput)
    (t : Nat) (h : ∀ k, k < t → left k = right k) :
    controlRun c left t = controlRun c right t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hp : ∀ k, k < t → left k = right k := by
      intro k hk
      exact h k (by omega)
    simp only [controlRun, ih hp, h t (by omega)]

structure ControlPipeline where
  logic : Control
  validDelay : Bool
  validStage0 : Bool
  validStage1 : Bool
  validStage2 : Bool
  syncStage0 : Bool
  syncStage1 : Bool
  syncStage2 : Bool
  syncStage3 : Bool
  deriving DecidableEq, Repr

structure ControlOutput where
  valid : Bool
  sync : Bool
  deriving DecidableEq, Repr

def controlPipelineInit : ControlPipeline :=
  ⟨controlInit, false, false, false, false, false, false, false, false⟩

def controlPipelineStep (c : Config) (s : ControlPipeline) (i : ControlInput) : ControlPipeline := {
  logic := controlStep c s.logic i
  validDelay := i.valid
  validStage0 := s.logic.flush && s.validDelay
  validStage1 := s.validStage0
  validStage2 := s.validStage1
  syncStage0 := start i
  syncStage1 := s.syncStage0
  syncStage2 := s.syncStage1
  syncStage3 := s.syncStage2 }

def controlPipelineRun (c : Config) (input : Nat → ControlInput) : Nat → ControlPipeline
  | 0 => controlPipelineInit
  | t + 1 => controlPipelineStep c (controlPipelineRun c input t) (input t)

def controlPipelineOutput (s : ControlPipeline) : ControlOutput :=
  ⟨s.validStage2, s.syncStage3⟩

def controlOutput (c : Config) (input : Nat → ControlInput) (t : Nat) : ControlOutput :=
  controlPipelineOutput (controlPipelineRun c input t)

def controlOutputSpec (c : Config) (input : Nat → ControlInput) (t : Nat) : ControlOutput :=
  if t < 4 then ⟨false, false⟩
  else ⟨(controlSpec c input (t - 3)).flush && (input (t - 4)).valid,
    start (input (t - 4))⟩

theorem pipeline_control_refinement (c : Config) (input : Nat → ControlInput) (t : Nat) :
    (controlPipelineRun c input t).logic = controlRun c input t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp [controlPipelineRun, controlPipelineStep, controlRun, ih]

theorem valid_latency (c : Config) (input : Nat → ControlInput) (t : Nat) :
    (controlOutput c input (t + 4)).valid =
      ((controlRun c input (t + 1)).flush && (input t).valid) := by
  change ((controlPipelineRun c input (t + 1)).logic.flush &&
      (controlPipelineRun c input (t + 1)).validDelay) = _
  rw [pipeline_control_refinement]
  rfl

theorem sync_latency (c : Config) (input : Nat → ControlInput) (t : Nat) :
    (controlOutput c input (t + 4)).sync = start (input t) := rfl

theorem control_startup (c : Config) (input : Nat → ControlInput) (t : Nat)
    (h : t < 4) : controlOutput c input t = ⟨false, false⟩ := by
  have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases ht with h | h | h | h <;> subst t <;> rfl

theorem control_output_refinement (c : Config) (input : Nat → ControlInput) (t : Nat) :
    controlOutput c input t = controlOutputSpec c input t := by
  by_cases h : t < 4
  · simp [controlOutputSpec, h, control_startup c input t h]
  · have he : (t - 4) + 4 = t := by omega
    have hf : t - 3 = (t - 4) + 1 := by omega
    have hv := valid_latency c input (t - 4)
    have hs := sync_latency c input (t - 4)
    rw [he, control_refinement] at hv
    rw [he] at hs
    cases hout : controlOutput c input t with
    | mk valid sync =>
      simp [hout] at hv hs
      simp [controlOutputSpec, h, hf, hv, hs]

theorem output_history_specification (c : Config) (input : Nat → ControlInput) (t : Nat) :
    ((controlOutput c input (t + 4)).valid = true ↔
      FlushWindow c input (t + 1) ∧ (input t).valid = true) ∧
    ((controlOutput c input (t + 4)).sync = true ↔
      (input t).valid = true ∧ (input t).newAcc = true) := by
  rw [valid_latency, sync_latency]
  simp [flush_history_specification, start]

theorem progress_at_restart (c : Config) (input : Nat → ControlInput) (t : Nat)
    (h : start (input t) = true) :
    (controlOutput c input (t + 4)).valid = true ∧
    (controlOutput c input (t + 4)).sync = true := by
  have hv : (input t).valid = true := by
    cases hh : (input t).valid <;> simp_all [start]
  rw [valid_latency, sync_latency]
  simp [controlRun, valid_restart_priority c _ _ h, hv, h]

theorem sync_implies_valid (c : Config) (input : Nat → ControlInput) (t : Nat)
    (h : (controlOutput c input t).sync = true) :
    (controlOutput c input t).valid = true := by
  by_cases ht : t < 4
  · rw [control_startup c input t ht] at h
    contradiction
  · have he : t = (t - 4) + 4 := by omega
    rw [he] at h ⊢
    rw [sync_latency] at h
    exact (progress_at_restart c input (t - 4) h).1

theorem recurring_restart_progress (c : Config) (input : Nat → ControlInput)
    (service : ∀ n, ∃ t, n ≤ t ∧ start (input t) = true) :
    ∀ n, ∃ t, n ≤ t ∧ (controlOutput c input t).valid = true ∧
      (controlOutput c input t).sync = true := by
  intro n
  obtain ⟨t, ht, hr⟩ := service n
  exact ⟨t + 4, by omega, progress_at_restart c input t hr⟩

def recurringRestartInput (_ : Nat) : ControlInput := ⟨true, true⟩

theorem recurring_service_witness (n : Nat) :
    ∃ t, n ≤ t ∧ start (recurringRestartInput t) = true :=
  ⟨n, Nat.le_refl n, rfl⟩

theorem recurring_productive_witness (c : Config) (t : Nat) :
    (controlOutput c recurringRestartInput (t + 4)).valid = true ∧
    (controlOutput c recurringRestartInput (t + 4)).sync = true :=
  progress_at_restart c recurringRestartInput t rfl

def continuousFrame (t : Nat) : ControlInput := ⟨true, t == 0⟩

theorem continuous_frame_controls (c : Config) (t : Nat) (h : t < depth c) :
    controlRun c continuousFrame (t + 1) = ⟨t, true⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ht : t < depth c := by omega
    have hne : t ≠ depth c - 1 := by omega
    change controlStep c (controlRun c continuousFrame (t + 1))
      (continuousFrame (t + 1)) = _
    rw [ih ht]
    simp [controlStep, counterNext, flushNext, start,
      continuousFrame, Nat.mod_eq_of_lt h, hne]

theorem productive_frame_witness (c : Config) (t : Nat) (h : t < depth c) :
    (controlOutput c continuousFrame (t + 4)).valid = true ∧
    (controlRun c continuousFrame (t + 1)).counter = t ∧
    ((controlOutput c continuousFrame (t + 4)).sync = true ↔ t = 0) := by
  rw [valid_latency, sync_latency, continuous_frame_controls c t h]
  simp [continuousFrame, start]

theorem continuous_frame_boundary (c : Config) :
    controlRun c continuousFrame (depth c + 1) = ⟨0, false⟩ := by
  have hp := depth_positive c
  have hb : depth c - 1 < depth c := by omega
  have he : depth c - 1 + 1 = depth c := by omega
  have prior := continuous_frame_controls c (depth c - 1) hb
  rw [he] at prior
  have hn : depth c ≠ 0 := by omega
  simp [controlRun, prior, controlStep, counterNext, flushNext, start,
    continuousFrame, hn, he]

theorem flush_stays_inactive (c : Config) (input : Nat → ControlInput) (t n : Nat)
    (inactive : (controlRun c input t).flush = false)
    (noRestart : ∀ k, k < n → start (input (t + k)) = false) :
    (controlRun c input (t + n)).flush = false := by
  induction n with
  | zero => simpa using inactive
  | succ n ih =>
    have earlier : ∀ k, k < n → start (input (t + k)) = false := by
      intro k hk
      exact noRestart k (by omega)
    have hn := noRestart n (by omega)
    simp [controlRun, controlStep, flushNext, ih earlier, hn]

theorem continuous_frame_finished (c : Config) (t : Nat) (h : depth c ≤ t) :
    (controlRun c continuousFrame (t + 1)).flush = false := by
  have hp := depth_positive c
  have he : t + 1 = (depth c + 1) + (t - depth c) := by omega
  rw [he]
  apply flush_stays_inactive
  · rw [continuous_frame_boundary]
  · intro k hk
    simp [continuousFrame, start]

theorem complete_frame_output_window (c : Config) (t : Nat) :
    (controlOutput c continuousFrame (t + 4)).valid = true ↔ t < depth c := by
  by_cases h : t < depth c
  · simp [(productive_frame_witness c t h).1, h]
  · have hge : depth c ≤ t := by omega
    rw [valid_latency, continuous_frame_finished c t hge]
    simp [h]

theorem no_frame_event_duplication (c : Config) (s t : Nat)
    (hs : s < depth c) (ht : t < depth c)
    (sameLane : (controlRun c continuousFrame (s + 1)).counter =
      (controlRun c continuousFrame (t + 1)).counter) : s = t := by
  simpa [continuous_frame_controls c s hs, continuous_frame_controls c t ht] using sameLane

theorem frame_delivery_order (s t : Nat) (h : s < t) : s + 4 < t + 4 := by omega

theorem exact_control_latency_witness (c : Config) :
    controlOutput c continuousFrame 3 = ⟨false, false⟩ ∧
    controlOutput c continuousFrame 4 = ⟨true, true⟩ := by
  constructor <;> rfl

theorem terminal_stall_counterexample (c : Config) :
    controlStep c ⟨depth c - 1, true⟩ ⟨false, true⟩ =
      ⟨depth c - 1, false⟩ := by
  exact terminal_stall_clears c _ true rfl

theorem no_restart_control_inactive (c : Config) (input : Nat → ControlInput) (t : Nat)
    (h : ∀ k, k < t → start (input k) = false) :
    (controlRun c input t).flush = false := by
  cases hf : (controlRun c input t).flush with
  | false => rfl
  | true =>
    obtain ⟨s, hs, hr, _⟩ := (flush_history_specification c input t).mp hf
    rw [h s hs] at hr
    contradiction

def noRestartInput (_ : Nat) : ControlInput := ⟨true, false⟩

theorem no_restart_output_witness (c : Config) (t : Nat) :
    controlOutput c noRestartInput t = ⟨false, false⟩ := by
  rw [control_output_refinement]
  simp [controlOutputSpec, controlSpec, flushSpec, noRestartInput, start]

theorem cold_first_lane_witness (c : Config) (h : 0 < c.exponent) :
    controlRun c noRestartInput 1 = ⟨1, false⟩ := by
  have hd : 1 < depth c := by
    have := positive_exponent_depth c h
    omega
  simp [controlRun, controlInit, controlStep, counterNext, flushNext, noRestartInput,
    start, Nat.mod_eq_of_lt hd]

end Casper.VaccAsync
