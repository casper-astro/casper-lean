import CasperLean.Blocks.FirTapContract
/-!
# fir_tap finite pipeline state and event identity

This module gives an explicit shift transition with at most D occupied cells.
Its state formula is proved for arbitrary clocks and arbitrary optional histories.
A tagged queue records lane and source clock independently of the numeric payload.
The tag is proof instrumentation, not an extra physical output or control signal.

The state interpretation refines the graph's recursive evaluator. The repository
checks current presence before exposing historical data, so delivery through
optional bubbles requires a present input at the delivery clock.
-/

namespace Casper.FirTap
open Casper.HW Casper.Fixed

universe u

/-- A finite-support pipeline state: theorems below establish that cells j ≥ D
are always empty. The total function avoids a special zero-capacity type. -/
def PipelineState (α : Type u) := ℕ → Option α

/-- One clock of ordinary shifting; no enable or reset port exists in this family. -/
def pipelineStep {α : Type u} (D : ℕ) (incoming : Option α)
    (state : PipelineState α) : PipelineState α
  | 0 => if 0 < D then incoming else none
  | j+1 => if j+1 < D then state j else none

/-- State immediately before clock t. Clock t's input enters cell zero at t+1. -/
def pipelineState {α : Type u} (D : ℕ) (x : ℕ → Option α) :
    ℕ → PipelineState α
  | 0 => fun _ => none
  | t+1 => pipelineStep D (x t) (pipelineState D x t)

/-- Independent closed history description; it does not call the transition. -/
def pipelineHistory {α : Type u} (D : ℕ) (x : ℕ → Option α)
    (t j : ℕ) : Option α :=
  if j < D ∧ j < t then x (t-1-j) else none

theorem pipeline_initial {α : Type u} (D : ℕ) (x : ℕ → Option α) (j : ℕ) :
    pipelineState D x 0 j = none := rfl

theorem pipeline_step {α : Type u} (D : ℕ) (x : ℕ → Option α) (t : ℕ) :
    pipelineState D x (t+1) = pipelineStep D (x t) (pipelineState D x t) := rfl

/-- Every cell, every finite capacity, and every unbounded history prefix. -/
theorem pipeline_state_contract {α : Type u} (D : ℕ) (x : ℕ → Option α)
    (t j : ℕ) : pipelineState D x t j = pipelineHistory D x t j := by
  induction t generalizing j with
  | zero => simp [pipelineState,pipelineHistory]
  | succ t ih =>
    cases j with
    | zero =>
      by_cases hd : 0 < D
      · simp [pipelineState,pipelineStep,pipelineHistory,hd]
      · simp [pipelineState,pipelineStep,pipelineHistory,hd]
    | succ j =>
      by_cases hd : j+1 < D
      · by_cases ht : j < t
        · have hdt : j < D := by omega
          have htt : j+1 < t+1 := by omega
          simp [pipelineState,pipelineStep,ih,pipelineHistory,hd,ht,hdt,htt]
          congr 1; omega
        · have htt : ¬ j+1 < t+1 := by omega
          simp [pipelineState,pipelineStep,ih,pipelineHistory,hd,ht,htt]
      · simp [pipelineState,pipelineStep,pipelineHistory,hd]

theorem pipeline_capacity {α : Type u} (D : ℕ) (x : ℕ → Option α)
    (t j : ℕ) (hj : D ≤ j) : pipelineState D x t j = none := by
  rw [pipeline_state_contract]
  simp [pipelineHistory,show ¬ j < D by omega]

theorem pipeline_prefix_consistent {α : Type u} (D : ℕ)
    (x y : ℕ → Option α) (t : ℕ)
    (h : ∀ s, s < t → x s = y s) :
    pipelineState D x t = pipelineState D y t := by
  funext j
  rw [pipeline_state_contract,pipeline_state_contract]
  unfold pipelineHistory
  split_ifs with hb
  · exact h _ (by omega)
  · rfl

/-- Value output from explicit state. Startup uses the current result's metadata,
as the existing primitive evaluator does. Current absence gates every branch. -/
def pipelineOutput (D : ℕ) (f : TV → TV) (x : ℕ → Option TV)
    (t : ℕ) : Option TV :=
  (x t).bind fun now =>
    if D = 0 then some (f now)
    else if t < D then some {f now with bits := 0}
    else (pipelineState D x t (D-1)).map f

theorem pipeline_output_contract (D : ℕ) (f : TV → TV)
    (x : ℕ → Option TV) (t : ℕ) :
    pipelineOutput D f x t = delaySpec D f x t := by
  by_cases hz : D = 0
  · cases hn : x t <;> simp [pipelineOutput,delaySpec,hz,hn]
  · by_cases ht : t < D
    · simp [pipelineOutput,delaySpec,hz,ht,show ¬ D ≤ t by omega]
    · have hd : D ≤ t := by omega
      have hj : D-1 < D := by omega
      have hjt : D-1 < t := by omega
      have heq : t-1-(D-1) = t-D := by omega
      simp [pipelineOutput,delaySpec,hz,ht,hd,pipeline_state_contract,
        pipelineHistory,hj,hjt,heq]

/-- Actual graph execution equals the explicit evolving pipeline interpretation. -/
theorem execution_state_bridge (c : Config) (input : Inputs) (o : Output) (t : ℕ) :
    execute c input o t =
      pipelineOutput (o.delay c) (o.transform c) (input o.lane.port) t := by
  rw [execute_correct]
  exact (pipeline_output_contract _ _ _ _).symm

/-- An event is a public input lane and its input clock. Numeric equality does
not identify events, and a zero coefficient does not erase these fields. -/
structure Origin where
  lane : Lane
  clock : ℕ
  deriving DecidableEq, Repr

def taggedInput (input : Inputs) (lane : Lane) (t : ℕ) : Option (Origin × TV) :=
  (input lane.port t).map fun v => (⟨lane,t⟩,v)

/-- The same shift state carries tags and payloads. Startup has no source event;
the zero startup words in execute therefore have no fabricated source tag. -/
def taggedExecute (c : Config) (input : Inputs) (o : Output)
    (t : ℕ) : Option (Origin × TV) :=
  (input o.lane.port t).bind fun _ =>
    if o.delay c ≤ t then
      if o.delay c = 0 then
        (taggedInput input o.lane t).map fun e => (e.1,o.transform c e.2)
      else
        (pipelineState (o.delay c) (taggedInput input o.lane) t (o.delay c-1)).map
          fun e => (e.1,o.transform c e.2)
    else none

/-- Independent event-history formula. It does not call pipelineState or execute. -/
def taggedSpec (c : Config) (input : Inputs) (o : Output)
    (t : ℕ) : Option (Origin × TV) :=
  (input o.lane.port t).bind fun _ =>
    if o.delay c ≤ t then
      (input o.lane.port (t-o.delay c)).map
        fun v => (⟨o.lane,t-o.delay c⟩,o.transform c v)
    else none

theorem tagged_execute_correct (c : Config) (input : Inputs) (o : Output) (t : ℕ) :
    taggedExecute c input o t = taggedSpec c input o t := by
  by_cases hd : o.delay c ≤ t
  · by_cases hz : o.delay c = 0
    · simp [taggedExecute,taggedSpec,hz,taggedInput,Option.map_map,Function.comp_def]
    · have hj : o.delay c-1 < o.delay c := by omega
      have hjt : o.delay c-1 < t := by omega
      have heq : t-1-(o.delay c-1) = t-o.delay c := by omega
      simp [taggedExecute,taggedSpec,hd,hz,pipeline_state_contract,pipelineHistory,
        hj,hjt,heq,taggedInput,Option.map_map,Function.comp_def]
  · simp [taggedExecute,taggedSpec,hd]

/-- Erasing the event tag gives the actual graph output after fill. Startup is
handled separately, since its zero word is not a delivery of an input event. -/
theorem tagged_payload_refines_execute (c : Config) (input : Inputs) (o : Output)
    (t : ℕ) (ht : o.delay c ≤ t) :
    (taggedExecute c input o t).map Prod.snd = execute c input o t := by
  rw [tagged_execute_correct,execute_correct]
  cases hn : input o.lane.port t <;>
    cases hp : input o.lane.port (t-o.delay c) <;>
    simp [taggedSpec,spec,delaySpec,ht,hn,hp]

theorem tagged_startup_has_no_origin (c : Config) (input : Inputs) (o : Output)
    (t : ℕ) (ht : t < o.delay c) : taggedExecute c input o t = none := by
  rw [tagged_execute_correct]
  cases hn : input o.lane.port t <;>
    simp [taggedSpec,hn,show ¬ o.delay c ≤ t by omega]

theorem tagged_current_absence (c : Config) (input : Inputs) (o : Output)
    (t : ℕ) (hn : input o.lane.port t = none) :
    taggedExecute c input o t = none := by
  simp [tagged_execute_correct,taggedSpec,hn]

/-- Exact delivery including event identity and payload; no output-side
assumption occurs. Both hypotheses concern the public input history. -/
theorem tagged_delivery (c : Config) (input : Inputs) (o : Output) (s : ℕ)
    (v now : TV) (hv : input o.lane.port s = some v)
    (hn : input o.lane.port (s+o.delay c) = some now) :
    taggedExecute c input o (s+o.delay c) =
      some (⟨o.lane,s⟩,o.transform c v) := by
  simp [tagged_execute_correct,taggedSpec,hn,hv]

theorem delivery_with_identity (c : Config) (input : Inputs) (o : Output) (s : ℕ)
    (v now : TV) (hv : input o.lane.port s = some v)
    (hn : input o.lane.port (s+o.delay c) = some now) :
    taggedExecute c input o (s+o.delay c) =
      some (⟨o.lane,s⟩,o.transform c v) ∧
    execute c input o (s+o.delay c) = some (o.transform c v) :=
  ⟨tagged_delivery c input o s v now hv hn,output_delivery c input o s v now hv hn⟩

/-- No fabricated event, wrong lane, wrong clock, or hidden numeric source.
This theorem derives the contributing input from an observed tagged delivery. -/
theorem tagged_source (c : Config) (input : Inputs) (o : Output) (t : ℕ)
    (event : Origin) (value : TV)
    (h : taggedExecute c input o t = some (event,value)) :
    ∃ s x, event = ⟨o.lane,s⟩ ∧ t = s+o.delay c ∧
      input o.lane.port s = some x ∧ value = o.transform c x := by
  rw [tagged_execute_correct] at h
  unfold taggedSpec at h
  cases hn : input o.lane.port t with
  | none => simp [hn] at h
  | some now =>
    simp only [hn,Option.bind_some] at h
    by_cases hd : o.delay c ≤ t
    · simp only [ite_eq_left hd] at h
      cases hp : input o.lane.port (t-o.delay c) with
      | none => simp [hp] at h
      | some x =>
        have hs : (⟨o.lane,t-o.delay c⟩ : Origin) = event ∧
            o.transform c x = value := by simpa [hp] using h
        exact ⟨t-o.delay c,x,hs.1.symm,(Nat.sub_add_cancel hd).symm,hp,hs.2.symm⟩
    · simp [hd] at h

theorem tagged_origin_time (c : Config) (input : Inputs) (o : Output) (t : ℕ)
    (event : Origin) (value : TV)
    (h : taggedExecute c input o t = some (event,value)) :
    event.lane = o.lane ∧ event.clock+o.delay c = t := by
  obtain ⟨s,x,he,ht,_,_⟩ := tagged_source c input o t event value h
  rw [he]
  exact ⟨rfl,ht.symm⟩

/-- Uniqueness is per public output. The source intentionally fans each input
out to a pass-through and a product port, so cross-port duplication is specified. -/
theorem no_duplicate_delivery (c : Config) (input : Inputs) (o : Output)
    (t u : ℕ) (event : Origin) (v w : TV)
    (ht : taggedExecute c input o t = some (event,v))
    (hu : taggedExecute c input o u = some (event,w)) : t = u := by
  have h₁ := (tagged_origin_time c input o t event v ht).2
  have h₂ := (tagged_origin_time c input o u event w hu).2
  omega

theorem no_reordering (c : Config) (input : Inputs) (o : Output)
    (t u : ℕ) (e₁ e₂ : Origin) (v w : TV)
    (ht : taggedExecute c input o t = some (e₁,v))
    (hu : taggedExecute c input o u = some (e₂,w))
    (h : e₁.clock < e₂.clock) : t < u := by
  have h₁ := (tagged_origin_time c input o t e₁ v ht).2
  have h₂ := (tagged_origin_time c input o u e₂ w hu).2
  omega

theorem tagged_progress (c : Config) (input : Inputs) (h : TotalInputs input)
    (o : Output) (s : ℕ) :
    ∃ v, input o.lane.port s = some v ∧
      taggedExecute c input o (s+o.delay c) =
        some (⟨o.lane,s⟩,o.transform c v) ∧
      execute c input o (s+o.delay c) = some (o.transform c v) := by
  obtain ⟨v,hv⟩ := h o.lane s
  obtain ⟨now,hn⟩ := h o.lane (s+o.delay c)
  exact ⟨v,hv,delivery_with_identity c input o s v now hv hn⟩

theorem tagged_origin_formula (c : Config) (input : Inputs) (o : Output) (t : ℕ) :
    (taggedExecute c input o t).map Prod.fst =
      (input o.lane.port t).bind fun _ =>
        if o.delay c ≤ t then
          (input o.lane.port (t-o.delay c)).map fun _ => (⟨o.lane,t-o.delay c⟩ : Origin)
        else none := by
  rw [tagged_execute_correct]
  by_cases hd : o.delay c ≤ t <;>
    cases hn : input o.lane.port t <;>
    cases hp : input o.lane.port (t-o.delay c) <;>
    simp [taggedSpec,hd,hn,hp]

/-- Event identity depends on input lane, clock, presence and latency, not on the
coefficient or any numeric precision/rounding/overflow selection. -/
theorem identity_independent_of_arithmetic (c d : Config) (input : Inputs)
    (o : Output) (t : ℕ) (hd : o.delay c = o.delay d) :
    (taggedExecute c input o t).map Prod.fst =
      (taggedExecute d input o t).map Prod.fst := by
  simp only [tagged_origin_formula,hd]

theorem zero_coefficient_preserves_identity (c : Config) (input : Inputs)
    (o : Output) (t : ℕ) :
    (taggedExecute c input o t).map Prod.fst =
      (taggedExecute {c with code := 0} input o t).map Prod.fst := by
  apply identity_independent_of_arithmetic
  cases o <;> rfl

/-- Equal numeric payloads still have distinct source events. This statement
also applies to zero-coefficient configurations, since c is unrestricted. -/
theorem equal_payloads_keep_identity (c : Config) (v : TV) (o : Output)
    (s u : ℕ) (hne : s ≠ u) :
    taggedExecute c (fun _ _ => some v) o (s+o.delay c) =
      some (⟨o.lane,s⟩,o.transform c v) ∧
    taggedExecute c (fun _ _ => some v) o (u+o.delay c) =
      some (⟨o.lane,u⟩,o.transform c v) ∧
    (⟨o.lane,s⟩ : Origin) ≠ ⟨o.lane,u⟩ := by
  refine ⟨tagged_delivery c _ o s v v rfl rfl,
    tagged_delivery c _ o u v v rfl rfl,?_⟩
  intro he
  exact hne (congrArg Origin.clock he)

theorem all_outputs_align_iff (c : Config) :
    (∀ o : Output, o.delay c = 1) ↔ c.latency = 1 := by
  constructor
  · intro h; exact h .real
  · intro h o; cases o <;> simp [Output.delay,h]

/-- Source-accurate counterexample to aligning products with pass-throughs at
latency two. The two origins differ even if their numeric values coincide. -/
theorem latency_two_misalignment (c : Config) (v : TV) (h : c.latency = 2) :
    taggedExecute c (fun _ _ => some v) .aOut 2 = some (⟨.a,1⟩,v) ∧
    taggedExecute c (fun _ _ => some v) .real 2 =
      some (⟨.a,0⟩,Output.transform c .real v) ∧
    (⟨.a,1⟩ : Origin) ≠ ⟨.a,0⟩ := by
  refine ⟨?_,?_,by decide⟩
  · simpa [Output.delay,Output.lane,Output.transform] using
      tagged_delivery c (fun _ _ => some v) .aOut 1 v v rfl rfl
  · simpa [Output.delay,Output.lane,h] using
      tagged_delivery c (fun _ _ => some v) .real 0 v v rfl rfl

def singleClockInput (v : TV) : Inputs :=
  fun _ t => if t = 0 then some v else none

/-- Preserve the optional-value semantics' suppression behavior rather than
claiming unconditional physical-style delivery through bubbles. -/
theorem current_absence_suppression_witness (c : Config) (v : TV) (o : Output)
    (hd : 0 < o.delay c) :
    singleClockInput v o.lane.port 0 = some v ∧
    execute c (singleClockInput v) o (o.delay c) = none ∧
    taggedExecute c (singleClockInput v) o (o.delay c) = none := by
  have hn : o.delay c ≠ 0 := by omega
  simp [singleClockInput,execute_correct,spec,delaySpec,tagged_execute_correct,
    taggedSpec,hn]

/-- Parameterized legal positive-width witness for every latency and inherited
numeric mode, including independent modes on the two product lanes. -/
def historyWitnessParams (w L : ℕ) (bp code : ℤ) : Params :=
  ⟨"resolved",code,(w+1 : ℕ),bp,L⟩

def historyWitnessConfig (w L : ℕ) (bp code : ℤ) (r : Inherited) : Config :=
  ⟨w+1,bp,code,L,r⟩

theorem positive_configuration_productive (w L : ℕ) (bp code : ℤ) (r : Inherited)
    (a b : TV) :
    resolve (historyWitnessParams w L bp code) r =
      .ok (some (historyWitnessConfig w L bp code r)) ∧
    TotalInputs (fun port _ => if port = 1 then some a else some b) ∧
    ∀ o : Output, ∀ s, ∃ v,
      (if o.lane.port = 1 then some a else some b) = some v ∧
      taggedExecute (historyWitnessConfig w L bp code r)
        (fun port _ => if port = 1 then some a else some b) o
        (s+o.delay (historyWitnessConfig w L bp code r)) =
        some (⟨o.lane,s⟩,o.transform (historyWitnessConfig w L bp code r) v) ∧
      execute (historyWitnessConfig w L bp code r)
        (fun port _ => if port = 1 then some a else some b) o
        (s+o.delay (historyWitnessConfig w L bp code r)) =
        some (o.transform (historyWitnessConfig w L bp code r) v) := by
  refine ⟨?_,total_witness a b,?_⟩
  · have hw : 0 < (historyWitnessParams w L bp code).coeffWidth := by
      dsimp [historyWitnessParams]; omega
    have hl : 0 ≤ (historyWitnessParams w L bp code).latency := by
      dsimp [historyWitnessParams]; omega
    simpa [historyWitnessParams,historyWitnessConfig] using
      resolve_active (historyWitnessParams w L bp code) r hw hl
  · intro o s
    exact tagged_progress (historyWitnessConfig w L bp code r) _
      (total_witness a b) o s

end Casper.FirTap

