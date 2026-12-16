import CasperLean.Blocks.SnapAdcContract

/-!
# Source graph binding and sampling-event timestamps

The graph inventory is connected to the driver relation actually followed by
the interpreter. A separate wrapper samples a supplied timeline at explicit
per-lane event timestamps and attaches those same timestamps to the results.
The timestamp type is arbitrary: a clock index is not silently treated as an
ADC hardware clock or a unit-duration physical time. No value held between
sampling events, vendor sampling algorithm, or physical clock is modeled.
-/

namespace Casper.Blocks.SnapAdc

/-- The interpreter follows exactly the declared source wire inventory. -/
theorem driver_wire_equivalence (n d : Node) :
    sourceDriver n = some d ↔ (d, n) ∈ wires := by
  cases n <;> cases d <;> rename_i l k <;> revert l k <;> decide

/-- The declared graph contains every node of the interpreter's node type. -/
theorem source_node_complete (n : Node) : n ∈ nodes := by
  cases n <;> rename_i l <;> revert l <;> decide

theorem source_nodes_unique : nodes.Nodup := by decide

theorem source_wires_unique : wires.Nodup := by decide

theorem source_wire_endpoints (d n : Node) (h : (d, n) ∈ wires) :
    d ∈ nodes ∧ n ∈ nodes ∧ sourceDriver n = some d :=
  ⟨source_node_complete d, source_node_complete n,
    (driver_wire_equivalence n d).mpr h⟩

/-- The event counter is separate from its resolved timestamp. Keeping both
also distinguishes repeated samples when a supplied schedule is noninjective. -/
structure Timed (Time α : Type) where
  timestamp : Time
  eventIndex : Nat
  lane : Lane
  value : α

abbrev SamplingSchedule (Time : Type) := Lane → Nat → Time
abbrev InputTimeline (Time : Type) := Time → InputFrame

/-- Sampling is explicit input-side selection, independent for every lane. -/
def sampleTimeline {Time : Type} (input : InputTimeline Time)
    (schedule : SamplingSchedule Time) : InputHistory :=
  fun event lane => input (schedule lane event) lane

/-- Generic retiming also applies to checked observations carrying a fault. -/
def retime {Time α : Type} (schedule : SamplingSchedule Time)
    (event : Tagged α) : Timed Time α :=
  ⟨schedule event.lane event.clock, event.clock, event.lane, event.value⟩

theorem retime_fields {Time α : Type} (schedule : SamplingSchedule Time)
    (event : Tagged α) :
    (retime schedule event).timestamp = schedule event.lane event.clock ∧
    (retime schedule event).eventIndex = event.clock ∧
    (retime schedule event).lane = event.lane ∧
    (retime schedule event).value = event.value := ⟨rfl, rfl, rfl, rfl⟩

def scheduledOutputAt {Time : Type} (p : Parameters) (m : GatewayModes)
    (input : InputTimeline Time) (schedule : SamplingSchedule Time)
    (event : Nat) (lane : Lane) : Option (Timed Time Word) :=
  (outputAt p m (sampleTimeline input schedule) event lane).map (retime schedule)

/-- Independent scheduled contract: read the timeline at the chosen event,
apply the independent arithmetic specification, and retain that timestamp. -/
def scheduledSpecificationAt {Time : Type} (p : Parameters) (m : GatewayModes)
    (input : InputTimeline Time) (schedule : SamplingSchedule Time)
    (event : Nat) (lane : Lane) : Option (Timed Time Word) :=
  match input (schedule lane event) lane with
  | none => none
  | some s => some ⟨schedule lane event, event, lane,
      specificationWord (setting p m lane) s⟩

/-- Every represented sampling schedule, including per-lane schedules, has
the same exact event-local graph refinement. There is no unit-period premise. -/
theorem scheduled_simulation_contract {Time : Type} (p : Parameters)
    (m : GatewayModes) (input : InputTimeline Time)
    (schedule : SamplingSchedule Time) (event : Nat) (lane : Lane) :
    scheduledOutputAt p m input schedule event lane =
      scheduledSpecificationAt p m input schedule event lane ∧
    stateAt (sampleTimeline input schedule) event = () := by
  constructor
  · unfold scheduledOutputAt
    rw [(simulation_contract p m (sampleTimeline input schedule) event lane).1]
    cases h : input (schedule lane event) lane <;>
      simp [specificationAt, sampleTimeline, scheduledSpecificationAt, h, retime]
  · exact no_circuit_state _ _

/-- No processing delay is introduced at the explicitly selected sample time.
This says nothing about held values at times with no selected event. -/
theorem scheduled_zero_latency {Time : Type} (p : Parameters) (m : GatewayModes)
    (input : InputTimeline Time) (schedule : SamplingSchedule Time)
    (event : Nat) (lane : Lane) (s : Sample)
    (h : input (schedule lane event) lane = some s) :
    scheduledOutputAt p m input schedule event lane =
      some ⟨schedule lane event, event, lane,
        specificationWord (setting p m lane) s⟩ := by
  rw [(scheduled_simulation_contract p m input schedule event lane).1]
  simp [scheduledSpecificationAt, h]

theorem scheduled_presence {Time : Type} (p : Parameters) (m : GatewayModes)
    (input : InputTimeline Time) (schedule : SamplingSchedule Time)
    (event : Nat) (lane : Lane) :
    (scheduledOutputAt p m input schedule event lane).isSome =
      (input (schedule lane event) lane).isSome := by
  rw [(scheduled_simulation_contract p m input schedule event lane).1]
  cases h : input (schedule lane event) lane <;>
    simp [scheduledSpecificationAt, h]

theorem scheduled_event_origin {Time : Type} (p : Parameters) (m : GatewayModes)
    (input : InputTimeline Time) (schedule : SamplingSchedule Time)
    (event : Nat) (lane : Lane) (w : Timed Time Word)
    (h : scheduledOutputAt p m input schedule event lane = some w) :
    w.timestamp = schedule lane event ∧ w.eventIndex = event ∧ w.lane = lane := by
  rw [(scheduled_simulation_contract p m input schedule event lane).1] at h
  cases hs : input (schedule lane event) lane with
  | none => simp [scheduledSpecificationAt, hs] at h
  | some s =>
      have hw : (⟨schedule lane event, event, lane,
          specificationWord (setting p m lane) s⟩ : Timed Time Word) = w := by
        simpa [scheduledSpecificationAt, hs] using h
      subst w
      exact ⟨rfl, rfl, rfl⟩

/-- Monotonicity is an input-side property of the resolved sampling schedule. -/
def IncreasingSchedule {Time : Type} [LT Time]
    (schedule : SamplingSchedule Time) : Prop :=
  ∀ lane i j, i < j → schedule lane i < schedule lane j

def InjectiveSchedule {Time : Type} (schedule : SamplingSchedule Time) : Prop :=
  ∀ lane i j, schedule lane i = schedule lane j → i = j

/-- Cross-lane order follows the actual supplied timestamps; a common event
index does not assert simultaneous physical sampling of different lanes. -/
theorem scheduled_time_order {Time : Type} [LT Time] (p : Parameters)
    (m : GatewayModes) (input : InputTimeline Time)
    (schedule : SamplingSchedule Time) (i j : Nat) (l k : Lane)
    (a b : Timed Time Word)
    (ha : scheduledOutputAt p m input schedule i l = some a)
    (hb : scheduledOutputAt p m input schedule j k = some b)
    (ht : schedule l i < schedule k j) : a.timestamp < b.timestamp := by
  rw [(scheduled_event_origin p m input schedule i l a ha).1,
    (scheduled_event_origin p m input schedule j k b hb).1]
  exact ht

theorem scheduled_event_order {Time : Type} [LT Time] (p : Parameters)
    (m : GatewayModes) (input : InputTimeline Time)
    (schedule : SamplingSchedule Time) (increasing : IncreasingSchedule schedule)
    (i j : Nat) (l : Lane) (a b : Timed Time Word)
    (ha : scheduledOutputAt p m input schedule i l = some a)
    (hb : scheduledOutputAt p m input schedule j l = some b)
    (hij : i < j) : a.timestamp < b.timestamp :=
  scheduled_time_order p m input schedule i j l l a b ha hb (increasing l i j hij)

/-- An injective per-lane input schedule rules out duplicate physical event
identity as well as the already preserved abstract event indices. -/
theorem scheduled_no_duplicate_identity {Time : Type} (p : Parameters)
    (m : GatewayModes) (input : InputTimeline Time)
    (schedule : SamplingSchedule Time) (injective : InjectiveSchedule schedule)
    (i j : Nat) (l k : Lane) (a b : Timed Time Word)
    (ha : scheduledOutputAt p m input schedule i l = some a)
    (hb : scheduledOutputAt p m input schedule j k = some b)
    (hid : (a.timestamp, a.lane) = (b.timestamp, b.lane)) : i = j ∧ l = k := by
  have oa := scheduled_event_origin p m input schedule i l a ha
  have ob := scheduled_event_origin p m input schedule j k b hb
  have hp := Prod.mk.inj hid
  have hlk : l = k := by simpa [oa.2.2, ob.2.2] using hp.2
  subst k
  have ht : schedule l i = schedule l j := by simpa [oa.1, ob.1] using hp.1
  exact ⟨injective l i j ht, rfl⟩

def scheduledRun {Time : Type} (p : Parameters) (m : GatewayModes)
    (input : InputTimeline Time) (schedule : SamplingSchedule Time)
    (horizon : Nat) : List (Lane → Option (Timed Time Word)) :=
  (List.range horizon).map (fun event => scheduledOutputAt p m input schedule event)

theorem scheduled_unbounded_contract {Time : Type} (p : Parameters)
    (m : GatewayModes) (input : InputTimeline Time)
    (schedule : SamplingSchedule Time) (horizon : Nat) :
    scheduledRun p m input schedule horizon =
      (List.range horizon).map
        (fun event lane => scheduledSpecificationAt p m input schedule event lane) := by
  unfold scheduledRun
  apply congrArg (List.map · (List.range horizon))
  funext event lane
  exact (scheduled_simulation_contract p m input schedule event lane).1

theorem scheduled_prefix_extension {Time : Type} (p : Parameters)
    (m : GatewayModes) (input : InputTimeline Time)
    (schedule : SamplingSchedule Time) (horizon : Nat) :
    scheduledRun p m input schedule (horizon + 1) =
      scheduledRun p m input schedule horizon ++
        [scheduledOutputAt p m input schedule horizon] := by
  simp [scheduledRun, List.range_succ]

theorem scheduled_productive_witness {Time : Type} (p : Parameters)
    (m : GatewayModes) (schedule : SamplingSchedule Time) (sample : Sample)
    (event : Nat) (lane : Lane) :
    scheduledOutputAt p m (fun _ _ => some sample) schedule event lane =
      some ⟨schedule lane event, event, lane,
        specificationWord (setting p m lane) sample⟩ :=
  scheduled_zero_latency p m (fun _ _ => some sample) schedule event lane sample rfl

/-- Concrete clock-unit schedule with independent phase and period per lane. -/
def integerPeriodSchedule (phase period : Lane → Nat) : SamplingSchedule Nat :=
  fun lane event => phase lane + period lane * event

theorem integer_period_step (phase period : Lane → Nat) (lane : Lane)
    (event : Nat) :
    integerPeriodSchedule phase period lane (event + 1) =
      integerPeriodSchedule phase period lane event + period lane := by
  simp [integerPeriodSchedule, Nat.mul_add, Nat.add_assoc]

theorem positive_integer_period_increasing (phase period : Lane → Nat)
    (positive : ∀ lane, 0 < period lane) :
    IncreasingSchedule (integerPeriodSchedule phase period) := by
  intro lane i j hij
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hij (positive lane)) _

theorem positive_integer_period_injective (phase period : Lane → Nat)
    (positive : ∀ lane, 0 < period lane) :
    InjectiveSchedule (integerPeriodSchedule phase period) := by
  intro lane i j he
  have hm := positive_integer_period_increasing phase period positive
  by_cases hij : i < j
  · have h := hm lane i j hij
    rw [he] at h
    exact False.elim (Nat.lt_irrefl _ h)
  · by_cases hji : j < i
    · have h := hm lane j i hji
      rw [he] at h
      exact False.elim (Nat.lt_irrefl _ h)
    · omega

/-- Every positive integer period and every phase delivers each present input
at its selected timestamp, including period one and arbitrarily long periods. -/
theorem positive_period_delivery (p : Parameters) (m : GatewayModes)
    (input : InputTimeline Nat) (phase period : Lane → Nat)
    (positive : ∀ lane, 0 < period lane) (event : Nat) (lane : Lane) (s : Sample)
    (h : input (phase lane + period lane * event) lane = some s) :
    IncreasingSchedule (integerPeriodSchedule phase period) ∧
    InjectiveSchedule (integerPeriodSchedule phase period) ∧
    scheduledOutputAt p m input (integerPeriodSchedule phase period) event lane =
      some ⟨phase lane + period lane * event, event, lane,
        specificationWord (setting p m lane) s⟩ :=
  ⟨positive_integer_period_increasing phase period positive,
    positive_integer_period_injective phase period positive,
    scheduled_zero_latency p m input (integerPeriodSchedule phase period) event lane s h⟩

/-! ## Repaired source graph under arbitrary resolved sampling schedules -/

def fixedScheduledOutputAt {Time : Type} (p : Parameters) (m : GatewayModes)
    (input : InputTimeline Time) (schedule : SamplingSchedule Time)
    (event : Nat) (lane : Lane) : Option (Timed Time Word) :=
  (fixedOutputAt p m (sampleTimeline input schedule) event lane).map (retime schedule)

def fixedScheduledSpecificationAt {Time : Type} (p : Parameters) (m : GatewayModes)
    (input : InputTimeline Time) (schedule : SamplingSchedule Time)
    (event : Nat) (lane : Lane) : Option (Timed Time Word) :=
  match input (schedule lane event) lane with
  | none => none
  | some s => some ⟨schedule lane event, event, lane,
      fixedSpecificationWord p (setting p m lane) s⟩

theorem fixed_scheduled_simulation_contract {Time : Type} (p : Parameters)
    (m : GatewayModes) (input : InputTimeline Time)
    (schedule : SamplingSchedule Time) (event : Nat) (lane : Lane) :
    fixedScheduledOutputAt p m input schedule event lane =
      fixedScheduledSpecificationAt p m input schedule event lane ∧
    stateAt (sampleTimeline input schedule) event = () := by
  constructor
  · unfold fixedScheduledOutputAt
    rw [(fixed_simulation_contract p m (sampleTimeline input schedule) event lane).1]
    cases h : input (schedule lane event) lane <;>
      simp [fixedSpecificationAt, sampleTimeline, fixedScheduledSpecificationAt, h, retime]
  · exact no_circuit_state _ _

theorem fixed_scheduled_delivery {Time : Type} (p : Parameters) (m : GatewayModes)
    (input : InputTimeline Time) (schedule : SamplingSchedule Time)
    (event : Nat) (lane : Lane) (s : Sample)
    (h : input (schedule lane event) lane = some s) :
    fixedScheduledOutputAt p m input schedule event lane =
      some ⟨schedule lane event, event, lane, fixedSpecificationWord p (setting p m lane) s⟩ := by
  rw [(fixed_scheduled_simulation_contract p m input schedule event lane).1]
  simp [fixedScheduledSpecificationAt, h]

theorem fixed_scheduled_presence {Time : Type} (p : Parameters) (m : GatewayModes)
    (input : InputTimeline Time) (schedule : SamplingSchedule Time)
    (event : Nat) (lane : Lane) :
    (fixedScheduledOutputAt p m input schedule event lane).isSome =
      (input (schedule lane event) lane).isSome := by
  rw [(fixed_scheduled_simulation_contract p m input schedule event lane).1]
  cases h : input (schedule lane event) lane <;> simp [fixedScheduledSpecificationAt, h]

end Casper.Blocks.SnapAdc
