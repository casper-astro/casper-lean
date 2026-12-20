import CasperLean.Blocks.ButterflyDirectFamilyPipeline
import CasperLean.Fixed.SyncDelayEn.Saved

/-!
Clocked storage primitives for the represented fft_stage_n circuit. The queue
interpreter has bounded state; its independent specification reads the enabled
input-event history. RAM uses read-before-write state and an independent last
write timestamp. Counters preserve reset/load priority across arbitrary stalls.
The primitive startup policy is explicit model data, not a claim about an unset
System Generator default.
-/
namespace Casper.Blocks.FftStageNFamily

abbrev clockDelay := @Casper.ButterflyDirectFamily.pipeline
abbrev clockSpec := @Casper.ButterflyDirectFamily.clockSpecification

structure Origin where
  clock : Nat
  secondInput : Bool
  deriving DecidableEq, Repr

structure Token where
  bits : Nat := 0
  origin : Option Origin := none
  deriving DecidableEq, Repr, Inhabited

def zeroToken : Token := {}

def tagInput (second : Bool) (input : Nat → Nat) (t : Nat) : Token :=
  ⟨input t, some ⟨t, second⟩⟩

def truncateToken (width : Nat) (value : Token) : Token :=
  { value with bits := value.bits % 2 ^ width }

theorem truncation_preserves_identity (width : Nat) (value : Token) :
    (truncateToken width value).origin = value.origin := rfl

theorem truncation_word_bound (width : Nat) (value : Token) :
    (truncateToken width value).bits < 2 ^ width := by
  exact Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem clock_contract {α : Type} (latency : Nat) (input : Nat → α)
    (initial : α) (t : Nat) :
    clockDelay latency input initial t = clockSpec latency input initial t :=
  Casper.ButterflyDirectFamily.pipeline_contract latency input initial t

theorem clock_function_contract {α : Type} (latency : Nat) (input : Nat → α)
    (initial : α) : clockDelay latency input initial = clockSpec latency input initial := by
  funext t
  exact clock_contract latency input initial t

/-- Most recent admitted event first; built from input timestamps, not storage. -/
def admissionHistory {α : Type} (input : Nat → α) (enable : Nat → Bool)
    (t : Nat) : List α :=
  (((List.range t).reverse).filter enable).map input

theorem admission_history_zero {α : Type} (input : Nat → α) (enable : Nat → Bool) :
    admissionHistory input enable 0 = [] := rfl

theorem admission_history_step {α : Type} (input : Nat → α)
    (enable : Nat → Bool) (t : Nat) :
    admissionHistory input enable (t + 1) =
      if enable t then input t :: admissionHistory input enable t
      else admissionHistory input enable t := by
  cases h : enable t <;>
    simp [admissionHistory, List.range_succ, List.reverse_append, h]

def queueState {α : Type} (depth : Nat) (initial : α)
    (input : Nat → α) (enable : Nat → Bool) : Nat → List α
  | 0 => List.replicate depth initial
  | t + 1 => if enable t then (input t :: queueState depth initial input enable t).take depth
      else queueState depth initial input enable t

theorem take_cons_take {α : Type} (depth : Nat) (value : α) (values : List α) :
    (value :: values.take depth).take depth = (value :: values).take depth := by
  cases depth with
  | zero => rfl
  | succ depth => simp [List.take_take, Nat.min_eq_left (Nat.le_succ depth)]

/-- Every cell of the finite shift-register state is determined by the most
recent admitted input events, including all initial/fill cells. -/
theorem queue_history_contract {α : Type} (depth : Nat) (initial : α)
    (input : Nat → α) (enable : Nat → Bool) (t : Nat) :
    queueState depth initial input enable t =
      (admissionHistory input enable t ++ List.replicate depth initial).take depth := by
  induction t with
  | zero => simp [queueState, admissionHistory]
  | succ t ih =>
      rw [queueState, admission_history_step]
      cases h : enable t <;> simp [h, ih, take_cons_take]

def enabledDelay {α : Type} (depth : Nat) (initial : α)
    (input : Nat → α) (enable : Nat → Bool) (t : Nat) : α :=
  if depth = 0 then input t
  else (queueState depth initial input enable t).getD (depth - 1) initial

def enabledDelaySpecification {α : Type} (depth : Nat) (initial : α)
    (input : Nat → α) (enable : Nat → Bool) (t : Nat) : α :=
  if depth = 0 then input t
  else ((admissionHistory input enable t ++ List.replicate depth initial).take depth).getD
    (depth - 1) initial

theorem enabled_delay_contract {α : Type} (depth : Nat) (initial : α)
    (input : Nat → α) (enable : Nat → Bool) (t : Nat) :
    enabledDelay depth initial input enable t =
      enabledDelaySpecification depth initial input enable t := by
  simp only [enabledDelay, enabledDelaySpecification, queue_history_contract]

theorem enabled_delay_function_contract {α : Type} (depth : Nat) (initial : α)
    (input : Nat → α) (enable : Nat → Bool) :
    enabledDelay depth initial input enable = enabledDelaySpecification depth initial input enable := by
  funext t
  exact enabled_delay_contract depth initial input enable t

theorem queue_stall {α : Type} (depth : Nat) (initial : α)
    (input : Nat → α) (enable : Nat → Bool) (t : Nat) (h : enable t = false) :
    queueState depth initial input enable (t + 1) =
      queueState depth initial input enable t := by simp [queueState, h]

/-- A source-time log independent of the counter's modular numeric state. -/
def phaseEvents (reset enable : Nat → Bool) : Nat → List Nat
  | 0 => []
  | t + 1 => if reset t then [] else if enable t then t :: phaseEvents reset enable t
      else phaseEvents reset enable t

def counterState (modulus : Nat) (reset enable : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => if reset t then 0 else if enable t then
      (counterState modulus reset enable t + 1) % modulus
      else counterState modulus reset enable t

theorem counter_history_contract (modulus : Nat) (reset enable : Nat → Bool) (t : Nat) :
    counterState modulus reset enable t = (phaseEvents reset enable t).length % modulus := by
  induction t with
  | zero => simp [counterState, phaseEvents]
  | succ t ih =>
      cases hr : reset t <;> cases he : enable t <;>
        simp [counterState, phaseEvents, hr, he, ih, Nat.add_mod]

theorem counter_function_contract (modulus : Nat) (reset enable : Nat → Bool) :
    counterState modulus reset enable = fun t => (phaseEvents reset enable t).length % modulus := by
  funext t
  exact counter_history_contract modulus reset enable t

theorem counter_reset_priority (modulus : Nat) (reset enable : Nat → Bool)
    (t : Nat) (h : reset t = true) :
    counterState modulus reset enable (t + 1) = 0 := by simp [counterState, h]

/-- Saved `.slx` SID 238 `sync_delay_en`: `sync` drives `Counter.load` directly
and `OR(In, AND(OR(In, count != 0), en))` drives `Counter.en`, so `sync = true`
loads `depth` immediately even when `enable = false`. Subsequent enabled cycles
decrement until the next `sync` load. -/
def syncEvents (sync enable : Nat → Bool) : Nat → Option (List Nat)
  | 0 => none
  | t + 1 => if sync t then some [] else if enable t then
      (syncEvents sync enable t).map (fun events => t :: events)
      else syncEvents sync enable t

def syncCounter (depth : Nat) (sync enable : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => if sync t then depth else if enable t then
      syncCounter depth sync enable t - 1 else syncCounter depth sync enable t

def syncCounterSpecification (depth : Nat) (sync enable : Nat → Bool) (t : Nat) : Nat :=
  match syncEvents sync enable t with
  | none => 0
  | some events => depth - events.length

theorem sync_history_contract (depth : Nat) (sync enable : Nat → Bool) (t : Nat) :
    syncCounter depth sync enable t = syncCounterSpecification depth sync enable t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      cases hs : sync t <;> cases he : enable t <;>
        simp only [syncCounter, syncCounterSpecification, syncEvents, hs, he,
          Bool.false_eq_true, ite_false, ite_true, List.length_nil,
          Nat.sub_zero, ih]
      cases ht : syncEvents sync enable t <;>
        simp [syncCounterSpecification, ht, Nat.sub_sub, Nat.add_comm]

theorem sync_function_contract (depth : Nat) (sync enable : Nat → Bool) :
    syncCounter depth sync enable = syncCounterSpecification depth sync enable := by
  funext t
  exact sync_history_contract depth sync enable t

/-- `sync_delay_en` (SID 238) loads `depth` on `sync = true` regardless of `enable`
(including `enable t = false`). -/
theorem sync_load_priority (depth : Nat) (sync enable : Nat → Bool)
    (t : Nat) (h : sync t = true) :
    syncCounter depth sync enable (t + 1) = depth := by simp [syncCounter, h]

theorem disabled_sync_holds (depth : Nat) (sync enable : Nat → Bool)
    (t : Nat) (hs : sync t = false) (h : enable t = false) :
    syncCounter depth sync enable (t + 1) = syncCounter depth sync enable t := by
  simp [syncCounter, hs, h]

/-- Real `.slx` SID 238 `sync_delay_en` output for positive depth (`1 == Counter`):
combinational level output held high across `enable = false` stalls and gated
externally by `logical0 = AND(sync_delay_en/1, mux_en)` in `fft_stage_n_init.m`. -/
def asyncDue (count : Nat → Nat) (_sync _enable : Nat → Bool) (t : Nat) : Bool :=
  decide (count t = 1)

def asyncDueSpec (depth : Nat) (sync enable : Nat → Bool) (t : Nat) : Bool :=
  decide (syncCounterSpecification depth sync enable t = 1)

theorem async_due_history (depth : Nat) (sync enable : Nat → Bool) :
    asyncDue (syncCounter depth sync enable) sync enable = asyncDueSpec depth sync enable := by
  funext t
  simp [asyncDue, asyncDueSpec, sync_history_contract]

theorem stalled_due_holds (depth : Nat) (sync enable : Nat → Bool)
    (t : Nat) (hs : sync t = false) (he : enable t = false) :
    asyncDue (syncCounter depth sync enable) sync enable (t + 1) =
      asyncDue (syncCounter depth sync enable) sync enable t := by
  simp [asyncDue, syncCounter, hs, he]

theorem stalled_external_gate_suppresses (depth : Nat) (sync enable : Nat → Bool)
    (t : Nat) (he : enable t = false) :
    (asyncDue (syncCounter depth sync enable) sync enable t && enable t) = false := by
  simp [he]

def syncDelayStream (sync enable : Nat → Bool) : Casper.Fixed.SyncDelay.Stream :=
  fun t => ⟨sync t, enable t, 0⟩

open Casper.Fixed.SyncDelayEn in
theorem syncCounter_eq_saved_syncDelayEn (depth host : Nat) (sync enable : Nat → Bool)
    (hfit : depth < 2 ^ savedWidth host) (t : Nat) :
    savedRun depth host (syncDelayStream sync enable) t = syncCounter depth sync enable t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [saved_step, ih, syncCounter, residue, Nat.mod_eq_of_lt hfit]
    cases he : enable t <;> simp [syncDelayStream, he]

/- SID 238 exposes the due level before the stage's external enable gate. -/
open Casper.Fixed.SyncDelayEn in
theorem asyncDue_eq_saved_syncDelayEn (depth host : Nat) (sync enable : Nat → Bool)
    (hd : 0 < depth) (hfit : depth < 2 ^ savedWidth host) (t : Nat) :
    savedOutput depth host (syncDelayStream sync enable) t =
      .bit (asyncDue (syncCounter depth sync enable) sync enable t) := by
  rw [savedOutput, saved_clock_pins, syncCounter_eq_saved_syncDelayEn _ _ _ _ hfit]
  simp [asyncDue, Nat.ne_of_gt hd, eq_comm]

def memoryState {α : Type} (initial : α) (address : Nat → Nat)
    (writeEnable : Nat → Bool) (input : Nat → α) : Nat → Nat → α
  | 0, _ => initial
  | t + 1, cell => if writeEnable t && decide (address t = cell) then input t
      else memoryState initial address writeEnable input t cell

/-- Last writer timestamp, independent of memory values and read outputs. -/
def lastWriter (address : Nat → Nat) (writeEnable : Nat → Bool)
    (cell : Nat) : Nat → Option Nat
  | 0 => none
  | t + 1 => if writeEnable t && decide (address t = cell) then some t
      else lastWriter address writeEnable cell t

def memorySpecification {α : Type} (initial : α) (address : Nat → Nat)
    (writeEnable : Nat → Bool) (input : Nat → α) (t cell : Nat) : α :=
  match lastWriter address writeEnable cell t with
  | none => initial
  | some writer => input writer

theorem memory_history_contract {α : Type} (initial : α) (address : Nat → Nat)
    (writeEnable : Nat → Bool) (input : Nat → α) (t cell : Nat) :
    memoryState initial address writeEnable input t cell =
      memorySpecification initial address writeEnable input t cell := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simp only [memoryState, memorySpecification, lastWriter]
      split
      · rfl
      · exact ih

theorem last_writer_is_prior (address : Nat → Nat) (writeEnable : Nat → Bool)
    (cell t writer : Nat) (h : lastWriter address writeEnable cell t = some writer) :
    writer < t := by
  induction t with
  | zero => simp [lastWriter] at h
  | succ t ih =>
      simp only [lastWriter] at h
      split at h
      · cases h; omega
      · have := ih h; omega

theorem memory_write_step {α : Type} (initial : α) (address : Nat → Nat)
    (writeEnable : Nat → Bool) (input : Nat → α) (t : Nat)
    (h : writeEnable t = true) :
    memoryState initial address writeEnable input (t + 1) (address t) = input t := by
  simp [memoryState, h]

def ram (depth fan latency width : Nat) (input : Nat → Token)
    (enable : Nat → Bool) : Nat → Token :=
  let address := clockDelay fan (counterState depth (fun _ => false) enable) 0
  let we := clockDelay fan enable false
  let data := clockDelay fan (fun t => truncateToken width (input t)) zeroToken
  clockDelay latency (fun t => memoryState zeroToken address we data t (address t)) zeroToken

def ramSpecification (depth fan latency width : Nat) (input : Nat → Token)
    (enable : Nat → Bool) : Nat → Token :=
  let address := clockSpec fan
    (fun t => (phaseEvents (fun _ => false) enable t).length % depth) 0
  let we := clockSpec fan enable false
  let data := clockSpec fan (fun t => truncateToken width (input t)) zeroToken
  clockSpec latency (fun t => memorySpecification zeroToken address we data t (address t)) zeroToken

theorem ram_history_contract (depth fan latency width : Nat) (input : Nat → Token)
    (enable : Nat → Bool) :
    ram depth fan latency width input enable =
      ramSpecification depth fan latency width input enable := by
  funext t
  simp only [ram, ramSpecification, clock_contract, counter_history_contract,
    clock_function_contract, counter_function_contract, memory_history_contract]

/-- Two arbitrary equal payloads remain distinguishable by their event clocks. -/
theorem equal_bits_distinct_origins (bits first second : Nat) (h : first ≠ second) :
    tagInput false (fun _ => bits) first ≠ tagInput false (fun _ => bits) second := by
  intro he
  have ho := congrArg (fun token => token.origin) he
  simp [tagInput] at ho
  exact h ho

theorem registered_delivery (latency event : Nat) (input : Nat → Token) :
    clockDelay latency input zeroToken (event + latency) = input event :=
  Casper.ButterflyDirectFamily.pipeline_delivery latency input zeroToken event

theorem register_no_duplication (latency first second : Nat)
    (h : first + latency = second + latency) : first = second := by omega

theorem register_event_order (latency first second : Nat) :
    first + latency < second + latency ↔ first < second := by omega

/-- Appending older initialization cells cannot alter an already present event. -/
theorem service_append_lookup {α : Type} (values suffix : List α)
    (index : Nat) (value initial : α) (h : values[index]? = some value) :
    (values ++ suffix).getD index initial = value := by
  induction values generalizing index with
  | nil => simp at h
  | cons first rest ih =>
      cases index with
      | zero =>
          change some first = some value at h
          cases h
          rfl
      | succ index => exact ih index h

theorem service_take_lookup {α : Type} (values : List α) (count index : Nat)
    (initial : α) (h : index < count) :
    (values.take count).getD index initial = values.getD index initial := by
  induction values generalizing count index with
  | nil => simp
  | cons first rest ih =>
      cases count with
      | zero => omega
      | succ count =>
          cases index with
          | zero => rfl
          | succ index => exact ih count index (by omega)

theorem admission_history_map {α : Type} (input : Nat → α)
    (enable : Nat → Bool) (t : Nat) :
    admissionHistory input enable t = (admissionHistory id enable t).map input := by
  simp [admissionHistory]

/-- Input-side service selects the depth-th most recent enabled clock. It
mentions only the enable history, and never queue execution or output data. -/
def QueueService (enable : Nat → Bool) (depth event time : Nat) : Prop :=
  0 < depth ∧ (admissionHistory id enable time)[depth - 1]? = some event

theorem queue_service_delivery {α : Type} (depth : Nat) (initial : α)
    (input : Nat → α) (enable : Nat → Bool) (event time : Nat)
    (h : QueueService enable depth event time) :
    enabledDelay depth initial input enable time = input event := by
  rcases h with ⟨hd, hh⟩
  have hn : depth ≠ 0 := by omega
  rw [enabled_delay_contract]
  simp only [enabledDelaySpecification, hn, if_false]
  rw [service_take_lookup _ depth (depth - 1) initial (by omega)]
  have hm : (admissionHistory input enable time)[depth - 1]? = some (input event) := by
    rw [admission_history_map]
    simp [List.getElem?_map, hh]
  exact service_append_lookup _ _ _ _ _ hm

theorem queue_eventual_delivery {α : Type} (depth : Nat) (initial : α)
    (input : Nat → α) (enable : Nat → Bool) (event : Nat)
    (h : ∃ time, QueueService enable depth event time) :
    ∃ time, enabledDelay depth initial input enable time = input event := by
  obtain ⟨time, ht⟩ := h
  exact ⟨time, queue_service_delivery depth initial input enable event time ht⟩

theorem admission_timestamp_member (enable : Nat → Bool) (event time : Nat) :
    event ∈ admissionHistory id enable time ↔ event < time ∧ enable event = true := by
  simp [admissionHistory]

/-- Distinct admissions retain distinct timestamps even when payloads agree. -/
theorem admission_timestamps_unique (enable : Nat → Bool) (time : Nat) :
    (admissionHistory id enable time).Nodup := by
  induction time with
  | zero => simp [admissionHistory]
  | succ time ih =>
      rw [admission_history_step]
      split
      · change List.Pairwise (fun a b => a ≠ b) (time :: admissionHistory id enable time)
        simp only [List.pairwise_cons]
        refine ⟨?_, ih⟩
        intro event he
        have ht := ((admission_timestamp_member enable event time).mp he).1
        omega
      · exact ih

theorem admission_timestamps_ordered (enable : Nat → Bool) (time : Nat) :
    (admissionHistory id enable time).Pairwise (fun newer older => older < newer) := by
  induction time with
  | zero => simp [admissionHistory]
  | succ time ih =>
      rw [admission_history_step]
      split
      · simp only [List.pairwise_cons]
        exact ⟨fun event he => ((admission_timestamp_member enable event time).mp he).1, ih⟩
      · exact ih

theorem queue_service_unique_event (enable : Nat → Bool) (depth first second time : Nat)
    (hf : QueueService enable depth first time) (hs : QueueService enable depth second time) :
    first = second := by
  have h := hf.2
  rw [hs.2] at h
  cases h
  rfl

/-- Tagged delivery identifies the admitted input, independently of payload bits. -/
theorem queue_tagged_service_delivery (depth : Nat) (input : Nat → Nat)
    (second : Bool) (enable : Nat → Bool) (event time : Nat)
    (h : QueueService enable depth event time) :
    (enabledDelay depth zeroToken (tagInput second input) enable time).origin =
      some ⟨event, second⟩ := by
  rw [queue_service_delivery depth zeroToken (tagInput second input) enable event time h]
  rfl

theorem always_enabled_admission_lookup (time index : Nat) (h : index < time) :
    (admissionHistory id (fun _ => true) time)[index]? = some (time - 1 - index) := by
  induction time generalizing index with
  | zero => omega
  | succ time ih =>
      rw [admission_history_step]
      simp only [if_true]
      cases index with
      | zero => simp
      | succ index =>
          change (admissionHistory id (fun _ => true) time)[index]? =
            some (time + 1 - 1 - (index + 1))
          have hi := ih index (by omega)
          have he : time - 1 - index = time + 1 - 1 - (index + 1) := by omega
          simpa only [he] using hi

/-- Every positive-depth queue is productive for all time under continuous
input service; this witness is quantified over the unbounded depth and event. -/
theorem queue_always_enabled_delivery {α : Type} (depth event : Nat) (hd : 0 < depth)
    (initial : α) (input : Nat → α) :
    enabledDelay depth initial input (fun _ => true) (event + depth) = input event := by
  apply queue_service_delivery depth initial input (fun _ => true) event (event + depth)
  refine ⟨hd, ?_⟩
  have h := always_enabled_admission_lookup (event + depth) (depth - 1) (by omega)
  have he : event + depth - 1 - (depth - 1) = event := by omega
  simpa only [he] using h

theorem queue_always_enabled_event_order (depth first second : Nat) :
    first + depth < second + depth ↔ first < second := by omega

theorem queue_always_enabled_no_duplication (depth first second : Nat)
    (h : first + depth = second + depth) : first = second := by omega

theorem last_writer_was_admitted (address : Nat → Nat) (writeEnable : Nat → Bool)
    (cell time writer : Nat) (h : lastWriter address writeEnable cell time = some writer) :
    writer < time ∧ writeEnable writer = true ∧ address writer = cell := by
  induction time with
  | zero => simp [lastWriter] at h
  | succ time ih =>
      cases hc : writeEnable time && decide (address time = cell)
      · have hp := ih (by simpa [lastWriter, hc] using h)
        exact ⟨by omega, hp.2⟩
      · have he : some time = some writer := by simpa [lastWriter, hc] using h
        cases he
        have hh := Bool.and_eq_true_iff.mp hc
        exact ⟨by omega, hh.1, by simpa using hh.2⟩

/-- A service condition computed solely from source enable timestamps and
the RAM's address sequence. It requires return to an admitted writer's cell
before that cell is overwritten; it does not assume any stored payload. -/
def RamService (depth fan : Nat) (enable : Nat → Bool) (event read : Nat) : Prop :=
  let address := clockSpec fan
    (fun t => (phaseEvents (fun _ => false) enable t).length % depth) 0
  let we := clockSpec fan enable false
  lastWriter address we (address read) read = some (event + fan)

theorem service_clock_spec_delivery {α : Type} (latency : Nat) (input : Nat → α)
    (initial : α) (event : Nat) : clockSpec latency input initial (event + latency) =
      input event := by
  simp [clockSpec, Casper.ButterflyDirectFamily.clockSpecification]

theorem ram_service_delivery (depth fan latency width : Nat) (input : Nat → Token)
    (enable : Nat → Bool) (event read : Nat)
    (h : RamService depth fan enable event read) :
    ram depth fan latency width input enable (read + latency) =
      truncateToken width (input event) := by
  rw [ram_history_contract]
  simp only [ramSpecification]
  rw [service_clock_spec_delivery]
  unfold RamService at h
  rw [memorySpecification, h]
  exact service_clock_spec_delivery fan _ zeroToken event

theorem ram_eventual_delivery (depth fan latency width : Nat) (input : Nat → Token)
    (enable : Nat → Bool) (event : Nat)
    (h : ∃ read, RamService depth fan enable event read) :
    ∃ time, ram depth fan latency width input enable time = truncateToken width (input event) := by
  obtain ⟨read, hr⟩ := h
  exact ⟨read + latency, ram_service_delivery depth fan latency width input enable event read hr⟩

theorem ram_service_preserves_origin (depth fan latency width : Nat) (input : Nat → Token)
    (enable : Nat → Bool) (event read : Nat)
    (h : RamService depth fan enable event read) :
    (ram depth fan latency width input enable (read + latency)).origin = (input event).origin := by
  rw [ram_service_delivery depth fan latency width input enable event read h]
  rfl

theorem ram_service_unique_event (depth fan : Nat) (enable : Nat → Bool)
    (first second read : Nat) (hf : RamService depth fan enable first read)
    (hs : RamService depth fan enable second read) : first = second := by
  unfold RamService at hf hs
  dsimp only at hf hs
  rw [hf] at hs
  have h : first + fan = second + fan := Option.some.inj hs
  omega

/-- A write is the last writer of its cell until another write reaches that cell. -/
theorem last_writer_latest (address : Nat → Nat) (writeEnable : Nat → Bool)
    (cell writer : Nat) (hw : writeEnable writer = true) (ha : address writer = cell)
    (time : Nat) : writer < time → (∀ s, writer < s → s < time → address s ≠ cell) →
      lastWriter address writeEnable cell time = some writer := by
  induction time with
  | zero => intro h; exact absurd h (Nat.not_lt_zero _)
  | succ time ih =>
      intro hlt hgap
      by_cases he : time = writer
      · simp [lastWriter, he, hw, ha]
      · have hs : address time ≠ cell := hgap time (by omega) (by omega)
        have hp := ih (by omega) (fun s h1 h2 => hgap s h1 (by omega))
        simp [lastWriter, hs, hp]

theorem always_enabled_phase_length (t : Nat) :
    (phaseEvents (fun _ => false) (fun _ => true) t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [phaseEvents, ih]

theorem mod_shift_ne (depth event j : Nat) (h0 : 0 < j) (hj : j < depth) :
    (event + j) % depth ≠ event % depth := by
  have hr : event % depth < depth := Nat.mod_lt _ (by omega)
  have key : ∀ r, r < depth → (r + j) % depth ≠ r := by
    intro r hrd
    by_cases hs : r + j < depth
    · rw [Nat.mod_eq_of_lt hs]
      omega
    · have h1 : r + j ≥ depth := by omega
      have h2 : r + j - depth < depth := by omega
      rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt h2]
      omega
  rw [Nat.add_mod, Nat.mod_eq_of_lt hj]
  exact key _ hr

/-- Under continuous enable the RAM service hypothesis is satisfiable for every
positive depth, fanout latency and event: the address returns to the event's
cell exactly `depth` cycles later, and no intervening write reaches that cell. -/
theorem ram_always_enabled_service (depth fan event : Nat) (hd : 0 < depth) :
    RamService depth fan (fun _ => true) event (event + fan + depth) := by
  have hA : ∀ t, fan ≤ t →
      clockSpec fan (fun t => (phaseEvents (fun _ => false) (fun _ => true) t).length % depth)
        0 t = (t - fan) % depth := by
    intro t ht
    simp [clockSpec, Casper.ButterflyDirectFamily.clockSpecification, ht,
      always_enabled_phase_length]
  have hW : ∀ t, fan ≤ t → clockSpec fan (fun _ => true) false t = true := by
    intro t ht
    simp [clockSpec, Casper.ButterflyDirectFamily.clockSpecification, ht]
  show lastWriter
      (clockSpec fan (fun t => (phaseEvents (fun _ => false) (fun _ => true) t).length % depth) 0)
      (clockSpec fan (fun _ => true) false)
      (clockSpec fan (fun t => (phaseEvents (fun _ => false) (fun _ => true) t).length % depth) 0
        (event + fan + depth))
      (event + fan + depth) = some (event + fan)
  refine last_writer_latest _ _ _ (event + fan) ?hw ?ha _ ?lt ?gap
  case hw => exact hW (event + fan) (by omega)
  case ha =>
    rw [hA (event + fan) (by omega), hA (event + fan + depth) (by omega)]
    have e1 : event + fan - fan = event := by omega
    have e2 : event + fan + depth - fan = event + depth := by omega
    rw [e1, e2, Nat.add_mod_right]
  case lt => omega
  case gap =>
    intro s h1 h2
    rw [hA s (by omega), hA (event + fan + depth) (by omega)]
    have e1 : s - fan = event + (s - fan - event) := by omega
    have e2 : event + fan + depth - fan = event + depth := by omega
    rw [e2, Nat.add_mod_right, e1]
    exact mod_shift_ne depth event (s - fan - event) (by omega) (by omega)

/-- Every positive-depth RAM delivers every event under continuous enable,
quantified over unbounded depth, fanout, read latency, width and event. -/
theorem ram_always_enabled_delivery (depth fan latency width : Nat) (input : Nat → Token)
    (event : Nat) (hd : 0 < depth) :
    ram depth fan latency width input (fun _ => true) (event + fan + depth + latency) =
      truncateToken width (input event) :=
  ram_service_delivery depth fan latency width input (fun _ => true) event
    (event + fan + depth) (ram_always_enabled_service depth fan event hd)

end Casper.Blocks.FftStageNFamily
