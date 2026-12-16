import CasperLean.Blocks.VaccAsyncProofs

namespace Casper.VaccAsync

def outputOrigin (c : Config) (input : Nat → Input) (t : Nat) : Option Nat :=
  (historyAt (ledgerRun c input t).history 3).time

def outputAddress (c : Config) (input : Nat → Input) (t : Nat) : Nat :=
  (historyAt (ledgerRun c input t).history 2).address

def outputEvents (c : Config) (input : Nat → Input) (t : Nat) : EventHistory :=
  (historyAt (ledgerRun c input t).history 2).events

def clockAt (t lag : Nat) : Option Nat :=
  if lag < t then some (t - (lag + 1)) else none

theorem ledger_history_length (c : Config) (input : Nat → Input) (t : Nat) :
    (ledgerRun c input t).history.length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ledgerRun, ledgerStep, ih]

theorem ledger_history_time (c : Config) (input : Nat → Input) (t lag : Nat) :
    (historyAt (ledgerRun c input t).history lag).time = clockAt t lag := by
  induction t generalizing lag with
  | zero => simp [ledgerRun, ledgerInit, historyAt, emptySnapshot, clockAt]
  | succ t ih =>
    cases lag with
    | zero => simp [ledgerRun, ledgerStep, historyAt, ledgerSnapshot, clockAt]
    | succ lag =>
      change (historyAt (ledgerRun c input t).history lag).time = clockAt (t + 1) (lag + 1)
      rw [ih]
      have he : t + 1 - (lag + 1 + 1) = t - (lag + 1) := by omega
      simp only [clockAt, Nat.add_lt_add_iff_right, he]

theorem active_origin_clock (c : Config) (input : Nat → Input) (t : Nat)
    (hv : (inputAt input (historyAt (ledgerRun c input t).history 4).time).valid = true) :
    ∃ e, (historyAt (ledgerRun c input t).history 4).time = some e ∧
      e + 5 = t ∧ (input e).valid = true := by
  by_cases ht : 5 ≤ t
  · have hlt : 4 < t := by omega
    have htime : (historyAt (ledgerRun c input t).history 4).time = some (t - 5) := by
      rw [ledger_history_time]
      simp [clockAt, hlt]
    refine ⟨t - 5, htime, by omega, ?_⟩
    simpa [htime, inputAt] using hv
  · have hlt : ¬ 4 < t := by omega
    simp [ledger_history_time, clockAt, hlt, inputAt, zeroInput] at hv

theorem output_origin_exact (c : Config) (input : Nat → Input) (t : Nat) :
    outputOrigin c input (t + 4) = some t := by
  have h := snapshot_latency c input t 3
  change historyAt (ledgerRun c input (t + 4)).history 3 = _ at h
  simp [outputOrigin, h, ledgerSnapshot]

theorem output_address_exact (c : Config) (input : Nat → Input) (t : Nat) :
    outputAddress c input (t + 4) =
      (controlSpec c (fun k => (input k).control) (t + 1)).counter := by
  have h := snapshot_latency c input (t + 1) 2
  change historyAt (ledgerRun c input (t + 4)).history 2 = _ at h
  simp [outputAddress, h, ledgerSnapshot]

theorem output_origin_injective (c : Config) (input : Nat → Input) (s t : Nat)
    (h : outputOrigin c input (s + 4) = outputOrigin c input (t + 4)) : s = t := by
  simpa [output_origin_exact] using h

theorem output_origin_order (c : Config) (input : Nat → Input) (s t : Nat)
    (h : s < t) :
    s + 4 < t + 4 ∧ outputOrigin c input (s + 4) = some s ∧
      outputOrigin c input (t + 4) = some t := by
  exact ⟨by omega, output_origin_exact c input s, output_origin_exact c input t⟩

/-- An ancestry is newest first. This strict order records contributing input
identities and implies absence of duplicated contributions independently of
payload equality or modular cancellation. -/
def Descending : EventHistory → Prop
  | [] => True
  | e :: es => (∀ a, a ∈ es → a < e) ∧ Descending es

structure EventsSafe (input : Nat → Input) (bound : Nat) (es : EventHistory) : Prop where
  ordered : Descending es
  valid : ∀ e, e ∈ es → (input e).valid = true
  age : ∀ e, e ∈ es → e + 6 ≤ bound

theorem empty_events_safe (input : Nat → Input) (bound : Nat) :
    EventsSafe input bound [] := by
  constructor
  · trivial
  · intro e h
    contradiction
  · intro e h
    contradiction

theorem events_safe_mono (input : Nat → Input) (s t : Nat) (es : EventHistory)
    (h : EventsSafe input s es) (hst : s ≤ t) : EventsSafe input t es := by
  refine ⟨h.ordered, h.valid, ?_⟩
  intro e he
  have ha := h.age e he
  omega

theorem events_safe_cons (input : Nat → Input) (s t e : Nat) (es : EventHistory)
    (h : EventsSafe input s es) (hst : s ≤ t)
    (hv : (input e).valid = true) (ha : e + 6 ≤ t)
    (newer : ∀ a, a ∈ es → a < e) : EventsSafe input t (e :: es) := by
  refine ⟨⟨newer, h.ordered⟩, ?_, ?_⟩
  · intro a hm
    rcases List.mem_cons.mp hm with he | hm
    · simpa [he] using hv
    · exact h.valid a hm
  · intro a hm
    rcases List.mem_cons.mp hm with he | hm
    · simpa [he] using ha
    · have hp := h.age a hm
      omega

theorem descending_distinct (es : EventHistory) (h : Descending es) : es.Nodup := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro he
    have hh := h.1 e he
    omega

def LedgerSafe (input : Nat → Input) (t : Nat) (l : Ledger) : Prop :=
  (∀ a, EventsSafe input t (lookupEvents l.writes a)) ∧
    ∀ lag, EventsSafe input (t - (lag + 1)) (historyAt l.history lag).events

theorem pending_events_safe (c : Config) (input : Nat → Input) (t : Nat)
    (safe : LedgerSafe input t (ledgerRun c input t))
    (hv : (inputAt input (historyAt (ledgerRun c input t).history 4).time).valid = true) :
    EventsSafe input (t + 1) (pendingEvents (ledgerRun c input t).history) := by
  obtain ⟨e, he, het, hvalid⟩ := active_origin_clock c input t hv
  have hold := safe.2 3
  unfold pendingEvents
  rw [he]
  unfold prependOrigin
  cases hc : (historyAt (ledgerRun c input t).history 3).clear
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply events_safe_cons input (t - 4) (t + 1) e _ hold
    · omega
    · exact hvalid
    · omega
    · intro a ha
      have hb := hold.age a ha
      omega
  · simp only [↓reduceIte]
    apply events_safe_cons input 0 (t + 1) e [] (empty_events_safe input 0)
    · omega
    · exact hvalid
    · omega
    · intro a ha
      contradiction

theorem ledger_safe_all_histories (c : Config) (input : Nat → Input) (t : Nat) :
    LedgerSafe input t (ledgerRun c input t) := by
  induction t with
  | zero =>
    constructor
    · intro a
      exact empty_events_safe input 0
    · intro lag
      simpa [ledgerRun, ledgerInit, historyAt, emptySnapshot] using empty_events_safe input 0
  | succ t ih =>
    constructor
    · intro a
      change EventsSafe input (t + 1)
        (lookupEvents (ledgerWrites input (ledgerRun c input t)) a)
      cases hv : (inputAt input (historyAt (ledgerRun c input t).history 4).time).valid
      · simp only [ledgerWrites, hv, Bool.false_eq_true, ↓reduceIte]
        exact events_safe_mono input t (t + 1) _ (ih.1 a) (by omega)
      · simp only [ledgerWrites, hv, ↓reduceIte, lookupEvents]
        split
        · exact pending_events_safe c input t ih hv
        · exact events_safe_mono input t (t + 1) _ (ih.1 a) (by omega)
    · intro lag
      cases lag with
      | zero =>
        simpa only [ledgerRun, ledgerStep, historyAt, List.getD_cons_zero,
          ledgerSnapshot, Nat.zero_add, Nat.add_sub_cancel_right] using
          ih.1 (controlSpec c (fun k => (input k).control) t).counter
      | succ lag =>
        change EventsSafe input (t + 1 - (lag + 1 + 1))
          (historyAt (ledgerRun c input t).history lag).events
        have he : t + 1 - (lag + 1 + 1) = t - (lag + 1) := by omega
        rw [he]
        exact ih.2 lag

theorem every_contribution_valid (c : Config) (input : Nat → Input) (t e : Nat)
    (h : e ∈ outputEvents c input t) : (input e).valid = true :=
  ((ledger_safe_all_histories c input t).2 2).valid e h

theorem no_duplicate_contributions (c : Config) (input : Nat → Input) (t : Nat) :
    (outputEvents c input t).Nodup :=
  descending_distinct _ ((ledger_safe_all_histories c input t).2 2).ordered

theorem contributions_in_source_order (c : Config) (input : Nat → Input) (t : Nat) :
    Descending (outputEvents c input t) :=
  ((ledger_safe_all_histories c input t).2 2).ordered

theorem contribution_causality (c : Config) (input : Nat → Input) (t e : Nat)
    (h : e ∈ outputEvents c input t) : e + 9 ≤ t := by
  have hb := ((ledger_safe_all_histories c input t).2 2).age e h
  omega

theorem memory_contributions_distinct (c : Config) (input : Nat → Input) (t a : Nat) :
    (lookupEvents (ledgerRun c input t).writes a).Nodup :=
  descending_distinct _ ((ledger_safe_all_histories c input t).1 a).ordered

theorem memory_step_contract (c : Config) (input : Nat → Input) (t a : Nat) :
    memorySpecification c input (t + 1) a =
      if (inputAt input (historyAt (ledgerRun c input t).history 4).time).valid then
        if (historyAt (ledgerRun c input t).history 3).address = a then
          eventsWord c input (pendingEvents (ledgerRun c input t).history)
        else memorySpecification c input t a
      else memorySpecification c input t a := by
  change eventsWord c input (lookupEvents (ledgerWrites input (ledgerRun c input t)) a) = _
  cases hv : (inputAt input (historyAt (ledgerRun c input t).history 4).time).valid <;>
    simp [ledgerWrites, hv, memorySpecification, lookupEvents]
  split <;> rfl

/-- Event t writes at the transition from t+5 to t+6. Its feedback was sampled
four clocks earlier. This exposes pipeline hazards instead of assuming an
instantaneous ideal accumulator or silently forwarding a colliding write. -/
theorem exact_write_latency (c : Config) (input : Nat → Input) (t a : Nat) :
    memorySpecification c input (t + 6) a =
      if (input t).valid then
        if (controlSpec c (fun k => (input k).control) (t + 1)).counter = a then
          addWord c (input t).sample
            (if (controlSpec c (fun k => (input k).control) (t + 1)).flush then 0
             else memorySpecification c input (t + 1)
               (controlSpec c (fun k => (input k).control) (t + 1)).counter)
        else memorySpecification c input (t + 5) a
      else memorySpecification c input (t + 5) a := by
  have h4 := snapshot_latency c input t 4
  have h3 := snapshot_latency c input (t + 1) 3
  change historyAt (ledgerRun c input (t + 5)).history 4 = _ at h4
  change historyAt (ledgerRun c input (t + 5)).history 3 = _ at h3
  rw [show t + 6 = (t + 5) + 1 by omega, memory_step_contract]
  simp only [pendingEvents, h4, h3, ledgerSnapshot, inputAt, prependOrigin]
  cases hv : (input t).valid <;> simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · rw [addWord_bits]
    cases hc : (controlSpec c (fun k => (input k).control) (t + 1)).flush <;>
      simp [eventsWord, wordOfEvent, memorySpecification]
  · rfl

def writeOrigin (c : Config) (input : Nat → Input) (t : Nat) : Option Nat :=
  if (inputAt input (historyAt (ledgerRun c input t).history 4).time).valid then
    (historyAt (ledgerRun c input t).history 4).time else none

theorem write_origin_exact (c : Config) (input : Nat → Input) (e : Nat) :
    writeOrigin c input (e + 5) = if (input e).valid then some e else none := by
  have h := snapshot_latency c input e 4
  change historyAt (ledgerRun c input (e + 5)).history 4 = _ at h
  simp [writeOrigin, h, ledgerSnapshot, inputAt]

theorem every_valid_event_schedules_write (c : Config) (input : Nat → Input)
    (e : Nat) (h : (input e).valid = true) : writeOrigin c input (e + 5) = some e := by
  simp [write_origin_exact, h]

theorem scheduled_write_identity_unique (c : Config) (input : Nat → Input)
    (s t : Nat) (hs : (input s).valid = true) (ht : (input t).valid = true)
    (he : writeOrigin c input (s + 5) = writeOrigin c input (t + 5)) : s = t := by
  simpa [write_origin_exact, hs, ht] using he

theorem exact_write_events (c : Config) (input : Nat → Input) (e : Nat)
    (hv : (input e).valid = true) :
    lookupEvents (ledgerRun c input (e + 6)).writes
        (controlSpec c (fun k => (input k).control) (e + 1)).counter =
      e :: (if (controlSpec c (fun k => (input k).control) (e + 1)).flush then []
        else lookupEvents (ledgerRun c input (e + 1)).writes
          (controlSpec c (fun k => (input k).control) (e + 1)).counter) := by
  have h4 := snapshot_latency c input e 4
  have h3 := snapshot_latency c input (e + 1) 3
  change historyAt (ledgerRun c input (e + 5)).history 4 = _ at h4
  change historyAt (ledgerRun c input (e + 5)).history 3 = _ at h3
  change lookupEvents (ledgerWrites input (ledgerRun c input (e + 5))) _ = _
  simp [ledgerWrites, pendingEvents, h4, h3, ledgerSnapshot, inputAt, hv,
    prependOrigin, lookupEvents]

/-- Every accepted event occurs exactly once in the value it commits. Later
transactions may overwrite it; that separate source behavior is not denied. -/
theorem no_loss_at_commit (c : Config) (input : Nat → Input) (e : Nat)
    (hv : (input e).valid = true) :
    ∃ prior, lookupEvents (ledgerRun c input (e + 6)).writes
        (controlSpec c (fun k => (input k).control) (e + 1)).counter = e :: prior ∧
      e ∉ prior := by
  let prior := if (controlSpec c (fun k => (input k).control) (e + 1)).flush then []
    else lookupEvents (ledgerRun c input (e + 1)).writes
      (controlSpec c (fun k => (input k).control) (e + 1)).counter
  have he : lookupEvents (ledgerRun c input (e + 6)).writes
      (controlSpec c (fun k => (input k).control) (e + 1)).counter = e :: prior :=
    exact_write_events c input e hv
  have hd := memory_contributions_distinct c input (e + 6)
    (controlSpec c (fun k => (input k).control) (e + 1)).counter
  rw [he] at hd
  exact ⟨prior, he, (List.nodup_cons.mp hd).1⟩

theorem control_spec_address_in_range (c : Config) (input : Nat → Input) (t : Nat) :
    (controlSpec c (fun k => (input k).control) t).counter < depth c := by
  rw [← control_refinement]
  exact counter_in_depth c (fun k => (input k).control) t

theorem history_address_in_range (c : Config) (input : Nat → Input) (t lag : Nat) :
    (historyAt (ledgerRun c input t).history lag).address < depth c := by
  induction t generalizing lag with
  | zero =>
    simpa [ledgerRun, ledgerInit, historyAt, emptySnapshot] using depth_positive c
  | succ t ih =>
    cases lag with
    | zero => exact control_spec_address_in_range c input t
    | succ lag => exact ih lag

theorem output_address_in_range (c : Config) (input : Nat → Input) (t : Nat) :
    outputAddress c input t < depth c := history_address_in_range c input t 2

theorem physical_addresses_in_range (c : Config) (input : Nat → Input) (t : Nat) :
    (run c input t).control.logic.counter < depth c ∧
      (run c input t).addressDelay.a < depth c ∧
      (run c input t).addressDelay.b < depth c ∧
      (run c input t).addressDelay.c < depth c ∧
      (run c input t).addressDelay.d < depth c := by
  rw [arbitrary_history_refinement]
  exact ⟨control_spec_address_in_range c input t,
    history_address_in_range c input t 0, history_address_in_range c input t 1,
    history_address_in_range c input t 2, history_address_in_range c input t 3⟩

theorem memory_outside_depth_zero (c : Config) (input : Nat → Input) (t a : Nat)
    (ha : depth c ≤ a) : (run c input t).memory a = 0 := by
  rw [complete_memory_contract]
  induction t with
  | zero => rfl
  | succ t ih =>
    have hb := history_address_in_range c input t 3
    have hn : (historyAt (ledgerRun c input t).history 3).address ≠ a := by omega
    rw [memory_step_contract]
    simp [hn, ih]

theorem ledger_writes_startup (c : Config) (input : Nat → Input) (t : Nat)
    (ht : t ≤ 5) : (ledgerRun c input t).writes = [] := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hp : t ≤ 5 := by omega
    have hn : ¬ 4 < t := by omega
    change ledgerWrites input (ledgerRun c input t) = []
    simp [ledgerWrites, ledger_history_time, clockAt, hn, inputAt, zeroInput, ih hp]

theorem invalid_event_no_write (c : Config) (input : Nat → Input) (e : Nat)
    (hv : (input e).valid = false) :
    (ledgerRun c input (e + 6)).writes = (ledgerRun c input (e + 5)).writes := by
  have h := snapshot_latency c input e 4
  change historyAt (ledgerRun c input (e + 5)).history 4 = _ at h
  change ledgerWrites input (ledgerRun c input (e + 5)) = _
  simp [ledgerWrites, h, ledgerSnapshot, inputAt, hv]

theorem physical_control_refinement (c : Config) (input : Nat → Input) (t : Nat) :
    (run c input t).control = controlPipelineRun c (fun k => (input k).control) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [run, step, controlPipelineRun, ih]

theorem public_control_refinement (c : Config) (input : Nat → Input) (t : Nat) :
    (execute c input t).valid = (controlOutput c (fun k => (input k).control) t).valid ∧
      (execute c input t).sync = (controlOutput c (fun k => (input k).control) t).sync := by
  change (run c input t).control.validStage2 = _ ∧ (run c input t).control.syncStage3 = _
  rw [physical_control_refinement]
  constructor <;> rfl

theorem restart_only_address_zero (c : Config) (input : Nat → Input)
    (h : ∀ t, (input t).valid = true → (input t).newAcc = true) (t : Nat) :
    (controlSpec c (fun k => (input k).control) t).counter = 0 := by
  rw [← control_refinement]
  induction t with
  | zero => rfl
  | succ t ih =>
    cases hv : (input t).valid with
    | false =>
      simp [controlRun, controlStep, counterNext, start, Input.control, hv]
      exact ih
    | true =>
      have hn := h t hv
      simp [controlRun, controlStep, counterNext, start, Input.control, hv, hn]

def twoTransactionInput (first second : Sample) (t : Nat) : Input :=
  if t = 0 then ⟨first, true, true⟩
  else if t = 6 then ⟨second, true, true⟩
  else zeroInput

theorem two_transaction_address_zero (c : Config) (first second : Sample) (t : Nat) :
    (controlSpec c (fun k => (twoTransactionInput first second k).control) t).counter = 0 := by
  apply restart_only_address_zero
  intro k hv
  by_cases h0 : k = 0
  · simp [twoTransactionInput, h0]
  by_cases h6 : k = 6
  · simp [twoTransactionInput, h6]
  simp [twoTransactionInput, h0, h6, zeroInput] at hv

/-- A non-vacuous numerical experiment for every resolved configuration and
every pair of fixed-point samples: a five-clock input-side drain interval
allows the second accepted restart to return the first quantized sample,
with exact origin ancestry and both public controls asserted. -/
theorem drained_transaction_witness (c : Config) (first second : Sample) :
    outputEvents c (twoTransactionInput first second) 10 = [0] ∧
      (execute c (twoTransactionInput first second) 10).word =
        BitVec.ofInt c.width (scaledInput c first) ∧
      (execute c (twoTransactionInput first second) 10).valid = true ∧
      (execute c (twoTransactionInput first second) 10).sync = true := by
  have hw := exact_write_events c (twoTransactionInput first second) 0
    (by simp [twoTransactionInput])
  rw [two_transaction_address_zero] at hw
  have h1 := ledger_writes_startup c (twoTransactionInput first second) 1 (by decide)
  have h6 : lookupEvents (ledgerRun c (twoTransactionInput first second) 6).writes 0 = [0] := by
    simpa [h1, lookupEvents] using hw
  have h7 := invalid_event_no_write c (twoTransactionInput first second) 1
    (by simp [twoTransactionInput, zeroInput])
  have hs := snapshot_latency c (twoTransactionInput first second) 7 2
  change historyAt (ledgerRun c (twoTransactionInput first second) 10).history 2 = _ at hs
  have he : outputEvents c (twoTransactionInput first second) 10 = [0] := by
    rw [outputEvents, hs]
    change lookupEvents (ledgerRun c (twoTransactionInput first second) 7).writes
      (controlSpec c (fun k => (twoTransactionInput first second k).control) 7).counter = [0]
    rw [two_transaction_address_zero, h7, h6]
  have hc := public_control_refinement c (twoTransactionInput first second) 10
  have hp := progress_at_restart c (fun k => (twoTransactionInput first second k).control) 6
    (by simp [twoTransactionInput, start, Input.control])
  refine ⟨he, ?_, hc.1.trans hp.1, hc.2.trans hp.2⟩
  rw [complete_output_contract]
  change eventsWord c (twoTransactionInput first second)
    (outputEvents c (twoTransactionInput first second) 10) = _
  rw [he]
  simp [eventsWord, wordOfEvent, twoTransactionInput]

def hazardConfig : Config := ⟨6, 8, by decide, 0, .unsigned⟩

def earlyRestartInput (t : Nat) : Input :=
  if t = 0 then ⟨⟨7, 0⟩, true, false⟩
  else if t = 1 then ⟨⟨0, 0⟩, true, true⟩
  else if t = 2 then ⟨⟨0, 0⟩, true, false⟩
  else zeroInput

/-- The source-supported 64-lane configuration exposes an unfinished old
write when restarted early: lane 1 is delivered as zero, while the previous
event's seven is only then becoming visible in RAM. No forwarding repair is
silently inserted into the represented circuit. -/
theorem early_restart_pending_write_counterexample :
    outputOrigin hazardConfig earlyRestartInput 6 = some 2 ∧
      outputAddress hazardConfig earlyRestartInput 6 = 1 ∧
      outputEvents hazardConfig earlyRestartInput 6 = [] ∧
      (execute hazardConfig earlyRestartInput 6).word = 0 ∧
      (execute hazardConfig earlyRestartInput 6).valid = true ∧
      (run hazardConfig earlyRestartInput 6).memory 1 = BitVec.ofInt 8 7 := by
  unfold hazardConfig
  decide

def smallHazardConfig : Config := ⟨1, 8, by decide, 0, .unsigned⟩

def shortVectorInput (t : Nat) : Input :=
  if t = 0 then ⟨⟨7, 0⟩, true, true⟩
  else if t = 1 then ⟨⟨3, 0⟩, true, false⟩
  else if t = 2 then ⟨⟨5, 0⟩, true, false⟩
  else zeroInput

/-- CASPER-113 still matters for the circuit. The two-lane trace is now
explicitly excluded by the initializer. -/
theorem excluded_two_lane_overwrite :
    resolve ⟨1, 8, 0, .unsigned⟩ = .error .depthRange ∧
    lookupEvents (ledgerRun smallHazardConfig shortVectorInput 6).writes 0 = [0] ∧
      lookupEvents (ledgerRun smallHazardConfig shortVectorInput 8).writes 0 = [2] ∧
      (run smallHazardConfig shortVectorInput 8).memory 0 = BitVec.ofInt 8 5 := by
  refine ⟨rfl, ?_⟩
  unfold smallHazardConfig
  decide

theorem quantized_one_nonzero (c : Config) :
    BitVec.ofInt c.width (scaledInput c ⟨1, c.binaryPoint⟩) ≠ 0 := by
  rw [scaledInput_same_point]
  have hp : 1 < 2 ^ c.width := by
    cases hw : c.width with
    | zero =>
      have hh := c.width_pos
      rw [hw] at hh
      omega
    | succ n =>
      have hh : 0 < 2 ^ n := Nat.pow_pos (by decide)
      simp only [Nat.pow_succ]
      omega
  have hi : (1 : Int) < ((2 ^ c.width : Nat) : Int) := by omega
  have hm : (1 : Int) % ((2 ^ c.width : Nat) : Int) = 1 :=
    Int.emod_eq_of_lt (by decide) hi
  intro hz
  have hn := congrArg (fun w : BitVec c.width => w.toNat) hz
  simp only [BitVec.toNat_ofInt] at hn
  rw [hm] at hn
  contradiction

/-- Every positive-width format admits a productive, nonzero result with a
five-clock input-side drain interval, including width one and either signed
interpretation. The claim concerns the stored bit pattern. -/
theorem nonzero_productive_witness (c : Config) :
    ∃ input : Nat → Input, (execute c input 10).word ≠ 0 ∧
      (execute c input 10).valid = true ∧ (execute c input 10).sync = true ∧
      outputEvents c input 10 = [0] := by
  let first : Sample := ⟨1, c.binaryPoint⟩
  let second : Sample := ⟨0, c.binaryPoint⟩
  have h := drained_transaction_witness c first second
  refine ⟨twoTransactionInput first second, ?_, h.2.2.1, h.2.2.2, h.1⟩
  rw [h.2.1]
  exact quantized_one_nonzero c

theorem write_events_at_address (c : Config) (input : Nat → Input) (e a : Nat) :
    lookupEvents (ledgerRun c input (e + 6)).writes a =
      if (input e).valid then
        if (controlSpec c (fun k => (input k).control) (e + 1)).counter = a then
          e :: (if (controlSpec c (fun k => (input k).control) (e + 1)).flush then []
            else lookupEvents (ledgerRun c input (e + 1)).writes
              (controlSpec c (fun k => (input k).control) (e + 1)).counter)
        else lookupEvents (ledgerRun c input (e + 5)).writes a
      else lookupEvents (ledgerRun c input (e + 5)).writes a := by
  have h4 := snapshot_latency c input e 4
  have h3 := snapshot_latency c input (e + 1) 3
  change historyAt (ledgerRun c input (e + 5)).history 4 = _ at h4
  change historyAt (ledgerRun c input (e + 5)).history 3 = _ at h3
  change lookupEvents (ledgerWrites input (ledgerRun c input (e + 5))) a = _
  cases hv : (input e).valid <;>
    simp [ledgerWrites, pendingEvents, h4, h3, ledgerSnapshot, inputAt, hv,
      prependOrigin, lookupEvents]

def accumulationConfig : Config := ⟨6, 8, by decide, 0, .unsigned⟩

/-- Two nonzero samples visit lane zero one full 64-lane revolution apart.
After its second write drains, a new restart exposes their accumulated sum. -/
def accumulatingInput (t : Nat) : Input :=
  if t < 65 then
    ⟨⟨if t = 0 then 7 else if t = 64 then 5 else 0, 0⟩, true, t == 0⟩
  else if t = 70 then ⟨⟨0, 0⟩, true, true⟩
  else zeroInput

theorem accumulating_configuration_accepted :
    resolve ⟨6, 8, 0, .unsigned⟩ = .ok accumulationConfig := rfl

theorem accumulating_control_prefix (t : Nat) (ht : t ≤ 65) :
    controlSpec accumulationConfig (fun k => (accumulatingInput k).control) t =
      controlRun accumulationConfig continuousFrame t := by
  rw [← control_refinement]
  apply control_prefix_consistency
  intro k hk
  have h65 : k < 65 := by omega
  simp [accumulatingInput, h65, Input.control, continuousFrame]

theorem accumulating_initial_read_point (e : Nat) (he : e < 64) :
    controlSpec accumulationConfig (fun k => (accumulatingInput k).control) (e + 1) =
      ⟨e, true⟩ := by
  rw [accumulating_control_prefix (e + 1) (by omega)]
  exact continuous_frame_controls accumulationConfig e he

theorem accumulating_wrap_point :
    controlSpec accumulationConfig (fun k => (accumulatingInput k).control) 65 =
      ⟨0, false⟩ := by
  rw [accumulating_control_prefix 65 (by decide)]
  exact continuous_frame_boundary accumulationConfig

/-- The first event's ancestry stays in lane zero while the intervening
accepted events write distinct lanes. This induction is over service events,
not a large closed simulation used as a proof surrogate. -/
theorem accumulating_first_lane_stable (n : Nat) (hn : n ≤ 59) :
    lookupEvents (ledgerRun accumulationConfig accumulatingInput (n + 6)).writes 0 = [0] := by
  induction n with
  | zero =>
    have hw := exact_write_events accumulationConfig accumulatingInput 0
      (by simp [accumulatingInput])
    have hp := accumulating_initial_read_point 0 (by decide)
    simpa [hp] using hw
  | succ n ih =>
    have hp := accumulating_initial_read_point (n + 1) (by omega)
    have earlier := ih (by omega)
    rw [write_events_at_address]
    simp [hp, earlier]

theorem accumulating_second_commit :
    lookupEvents (ledgerRun accumulationConfig accumulatingInput 70).writes 0 = [64, 0] := by
  have hw := exact_write_events accumulationConfig accumulatingInput 64
    (by simp [accumulatingInput])
  rw [accumulating_wrap_point] at hw
  have hp := accumulating_first_lane_stable 59 (by decide)
  simpa [hp] using hw

theorem accumulating_observation_restart :
    controlSpec accumulationConfig (fun k => (accumulatingInput k).control) 71 =
      ⟨0, true⟩ := by
  rw [← control_refinement]
  change controlStep accumulationConfig
    (controlRun accumulationConfig (fun k => (accumulatingInput k).control) 70)
    (accumulatingInput 70).control = _
  exact valid_restart_priority accumulationConfig _ _
    (by simp [accumulatingInput, start, Input.control])

/-- A source-supported 64-lane productive accumulation with two nonzero
contributors. Event 64 adds five to event zero's seven without clearing;
the later drained restart delivers twelve with ancestry [64,0]. -/
theorem accumulating_productive_witness :
    outputEvents accumulationConfig accumulatingInput 74 = [64, 0] ∧
      (execute accumulationConfig accumulatingInput 74).word = BitVec.ofInt 8 12 ∧
      (execute accumulationConfig accumulatingInput 74).valid = true ∧
      (execute accumulationConfig accumulatingInput 74).sync = true := by
  have hw := invalid_event_no_write accumulationConfig accumulatingInput 65
    (by simp [accumulatingInput, zeroInput])
  have hs := snapshot_latency accumulationConfig accumulatingInput 71 2
  change historyAt (ledgerRun accumulationConfig accumulatingInput 74).history 2 = _ at hs
  have he : outputEvents accumulationConfig accumulatingInput 74 = [64, 0] := by
    rw [outputEvents, hs]
    change lookupEvents (ledgerRun accumulationConfig accumulatingInput 71).writes
      (controlSpec accumulationConfig (fun k => (accumulatingInput k).control) 71).counter = _
    rw [accumulating_observation_restart, hw]
    exact accumulating_second_commit
  have hc := public_control_refinement accumulationConfig accumulatingInput 74
  have hp := progress_at_restart accumulationConfig (fun k => (accumulatingInput k).control) 70
    (by simp [accumulatingInput, start, Input.control])
  refine ⟨he, ?_, hc.1.trans hp.1, hc.2.trans hp.2⟩
  rw [complete_output_contract]
  change eventsWord accumulationConfig accumulatingInput
    (outputEvents accumulationConfig accumulatingInput 74) = _
  rw [he]
  unfold accumulationConfig
  decide

end Casper.VaccAsync
