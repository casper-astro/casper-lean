import Std

/-!
# Red Pitaya ADC controller and explicit FIFO model

The event scheduler observes arbitrary ADC/DSP edges and raw reset inputs.
Both two-stage reset synchronizers initialize to `11`, assert asynchronously,
and release on their own clock edges. Downstream logic samples their old high
stage, so two release edges precede the first active edge. All transfers use
the old state. Raw ADC reset has priority over FIFO transfers and
exposes an empty FIFO to a simultaneous DSP edge. This atomic convention, the
queue's immediate occupancy flags, and holding `dout` on an unsuccessful read
are explicit formal-model choices. Vendor asynchronous flag synchronization and
generated FIFO execution are external correspondence boundaries.

`none` in capture/dout means that no event has been captured/delivered since
reset; physical RTL resets its data bits to zero. Public `valid` is cleared by
the synchronized DSP reset and samples a successful, nonempty FIFO read on
each active DSP edge. Between DSP edges it holds the last sampled value.
-/

namespace Casper.RedPitayaAdc.Control

universe u

/-- Ghost event identity accompanies any numeric payload supplied by the model. -/
structure Capture (α : Type u) where
  event : Nat
  payload : α
  deriving DecidableEq

/-- One atomic observation of the clocks and raw reset levels. `adcReset` is
the OR of ADC_RST_IN and ADC_RST_IN2; `dspReset` is DSP_RST_IN alone. -/
structure Event (α : Type u) where
  adc : Option α := none
  dsp : Bool := false
  adcReset : Bool := false
  dspReset : Bool := false
  deriving DecidableEq

def capacity : Nat := 512

/-- Exact two-bit `red_pitaya_reset_sync` register, high bit first. -/
structure ResetSync where
  hi : Bool := true
  lo : Bool := true
  deriving DecidableEq

def releasedSync : ResetSync := ⟨false, false⟩

/-- The raw reset asynchronously asserts both stages; otherwise an own-domain
edge shifts the old low stage into the high stage and shifts in zero. -/
def resetSyncStep (s : ResetSync) (asyncReset edge : Bool) : ResetSync :=
  if asyncReset then {} else if edge then ⟨s.lo, false⟩ else s

structure State (α : Type u) where
  nextEvent : Nat := 0
  age : Nat := 0
  counter : Nat := 0
  armed : Bool := false
  capture : Option (Capture α) := none
  queue : List (Capture α) := []
  dout : Option (Capture α) := none
  rdEn : Bool := false
  valid : Bool := false
  adcSync : ResetSync := {}
  dspSync : ResetSync := {}
  deriving DecidableEq

def initial : State α := {}

/-- Pre-edge effective reset, including immediate asynchronous assertion. -/
def adcReset (s : State α) (e : Event α) : Bool := e.adcReset || s.adcSync.hi

def dspReset (s : State α) (e : Event α) : Bool :=
  e.adcReset || e.dspReset || s.dspSync.hi

/-- The exact combinational `FifoRead`, sampled before a DSP edge. -/
def fifoRead (s : State α) : Bool := s.rdEn && !s.queue.isEmpty

def pop (q : List (Capture α)) (read : Bool) :
    Option (Capture α) × List (Capture α) :=
  if read then
    match q with
    | [] => (none, [])
    | x :: xs => (some x, xs)
  else (none, q)

def acceptedWrite (s : State α) (e : Event α) : Option (Capture α) :=
  if e.adc.isSome && !(adcReset s e) && s.armed && decide (s.queue.length < capacity)
    then s.capture else none

def acceptedRead (s : State α) (e : Event α) : Option (Capture α) :=
  if e.adcReset then none else (pop s.queue (e.dsp && s.rdEn)).1

/-- The old capture is discarded when a full FIFO prevents its ADC-edge write. -/
def droppedOnFull (s : State α) (e : Event α) : Option (Capture α) :=
  if e.adc.isSome && !(adcReset s e) && s.armed && decide (capacity ≤ s.queue.length)
    then s.capture else none

def flushedByReset (s : State α) (e : Event α) : List (Capture α) :=
  if e.adcReset then s.queue else []

def nextQueue (s : State α) (e : Event α) : List (Capture α) :=
  if e.adcReset then []
  else (pop s.queue (e.dsp && s.rdEn)).2 ++ (acceptedWrite s e).toList

def nextDout (s : State α) (e : Event α) : Option (Capture α) :=
  if e.adcReset then none
  else match acceptedRead s e with
    | none => s.dout
    | some x => some x

def nextCapture (s : State α) (e : Event α) : Option (Capture α) :=
  if adcReset s e then none
  else match e.adc with
    | none => s.capture
    | some x => some ⟨s.nextEvent, x⟩

def nextAge (s : State α) (e : Event α) : Nat :=
  if adcReset s e then 0 else if e.adc.isSome then s.age + 1 else s.age

def nextCounter (s : State α) (e : Event α) : Nat :=
  if adcReset s e then 0
  else if e.adc.isSome then (s.counter + 1) % 32 else s.counter

def nextArmed (s : State α) (e : Event α) : Bool :=
  if adcReset s e then false
  else if e.adc.isSome then s.armed || decide (s.counter = 16) else s.armed

def nextReadEnable (s : State α) (e : Event α) : Bool :=
  if dspReset s e then false
  else if e.dsp then !(if e.adcReset then [] else s.queue).isEmpty else s.rdEn

def nextValid (s : State α) (e : Event α) : Bool :=
  if dspReset s e then false else if e.dsp then fifoRead s else s.valid

def step (s : State α) (e : Event α) : State α where
  nextEvent := s.nextEvent + 1
  age := nextAge s e
  counter := nextCounter s e
  armed := nextArmed s e
  capture := nextCapture s e
  queue := nextQueue s e
  dout := nextDout s e
  rdEn := nextReadEnable s e
  valid := nextValid s e
  adcSync := resetSyncStep s.adcSync e.adcReset e.adc.isSome
  dspSync := resetSyncStep s.dspSync (e.adcReset || e.dspReset) e.dsp

/-- Both exact source synchronizer recurrences are part of the public state
transition, with ADC and DSP using their own clock edges. -/
theorem reset_sync_recurrence (s : State α) (e : Event α) :
    (step s e).adcSync = resetSyncStep s.adcSync e.adcReset e.adc.isSome ∧
    (step s e).dspSync = resetSyncStep s.dspSync (e.adcReset || e.dspReset) e.dsp :=
  ⟨rfl, rfl⟩

theorem reset_sync_async_assert (s : ResetSync) (edge : Bool) :
    resetSyncStep s true edge = ({} : ResetSync) := rfl

theorem reset_sync_no_edge (s : ResetSync) : resetSyncStep s false false = s := rfl

/-- From any stage bits, two unreset own-domain edges produce `00`. -/
theorem reset_sync_two_release_edges (s : ResetSync) :
    resetSyncStep (resetSyncStep s false true) false true = releasedSync := rfl

/-- Starting at the source's initialized `11`, the first two downstream edges
sample reset high; the third samples low. This includes nonblocking timing. -/
theorem reset_sync_release_timing :
    ({} : ResetSync).hi = true ∧
    (resetSyncStep {} false true).hi = true ∧
    (resetSyncStep (resetSyncStep {} false true) false true).hi = false :=
  ⟨rfl, rfl, rfl⟩

theorem initial_reset_stages :
    (initial : State α).adcSync = ({} : ResetSync) ∧
    (initial : State α).dspSync = ({} : ResetSync) := ⟨rfl, rfl⟩

/-- Independent list-accounting contract for the formal FIFO. -/
def FifoContract (s : State α) (e : Event α) (s' : State α) : Prop :=
  s.queue ++ (acceptedWrite s e).toList =
    (acceptedRead s e).toList ++ flushedByReset s e ++ s'.queue

/-- Chronological records; reset flushes are distinguished from accepted reads. -/
structure History (α : Type u) where
  written : List (Capture α) := []
  retired : List (Capture α) := []
  read : List (Capture α) := []
  flushed : List (Capture α) := []
  dropped : List (Capture α) := []
  deriving DecidableEq

def record (h : History α) (s : State α) (e : Event α) : History α where
  written := h.written ++ (acceptedWrite s e).toList
  retired := h.retired ++ (acceptedRead s e).toList ++ flushedByReset s e
  read := h.read ++ (acceptedRead s e).toList
  flushed := h.flushed ++ flushedByReset s e
  dropped := h.dropped ++ (droppedOnFull s e).toList

/-- Every admitted event is either retired in order or still in the queue. -/
def Conserves (s : State α) (h : History α) : Prop :=
  h.written = h.retired ++ s.queue ∧
  h.retired.length = h.read.length + h.flushed.length

def AdcConsistent (s : State α) : Prop :=
  s.counter = s.age % 32 ∧ s.armed = decide (17 ≤ s.age)

def Bounded (s : State α) : Prop := s.queue.length ≤ capacity

def runFrom : State α → History α → List (Event α) → State α × History α
  | s, h, [] => (s, h)
  | s, h, e :: es => runFrom (step s e) (record h s e) es

def run (events : List (Event α)) : State α := (runFrom initial {} events).1

def history (events : List (Event α)) : History α := (runFrom initial {} events).2

theorem pop_partition (q : List (Capture α)) (read : Bool) :
    q = (pop q read).1.toList ++ (pop q read).2 := by
  cases read <;> cases q <;> rfl

theorem pop_length (q : List (Capture α)) (read : Bool) :
    (pop q read).2.length ≤ q.length := by
  cases read <;> cases q <;> simp [pop]

theorem pop_head (x : Capture α) (xs : List (Capture α)) :
    pop (x :: xs) true = (some x, xs) := rfl

/-- The source drives the FIFO read port with `rdEn && !empty`. The list
model's successful-pop and queue transition agree exactly with that port. -/
theorem fifo_read_port_contract (s : State α) (e : Event α) :
    fifoRead s = (s.rdEn && !s.queue.isEmpty) ∧
    acceptedRead s e =
      (if e.adcReset then none else (pop s.queue (e.dsp && fifoRead s)).1) ∧
    (step s e).queue =
      (if e.adcReset then [] else
        (pop s.queue (e.dsp && fifoRead s)).2 ++ (acceptedWrite s e).toList) := by
  have hp : pop s.queue (e.dsp && fifoRead s) = pop s.queue (e.dsp && s.rdEn) := by
    cases hd : e.dsp <;> cases he : s.rdEn <;> cases hq : s.queue <;>
      simp [pop, fifoRead, hd, he, hq]
  refine ⟨rfl, ?_, ?_⟩
  · rw [hp]
    rfl
  · rw [hp]
    rfl

theorem accepted_write_room (s : State α) (e : Event α) (x : Capture α)
    (hx : acceptedWrite s e = some x) : s.queue.length < capacity := by
  by_cases hn : s.queue.length < capacity
  · exact hn
  · simp [acceptedWrite, hn] at hx

theorem no_adc_no_write (s : State α) (e : Event α) (h : e.adc = none) :
    acceptedWrite s e = none := by simp [acceptedWrite, h]

theorem adc_reset_no_transfers (s : State α) (e : Event α)
    (h : e.adcReset = true) :
    acceptedWrite s e = none ∧ acceptedRead s e = none ∧
    (step s e).queue = [] ∧ (step s e).dout = none := by
  simp [acceptedWrite, acceptedRead, step, nextQueue, nextDout, adcReset, h]

theorem full_no_write (s : State α) (e : Event α)
    (h : capacity ≤ s.queue.length) : acceptedWrite s e = none := by
  have hn : ¬s.queue.length < capacity := by omega
  simp [acceptedWrite, hn]

/-- Write admission: a reset-free ADC edge with the controller armed and the
pre-event queue below capacity admits the old capture. -/
theorem write_admitted (s : State α) (e : Event α) (x : α)
    (ha : e.adc = some x) (hr : adcReset s e = false) (harm : s.armed = true)
    (hroom : s.queue.length < capacity) : acceptedWrite s e = s.capture := by
  simp [acceptedWrite, ha, hr, harm, hroom]

/-- An admitted capture is appended behind the post-read remainder of the queue. -/
theorem write_admitted_queue (s : State α) (e : Event α) (x : α) (c : Capture α)
    (ha : e.adc = some x) (hr : adcReset s e = false) (harm : s.armed = true)
    (hroom : s.queue.length < capacity) (hc : s.capture = some c) :
    acceptedWrite s e = some c ∧
      (step s e).queue = (pop s.queue (e.dsp && s.rdEn)).2 ++ [c] := by
  have hw : acceptedWrite s e = some c := (write_admitted s e x ha hr harm hroom).trans hc
  have hraw : e.adcReset = false := (Bool.or_eq_false_iff.mp hr).1
  refine ⟨hw, ?_⟩
  simp only [step, nextQueue, hraw, Bool.false_eq_true, ↓reduceIte, hw, Option.toList_some]

theorem write_admitted_mem (s : State α) (e : Event α) (x : α) (c : Capture α)
    (ha : e.adc = some x) (hr : adcReset s e = false) (harm : s.armed = true)
    (hroom : s.queue.length < capacity) (hc : s.capture = some c) :
    c ∈ (step s e).queue := by
  rw [(write_admitted_queue s e x c ha hr harm hroom hc).2]
  simp

/-- Outside the admission condition no write is accepted. -/
theorem write_rejected (s : State α) (e : Event α)
    (h : e.adc = none ∨ adcReset s e = true ∨ s.armed = false ∨
      capacity ≤ s.queue.length) : acceptedWrite s e = none := by
  rcases h with h | h | h | h
  · exact no_adc_no_write s e h
  · simp [acceptedWrite, h]
  · simp [acceptedWrite, h]
  · exact full_no_write s e h

/-- Public valid is exactly the DSP-domain sampled successful read: cleared by
the effective DSP reset, loaded from old read-enable/nonempty on a DSP edge,
and held otherwise. -/
theorem valid_iff (s : State α) (e : Event α) :
    (step s e).valid = true ↔ dspReset s e = false ∧
      ((e.dsp = true ∧ s.rdEn = true ∧ s.queue.isEmpty = false) ∨
        (e.dsp = false ∧ s.valid = true)) := by
  cases hr : dspReset s e <;> cases hd : e.dsp <;> cases he : s.rdEn <;>
    cases hv : s.valid <;> cases hq : s.queue.isEmpty <;>
    simp [step, nextValid, fifoRead, hr, hd, he, hv, hq]

/-- On every DSP edge, public valid is high exactly when the effective DSP
reset is low and the FIFO actually accepts a read. -/
theorem valid_on_dsp_iff_successful_read (s : State α) (e : Event α)
    (hd : e.dsp = true) :
    (step s e).valid = true ↔
      dspReset s e = false ∧ (acceptedRead s e).isSome = true := by
  cases hr : e.adcReset <;> cases hdr : e.dspReset <;>
    cases hs : s.dspSync.hi <;> cases he : s.rdEn <;> cases hq : s.queue <;>
    simp [step, nextValid, dspReset, fifoRead, acceptedRead, pop, hd, hr, hdr, hs, he, hq]

/-- An empty FIFO can never produce valid on a DSP edge, even if rdEn is high. -/
theorem empty_dsp_clears_valid (s : State α) (e : Event α)
    (hd : e.dsp = true) (hq : s.queue = []) : (step s e).valid = false := by
  cases hr : dspReset s e <;> simp [step, nextValid, fifoRead, hd, hq, hr]

theorem effective_dsp_reset_clears_valid (s : State α) (e : Event α)
    (hr : dspReset s e = true) :
    (step s e).rdEn = false ∧ (step s e).valid = false := by
  simp [step, nextReadEnable, nextValid, hr]

/-- Public valid never refers to an absent (reset) FIFO output. -/
def ValidDout (s : State α) : Prop := s.valid = true → s.dout.isSome = true

theorem valid_dout_step (s : State α) (e : Event α) (hs : ValidDout s) :
    ValidDout (step s e) := by
  intro hv
  have hdr : dspReset s e = false := ((valid_iff s e).mp hv).1
  have hra : e.adcReset = false := by
    cases hraw : e.adcReset with
    | false => rfl
    | true => simp [dspReset, hraw] at hdr
  cases hd : e.dsp with
  | false =>
    have hold : s.valid = true := by simpa [step, nextValid, hdr, hd] using hv
    simpa [step, nextDout, acceptedRead, pop, hra, hd] using hs hold
  | true =>
    have hr : (acceptedRead s e).isSome = true :=
      ((valid_on_dsp_iff_successful_read s e hd).mp hv).2
    cases hread : acceptedRead s e with
    | none => simp [hread] at hr
    | some c => simp [step, nextDout, hra, hread]

theorem runFrom_valid_dout (s : State α) (h : History α) (events : List (Event α))
    (hs : ValidDout s) : ValidDout (runFrom s h events).1 := by
  induction events generalizing s h with
  | nil => exact hs
  | cons e es ih => exact ih (step s e) (record h s e) (valid_dout_step s e hs)

theorem run_valid_dout (events : List (Event α)) : ValidDout (run events) := by
  apply runFrom_valid_dout
  simp [ValidDout, initial]

/-- Without an accepted read (and without ADC reset) the output register holds. -/
theorem no_read_holds_dout (s : State α) (e : Event α)
    (hr : e.adcReset = false) (hn : acceptedRead s e = none) :
    (step s e).dout = s.dout := by
  simp [step, nextDout, hr, hn]

theorem fifo_contract (s : State α) (e : Event α) : FifoContract s e (step s e) := by
  cases hr : e.adcReset with
  | true => simp [FifoContract, acceptedWrite, acceptedRead, flushedByReset,
      step, nextQueue, adcReset, hr]
  | false =>
    unfold FifoContract
    simp only [acceptedRead, flushedByReset, step, nextQueue, hr, Bool.false_eq_true,
      ↓reduceIte, List.append_nil]
    calc
      s.queue ++ (acceptedWrite s e).toList =
          ((pop s.queue (e.dsp && s.rdEn)).1.toList ++
            (pop s.queue (e.dsp && s.rdEn)).2) ++ (acceptedWrite s e).toList := by
        exact congrArg (fun q => q ++ (acceptedWrite s e).toList)
          (pop_partition s.queue (e.dsp && s.rdEn))
      _ = _ := by simp only [List.append_assoc]

theorem bounded_step (s : State α) (e : Event α) (h : Bounded s) :
    Bounded (step s e) := by
  cases hr : e.adcReset with
  | true => simp [Bounded, step, nextQueue, hr, capacity]
  | false =>
    have hp := pop_length s.queue (e.dsp && s.rdEn)
    cases hw : acceptedWrite s e with
    | none => simpa [Bounded, step, nextQueue, hr, hw] using Nat.le_trans hp h
    | some x =>
      have hc := accepted_write_room s e x hw
      simp only [Bounded, step, nextQueue, hr, Bool.false_eq_true, ↓reduceIte,
        hw, Option.toList_some, List.length_append, List.length_singleton]
      omega

theorem arming_recurrence (n : Nat) :
    (decide (17 ≤ n) || decide (n % 32 = 16)) = decide (17 ≤ n + 1) := by
  by_cases hn : 17 ≤ n
  · have hn' : 17 ≤ n + 1 := by omega
    simp [hn, hn']
  · have hm : n % 32 = n := Nat.mod_eq_of_lt (by omega)
    have he : (n = 16) ↔ 17 ≤ n + 1 := by omega
    simp [hn, hm, he]

theorem adc_consistent_step (s : State α) (e : Event α) (h : AdcConsistent s) :
    AdcConsistent (step s e) := by
  rcases h with ⟨hc, ha⟩
  cases hr : adcReset s e with
  | true => simp [AdcConsistent, step, nextCounter, nextAge, nextArmed, hr]
  | false =>
    cases he : e.adc with
    | none => simpa [AdcConsistent, step, nextCounter, nextAge, nextArmed, hr, he]
        using And.intro hc ha
    | some x =>
      simp only [AdcConsistent, step, nextCounter, nextAge, nextArmed, hr,
        Bool.false_eq_true, ↓reduceIte, he, Option.isSome_some]
      constructor
      · rw [hc]
        omega
      · rw [ha, hc]
        exact arming_recurrence s.age

theorem conserves_step (s : State α) (h : History α) (e : Event α)
    (hc : Conserves s h) : Conserves (step s e) (record h s e) := by
  rcases hc with ⟨hq, hl⟩
  constructor
  · change h.written ++ (acceptedWrite s e).toList =
      (h.retired ++ (acceptedRead s e).toList ++ flushedByReset s e) ++
        (step s e).queue
    rw [hq]
    have hf := fifo_contract s e
    unfold FifoContract at hf
    simpa only [List.append_assoc] using congrArg (fun q => h.retired ++ q) hf
  · change (h.retired ++ (acceptedRead s e).toList ++ flushedByReset s e).length =
      (h.read ++ (acceptedRead s e).toList).length +
        (h.flushed ++ flushedByReset s e).length
    simp only [List.length_append]
    omega

theorem runFrom_invariants (s : State α) (h : History α) (events : List (Event α))
    (hb : Bounded s) (ha : AdcConsistent s) (hc : Conserves s h) :
    Bounded (runFrom s h events).1 ∧ AdcConsistent (runFrom s h events).1 ∧
    Conserves (runFrom s h events).1 (runFrom s h events).2 := by
  induction events generalizing s h with
  | nil => exact ⟨hb, ha, hc⟩
  | cons e es ih =>
    exact ih (step s e) (record h s e) (bounded_step s e hb)
      (adc_consistent_step s e ha) (conserves_step s h e hc)

theorem run_invariants (events : List (Event α)) :
    Bounded (run events) ∧ AdcConsistent (run events) ∧
    Conserves (run events) (history events) := by
  apply runFrom_invariants
  · simp [Bounded, initial, capacity]
  · simp [AdcConsistent, initial]
  · simp [Conserves, initial]

theorem runFrom_nextEvent (s : State α) (h : History α) (events : List (Event α)) :
    (runFrom s h events).1.nextEvent = s.nextEvent + events.length := by
  induction events generalizing s h with
  | nil => simp [runFrom]
  | cons e es ih =>
    simp only [runFrom, ih, step, List.length_cons]
    omega

theorem run_nextEvent (events : List (Event α)) : (run events).nextEvent = events.length := by
  simpa [run, initial] using runFrom_nextEvent (initial : State α) {} events

theorem capture_identity (s : State α) (e : Event α) (x : α)
    (hr : adcReset s e = false) (ha : e.adc = some x) :
    (step s e).capture = some ⟨s.nextEvent, x⟩ := by
  simp [step, nextCapture, hr, ha]

theorem public_valid_recurrence (s : State α) (e : Event α) :
    (step s e).valid =
      if dspReset s e then false else if e.dsp then s.rdEn && !s.queue.isEmpty
      else s.valid := rfl

theorem read_enable_recurrence (s : State α) (e : Event α) :
    (step s e).rdEn =
      if dspReset s e then false
      else if e.dsp then !(if e.adcReset then [] else s.queue).isEmpty else s.rdEn := rfl

theorem dsp_reset_priority (s : State α) (e : Event α) (h : e.dspReset = true) :
    (step s e).rdEn = false ∧ (step s e).valid = false := by
  simp [step, nextReadEnable, nextValid, dspReset, h]

theorem adc_reset_priority (s : State α) (e : Event α) (h : e.adcReset = true) :
    (step s e).age = 0 ∧ (step s e).counter = 0 ∧ (step s e).armed = false ∧
    (step s e).capture = none ∧ (step s e).queue = [] ∧ (step s e).dout = none := by
  simp [step, nextAge, nextCounter, nextArmed, nextCapture, nextQueue, nextDout, adcReset, h]

/-- During ADC synchronizer release the capture/write side is held in reset,
but the raw FIFO reset is already low: queued events are neither flushed nor
silently discarded, and a DSP edge can still consume its old head. -/
theorem adc_hold_not_fifo_reset (s : State α) (e : Event α)
    (hr : e.adcReset = false) (hs : s.adcSync.hi = true) :
    (step s e).capture = none ∧ acceptedWrite s e = none ∧
    flushedByReset s e = [] ∧
    (step s e).queue = (pop s.queue (e.dsp && s.rdEn)).2 := by
  simp [step, nextCapture, nextQueue, acceptedWrite, flushedByReset, adcReset, hr, hs]

theorem accepted_read_is_head (s : State α) (e : Event α) (x : Capture α)
    (xs : List (Capture α)) (hr : e.adcReset = false) (hd : e.dsp = true)
    (he : s.rdEn = true) (hq : s.queue = x :: xs) :
    acceptedRead s e = some x ∧ (step s e).dout = some x := by
  simp [acceptedRead, step, nextDout, pop, hr, hd, he, hq]

theorem no_underflow_delivery (s : State α) (e : Event α) (hq : s.queue = []) :
    acceptedRead s e = none := by
  cases hr : e.adcReset <;> cases hd : e.dsp <;> cases he : s.rdEn <;>
    simp [acceptedRead, pop, hr, hd, he, hq]

def dspEvent : Event α := { dsp := true }

def adcEvent (x : α) : Event α := { adc := some x }

/-- The two release edges are integrated into the ADC state transition. -/
theorem adc_reset_release_edges (s : State α) (x : α) :
    let r := { s with adcSync := ({} : ResetSync) }
    adcReset r (adcEvent x) = true ∧
    adcReset (step r (adcEvent x)) (adcEvent x) = true ∧
    adcReset (step (step r (adcEvent x)) (adcEvent x)) (adcEvent x) = false := by
  simp [adcReset, step, adcEvent, resetSyncStep]

/-- Likewise, DSP release waits for its own two edges, independently of ADC
edges; downstream valid remains reset on both release edges. -/
theorem dsp_reset_release_edges (s : State α) :
    let r := { s with dspSync := ({} : ResetSync) }
    dspReset r dspEvent = true ∧
    dspReset (step r dspEvent) dspEvent = true ∧
    dspReset (step (step r dspEvent) dspEvent) dspEvent = false ∧
    (step r dspEvent).valid = false ∧
    (step (step r dspEvent) dspEvent).valid = false := by
  simp [dspReset, step, dspEvent, resetSyncStep, nextValid]

/-- After reset release, a nonempty head is consumed within two DSP edges. -/
theorem head_progress (s : State α) (x : Capture α) (xs : List (Capture α))
    (hq : s.queue = x :: xs) (hsync : s.dspSync = releasedSync) :
    acceptedRead s dspEvent = some x ∨
      acceptedRead (step s dspEvent) dspEvent = some x := by
  cases he : s.rdEn with
  | false =>
    right
    simp [acceptedRead, dspEvent, step, nextQueue, acceptedWrite,
      nextReadEnable, pop, hq, he, dspReset, hsync, releasedSync]
  | true =>
    left
    simp [acceptedRead, dspEvent, pop, hq, he]

/-- Once enabled, a DSP edge retires the old queue head without new ADC writes.
The FIFO samples old rdEn even on a simultaneous DSP reset edge. -/
theorem enabled_dsp_tail (s : State α) (x : Capture α) (xs : List (Capture α))
    (hq : s.queue = x :: xs) (he : s.rdEn = true) :
    (step s dspEvent).queue = xs ∧ acceptedRead s dspEvent = some x := by
  simp [step, nextQueue, dspEvent, acceptedWrite, acceptedRead, pop, hq, he]

def service : Nat → State α → State α
  | 0, s => s
  | n + 1, s => service n (step s dspEvent)

theorem empty_service (s : State α) (n : Nat) (hq : s.queue = []) :
    (service n s).queue = [] := by
  induction n generalizing s with
  | zero => exact hq
  | succ n ih =>
    apply ih
    cases he : s.rdEn <;> simp [step, nextQueue, pop, acceptedWrite, dspEvent, hq, he]

theorem active_service (q : List (Capture α)) (s : State α) (n : Nat)
    (hq : s.queue = q) (he : s.rdEn = true) (hn : q.length ≤ n)
    (hsync : s.dspSync = releasedSync) :
    (service n s).queue = [] := by
  induction q generalizing s n with
  | nil => exact empty_service s n hq
  | cons x xs ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      apply ih (step s dspEvent) n
      · exact (enabled_dsp_tail s x xs hq he).1
      · simp [step, nextReadEnable, dspEvent, dspReset, hsync, releasedSync, hq]
      · simpa using hn
      · simp [step, resetSyncStep, dspEvent, hsync, releasedSync]

/-- Once the DSP reset synchronizer has released, occupancy+1 service edges
suffice, including a possible initial read-enable acquisition edge. -/
theorem released_service_drain (s : State α) (n : Nat)
    (hn : s.queue.length + 1 ≤ n) (hsync : s.dspSync = releasedSync) :
    (service n s).queue = [] := by
  cases hq : s.queue with
  | nil => exact empty_service s _ hq
  | cons x xs =>
    cases he : s.rdEn with
    | true => exact active_service (x :: xs) s n hq he (by simpa [hq] using Nat.le_of_succ_le hn) hsync
    | false =>
      cases n with
      | zero => omega
      | succ n =>
        apply active_service (x :: xs) (step s dspEvent) n
        · simp [step, nextQueue, pop, acceptedWrite, dspEvent, hq, he]
        · simp [step, nextReadEnable, dspEvent, dspReset, hsync, releasedSync, hq]
        · simpa [hq] using hn
        · simp [step, resetSyncStep, dspEvent, hsync, releasedSync]

/-- Including the two possible reset-release edges, occupancy+3 raw DSP
service edges drain any finite queue, for every initial synchronizer state. -/
theorem service_drain (s : State α) :
    (service (s.queue.length + 3) s).queue = [] := by
  let s₁ := step s dspEvent
  let s₂ := step s₁ dspEvent
  have hsync : s₂.dspSync = releasedSync := by
    simp [s₂, s₁, step, dspEvent, resetSyncStep, releasedSync]
  have hlen₁ : s₁.queue.length ≤ s.queue.length := by
    simpa [s₁, step, nextQueue, dspEvent, acceptedWrite] using pop_length s.queue s.rdEn
  have hlen₂ : s₂.queue.length ≤ s₁.queue.length := by
    simpa [s₂, step, nextQueue, dspEvent, acceptedWrite] using pop_length s₁.queue s₁.rdEn
  change (service (s.queue.length + 1) s₂).queue = []
  exact released_service_drain s₂ (s.queue.length + 1) (by omega) hsync

theorem service_runFrom (s : State α) (h : History α) (n : Nat) :
    (runFrom s h (List.replicate n dspEvent)).1 = service n s := by
  induction n generalizing s h with
  | zero => rfl
  | succ n ih =>
    simpa only [List.replicate_succ, runFrom, service] using
      (ih (step s dspEvent) (record h s dspEvent))

/-- An input-side full queue can drop a tagged source event even while capturing the next. -/
theorem full_capture_drop (s : State α) (x : α) (c : Capture α)
    (hf : capacity ≤ s.queue.length) (ha : s.armed = true) (hc : s.capture = some c)
    (hsync : s.adcSync.hi = false) :
    acceptedWrite s (adcEvent x) = none ∧ droppedOnFull s (adcEvent x) = some c ∧
    (step s (adcEvent x)).capture = some ⟨s.nextEvent, x⟩ := by
  have hn : ¬ s.queue.length < capacity := by omega
  simp [acceptedWrite, droppedOnFull, adcEvent, step, nextCapture, adcReset, hf, hn, ha, hc, hsync]

def oneWordState : State Nat :=
  { queue := [⟨17, 73⟩], rdEn := true, nextEvent := 19, adcSync := releasedSync, dspSync := releasedSync }

/-- The successful last read is valid; the following empty read clears valid. -/
theorem drain_clears_valid :
    acceptedRead oneWordState dspEvent = some ⟨17, 73⟩ ∧
    acceptedRead (step oneWordState dspEvent) dspEvent = none ∧
    (step (step oneWordState dspEvent) dspEvent).valid = false ∧
    (step (step oneWordState dspEvent) dspEvent).dout = some ⟨17, 73⟩ := by decide

/-- Raw ADC reset asynchronously clears public valid and the FIFO output,
even without either clock edge. This replaces the stale-valid witness. -/
theorem adc_reset_clears_valid (s : State α) (e : Event α) (h : e.adcReset = true) :
    (step s e).valid = false ∧ (step s e).rdEn = false ∧
    (step s e).dout = none ∧ (step s e).queue = [] := by
  simp [step, nextValid, nextReadEnable, nextDout, nextQueue, dspReset, h]

/-- A simultaneous ADC reset/DSP edge samples the reset-empty formal FIFO. -/
theorem simultaneous_reset_snapshot :
    let s : State Nat := { queue := [⟨7, 9⟩], rdEn := true }
    let e : Event Nat := { adcReset := true, dsp := true }
    (step s e).rdEn = false ∧ (step s e).valid = false ∧
      acceptedRead s e = none ∧ flushedByReset s e = [⟨7, 9⟩] := by decide

/-- DSP reset clears public-valid registers, but does not reset the source FIFO. -/
theorem dsp_reset_separate :
    let s : State Nat := { queue := [⟨7, 9⟩], rdEn := true, armed := true, counter := 23, adcSync := releasedSync }
    let e : Event Nat := { dspReset := true }
    (step s e).queue = [⟨7, 9⟩] ∧ (step s e).armed = true ∧
      (step s e).counter = 23 ∧ (step s e).valid = false := by decide

/-- At a DSP clock with reset high, the old read enable still drives the FIFO. -/
theorem dsp_reset_clock_consumes :
    let s : State Nat := { queue := [⟨7, 9⟩], rdEn := true }
    let e : Event Nat := { dspReset := true, dsp := true }
    acceptedRead s e = some ⟨7, 9⟩ ∧ (step s e).queue = [] ∧
      (step s e).valid = false := by decide

/-- The actual input payload, indexed by global schedule-event identity. -/
def sourceAt : List (Event α) → Nat → Option α
  | [], _ => none
  | e :: _, 0 => e.adc
  | _ :: es, n + 1 => sourceAt es n

def Origins (source : Nat → Option α) (xs : List (Capture α)) : Prop :=
  ∀ c ∈ xs, source c.event = some c.payload

def StateOrigins (source : Nat → Option α) (s : State α) : Prop :=
  Origins source s.capture.toList ∧ Origins source s.queue ∧ Origins source s.dout.toList

theorem origins_append (source : Nat → Option α) (xs ys : List (Capture α))
    (hx : Origins source xs) (hy : Origins source ys) : Origins source (xs ++ ys) := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact hx c hc
  · exact hy c hc

theorem pop_origins (source : Nat → Option α) (q : List (Capture α)) (read : Bool)
    (h : Origins source q) :
    Origins source (pop q read).1.toList ∧ Origins source (pop q read).2 := by
  cases read <;> cases q <;> simp_all [pop, Origins]

theorem accepted_write_origins (source : Nat → Option α) (s : State α) (e : Event α)
    (h : Origins source s.capture.toList) : Origins source (acceptedWrite s e).toList := by
  unfold acceptedWrite
  split
  · exact h
  · simp [Origins]

theorem accepted_read_origins (source : Nat → Option α) (s : State α) (e : Event α)
    (h : Origins source s.queue) : Origins source (acceptedRead s e).toList := by
  cases hr : e.adcReset with
  | true => simp [acceptedRead, hr, Origins]
  | false => simpa [acceptedRead, hr] using (pop_origins source s.queue (e.dsp && s.rdEn) h).1

theorem state_origins_step (source : Nat → Option α) (s : State α) (e : Event α)
    (hs : StateOrigins source s) (he : source s.nextEvent = e.adc) :
    StateOrigins source (step s e) := by
  rcases hs with ⟨hc, hq, hd⟩
  constructor
  · cases hr : adcReset s e with
    | true => simp [step, nextCapture, hr, Origins]
    | false =>
      cases ha : e.adc with
      | none => simpa [step, nextCapture, hr, ha] using hc
      | some x => simpa [step, nextCapture, hr, ha, Origins] using he.trans ha
  cases hr : e.adcReset with
  | true => simp [step, nextQueue, nextDout, hr, Origins]
  | false =>
    constructor
    · simpa [step, nextQueue, hr] using origins_append source _ _
        (pop_origins source s.queue (e.dsp && s.rdEn) hq).2
        (accepted_write_origins source s e hc)
    · have ho := accepted_read_origins source s e hq
      cases ha : acceptedRead s e with
      | none => simpa [step, nextDout, hr, ha] using hd
      | some x => simpa [step, nextDout, hr, ha] using ho

def SourceAgrees (source : Nat → Option α) (start : Nat) (events : List (Event α)) : Prop :=
  ∀ n, source (start + n) = sourceAt events n

theorem runFrom_origins (source : Nat → Option α) (s : State α) (h : History α)
    (events : List (Event α)) (hs : StateOrigins source s)
    (he : SourceAgrees source s.nextEvent events) :
    StateOrigins source (runFrom s h events).1 := by
  induction events generalizing s h with
  | nil => exact hs
  | cons e es ih =>
    apply ih (step s e) (record h s e)
    · apply state_origins_step source s e hs
      simpa [sourceAt] using he 0
    · intro n
      simpa [step, sourceAt, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        using he (n + 1)

/-- Every modeled stored or delivered payload names the exact originating input event. -/
theorem run_origins (events : List (Event α)) : StateOrigins (sourceAt events) (run events) := by
  apply runFrom_origins
  · simp [StateOrigins, initial, Origins]
  · intro n
    simp [initial]

theorem delivered_origin (events : List (Event α)) (c : Capture α)
    (h : (run events).dout = some c) : sourceAt events c.event = some c.payload := by
  have ho := (run_origins events).2.2
  exact ho c (by simp [h])

def mapCapture (f : α → β) (c : Capture α) : Capture β := ⟨c.event, f c.payload⟩

def mapEvent (f : α → β) (e : Event α) : Event β where
  adc := e.adc.map f
  dsp := e.dsp
  adcReset := e.adcReset
  dspReset := e.dspReset

def mapState (f : α → β) (s : State α) : State β where
  nextEvent := s.nextEvent
  age := s.age
  counter := s.counter
  armed := s.armed
  capture := s.capture.map (mapCapture f)
  queue := s.queue.map (mapCapture f)
  dout := s.dout.map (mapCapture f)
  rdEn := s.rdEn
  valid := s.valid
  adcSync := s.adcSync
  dspSync := s.dspSync

def mapHistory (f : α → β) (h : History α) : History β where
  written := h.written.map (mapCapture f)
  retired := h.retired.map (mapCapture f)
  read := h.read.map (mapCapture f)
  flushed := h.flushed.map (mapCapture f)
  dropped := h.dropped.map (mapCapture f)

theorem pop_map (f : α → β) (q : List (Capture α)) (read : Bool) :
    pop (q.map (mapCapture f)) read =
      ((pop q read).1.map (mapCapture f), (pop q read).2.map (mapCapture f)) := by
  cases read <;> cases q <;> rfl

theorem acceptedWrite_map (f : α → β) (s : State α) (e : Event α) :
    acceptedWrite (mapState f s) (mapEvent f e) = (acceptedWrite s e).map (mapCapture f) := by
  cases ha : e.adc <;> simp [acceptedWrite, adcReset, mapState, mapEvent, ha]
  split <;> simp_all

theorem acceptedRead_map (f : α → β) (s : State α) (e : Event α) :
    acceptedRead (mapState f s) (mapEvent f e) = (acceptedRead s e).map (mapCapture f) := by
  cases hr : e.adcReset <;> simp [acceptedRead, mapState, mapEvent, pop_map, hr]

theorem step_map (f : α → β) (s : State α) (e : Event α) :
    step (mapState f s) (mapEvent f e) = mapState f (step s e) := by
  have hw := acceptedWrite_map f s e
  have hr := acceptedRead_map f s e
  cases ha : e.adc <;> cases hreset : e.adcReset <;>
    cases hd : e.dsp <;> cases hdr : e.dspReset <;>
    cases hp : acceptedRead s e <;>
    simp_all [step, mapState, mapEvent, nextAge, nextCounter, nextArmed, nextCapture,
      nextQueue, nextDout, nextReadEnable, nextValid, ha, hreset, hd, hdr,
      acceptedWrite_map, acceptedRead_map, pop_map, hp, mapCapture,
      Option.toList_map, List.map_append, adcReset, dspReset, fifoRead, resetSyncStep]
  all_goals split <;> simp_all [mapCapture]
  all_goals rfl

theorem record_map (f : α → β) (h : History α) (s : State α) (e : Event α) :
    record (mapHistory f h) (mapState f s) (mapEvent f e) = mapHistory f (record h s e) := by
  by_cases hroom : s.queue.length < capacity <;>
    by_cases hfull : capacity ≤ s.queue.length <;>
    cases hs : s.armed <;> cases ha : e.adc <;> cases hr : e.adcReset <;>
    simp [record, mapHistory, mapState, mapEvent, acceptedWrite_map, acceptedRead_map,
      flushedByReset, droppedOnFull, acceptedWrite, acceptedRead, pop_map,
      hr, ha, hs, hroom, hfull, Option.toList_map, List.map_append, adcReset]
  all_goals split <;> simp_all [Option.toList_map]

theorem runFrom_map (f : α → β) (s : State α) (h : History α) (events : List (Event α)) :
    runFrom (mapState f s) (mapHistory f h) (events.map (mapEvent f)) =
      (mapState f (runFrom s h events).1, mapHistory f (runFrom s h events).2) := by
  induction events generalizing s h with
  | nil => rfl
  | cons e es ih =>
    simpa only [List.map_cons, runFrom, step_map, record_map] using
      ih (step s e) (record h s e)

/-- Numeric conversion composes with every legal interleaving and reset history. -/
theorem run_map (f : α → β) (events : List (Event α)) :
    run (events.map (mapEvent f)) = mapState f (run events) := by
  have h := congrArg Prod.fst (runFrom_map f (initial : State α) {} events)
  simpa [run, mapState, mapHistory, initial] using h

theorem history_map (f : α → β) (events : List (Event α)) :
    history (events.map (mapEvent f)) = mapHistory f (history events) := by
  have h := congrArg Prod.snd (runFrom_map f (initial : State α) {} events)
  simpa [history, mapState, mapHistory, initial] using h

theorem sourceAt_map (f : α → β) (events : List (Event α)) (n : Nat) :
    sourceAt (events.map (mapEvent f)) n = (sourceAt events n).map f := by
  induction events generalizing n with
  | nil => rfl
  | cons e es ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n

def Before (n : Nat) (xs : List (Capture α)) : Prop :=
  ∀ c ∈ xs, c.event < n

def StrictSources : List (Capture α) → Prop
  | [] => True
  | c :: cs => (∀ d ∈ cs, c.event < d.event) ∧ StrictSources cs

def SourceOrder (s : State α) (h : History α) : Prop :=
  StrictSources h.written ∧ Before s.nextEvent h.written ∧
    ∀ c, s.capture = some c → c.event < s.nextEvent ∧ Before c.event h.written

def IdentityContract (s : State α) (h : History α) : Prop :=
  SourceOrder s h ∧ StrictSources h.read ∧ ∀ c ∈ h.read, c ∈ h.retired

theorem before_mono (xs : List (Capture α)) (m n : Nat)
    (h : Before m xs) (hm : m ≤ n) : Before n xs := by
  intro c hc
  have := h c hc
  omega

theorem before_append (xs ys : List (Capture α)) (n : Nat)
    (hx : Before n xs) (hy : Before n ys) : Before n (xs ++ ys) := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact hx c hc
  · exact hy c hc

theorem strict_append_one (xs : List (Capture α)) (c : Capture α)
    (hs : StrictSources xs) (hb : Before c.event xs) : StrictSources (xs ++ [c]) := by
  induction xs with
  | nil => simp [StrictSources]
  | cons a as ih =>
    rcases hs with ⟨ha, hs⟩
    constructor
    · intro d hd
      rcases List.mem_append.mp hd with hd | hd
      · exact ha d hd
      · have he : d = c := by simpa using hd
        subst d
        exact hb a (by simp)
    · apply ih hs
      intro d hd
      exact hb d (by simp [hd])

theorem strict_split (xs ys : List (Capture α)) (h : StrictSources (xs ++ ys)) :
    StrictSources xs ∧ StrictSources ys ∧
      ∀ a ∈ xs, ∀ b ∈ ys, a.event < b.event := by
  induction xs with
  | nil => simpa [StrictSources] using h
  | cons a as ih =>
    rcases h with ⟨ha, ht⟩
    rcases ih ht with ⟨hx, hy, hc⟩
    refine ⟨⟨?_, hx⟩, hy, ?_⟩
    · intro d hd
      exact ha d (List.mem_append.mpr (Or.inl hd))
    · intro d hd b hb
      rcases List.mem_cons.mp hd with hd | hd
      · subst d
        exact ha b (List.mem_append.mpr (Or.inr hb))
      · exact hc d hd b hb

theorem strict_source_nodup (xs : List (Capture α)) (h : StrictSources xs) :
    (xs.map Capture.event).Nodup := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    rcases h with ⟨ha, ht⟩
    simp only [List.map_cons, List.nodup_cons]
    constructor
    · intro hm
      rcases List.mem_map.mp hm with ⟨b, hb, he⟩
      have := ha b hb
      omega
    · exact ih ht

theorem accepted_write_capture (s : State α) (e : Event α) (c : Capture α)
    (h : acceptedWrite s e = some c) : s.capture = some c := by
  unfold acceptedWrite at h
  split at h
  · exact h
  · contradiction

theorem pop_member (q : List (Capture α)) (read : Bool) (c : Capture α)
    (h : (pop q read).1 = some c) : c ∈ q := by
  cases read with
  | false => simp [pop] at h
  | true =>
    cases q with
    | nil => simp [pop] at h
    | cons a as =>
      have he : a = c := by simpa [pop] using h
      subst c
      simp

theorem accepted_read_member (s : State α) (e : Event α) (c : Capture α)
    (h : acceptedRead s e = some c) : c ∈ s.queue := by
  unfold acceptedRead at h
  split at h
  · contradiction
  · exact pop_member s.queue (e.dsp && s.rdEn) c h

theorem source_order_step (s : State α) (h : History α) (e : Event α)
    (ho : SourceOrder s h) : SourceOrder (step s e) (record h s e) := by
  rcases ho with ⟨hs, hb, hc⟩
  cases hr : adcReset s e with
  | true =>
    have hw : acceptedWrite s e = none := by simp [acceptedWrite, hr]
    have hb' := before_mono h.written s.nextEvent (s.nextEvent + 1) hb (by omega)
    simpa [SourceOrder, step, record, nextCapture, hr, hw] using And.intro hs hb'
  | false =>
    cases ha : e.adc with
    | none =>
      have hw : acceptedWrite s e = none := no_adc_no_write s e ha
      have hb' := before_mono h.written s.nextEvent (s.nextEvent + 1) hb (by omega)
      have hc' : ∀ c, s.capture = some c →
          c.event < s.nextEvent + 1 ∧ Before c.event h.written := by
        intro c he
        have hh := hc c he
        exact ⟨by omega, hh.2⟩
      simpa [SourceOrder, step, record, nextCapture, hr, ha, hw] using
        And.intro hs (And.intro hb' hc')
    | some x =>
      have hs' : StrictSources (record h s e).written ∧
          Before s.nextEvent (record h s e).written := by
        cases hw : acceptedWrite s e with
        | none => simpa [record, hw] using And.intro hs hb
        | some c =>
          have hh := hc c (accepted_write_capture s e c hw)
          have hb' : Before s.nextEvent [c] := by
            intro d hd
            have he : d = c := by simpa using hd
            subst d
            exact hh.1
          simpa [record, hw] using And.intro (strict_append_one h.written c hs hh.2)
            (before_append h.written [c] s.nextEvent hb hb')
      refine ⟨hs'.1, before_mono _ _ _ hs'.2 (by simp [step]), ?_⟩
      intro c he
      have he' : c = ⟨s.nextEvent, x⟩ := by
        have hh : some (Capture.mk s.nextEvent x) = some c := by
          simpa [step, nextCapture, hr, ha] using he
        exact (Option.some.inj hh).symm
      subst c
      exact ⟨by simp [step], hs'.2⟩

theorem identity_step (s : State α) (h : History α) (e : Event α)
    (hc : Conserves s h) (hi : IdentityContract s h) :
    IdentityContract (step s e) (record h s e) := by
  rcases hi with ⟨ho, hr, hm⟩
  refine ⟨source_order_step s h e ho, ?_, ?_⟩
  · cases he : acceptedRead s e with
    | none => simpa [record, he] using hr
    | some c =>
      have hs : StrictSources (h.retired ++ s.queue) := by
        rw [← hc.1]
        exact ho.1
      have hall := (strict_split h.retired s.queue hs).2.2
      have hb : Before c.event h.read := by
        intro a ha
        exact hall a (hm a ha) c (accepted_read_member s e c he)
      simpa [record, he] using strict_append_one h.read c hr hb
  · intro c hmem
    change c ∈ h.read ++ (acceptedRead s e).toList at hmem
    change c ∈ (h.retired ++ (acceptedRead s e).toList) ++ flushedByReset s e
    apply List.mem_append.mpr
    left
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact List.mem_append.mpr (Or.inl (hm c hmem))
    · exact List.mem_append.mpr (Or.inr hmem)

theorem runFrom_identity (s : State α) (h : History α) (events : List (Event α))
    (hc : Conserves s h) (hi : IdentityContract s h) :
    IdentityContract (runFrom s h events).1 (runFrom s h events).2 := by
  induction events generalizing s h with
  | nil => exact hi
  | cons e es ih =>
    exact ih (step s e) (record h s e)
      (conserves_step s h e hc) (identity_step s h e hc hi)

/-- Accepted writes and accepted reads retain strict source-event order. -/
theorem run_identity (events : List (Event α)) : IdentityContract (run events) (history events) := by
  apply runFrom_identity
  · simp [Conserves, initial]
  · simp [IdentityContract, SourceOrder, StrictSources, Before, initial]

theorem run_no_duplicate_source (events : List (Event α)) :
    ((history events).written.map Capture.event).Nodup ∧
      ((history events).read.map Capture.event).Nodup := by
  exact ⟨strict_source_nodup _ (run_identity events).1.1,
    strict_source_nodup _ (run_identity events).2.1⟩

theorem run_fifo_source_order (events : List (Event α)) :
    StrictSources (history events).retired ∧ StrictSources (run events).queue ∧
      ∀ a ∈ (history events).retired, ∀ b ∈ (run events).queue, a.event < b.event := by
  have hs : StrictSources ((history events).retired ++ (run events).queue) := by
    rw [← (run_invariants events).2.2.1]
    exact (run_identity events).1.1
  exact strict_split _ _ hs

theorem startup_zero :
    (run (List.replicate 19 (adcEvent 0))).armed = true ∧
    (run (List.replicate 19 (adcEvent 0))).queue = [] ∧
    (run (List.replicate 20 (adcEvent 0))).queue = [⟨18, 0⟩] := by decide

/-- Two reset-release edges precede startup: raw edge nineteen arms writes;
raw edge twenty admits the capture from event eighteen. -/
theorem startup_first_write (x : α) :
    (run (List.replicate 19 (adcEvent x))).armed = true ∧
    (run (List.replicate 19 (adcEvent x))).queue = [] ∧
    (run (List.replicate 20 (adcEvent x))).queue = [⟨18, x⟩] := by
  have hm (n : Nat) : run (List.replicate n (adcEvent x)) =
      mapState (fun _ : Nat => x) (run (List.replicate n (adcEvent 0))) := by
    simpa [mapEvent, adcEvent] using
      (run_map (fun _ : Nat => x) (List.replicate n (adcEvent 0)))
  rw [hm 19, hm 20]
  constructor
  · exact startup_zero.1
  constructor
  · change ((run (List.replicate 19 (adcEvent (0 : Nat)))).queue.map
      (mapCapture (fun _ : Nat => x))) = []
    rw [startup_zero.2.1]
    rfl
  · change ((run (List.replicate 20 (adcEvent (0 : Nat)))).queue.map
      (mapCapture (fun _ : Nat => x))) = [⟨18, x⟩]
    rw [startup_zero.2.2]
    rfl

def reachableDrain : List (Event Nat) :=
  List.replicate 20 (adcEvent 73) ++ List.replicate 5 dspEvent

/-- A reachable startup/drain execution delivers its sole event once and
clears public valid on the next empty read, after both reset synchronizers release. -/
theorem reachable_drain_valid :
    (run reachableDrain).valid = false ∧ (run reachableDrain).dout = some ⟨18, 73⟩ ∧
      (history reachableDrain).read = [⟨18, 73⟩] ∧
      acceptedRead (run (List.replicate 20 (adcEvent 73) ++ List.replicate 4 dspEvent))
        dspEvent = none := by decide

theorem runFrom_conserves (s : State α) (h : History α) (events : List (Event α))
    (hc : Conserves s h) : Conserves (runFrom s h events).1 (runFrom s h events).2 := by
  induction events generalizing s h with
  | nil => exact hc
  | cons e es ih => exact ih (step s e) (record h s e) (conserves_step s h e hc)

theorem service_history (s : State α) (h : History α) (n : Nat)
    (he : h.retired = h.read) :
    (runFrom s h (List.replicate n dspEvent)).2.written = h.written ∧
      (runFrom s h (List.replicate n dspEvent)).2.retired =
        (runFrom s h (List.replicate n dspEvent)).2.read := by
  induction n generalizing s h with
  | zero => exact ⟨rfl, he⟩
  | succ n ih =>
    have he' : (record h s dspEvent).retired = (record h s dspEvent).read := by
      simp [record, dspEvent, flushedByReset, he]
    simpa [List.replicate_succ, runFrom, record, dspEvent, acceptedWrite, flushedByReset]
      using ih (step s dspEvent) (record h s dspEvent) he'

/-- Every queued event is delivered exactly once and in order under the explicit finite service schedule. -/
theorem service_delivers_queue (s : State α) :
    (runFrom s { written := s.queue }
      (List.replicate (s.queue.length + 3) dspEvent)).2.read = s.queue := by
  have hc : Conserves s ({ written := s.queue } : History α) := by simp [Conserves]
  have hf := runFrom_conserves s { written := s.queue }
    (List.replicate (s.queue.length + 3) dspEvent) hc
  have hh := service_history s { written := s.queue } (s.queue.length + 3) rfl
  have hq : (runFrom s ({ written := s.queue } : History α)
      (List.replicate (s.queue.length + 3) dspEvent)).1.queue = [] := by
    rw [service_runFrom]
    exact service_drain s
  have he := hf.1
  rw [hq, List.append_nil, hh.1, hh.2] at he
  exact he.symm

end Casper.RedPitayaAdc.Control
