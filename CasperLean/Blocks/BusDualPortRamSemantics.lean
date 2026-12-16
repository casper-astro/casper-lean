import Std

/-!
# Dual-port RAM primitive and independent event-history contract

Each primitive stores individual bits, so unequal A/B widths refer to the same
underlying memory. Both reads observe the memory before this clock's writes.
Two enabled writes to overlapping bit addresses invalidate the overlapping
stored bits and both read responses; there is no invented port priority.
Positive-latency registers advance independently on their port's enable.

This is an explicit resolved primitive model, not a proof of a vendor model.
`none` at a pipeline output denotes unfilled model state; `Cell.value = none`
denotes an invalid/unknown bit. Those conventions are distinct from physical
power-up values, Simulink NaN, and the absence of an optional public port.
-/

namespace Casper.BusDualPortRam

abbrev WireWord (width : Nat) := Fin width → Bool

inductive BitOrigin where
  | initialized (address : Nat)
  | writeA (clock : Nat) (source : Option Nat) (bit : Nat)
  | writeB (clock : Nat) (source : Option Nat) (bit : Nat)
  | collision (clock : Nat)
  deriving Repr, DecidableEq

structure Cell where
  value : Option Bool
  origin : BitOrigin
  deriving Repr, DecidableEq

def initializedMemory (bits : Nat → Bool) : Nat → Cell :=
  fun address => ⟨some (bits address), .initialized address⟩

structure PortPins (width : Nat) where
  address : Nat
  data : WireWord width
  write : Bool
  enable : Bool
  addressCycle : Option Nat
  dataCycle : Option Nat
  writeCycle : Option Nat
  enableCycle : Option Nat

structure RamPins (widthA widthB : Nat) where
  clock : Nat
  a : PortPins widthA
  b : PortPins widthB

def bitBase {width : Nat} (pins : PortPins width) : Nat := pins.address * width

def covers {width : Nat} (pins : PortPins width) (address : Nat) : Bool :=
  pins.enable && pins.write && decide (bitBase pins ≤ address ∧ address < bitBase pins + width)

def pinBit {width : Nat} (pins : PortPins width) (index : Nat) : Bool :=
  if h : index < width then pins.data ⟨index, h⟩ else false

def newCellA {wa wb : Nat} (pins : RamPins wa wb) (address : Nat) : Cell :=
  ⟨some (pinBit pins.a (address - bitBase pins.a)),
    .writeA pins.clock pins.a.dataCycle (address - bitBase pins.a)⟩

def newCellB {wa wb : Nat} (pins : RamPins wa wb) (address : Nat) : Cell :=
  ⟨some (pinBit pins.b (address - bitBase pins.b)),
    .writeB pins.clock pins.b.dataCycle (address - bitBase pins.b)⟩

def invalidCell (clock : Nat) : Cell := ⟨none, .collision clock⟩

def storeA {wa wb : Nat} (pins : RamPins wa wb) (memory : Nat → Cell) : Nat → Cell :=
  fun address => if covers pins.a address then newCellA pins address else memory address

def storeB {wa wb : Nat} (pins : RamPins wa wb) (memory : Nat → Cell) : Nat → Cell :=
  fun address => if covers pins.b address then newCellB pins address else memory address

/-- Executable implementation: two functional stores followed by explicit
conflict invalidation. Its contract below uses independent newest-write search. -/
def updateMemory {wa wb : Nat} (pins : RamPins wa wb) (memory : Nat → Cell) : Nat → Cell :=
  fun address => if covers pins.a address && covers pins.b address then
    invalidCell pins.clock else storeB pins (storeA pins memory) address

def writeCollision {wa wb : Nat} (pins : RamPins wa wb) : Bool :=
  pins.a.enable && pins.a.write && pins.b.enable && pins.b.write &&
    decide (bitBase pins.a < bitBase pins.b + wb ∧ bitBase pins.b < bitBase pins.a + wa)

structure ReadIdentity where
  clock : Nat
  address : Nat
  addressCycle : Option Nat
  dataCycle : Option Nat
  writeCycle : Option Nat
  enableCycle : Option Nat
  deriving Repr, DecidableEq

structure ReadResponse where
  identity : ReadIdentity
  /-- Least-significant bit first within this RAM word. -/
  cells : List Cell
  collision : Bool
  deriving Repr, DecidableEq

def identityOf {w : Nat} (clock : Nat) (port : PortPins w) : ReadIdentity :=
  ⟨clock, port.address, port.addressCycle, port.dataCycle, port.writeCycle, port.enableCycle⟩

def readA {wa wb : Nat} (memory : Nat → Cell) (pins : RamPins wa wb) : ReadResponse :=
  { identity := identityOf pins.clock pins.a
    cells := (List.range wa).map (fun i => if writeCollision pins then invalidCell pins.clock
      else memory (bitBase pins.a + i))
    collision := writeCollision pins }

def readB {wa wb : Nat} (memory : Nat → Cell) (pins : RamPins wa wb) : ReadResponse :=
  { identity := identityOf pins.clock pins.b
    cells := (List.range wb).map (fun i => if writeCollision pins then invalidCell pins.clock
      else memory (bitBase pins.b + i))
    collision := writeCollision pins }

structure RamState where
  memory : Nat → Cell
  pipeA : List ReadResponse
  pipeB : List ReadResponse

def initialState (memory : Nat → Cell) : RamState := ⟨memory, [], []⟩

def step {wa wb : Nat} (latency : Nat) (state : RamState) (pins : RamPins wa wb) : RamState :=
  { memory := updateMemory pins state.memory
    pipeA := if pins.a.enable then (readA state.memory pins :: state.pipeA).take latency else state.pipeA
    pipeB := if pins.b.enable then (readB state.memory pins :: state.pipeB).take latency else state.pipeB }

def run {wa wb : Nat} (latency : Nat) (initial : Nat → Cell)
    (events : Nat → RamPins wa wb) : Nat → RamState
  | 0 => initialState initial
  | t + 1 => step latency (run latency initial events t) (events t)

/-- Observation precedes the current clock's state transition. -/
def outputA {wa wb : Nat} (latency : Nat) (state : RamState)
    (pins : RamPins wa wb) : Option ReadResponse :=
  if latency = 0 then some (readA state.memory pins) else state.pipeA[latency - 1]?

def outputB {wa wb : Nat} (latency : Nat) (state : RamState)
    (pins : RamPins wa wb) : Option ReadResponse :=
  if latency = 0 then some (readB state.memory pins) else state.pipeB[latency - 1]?

/-- History specification: scan most-recent events first for this bit's
latest effective write, retaining the initialization if no event touches it.
It is independent of the store/queue state machine only: it reuses `covers`,
`newCellA`/`newCellB` and `invalidCell`, with the same branch structure as
`updateMemory`, so a defect in those shared definitions is not detected. -/
def historyCell {wa wb : Nat} (initial : Nat → Cell) : List (RamPins wa wb) → Nat → Cell
  | [], address => initial address
  | event :: older, address =>
    if covers event.a address then
      if covers event.b address then invalidCell event.clock else newCellA event address
    else if covers event.b address then newCellB event address
    else historyCell initial older address

def specifiedReadA {wa wb : Nat} (initial : Nat → Cell)
    (older : List (RamPins wa wb)) (event : RamPins wa wb) : ReadResponse :=
  { identity := ⟨event.clock, event.a.address, event.a.addressCycle, event.a.dataCycle,
      event.a.writeCycle, event.a.enableCycle⟩
    cells := (List.range wa).map (fun i =>
      if writeCollision event then ⟨none, .collision event.clock⟩
      else historyCell initial older (event.a.address * wa + i))
    collision := writeCollision event }

def specifiedReadB {wa wb : Nat} (initial : Nat → Cell)
    (older : List (RamPins wa wb)) (event : RamPins wa wb) : ReadResponse :=
  { identity := ⟨event.clock, event.b.address, event.b.addressCycle, event.b.dataCycle,
      event.b.writeCycle, event.b.enableCycle⟩
    cells := (List.range wb).map (fun i =>
      if writeCollision event then ⟨none, .collision event.clock⟩
      else historyCell initial older (event.b.address * wb + i))
    collision := writeCollision event }

def readLogA {wa wb : Nat} (initial : Nat → Cell) : List (RamPins wa wb) → List ReadResponse
  | [] => []
  | event :: older => if event.a.enable then
      specifiedReadA initial older event :: readLogA initial older else readLogA initial older

def readLogB {wa wb : Nat} (initial : Nat → Cell) : List (RamPins wa wb) → List ReadResponse
  | [] => []
  | event :: older => if event.b.enable then
      specifiedReadB initial older event :: readLogB initial older else readLogB initial older

def eventHistory {wa wb : Nat} (events : Nat → RamPins wa wb) : Nat → List (RamPins wa wb)
  | 0 => []
  | t + 1 => events t :: eventHistory events t

def specifiedOutputA {wa wb : Nat} (latency : Nat) (initial : Nat → Cell)
    (history : List (RamPins wa wb)) (now : RamPins wa wb) : Option ReadResponse :=
  if latency = 0 then some (specifiedReadA initial history now)
  else (readLogA initial history)[latency - 1]?

def specifiedOutputB {wa wb : Nat} (latency : Nat) (initial : Nat → Cell)
    (history : List (RamPins wa wb)) (now : RamPins wa wb) : Option ReadResponse :=
  if latency = 0 then some (specifiedReadB initial history now)
  else (readLogB initial history)[latency - 1]?

theorem update_history_cell {wa wb : Nat} (initial : Nat → Cell)
    (older : List (RamPins wa wb)) (event : RamPins wa wb) (address : Nat) :
    updateMemory event (historyCell initial older) address =
      historyCell initial (event :: older) address := by
  cases ha : covers event.a address <;> cases hb : covers event.b address <;>
    simp [updateMemory, storeA, storeB, historyCell, ha, hb]

theorem readA_history {wa wb : Nat} (initial : Nat → Cell)
    (older : List (RamPins wa wb)) (event : RamPins wa wb) :
    readA (historyCell initial older) event = specifiedReadA initial older event := rfl

theorem readB_history {wa wb : Nat} (initial : Nat → Cell)
    (older : List (RamPins wa wb)) (event : RamPins wa wb) :
    readB (historyCell initial older) event = specifiedReadB initial older event := rfl

theorem take_cons_take {A : Type} (xs : List A) (x : A) (n : Nat) :
    (x :: xs.take n).take n = (x :: xs).take n := by
  cases n with
  | zero => rfl
  | succ n => simp [List.take_take, Nat.min_eq_left (Nat.le_succ n)]

def StateContract {wa wb : Nat} (latency : Nat) (initial : Nat → Cell)
    (history : List (RamPins wa wb)) (state : RamState) : Prop :=
  state.memory = historyCell initial history ∧
  state.pipeA = (readLogA initial history).take latency ∧
  state.pipeB = (readLogB initial history).take latency

theorem initial_state_contract {wa wb : Nat} (latency : Nat) (initial : Nat → Cell) :
    StateContract (wa := wa) (wb := wb) latency initial [] (initialState initial) := by
  simp [StateContract, initialState, historyCell, readLogA, readLogB]

/-- Internal child obligations are discharged here; correctness is not a
field required from the caller. Both ports may enable/write simultaneously. -/
theorem step_preserves_contract {wa wb : Nat} (latency : Nat) (initial : Nat → Cell)
    (history : List (RamPins wa wb)) (state : RamState) (event : RamPins wa wb)
    (h : StateContract latency initial history state) :
    StateContract latency initial (event :: history) (step latency state event) := by
  rcases h with ⟨hm, ha, hb⟩
  refine ⟨?_, ?_, ?_⟩
  · funext address
    simpa only [step, hm] using update_history_cell initial history event address
  · cases hen : event.a.enable <;>
      simp [step, readLogA, hen, ha, hm, readA_history, take_cons_take]
  · cases hen : event.b.enable <;>
      simp [step, readLogB, hen, hb, hm, readB_history, take_cons_take]

/-- Arbitrary finite prefixes of an unbounded trace, with every cell and both
enabled pipelines characterized independently. There is no history restriction. -/
theorem run_refines_history {wa wb : Nat} (latency : Nat) (initial : Nat → Cell)
    (events : Nat → RamPins wa wb) (time : Nat) :
    StateContract latency initial (eventHistory events time) (run latency initial events time) := by
  induction time with
  | zero => exact initial_state_contract latency initial
  | succ t ih => exact step_preserves_contract latency initial _ _ _ ih

theorem lookup_take {A : Type} (xs : List A) (bound index : Nat) (h : index < bound) :
    (xs.take bound)[index]? = xs[index]? := by
  induction bound generalizing xs index with
  | zero => omega
  | succ bound ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      cases index with
      | zero => rfl
      | succ index => simpa using ih xs index (by omega)

theorem run_outputA_exact {wa wb : Nat} (latency : Nat) (initial : Nat → Cell)
    (events : Nat → RamPins wa wb) (time : Nat) :
    outputA latency (run latency initial events time) (events time) =
      specifiedOutputA latency initial (eventHistory events time) (events time) := by
  obtain ⟨hm, ha, _⟩ := run_refines_history latency initial events time
  by_cases hz : latency = 0
  · subst latency
    simp [outputA, specifiedOutputA, hm, readA_history]
  · simp only [outputA, specifiedOutputA, hz, ↓reduceIte, ha]
    exact lookup_take _ latency (latency - 1) (by omega)

theorem run_outputB_exact {wa wb : Nat} (latency : Nat) (initial : Nat → Cell)
    (events : Nat → RamPins wa wb) (time : Nat) :
    outputB latency (run latency initial events time) (events time) =
      specifiedOutputB latency initial (eventHistory events time) (events time) := by
  obtain ⟨hm, _, hb⟩ := run_refines_history latency initial events time
  by_cases hz : latency = 0
  · subst latency
    simp [outputB, specifiedOutputB, hm, readB_history]
  · simp only [outputB, specifiedOutputB, hz, ↓reduceIte, hb]
    exact lookup_take _ latency (latency - 1) (by omega)

theorem read_shape {wa wb : Nat} (memory : Nat → Cell) (pins : RamPins wa wb) :
    (readA memory pins).cells.length = wa ∧ (readB memory pins).cells.length = wb := by
  simp [readA, readB]

theorem disabled_ports_hold {wa wb : Nat} (latency : Nat) (state : RamState)
    (pins : RamPins wa wb) (ha : pins.a.enable = false) (hb : pins.b.enable = false) :
    step latency state pins = state := by
  have hm : updateMemory pins state.memory = state.memory := by
    funext address
    simp [updateMemory, storeA, storeB, covers, ha, hb]
  cases state
  simp [step, ha, hb, hm]

theorem portA_pipeline_stall {wa wb : Nat} (latency : Nat) (state : RamState)
    (pins : RamPins wa wb) (h : pins.a.enable = false) :
    (step latency state pins).pipeA = state.pipeA := by simp [step, h]

theorem portB_pipeline_stall {wa wb : Nat} (latency : Nat) (state : RamState)
    (pins : RamPins wa wb) (h : pins.b.enable = false) :
    (step latency state pins).pipeB = state.pipeB := by simp [step, h]

theorem simultaneous_collision_invalidates_cell {wa wb : Nat} (memory : Nat → Cell)
    (pins : RamPins wa wb) (address : Nat)
    (ha : covers pins.a address = true) (hb : covers pins.b address = true) :
    (updateMemory pins memory address).value = none ∧
    (updateMemory pins memory address).origin = .collision pins.clock := by
  simp [updateMemory, ha, hb, invalidCell]

theorem unaddressed_cell_preserved {wa wb : Nat} (memory : Nat → Cell)
    (pins : RamPins wa wb) (address : Nat)
    (ha : covers pins.a address = false) (hb : covers pins.b address = false) :
    updateMemory pins memory address = memory address := by
  simp [updateMemory, storeA, storeB, ha, hb]

theorem single_writerA_exact {wa wb : Nat} (memory : Nat → Cell)
    (pins : RamPins wa wb) (address : Nat)
    (ha : covers pins.a address = true) (hb : covers pins.b address = false) :
    updateMemory pins memory address = newCellA pins address := by
  simp [updateMemory, storeA, storeB, ha, hb]

theorem single_writerB_exact {wa wb : Nat} (memory : Nat → Cell)
    (pins : RamPins wa wb) (address : Nat)
    (ha : covers pins.a address = false) (hb : covers pins.b address = true) :
    updateMemory pins memory address = newCellB pins address := by
  simp [updateMemory, storeB, ha, hb]

theorem readLogA_identity {wa wb : Nat} (initial : Nat → Cell)
    (history : List (RamPins wa wb)) :
    (readLogA initial history).map (fun r => r.identity.clock) =
      (history.filter (fun e => e.a.enable)).map (fun e => e.clock) := by
  induction history with
  | nil => rfl
  | cons event older ih =>
    cases h : event.a.enable <;> simp [readLogA, specifiedReadA, h, ih]

theorem readLogB_identity {wa wb : Nat} (initial : Nat → Cell)
    (history : List (RamPins wa wb)) :
    (readLogB initial history).map (fun r => r.identity.clock) =
      (history.filter (fun e => e.b.enable)).map (fun e => e.clock) := by
  induction history with
  | nil => rfl
  | cons event older ih =>
    cases h : event.b.enable <;> simp [readLogB, specifiedReadB, h, ih]

theorem readLogA_count {wa wb : Nat} (initial : Nat → Cell)
    (history : List (RamPins wa wb)) :
    (readLogA initial history).length = (history.filter (fun e => e.a.enable)).length := by
  have h := congrArg List.length (readLogA_identity initial history)
  simpa using h

theorem readLogB_count {wa wb : Nat} (initial : Nat → Cell)
    (history : List (RamPins wa wb)) :
    (readLogB initial history).length = (history.filter (fun e => e.b.enable)).length := by
  have h := congrArg List.length (readLogB_identity initial history)
  simpa using h

theorem lookup_exists {A : Type} (xs : List A) (index : Nat) (h : index < xs.length) :
    ∃ x, xs[index]? = some x := by
  induction xs generalizing index with
  | nil => simp at h
  | cons x xs ih =>
    cases index with
    | zero => exact ⟨x, rfl⟩
    | succ index =>
      obtain ⟨value, hv⟩ := ih index (by simpa using h)
      exact ⟨value, by simpa using hv⟩

theorem portA_service_progress {wa wb : Nat} (latency : Nat) (hl : 0 < latency)
    (initial : Nat → Cell) (events : Nat → RamPins wa wb) (time : Nat)
    (service : latency ≤ ((eventHistory events time).filter (fun e => e.a.enable)).length) :
    ∃ response, outputA latency (run latency initial events time) (events time) = some response := by
  rw [run_outputA_exact]
  simp only [specifiedOutputA, Nat.ne_of_gt hl, ↓reduceIte]
  apply lookup_exists
  rw [readLogA_count]
  omega

theorem portB_service_progress {wa wb : Nat} (latency : Nat) (hl : 0 < latency)
    (initial : Nat → Cell) (events : Nat → RamPins wa wb) (time : Nat)
    (service : latency ≤ ((eventHistory events time).filter (fun e => e.b.enable)).length) :
    ∃ response, outputB latency (run latency initial events time) (events time) = some response := by
  rw [run_outputB_exact]
  simp only [specifiedOutputB, Nat.ne_of_gt hl, ↓reduceIte]
  apply lookup_exists
  rw [readLogB_count]
  omega

theorem selected_event_identityA {wa wb : Nat} (latency : Nat) (hl : 0 < latency)
    (initial : Nat → Cell) (events : Nat → RamPins wa wb) (time : Nat) :
    (outputA latency (run latency initial events time) (events time)).map
      (fun response => response.identity.clock) =
      (((eventHistory events time).filter (fun e => e.a.enable)).map
        (fun event => event.clock))[latency - 1]? := by
  rw [run_outputA_exact]
  simp only [specifiedOutputA, Nat.ne_of_gt hl, ↓reduceIte]
  rw [← List.getElem?_map, readLogA_identity]

theorem selected_event_identityB {wa wb : Nat} (latency : Nat) (hl : 0 < latency)
    (initial : Nat → Cell) (events : Nat → RamPins wa wb) (time : Nat) :
    (outputB latency (run latency initial events time) (events time)).map
      (fun response => response.identity.clock) =
      (((eventHistory events time).filter (fun e => e.b.enable)).map
        (fun event => event.clock))[latency - 1]? := by
  rw [run_outputB_exact]
  simp only [specifiedOutputB, Nat.ne_of_gt hl, ↓reduceIte]
  rw [← List.getElem?_map, readLogB_identity]

theorem history_length {wa wb : Nat} (events : Nat → RamPins wa wb) (time : Nat) :
    (eventHistory events time).length = time := by
  induction time with
  | zero => rfl
  | succ t ih => simp [eventHistory, ih]

theorem history_clock_bound {wa wb : Nat} (events : Nat → RamPins wa wb)
    (hclock : ∀ t, (events t).clock = t) (time : Nat) :
    ∀ event ∈ eventHistory events time, event.clock < time := by
  induction time with
  | zero => simp [eventHistory]
  | succ t ih =>
    intro event he
    simp only [eventHistory, List.mem_cons] at he
    rcases he with rfl | he
    · rw [hclock]
      omega
    · have := ih event he
      omega

theorem history_clock_order {wa wb : Nat} (events : Nat → RamPins wa wb)
    (hclock : ∀ t, (events t).clock = t) (time : Nat) :
    ((eventHistory events time).map (fun event => event.clock)).Pairwise
      (fun newer older => older < newer) := by
  induction time with
  | zero => simp [eventHistory]
  | succ t ih =>
    simp only [eventHistory, List.map_cons, List.pairwise_cons]
    refine ⟨?_, ih⟩
    intro clock hmem
    obtain ⟨event, he, hvalue⟩ := List.mem_map.mp hmem
    have hb := history_clock_bound events hclock t event he
    rw [hclock]
    omega

theorem filtered_clocks_order {wa wb : Nat} (history : List (RamPins wa wb))
    (select : RamPins wa wb → Bool)
    (h : (history.map (fun event => event.clock)).Pairwise (fun newer older => older < newer)) :
    ((history.filter select).map (fun event => event.clock)).Pairwise
      (fun newer older => older < newer) := by
  induction history with
  | nil => simp
  | cons event older ih =>
    have hh := List.pairwise_cons.mp h
    cases hs : select event
    · simpa [hs] using ih hh.2
    · simp only [List.filter_cons, hs, ↓reduceIte, List.map_cons, List.pairwise_cons]
      refine ⟨?_, ih hh.2⟩
      intro clock hclock
      obtain ⟨earlier, he, hv⟩ := List.mem_map.mp hclock
      exact hh.1 clock (List.mem_map.mpr ⟨earlier, (List.mem_filter.mp he).1, hv⟩)

theorem strict_order_nodup (clocks : List Nat)
    (h : clocks.Pairwise (fun newer older => older < newer)) : clocks.Nodup := by
  induction clocks with
  | nil => simp
  | cons clock older ih =>
    obtain ⟨hb, ht⟩ := List.pairwise_cons.mp h
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      have := hb clock hm
      omega
    · exact ih ht

/-- Every enabled read appears once, in order, even for identical payloads
and addresses. Repeated observations of a held output are not new events. -/
theorem read_identity_no_loss_duplication_reordering {wa wb : Nat} (initial : Nat → Cell)
    (events : Nat → RamPins wa wb) (hclock : ∀ t, (events t).clock = t) (time : Nat) :
    ((readLogA initial (eventHistory events time)).map (fun r => r.identity.clock)) =
      (((eventHistory events time).filter (fun e => e.a.enable)).map (fun e => e.clock)) ∧
    ((readLogB initial (eventHistory events time)).map (fun r => r.identity.clock)) =
      (((eventHistory events time).filter (fun e => e.b.enable)).map (fun e => e.clock)) ∧
    ((readLogA initial (eventHistory events time)).map (fun r => r.identity.clock)).Pairwise
      (fun newer older => older < newer) ∧
    ((readLogB initial (eventHistory events time)).map (fun r => r.identity.clock)).Pairwise
      (fun newer older => older < newer) ∧
    ((readLogA initial (eventHistory events time)).map (fun r => r.identity.clock)).Nodup ∧
    ((readLogB initial (eventHistory events time)).map (fun r => r.identity.clock)).Nodup := by
  have ha := filtered_clocks_order (eventHistory events time) (fun e => e.a.enable)
    (history_clock_order events hclock time)
  have hb := filtered_clocks_order (eventHistory events time) (fun e => e.b.enable)
    (history_clock_order events hclock time)
  rw [← readLogA_identity initial] at ha
  rw [← readLogB_identity initial] at hb
  exact ⟨readLogA_identity initial _, readLogB_identity initial _, ha, hb,
    strict_order_nodup _ ha, strict_order_nodup _ hb⟩

theorem lookup_some_member {A : Type} (xs : List A) (index : Nat) (value : A)
    (h : xs[index]? = some value) : value ∈ xs := by
  induction xs generalizing index with
  | nil => simp at h
  | cons first older ih =>
    cases index with
    | zero =>
      have hv : first = value := by simpa using h
      simp [hv]
    | succ index =>
      exact List.mem_cons_of_mem first (ih index (by simpa using h))

theorem readLogA_shape {wa wb : Nat} (initial : Nat → Cell) (history : List (RamPins wa wb)) :
    ∀ response ∈ readLogA initial history, response.cells.length = wa := by
  induction history with
  | nil => simp [readLogA]
  | cons event older ih =>
    intro response hr
    cases he : event.a.enable
    · exact ih response (by simpa [readLogA, he] using hr)
    · simp only [readLogA, he, ↓reduceIte, List.mem_cons] at hr
      rcases hr with rfl | hr
      · simp [specifiedReadA]
      · exact ih response hr

theorem readLogB_shape {wa wb : Nat} (initial : Nat → Cell) (history : List (RamPins wa wb)) :
    ∀ response ∈ readLogB initial history, response.cells.length = wb := by
  induction history with
  | nil => simp [readLogB]
  | cons event older ih =>
    intro response hr
    cases he : event.b.enable
    · exact ih response (by simpa [readLogB, he] using hr)
    · simp only [readLogB, he, ↓reduceIte, List.mem_cons] at hr
      rcases hr with rfl | hr
      · simp [specifiedReadB]
      · exact ih response hr

theorem outputA_shape {wa wb : Nat} (latency : Nat) (initial : Nat → Cell)
    (events : Nat → RamPins wa wb) (time : Nat) (response : ReadResponse)
    (h : outputA latency (run latency initial events time) (events time) = some response) :
    response.cells.length = wa := by
  rw [run_outputA_exact] at h
  by_cases hz : latency = 0
  · have hr : specifiedReadA initial (eventHistory events time) (events time) = response := by
      simpa [specifiedOutputA, hz] using h
    rw [← hr]
    simp [specifiedReadA]
  · apply readLogA_shape initial (eventHistory events time) response
    exact lookup_some_member _ _ _ (by simpa [specifiedOutputA, hz] using h)

theorem outputB_shape {wa wb : Nat} (latency : Nat) (initial : Nat → Cell)
    (events : Nat → RamPins wa wb) (time : Nat) (response : ReadResponse)
    (h : outputB latency (run latency initial events time) (events time) = some response) :
    response.cells.length = wb := by
  rw [run_outputB_exact] at h
  by_cases hz : latency = 0
  · have hr : specifiedReadB initial (eventHistory events time) (events time) = response := by
      simpa [specifiedOutputB, hz] using h
    rw [← hr]
    simp [specifiedReadB]
  · apply readLogB_shape initial (eventHistory events time) response
    exact lookup_some_member _ _ _ (by simpa [specifiedOutputB, hz] using h)

def oneBitWriteEvent : RamPins 1 1 :=
  { clock := 7
    a := ⟨0, fun _ => true, true, true, some 6, some 5, some 4, some 3⟩
    b := ⟨0, fun _ => false, false, true, some 6, some 5, some 4, some 3⟩ }

theorem read_before_write_distinguishing_witness :
    ((readA (initializedMemory (fun _ => false)) oneBitWriteEvent).cells[0]?).map Cell.value =
      some (some false) ∧
    ((readB (initializedMemory (fun _ => false)) oneBitWriteEvent).cells[0]?).map Cell.value =
      some (some false) ∧
    (updateMemory oneBitWriteEvent (initializedMemory (fun _ => false)) 0).value = some true ∧
    (updateMemory oneBitWriteEvent (initializedMemory (fun _ => false)) 0).origin =
      .writeA 7 (some 5) 0 := by decide

def conflictingWriteEvent : RamPins 1 1 :=
  { oneBitWriteEvent with b := { oneBitWriteEvent.b with write := true } }

theorem collision_has_no_port_priority :
    (updateMemory conflictingWriteEvent (initializedMemory (fun _ => false)) 0).value = none ∧
    (readA (initializedMemory (fun _ => false)) conflictingWriteEvent).collision = true ∧
    (readB (initializedMemory (fun _ => false)) conflictingWriteEvent).collision = true := by decide

def asymmetricWriteEvent : RamPins 1 2 :=
  { clock := 11
    a := ⟨1, fun _ => false, false, true, some 10, some 9, some 8, some 7⟩
    b := ⟨0, fun i => decide (i.val = 0), true, true, some 10, some 9, some 8, some 7⟩ }

theorem asymmetric_bit_addressing_witness :
    (updateMemory asymmetricWriteEvent (initializedMemory (fun _ => false)) 0).value = some true ∧
    (updateMemory asymmetricWriteEvent (initializedMemory (fun _ => true)) 1).value = some false ∧
    (updateMemory asymmetricWriteEvent (initializedMemory (fun _ => true)) 1).origin =
      .writeB 11 (some 9) 1 := by decide

end Casper.BusDualPortRam
