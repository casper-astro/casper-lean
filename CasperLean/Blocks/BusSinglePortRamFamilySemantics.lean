import CasperLean.Blocks.BusSinglePortRamFamilyPacking

/-!
Executable parallel-bank, read-before-write RAM with an enabled pipeline.
The specification independently searches the full input history for the most
recent enabled write, and indexes the complete log of enabled reads. The
implementation keeps separate physical bank memories and only `latency`
pipeline slots. No specification definition calls the implementation.

Outputs at clock t observe the state before the input at t is applied. A None
pipeline slot denotes power-up zero together with absence of an originating
read event; it is not a hardware valid pin. The enable is general here; the
399af2db drawing ties it high (`'en','off'`, a free-running RAM), and its
optional dvalid is the accepted read token delayed by the RAM latency
(`BusSinglePortRamFamilyContract`).
-/

namespace Casper.BusSinglePortRamFamily

/-- Provenance is separate from payload, so equal data cannot hide a wrong event. -/
structure WriteOrigin where
  clock : Nat
  addressCycle : Option Nat
  dataCycle : Option Nat
  writeCycle : Option Nat
  enableCycle : Option Nat
  deriving Repr, DecidableEq

/-- Inputs at the physical RAM pins, after their independently selected delays. -/
structure RamEvent (Addr : Type) (width : Nat) where
  clock : Nat
  address : Addr
  data : BitWord width
  write : Bool
  enable : Bool
  addressCycle : Option Nat
  dataCycle : Option Nat
  writeCycle : Option Nat
  enableCycle : Option Nat

def eventOrigin {Addr : Type} {width : Nat} (event : RamEvent Addr width) : WriteOrigin :=
  ⟨event.clock, event.addressCycle, event.dataCycle, event.writeCycle, event.enableCycle⟩

structure ReadResponse (Addr Data : Type) where
  data : Data
  clock : Nat
  address : Addr
  addressCycle : Option Nat
  storedOrigin : Option WriteOrigin

def mapResponse {Addr A B : Type} (f : A → B)
    (r : ReadResponse Addr A) : ReadResponse Addr B :=
  ⟨f r.data, r.clock, r.address, r.addressCycle, r.storedOrigin⟩

abbrev PackedResponse (Addr : Type) (widths : List Nat) :=
  ReadResponse Addr (BitWord widths.sum)

abbrev BankResponse (Addr : Type) (widths : List Nat) :=
  ReadResponse Addr (BankWords widths)

def joinResponse {Addr : Type} (widths : List Nat) :
    BankResponse Addr widths → PackedResponse Addr widths :=
  mapResponse (joinBanks widths)

/-- Separate physical memories; the list represents one register per stage
in every bank, transposed by stage. Index zero is the newest pipeline slot. -/
structure PhysicalState (Addr : Type) (widths : List Nat) where
  memory : BankMemory Addr widths
  origins : Addr → Option WriteOrigin
  pipeline : List (Option (BankResponse Addr widths))

def initialPhysical {Addr : Type} (widths : List Nat) (latency : Nat)
    (initial : Addr → BitWord widths.sum) : PhysicalState Addr widths :=
  ⟨splitMemory widths initial, fun _ => none, List.replicate latency none⟩

def physicalRead {Addr : Type} (widths : List Nat)
    (state : PhysicalState Addr widths) (event : RamEvent Addr widths.sum) :
    BankResponse Addr widths :=
  ⟨readBanks widths state.memory event.address, event.clock, event.address,
    event.addressCycle, state.origins event.address⟩

/-- Read uses the pre-write memories. An inactive enable holds both memory
and every RAM pipeline register, including during an asserted write. -/
def physicalStep {Addr : Type} [DecidableEq Addr] (widths : List Nat) (latency : Nat)
    (state : PhysicalState Addr widths) (event : RamEvent Addr widths.sum) :
    PhysicalState Addr widths :=
  if event.enable then
    { memory := if event.write then
        writeBankMemory widths state.memory event.address (splitBanks widths event.data)
        else state.memory
      origins := if event.write then
        fun query => if query = event.address then some (eventOrigin event) else state.origins query
        else state.origins
      pipeline := (some (physicalRead widths state event) :: state.pipeline).take latency }
  else state

def physicalRun {Addr : Type} [DecidableEq Addr] (widths : List Nat) (latency : Nat)
    (initial : Addr → BitWord widths.sum) (events : Nat → RamEvent Addr widths.sum) :
    Nat → PhysicalState Addr widths
  | 0 => initialPhysical widths latency initial
  | t + 1 => physicalStep widths latency
      (physicalRun widths latency initial events t) (events t)

def physicalOutput {Addr : Type} (widths : List Nat) (latency : Nat)
    (state : PhysicalState Addr widths) (current : RamEvent Addr widths.sum) :
    Option (PackedResponse Addr widths) :=
  if latency = 0 then some (joinResponse widths (physicalRead widths state current))
  else ((state.pipeline[latency - 1]?).join).map (joinResponse widths)

/-- Full history, most recent clock first. This is specification-only storage. -/
def eventHistory {Addr : Type} {width : Nat} (events : Nat → RamEvent Addr width) :
    Nat → List (RamEvent Addr width)
  | 0 => []
  | t + 1 => events t :: eventHistory events t

/-- Independently find the latest effective write to one queried address. -/
def lastWrite {Addr : Type} [DecidableEq Addr] {width : Nat} :
    List (RamEvent Addr width) → Addr → Option (RamEvent Addr width)
  | [], _ => none
  | event :: older, query =>
      if event.enable && event.write && decide (query = event.address) then some event
      else lastWrite older query

def specWord {Addr : Type} [DecidableEq Addr] {width : Nat}
    (initial : Addr → BitWord width) (history : List (RamEvent Addr width))
    (query : Addr) : BitWord width :=
  match lastWrite history query with
  | none => initial query
  | some event => event.data

def specOrigin {Addr : Type} [DecidableEq Addr] {width : Nat}
    (history : List (RamEvent Addr width)) (query : Addr) : Option WriteOrigin :=
  (lastWrite history query).map eventOrigin

def specifiedRead {Addr : Type} [DecidableEq Addr] {width : Nat}
    (initial : Addr → BitWord width) (older : List (RamEvent Addr width))
    (event : RamEvent Addr width) : ReadResponse Addr (BitWord width) :=
  ⟨specWord initial older event.address, event.clock, event.address,
    event.addressCycle, specOrigin older event.address⟩

/-- All accepted reads, with their pre-write values and independent event IDs. -/
def readLog {Addr : Type} [DecidableEq Addr] {width : Nat}
    (initial : Addr → BitWord width) : List (RamEvent Addr width) →
    List (ReadResponse Addr (BitWord width))
  | [] => []
  | event :: older =>
      if event.enable then specifiedRead initial older event :: readLog initial older
      else readLog initial older

/-- The mathematical pipeline specification selects the last L enabled reads
from a complete log and pads an unfilled pipeline with power-up zeros. -/
def specifiedPipeline {Addr : Type} [DecidableEq Addr] {width : Nat}
    (latency : Nat) (initial : Addr → BitWord width)
    (history : List (RamEvent Addr width)) :
    List (Option (ReadResponse Addr (BitWord width))) :=
  ((readLog initial history).map some ++ List.replicate latency none).take latency

def specifiedOutput {Addr : Type} [DecidableEq Addr] {width : Nat}
    (latency : Nat) (initial : Addr → BitWord width)
    (history : List (RamEvent Addr width)) (current : RamEvent Addr width) :
    Option (ReadResponse Addr (BitWord width)) :=
  if latency = 0 then some (specifiedRead initial history current)
  else (specifiedPipeline latency initial history)[latency - 1]?.join

def pipelineView {Addr : Type} (widths : List Nat) (state : PhysicalState Addr widths) :=
  state.pipeline.map (Option.map (joinResponse widths))

/-- All externally relevant state, including the provenance of every cell,
and every stage of every physical bank, is constrained by this refinement. -/
def HistoryContract {Addr : Type} [DecidableEq Addr] (widths : List Nat) (latency : Nat)
    (initial : Addr → BitWord widths.sum) (history : List (RamEvent Addr widths.sum))
    (state : PhysicalState Addr widths) : Prop :=
  (∀ query, joinBanks widths (readBanks widths state.memory query) = specWord initial history query) ∧
  (∀ query, state.origins query = specOrigin history query) ∧
  pipelineView widths state = specifiedPipeline latency initial history

theorem initial_history_contract {Addr : Type} [DecidableEq Addr]
    (widths : List Nat) (latency : Nat) (initial : Addr → BitWord widths.sum) :
    HistoryContract widths latency initial [] (initialPhysical widths latency initial) := by
  constructor
  · intro query
    simpa [initialPhysical, specWord, lastWrite] using bank_initialization_exact widths initial query
  constructor
  · intro query
    rfl
  · simp [pipelineView, initialPhysical, specifiedPipeline, readLog]

theorem take_cons_take {A : Type} (n : Nat) (x : A) (xs : List A) :
    (x :: xs.take n).take n = (x :: xs).take n := by
  cases n with
  | zero => rfl
  | succ n => simp [List.take_take, Nat.min_eq_left (Nat.le_succ n)]

theorem physical_read_refines {Addr : Type} [DecidableEq Addr]
    (widths : List Nat) (latency : Nat) (initial : Addr → BitWord widths.sum)
    (history : List (RamEvent Addr widths.sum)) (state : PhysicalState Addr widths)
    (h : HistoryContract widths latency initial history state)
    (event : RamEvent Addr widths.sum) :
    joinResponse widths (physicalRead widths state event) = specifiedRead initial history event := by
  simp only [joinResponse, physicalRead, mapResponse, specifiedRead]
  rw [h.1 event.address, h.2.1 event.address]

theorem step_history_contract {Addr : Type} [DecidableEq Addr]
    (widths : List Nat) (latency : Nat) (initial : Addr → BitWord widths.sum)
    (history : List (RamEvent Addr widths.sum)) (state : PhysicalState Addr widths)
    (h : HistoryContract widths latency initial history state)
    (event : RamEvent Addr widths.sum) :
    HistoryContract widths latency initial (event :: history)
      (physicalStep widths latency state event) := by
  rcases h with ⟨hmemory, horigins, hpipe⟩
  have hread : joinResponse widths (physicalRead widths state event) =
      specifiedRead initial history event :=
    physical_read_refines widths latency initial history state ⟨hmemory, horigins, hpipe⟩ event
  cases hen : event.enable with
  | false =>
      simpa [HistoryContract, physicalStep, hen, specWord, specOrigin, lastWrite,
        specifiedPipeline, readLog] using (show HistoryContract widths latency initial history state
          from ⟨hmemory, horigins, hpipe⟩)
  | true =>
      constructor
      · intro query
        cases hwe : event.write with
        | false =>
            simpa [physicalStep, hen, hwe, specWord, lastWrite] using hmemory query
        | true =>
            simp only [physicalStep, hen, hwe, ↓reduceIte, write_memory_refinement]
            by_cases ha : query = event.address
            · simp [specWord, lastWrite, hen, hwe, ha]
            · simpa [specWord, lastWrite, hen, hwe, ha] using hmemory query
      constructor
      · intro query
        cases hwe : event.write with
        | false =>
            simpa [physicalStep, hen, hwe, specOrigin, lastWrite] using horigins query
        | true =>
            by_cases ha : query = event.address
            · simp [physicalStep, specOrigin, lastWrite, hen, hwe, ha]
            · simpa [physicalStep, specOrigin, lastWrite, hen, hwe, ha] using horigins query
      · simp only [pipelineView, physicalStep, hen, ↓reduceIte, List.map_take,
          List.map_cons, Option.map_some, hread]
        change (some (specifiedRead initial history event) :: pipelineView widths state).take latency = _
        rw [hpipe]
        simp only [specifiedPipeline, readLog, hen, ↓reduceIte, List.map_cons,
          List.cons_append]
        exact take_cons_take latency _ _

/-- Main unbounded-history theorem. No child correctness hypothesis, output
contract assumption, finite horizon bound, or fairness premise is required. -/
theorem run_refines_history {Addr : Type} [DecidableEq Addr]
    (widths : List Nat) (latency : Nat) (initial : Addr → BitWord widths.sum)
    (events : Nat → RamEvent Addr widths.sum) (t : Nat) :
    HistoryContract widths latency initial (eventHistory events t)
      (physicalRun widths latency initial events t) := by
  induction t with
  | zero => exact initial_history_contract widths latency initial
  | succ t ih => exact step_history_contract widths latency initial _ _ ih _

theorem output_view {Addr : Type} (widths : List Nat) (latency : Nat)
    (state : PhysicalState Addr widths) (current : RamEvent Addr widths.sum) :
    physicalOutput widths latency state current =
      if latency = 0 then some (joinResponse widths (physicalRead widths state current))
      else (pipelineView widths state)[latency - 1]?.join := by
  by_cases hz : latency = 0
  · simp [physicalOutput, hz]
  · simp only [physicalOutput, hz, ↓reduceIte, pipelineView, List.getElem?_map]
    cases state.pipeline[latency - 1]? <;> simp

theorem run_output_exact {Addr : Type} [DecidableEq Addr]
    (widths : List Nat) (latency : Nat) (initial : Addr → BitWord widths.sum)
    (events : Nat → RamEvent Addr widths.sum) (t : Nat) :
    physicalOutput widths latency (physicalRun widths latency initial events t) (events t) =
      specifiedOutput latency initial (eventHistory events t) (events t) := by
  rw [output_view]
  by_cases hz : latency = 0
  · simp only [hz, ↓reduceIte, specifiedOutput]
    congr 1
    exact physical_read_refines widths 0 initial _ _
      (run_refines_history widths 0 initial events t) _
  · rw [(run_refines_history widths latency initial events t).2.2]
    simp only [specifiedOutput, hz, ↓reduceIte]

/-- An explicit write cannot override a low enable. -/
theorem enable_holds_entire_state {Addr : Type} [DecidableEq Addr]
    (widths : List Nat) (latency : Nat) (state : PhysicalState Addr widths)
    (event : RamEvent Addr widths.sum) (h : event.enable = false) :
    physicalStep widths latency state event = state := by
  simp [physicalStep, h]

theorem memory_latest_write {Addr : Type} [DecidableEq Addr]
    (widths : List Nat) (latency : Nat) (initial : Addr → BitWord widths.sum)
    (events : Nat → RamEvent Addr widths.sum) (t : Nat) (query : Addr) :
    joinBanks widths (readBanks widths
      (physicalRun widths latency initial events t).memory query) =
      match lastWrite (eventHistory events t) query with
      | none => initial query
      | some event => event.data := by
  have h := (run_refines_history widths latency initial events t).1 query
  cases hl : lastWrite (eventHistory events t) query <;>
    simpa [specWord, hl] using h

theorem readLog_event_identity {Addr : Type} [DecidableEq Addr] {width : Nat}
    (initial : Addr → BitWord width) (history : List (RamEvent Addr width)) :
    (readLog initial history).map (fun r => r.clock) =
      (history.filter (fun e => e.enable)).map (fun e => e.clock) := by
  induction history with
  | nil => rfl
  | cons event older ih =>
      cases h : event.enable <;> simp [readLog, h, specifiedRead, ih]

theorem readLog_count {Addr : Type} [DecidableEq Addr] {width : Nat}
    (initial : Addr → BitWord width) (history : List (RamEvent Addr width)) :
    (readLog initial history).length = (history.filter (fun e => e.enable)).length := by
  have h := congrArg List.length (readLog_event_identity initial history)
  simpa using h

/-- The logical trace at an earlier clock is unaffected by later inputs. -/
theorem run_prefix_consistency {Addr : Type} [DecidableEq Addr]
    (widths : List Nat) (latency : Nat) (initial : Addr → BitWord widths.sum)
    (left right : Nat → RamEvent Addr widths.sum) (t : Nat)
    (same : ∀ k, k < t → left k = right k) :
    physicalRun widths latency initial left t = physicalRun widths latency initial right t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simp only [physicalRun]
      rw [ih (fun k hk => same k (by omega)), same t (by omega)]

end Casper.BusSinglePortRamFamily
