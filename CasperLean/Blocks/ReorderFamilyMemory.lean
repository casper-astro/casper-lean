import Std

/-!
Family-scoped executable memory and an independent latest-write specification.

`memoryRun` executes writes chronologically by a forward left fold.  In contrast,
`latestWrite` searches the tail of the input history before considering its head.
The refinement theorem therefore identifies the actual contributing write event,
including its identity when distinct events carry equal payloads.  A `none`
origin denotes an initial cell; it does not assert physical memory invalidity.
-/

namespace Casper.ReorderFamily

universe u v

structure Cell (α : Type u) where
  value : α
  origin : Option Nat
  deriving Repr, DecidableEq

structure Write (κ : Type v) (α : Type u) where
  address : κ
  value : α
  eventId : Nat
  deriving Repr, DecidableEq

abbrev Memory (κ : Type v) (α : Type u) := κ → Cell α

variable {κ : Type v} {α : Type u}

def writtenCell (event : Write κ α) : Cell α :=
  ⟨event.value, some event.eventId⟩

def memoryStep [DecidableEq κ] (memory : Memory κ α)
    (event : Write κ α) : Memory κ α :=
  fun address => if address = event.address then writtenCell event else memory address

def memoryRun [DecidableEq κ] (initial : Memory κ α)
    (history : List (Write κ α)) : Memory κ α :=
  history.foldl memoryStep initial

/-- A backwards search for the last matching write; it never calls the executor. -/
def latestWrite [DecidableEq κ] : List (Write κ α) → κ → Option (Write κ α)
  | [], _ => none
  | event :: rest, address =>
    match latestWrite rest address with
    | some last => some last
    | none => if address = event.address then some event else none

theorem memory_step_same [DecidableEq κ] (memory : Memory κ α)
    (event : Write κ α) :
    memoryStep memory event event.address = writtenCell event := by
  simp [memoryStep]

theorem memory_step_other [DecidableEq κ] (memory : Memory κ α)
    (event : Write κ α) (address : κ) (h : address ≠ event.address) :
    memoryStep memory event address = memory address := by
  simp [memoryStep, h]

/-- Forward execution agrees with the independently defined latest-write search:
the cell is the latest matching write, or the initial cell when none matches. -/
theorem memory_run_latest [DecidableEq κ] (initial : Memory κ α)
    (history : List (Write κ α)) (address : κ) :
    memoryRun initial history address =
      (latestWrite history address).elim (initial address) writtenCell := by
  induction history generalizing initial with
  | nil => rfl
  | cons event rest ih =>
    change memoryRun (memoryStep initial event) rest address = _
    rw [ih]
    cases h : latestWrite rest address with
    | none =>
      simp only [latestWrite, h]
      by_cases same : address = event.address
      · simp [memoryStep, same]
      · simp [memoryStep, same]
    | some last => simp [latestWrite, h]

theorem memory_run_value [DecidableEq κ] (initial : Memory κ α)
    (history : List (Write κ α)) (address : κ) :
    (memoryRun initial history address).value =
      match latestWrite history address with
      | none => (initial address).value
      | some event => event.value := by
  rw [memory_run_latest]
  cases latestWrite history address <;> rfl

theorem memory_run_origin [DecidableEq κ] (initial : Memory κ α)
    (history : List (Write κ α)) (address : κ) :
    (memoryRun initial history address).origin =
      match latestWrite history address with
      | none => (initial address).origin
      | some event => some event.eventId := by
  rw [memory_run_latest]
  cases latestWrite history address <;> rfl

/-- Every reported latest write really occurs in the input history at this address. -/
theorem latestWrite_some_mem [DecidableEq κ]
    (history : List (Write κ α)) (address : κ) (event : Write κ α)
    (h : latestWrite history address = some event) :
    event ∈ history ∧ event.address = address := by
  revert h
  induction history with
  | nil =>
    intro h
    simp [latestWrite] at h
  | cons first rest ih =>
    intro h
    cases tail : latestWrite rest address with
    | none =>
      simp only [latestWrite, tail] at h
      by_cases same : address = first.address
      · have eq : first = event := by simpa [same] using h
        subst event
        exact ⟨by simp, same.symm⟩
      · simp [same] at h
    | some last =>
      have eq : last = event := by simpa [latestWrite, tail] using h
      subst event
      have found := ih tail
      exact ⟨List.mem_cons_of_mem first found.1, found.2⟩

theorem latestWrite_none_of_no_write [DecidableEq κ]
    (history : List (Write κ α)) (address : κ)
    (h : ∀ event ∈ history, address ≠ event.address) :
    latestWrite history address = none := by
  revert h
  induction history with
  | nil =>
    intro h
    rfl
  | cons first rest ih =>
    intro h
    have firstOther : address ≠ first.address := h first (by simp)
    have restOther : ∀ event ∈ rest, address ≠ event.address := by
      intro event member
      exact h event (List.mem_cons_of_mem first member)
    simp [latestWrite, ih restOther, firstOther]

theorem memory_run_no_write [DecidableEq κ] (initial : Memory κ α)
    (history : List (Write κ α)) (address : κ)
    (h : ∀ event ∈ history, address ≠ event.address) :
    memoryRun initial history address = initial address := by
  rw [memory_run_latest, latestWrite_none_of_no_write history address h]
  rfl

/-- Arbitrary finite prefixes compose without restarting memory. -/
theorem memory_run_append [DecidableEq κ] (initial : Memory κ α)
    (earlier suffix : List (Write κ α)) :
    memoryRun initial (earlier ++ suffix) =
      memoryRun (memoryRun initial earlier) suffix := by
  simp [memoryRun, List.foldl_append]

theorem memory_run_snoc [DecidableEq κ] (initial : Memory κ α)
    (history : List (Write κ α)) (event : Write κ α) :
    memoryRun initial (history ++ [event]) =
      memoryStep (memoryRun initial history) event := by
  rw [memory_run_append]
  rfl

/-- The newest matching event wins; an event at another address preserves the search. -/
theorem latestWrite_append_singleton [DecidableEq κ]
    (history : List (Write κ α)) (event : Write κ α) (address : κ) :
    latestWrite (history ++ [event]) address =
      if address = event.address then some event else latestWrite history address := by
  induction history with
  | nil =>
    by_cases same : address = event.address <;> simp [latestWrite, same]
  | cons first rest ih =>
    simp only [List.cons_append, latestWrite]
    rw [ih]
    by_cases same : address = event.address <;> simp [same]

theorem memory_run_prefix_stable [DecidableEq κ] (initial : Memory κ α)
    (earlier suffix : List (Write κ α)) (address : κ)
    (h : ∀ event ∈ suffix, address ≠ event.address) :
    memoryRun initial (earlier ++ suffix) address = memoryRun initial earlier address := by
  rw [memory_run_append]
  exact memory_run_no_write (memoryRun initial earlier) suffix address h

/-- A write is observable after any number of later non-overwriting writes. -/
theorem written_event_retained [DecidableEq κ] (initial : Memory κ α)
    (earlier suffix : List (Write κ α)) (event : Write κ α)
    (h : ∀ later ∈ suffix, event.address ≠ later.address) :
    memoryRun initial (earlier ++ event :: suffix) event.address = writtenCell event := by
  rw [memory_run_append]
  change memoryRun (memoryStep (memoryRun initial earlier) event) suffix event.address = _
  rw [memory_run_no_write _ suffix event.address h]
  exact memory_step_same _ event

def memoryTick [DecidableEq κ] (memory : Memory κ α)
    (write : Option (Write κ α)) : Memory κ α :=
  match write with
  | none => memory
  | some event => memoryStep memory event

def memoryTicks [DecidableEq κ] (initial : Memory κ α)
    (cycles : List (Option (Write κ α))) : Memory κ α :=
  cycles.foldl memoryTick initial

theorem memory_tick_disabled [DecidableEq κ] (memory : Memory κ α) :
    memoryTick memory none = memory := rfl

theorem memory_ticks_snoc [DecidableEq κ] (initial : Memory κ α)
    (cycles : List (Option (Write κ α))) (write : Option (Write κ α)) :
    memoryTicks initial (cycles ++ [write]) =
      memoryTick (memoryTicks initial cycles) write := by
  simp [memoryTicks, List.foldl_append]

theorem memory_ticks_filter [DecidableEq κ] (initial : Memory κ α)
    (cycles : List (Option (Write κ α))) :
    memoryTicks initial cycles = memoryRun initial (cycles.filterMap id) := by
  induction cycles generalizing initial with
  | nil => rfl
  | cons event rest ih =>
    cases event with
    | none => simpa [memoryTicks, memoryRun, memoryTick] using ih initial
    | some write =>
      simpa [memoryTicks, memoryRun, memoryTick] using ih (memoryStep initial write)

/-- Reading uses pre-edge memory, independently of whether a write is enabled. -/
def readWriteStep [DecidableEq κ] (memory : Memory κ α)
    (readAddress : κ) (write : Option (Write κ α)) : Cell α × Memory κ α :=
  (memory readAddress, memoryTick memory write)

theorem read_before_write [DecidableEq κ] (memory : Memory κ α)
    (readAddress : κ) (write : Option (Write κ α)) :
    (readWriteStep memory readAddress write).1 = memory readAddress := rfl

theorem read_before_write_history [DecidableEq κ] (initial : Memory κ α)
    (history : List (Write κ α)) (readAddress : κ) (write : Option (Write κ α)) :
    (readWriteStep (memoryRun initial history) readAddress write).1 =
      (latestWrite history readAddress).elim (initial readAddress) writtenCell :=
  memory_run_latest initial history readAddress

/-- When event identifiers are clock indices, this identifies the exact source clock. -/
theorem read_before_write_latest_origin [DecidableEq κ] (initial : Memory κ α)
    (history : List (Write κ α)) (readAddress : κ) (write : Option (Write κ α))
    (event : Write κ α) (found : latestWrite history readAddress = some event) :
    (readWriteStep (memoryRun initial history) readAddress write).1.origin =
      some event.eventId := by
  change (memoryRun initial history readAddress).origin = some event.eventId
  rw [memory_run_origin, found]

/-- Same-address collisions return the old cell and commit the new cell. -/
theorem read_write_same_address [DecidableEq κ] (memory : Memory κ α)
    (event : Write κ α) :
    (readWriteStep memory event.address (some event)).1 = memory event.address ∧
    (readWriteStep memory event.address (some event)).2 event.address = writtenCell event := by
  simp [readWriteStep, memoryTick, memoryStep]

/-- Productive witness for every address, payload, event identity and initial memory. -/
theorem write_then_read [DecidableEq κ] (initial : Memory κ α)
    (event : Write κ α) :
    (readWriteStep (memoryRun initial [event]) event.address none).1 = writtenCell event := by
  simp [readWriteStep, memoryRun, memoryStep]

/-- Equal payloads cannot hide replacement by a different event. -/
theorem equal_payloads_preserve_last_origin [DecidableEq κ] (initial : Memory κ α)
    (address : κ) (value : α) (firstId lastId : Nat) :
    memoryRun initial [⟨address, value, firstId⟩, ⟨address, value, lastId⟩] address =
      (⟨value, some lastId⟩ : Cell α) := by
  simp [memoryRun, memoryStep, writtenCell]

theorem distinct_event_ids_distinguished [DecidableEq κ] (initial : Memory κ α)
    (address : κ) (value : α) (firstId lastId : Nat) (different : firstId ≠ lastId) :
    (memoryRun initial [⟨address, value, firstId⟩, ⟨address, value, lastId⟩] address).origin ≠
      some firstId := by
  rw [equal_payloads_preserve_last_origin]
  intro same
  exact different (Option.some.inj same).symm

end Casper.ReorderFamily
