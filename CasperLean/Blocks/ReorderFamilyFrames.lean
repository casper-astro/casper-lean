import CasperLean.Blocks.ReorderFamilyMemory

/-!
Quantified frame and event-identity facts for completed reorder memory banks.

These results prove the memory and gather obligations for every frame length,
payload and initial memory. They do not assume that the circuit has produced a
particular write schedule, nor do they assert a wall-clock latency. The circuit
contract must supply its actual write history when applying these lemmas.
-/

namespace Casper.ReorderFamily

universe u

/-- Chronological writes to consecutive addresses, with an independent event-ID base. -/
def bankWrites {α : Type u} (bank : Bool) (count firstId : Nat)
    (payload : Nat → α) : List (Write (Bool × Nat) α) :=
  (List.range count).map fun index => ⟨(bank, index), payload index, firstId + index⟩

/-- The source event for slot i in frame f is f*N+i, even for equal payloads. -/
def frameWrites {α : Type u} (bank : Bool) (length frame : Nat)
    (payload : Nat → α) : List (Write (Bool × Nat) α) :=
  bankWrites bank length (frame * length) payload

theorem bankWrites_succ {α : Type u} (bank : Bool) (count firstId : Nat)
    (payload : Nat → α) :
    bankWrites bank (count + 1) firstId payload =
      bankWrites bank count firstId payload ++
        [⟨(bank, count), payload count, firstId + count⟩] := by
  simp [bankWrites, List.range_succ]

theorem bankWrites_length {α : Type u} (bank : Bool) (count firstId : Nat)
    (payload : Nat → α) :
    (bankWrites bank count firstId payload).length = count := by
  simp [bankWrites]

theorem frameWrites_length {α : Type u} (bank : Bool) (length frame : Nat)
    (payload : Nat → α) :
    (frameWrites bank length frame payload).length = length := by
  simp [frameWrites, bankWrites]

/-- Every written slot contains its own payload and event ID, for arbitrary initial memory. -/
theorem bank_fill_lookup {α : Type u} (initial : Memory (Bool × Nat) α)
    (bank : Bool) (count firstId : Nat) (payload : Nat → α) :
    ∀ index, index < count →
      memoryRun initial (bankWrites bank count firstId payload) (bank, index) =
        (⟨payload index, some (firstId + index)⟩ : Cell α) := by
  induction count with
  | zero =>
    intro index bound
    omega
  | succ count ih =>
    intro index bound
    rw [bankWrites_succ, memory_run_append]
    change memoryStep (memoryRun initial (bankWrites bank count firstId payload))
      ⟨(bank, count), payload count, firstId + count⟩ (bank, index) = _
    by_cases finalSlot : index = count
    · subst index
      simp [memoryStep, writtenCell]
    · have earlierSlot : index < count := by omega
      have different : (bank, index) ≠ (bank, count) := by
        intro same
        exact finalSlot (congrArg Prod.snd same)
      rw [memory_step_other _ _ _ different]
      exact ih index earlierSlot

/-- A bank fill cannot modify a cell in the other bank. -/
theorem bank_fill_other {α : Type u} (initial : Memory (Bool × Nat) α)
    (bank otherBank : Bool) (different : otherBank ≠ bank)
    (count firstId : Nat) (payload : Nat → α) (index : Nat) :
    memoryRun initial (bankWrites bank count firstId payload) (otherBank, index) =
      initial (otherBank, index) := by
  apply memory_run_no_write
  intro event member
  change event ∈ (List.range count).map
    (fun slot => (⟨(bank, slot), payload slot, firstId + slot⟩ : Write (Bool × Nat) α)) at member
  rcases List.mem_map.mp member with ⟨slot, _, sameEvent⟩
  subst event
  intro sameAddress
  exact different (congrArg Prod.fst sameAddress)

theorem completed_frame_lookup {α : Type u} (initial : Memory (Bool × Nat) α)
    (bank : Bool) (length frame : Nat) (payload : Nat → α)
    (index : Nat) (bound : index < length) :
    memoryRun initial (frameWrites bank length frame payload) (bank, index) =
      (⟨payload index, some (frame * length + index)⟩ : Cell α) :=
  bank_fill_lookup initial bank length (frame * length) payload index bound

/-- Independent gather specification. It contains neither a memory update nor an executor. -/
def gatherCell {α : Type u} {length : Nat} (frame : Nat) (payload : Nat → α)
    (mapping : Fin length → Fin length) (slot : Fin length) : Cell α :=
  ⟨payload (mapping slot).val, some (frame * length + (mapping slot).val)⟩

def gatherEvent {length : Nat} (frame : Nat)
    (mapping : Fin length → Fin length) (slot : Fin length) : Nat :=
  frame * length + (mapping slot).val

def MapInjective {length : Nat} (mapping : Fin length → Fin length) : Prop :=
  ∀ first second, mapping first = mapping second → first = second

def MapSurjective {length : Nat} (mapping : Fin length → Fin length) : Prop :=
  ∀ source, ∃ destination, mapping destination = source

/-- Completed-bank reads implement gather order and name the exact original event. -/
theorem completed_bank_gather {α : Type u} {length : Nat}
    (initial : Memory (Bool × Nat) α) (bank : Bool) (frame : Nat)
    (payload : Nat → α) (mapping : Fin length → Fin length) (slot : Fin length) :
    memoryRun initial (frameWrites bank length frame payload) (bank, (mapping slot).val) =
      gatherCell frame payload mapping slot :=
  completed_frame_lookup initial bank length frame payload (mapping slot).val (mapping slot).isLt

theorem gather_event_injective {length : Nat} (frame : Nat)
    (mapping : Fin length → Fin length) (injective : MapInjective mapping)
    (first second : Fin length)
    (same : gatherEvent frame mapping first = gatherEvent frame mapping second) :
    first = second := by
  apply injective first second
  apply Fin.ext
  exact Nat.add_left_cancel same

/-- Equal payloads do not weaken the no-duplication result: it compares event IDs. -/
theorem gather_no_duplicate_origin {α : Type u} {length : Nat}
    (frame : Nat) (payload : Nat → α) (mapping : Fin length → Fin length)
    (injective : MapInjective mapping) (first second : Fin length)
    (same : (gatherCell frame payload mapping first).origin =
      (gatherCell frame payload mapping second).origin) : first = second := by
  apply gather_event_injective frame mapping injective first second
  exact Option.some.inj same

/-- Surjectivity delivers every input event, with both payload and identity preserved. -/
theorem gather_every_event {α : Type u} {length : Nat} (frame : Nat)
    (payload : Nat → α) (mapping : Fin length → Fin length)
    (surjective : MapSurjective mapping) (source : Fin length) :
    ∃ destination : Fin length, gatherCell frame payload mapping destination =
      (⟨payload source.val, some (frame * length + source.val)⟩ : Cell α) := by
  rcases surjective source with ⟨destination, mapped⟩
  refine ⟨destination, ?_⟩
  simp [gatherCell, mapped]

theorem completed_bank_every_event {α : Type u} {length : Nat}
    (initial : Memory (Bool × Nat) α) (bank : Bool) (frame : Nat)
    (payload : Nat → α) (mapping : Fin length → Fin length)
    (surjective : MapSurjective mapping) (source : Fin length) :
    ∃ destination : Fin length,
      memoryRun initial (frameWrites bank length frame payload) (bank, (mapping destination).val) =
        (⟨payload source.val, some (frame * length + source.val)⟩ : Cell α) := by
  rcases gather_every_event frame payload mapping surjective source with ⟨destination, delivered⟩
  refine ⟨destination, ?_⟩
  rw [completed_bank_gather]
  exact delivered

/-- Every positive frame length has a productive witness, for every payload and initial memory. -/
theorem positive_frame_productive {α : Type u} (initial : Memory (Bool × Nat) α)
    (bank : Bool) (length frame : Nat) (payload : Nat → α) (positive : 0 < length) :
    ∃ index : Fin length,
      memoryRun initial (frameWrites bank length frame payload) (bank, index.val) =
        (⟨payload index.val, some (frame * length + index.val)⟩ : Cell α) := by
  exact ⟨⟨0, positive⟩, completed_frame_lookup initial bank length frame payload 0 positive⟩

/-- Consecutive full frames occupy separate banks without corrupting the earlier frame. -/
theorem two_completed_banks {α : Type u} (initial : Memory (Bool × Nat) α)
    (bank : Bool) (length frame : Nat) (first second : Nat → α)
    (index : Nat) (bound : index < length) :
    let filled := memoryRun
      (memoryRun initial (frameWrites bank length frame first))
      (frameWrites (!bank) length (frame + 1) second)
    filled (bank, index) = (⟨first index, some (frame * length + index)⟩ : Cell α) ∧
    filled (!bank, index) = (⟨second index, some ((frame + 1) * length + index)⟩ : Cell α) := by
  dsimp only
  constructor
  · have different : bank ≠ !bank := by cases bank <;> decide
    change memoryRun (memoryRun initial (frameWrites bank length frame first))
      (bankWrites (!bank) length ((frame + 1) * length) second) (bank, index) = _
    rw [bank_fill_other _ (!bank) bank different]
    exact completed_frame_lookup initial bank length frame first index bound
  · exact completed_frame_lookup _ (!bank) length (frame + 1) second index bound

def duplicateTwoMap : Fin 2 → Fin 2 := fun _ => ⟨0, by decide⟩

theorem gather_duplicate_map_duplicates_event {α : Type u} (frame : Nat) (payload : Nat → α) :
    (gatherCell frame payload duplicateTwoMap ⟨0, by decide⟩).origin =
      (gatherCell frame payload duplicateTwoMap ⟨1, by decide⟩).origin := rfl

theorem duplicate_map_loses_second_event {α : Type u} (frame : Nat) (payload : Nat → α)
    (slot : Fin 2) :
    (gatherCell frame payload duplicateTwoMap slot).origin ≠ some (frame * 2 + 1) := by
  intro same
  have impossible := Option.some.inj same
  change frame * 2 + 0 = frame * 2 + 1 at impossible
  omega

theorem duplicate_two_slots_distinct :
    (⟨0, by decide⟩ : Fin 2) ≠ ⟨1, by decide⟩ := by decide

end Casper.ReorderFamily
