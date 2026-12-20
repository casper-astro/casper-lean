import CasperLean.Blocks.SimpleBramVaccIdentity
import CasperLean.Blocks.SimpleBramVaccMemory

/-! Executable provenance for the physical-address BRAM accumulator.  Event
lists pass through the same polymorphic point-write RAM transition as words.
Two independent simulations relate these states to the logical tag machine
and, by value erasure, to every register and location of the physical word
machine.  Neither simulation assumes a contributor or output contract. -/

namespace Casper.SimpleBramVacc

/-- Map payloads without changing physical addresses or memory locations. -/
def physicalDataMap (f : α → β) (s : PhysicalDataState α) : PhysicalDataState β :=
  ⟨f s.adder0, f s.adder1, f s.ram0, f s.ram1, s.address,
    fun location => f (s.memory location)⟩

theorem map_memoryWrite (f : α → β) (memory : Nat → α) (address : Nat) (word : α) :
    (fun location => f (memoryWrite memory address word location)) =
      memoryWrite (fun location => f (memory location)) address (f word) := by
  funext location
  by_cases h : location = address <;> simp [memoryWrite, h]

/-- Payload mapping commutes with reading the old cell, writing the old
second adder register, and advancing the physical address. -/
theorem physicalDataMap_advance (f : α → β) (N : Nat)
    (s : PhysicalDataState α) (word : α) :
    physicalDataMap f (s.advance N word) =
      (physicalDataMap f s).advance N (f word) := by
  simp only [PhysicalDataState.advance, physicalDataMap, map_memoryWrite]

structure PhysicalIdentityState (c : Config) where
  data : PhysicalDataState (List Nat)
  control : Control

def PhysicalIdentityState.initial (c : Config) : PhysicalIdentityState c :=
  ⟨PhysicalDataState.initial [] (fun _ => []), initialControl⟩

/-- The physical machine selects the executed feedback tags and appends
the current clock identity before the ordinary physical datapath advances. -/
def physicalIdentityStep (c : Config) (clock : Nat)
    (s : PhysicalIdentityState c) (newAcc : Bool) : PhysicalIdentityState c :=
  let feedback := if valid c.length s.control then [] else s.data.ram1
  ⟨s.data.advance c.memorySize (feedback ++ [clock]),
    controlStep c.length s.control newAcc⟩

def physicalIdentityRun (c : Config) (newAcc : Nat → Bool) : Nat → PhysicalIdentityState c
  | 0 => PhysicalIdentityState.initial c
  | t + 1 => physicalIdentityStep c t (physicalIdentityRun c newAcc t) (newAcc t)

def physicalIdentityOutput (c : Config) (newAcc : Nat → Bool) (t : Nat) : List Nat :=
  (physicalIdentityRun c newAcc t).data.ram1

/-- This simulation proves the entire address-indexed RAM relation and
control equality for arbitrary histories.  Its premises contain no result
about the desired event list. -/
theorem physical_identity_refinement (c : Config) (newAcc : Nat → Bool) (t : Nat) :
    DataCorrespondence [] c.memorySize (identityRun c newAcc t).data
      (physicalIdentityRun c newAcc t).data ∧
      (identityRun c newAcc t).control = (physicalIdentityRun c newAcc t).control := by
  induction t with
  | zero =>
    exact ⟨physical_initial_correspondence [] c.memorySize c.memoryPositive
      (fun _ => []) (by intros; rfl), rfl⟩
  | succ t ih =>
    have hfeedback :
        (if valid c.length (identityRun c newAcc t).control then []
          else (identityRun c newAcc t).data.ram1) =
        (if valid c.length (physicalIdentityRun c newAcc t).control then []
          else (physicalIdentityRun c newAcc t).data.ram1) := by
      rw [ih.2, ih.1.ram1]
    constructor
    · simp only [identityRun, identityStep, physicalIdentityRun, physicalIdentityStep]
      rw [hfeedback]
      exact physical_data_step [] c.memorySize c.memoryPositive _ _ _ ih.1
    · simpa only [identityRun, identityStep, physicalIdentityRun, physicalIdentityStep] using
        congrArg (fun q => controlStep c.length q (newAcc t)) ih.2

def erasePhysicalIdentity (c : Config) (input : Nat → Sample)
    (s : PhysicalIdentityState c) : PhysicalState c :=
  ⟨physicalDataMap (identityValue c input) s.data, s.control⟩

/-- One-step value erasure works on every physical state, including every
memory location, without reachability or uniqueness assumptions. -/
theorem physical_identity_step_erasure (c : Config) (input : Nat → Sample)
    (clock : Nat) (s : PhysicalIdentityState c) (newAcc : Bool) :
    erasePhysicalIdentity c input (physicalIdentityStep c clock s newAcc) =
      physicalStep c (erasePhysicalIdentity c input s) (input clock) newAcc := by
  simp only [erasePhysicalIdentity, physicalIdentityStep, physicalStep]
  rw [physicalDataMap_advance, identityValue_injection]
  rfl

/-- The entire physical word execution is the erasure of the tagged
execution, for all inputs, controls, configurations, and unbounded clocks. -/
theorem physical_identity_erasure (c : Config) (input : Nat → Sample)
    (newAcc : Nat → Bool) (t : Nat) :
    erasePhysicalIdentity c input (physicalIdentityRun c newAcc t) =
      physicalRun c (fun _ => 0) input newAcc t := by
  induction t with
  | zero =>
    simp [erasePhysicalIdentity, physicalIdentityRun, physicalRun,
      PhysicalIdentityState.initial, PhysicalState.initial, physicalDataMap,
      PhysicalDataState.initial, identityValue_nil]
  | succ t ih =>
    rw [physicalIdentityRun, physical_identity_step_erasure, ih]
    rfl

theorem physical_identity_output_erasure (c : Config) (input : Nat → Sample)
    (newAcc : Nat → Bool) (t : Nat) :
    identityValue c input (physicalIdentityOutput c newAcc t) =
      (physicalOutput c input newAcc t).dout := by
  have h := congrArg (fun s : PhysicalState c => s.data.ram1)
    (physical_identity_erasure c input newAcc t)
  simpa only [erasePhysicalIdentity, physicalDataMap, physicalIdentityOutput,
    physicalOutput] using h

theorem physical_identity_control_projection (c : Config) (newAcc : Nat → Bool) (t : Nat) :
    (physicalIdentityRun c newAcc t).control = controlRun c.length newAcc t := by
  rw [← (physical_identity_refinement c newAcc t).2]
  exact identity_control_projection c newAcc t

theorem physical_identity_output_refinement (c : Config) (newAcc : Nat → Bool) (t : Nat) :
    physicalIdentityOutput c newAcc t = identityOutput c newAcc t :=
  (physical_identity_refinement c newAcc t).1.ram1.symm

/-- Executed tags at the physical output equal the independent input-only
specification, through the proved physical-to-logical state simulation. -/
theorem physical_identity_output_exact (c : Config) (newAcc : Nat → Bool) (t : Nat) :
    physicalIdentityOutput c newAcc t = contributors c newAcc t := by
  rw [physical_identity_output_refinement, identity_output_exact]

/-- Each active physical cell carries the event list for its actual future
read clock, including the two RAM output registers after that cell. -/
theorem physical_identity_memory_events (c : Config) (newAcc : Nat → Bool)
    (t i : Nat) (hi : i < c.memorySize) :
    (physicalIdentityRun c newAcc t).data.memory
        (((physicalIdentityRun c newAcc t).data.address + i) % c.memorySize) =
      contributors c newAcc (t + (i + 2)) := by
  have hrel := (physical_identity_refinement c newAcc t).1.memory.2 i hi
  have hf : slot [] (identityRun c newAcc t).data.flatten (i + 2) =
      slot [] (identityRun c newAcc t).data.memory i := by
    change slot [] ((identityRun c newAcc t).data.memory ++
      [(identityRun c newAcc t).data.adder1, (identityRun c newAcc t).data.adder0]) i = _
    exact slot_append_left [] _ _ i (by simpa [identity_memory_size] using hi)
  have hslots := identity_slots c newAcc t (i + 2) (by
    simp only [Config.length]
    omega)
  exact hrel.symm.trans (hf.symm.trans hslots)

theorem physical_identity_nodup (c : Config) (newAcc : Nat → Bool) (t : Nat) :
    (physicalIdentityOutput c newAcc t).Nodup := by
  rw [physical_identity_output_refinement]
  exact identity_nodup c newAcc t

theorem physical_identity_ordered (c : Config) (newAcc : Nat → Bool) (t : Nat) :
    (physicalIdentityOutput c newAcc t).Pairwise (fun a b => a < b) := by
  rw [physical_identity_output_refinement]
  exact identity_ordered c newAcc t

theorem physical_identity_lane (c : Config) (newAcc : Nat → Bool) (t e : Nat)
    (he : e ∈ physicalIdentityOutput c newAcc t) : e % c.length = t % c.length := by
  rw [physical_identity_output_refinement] at he
  exact identity_lane c newAcc t e he

theorem physical_identity_before_output (c : Config) (newAcc : Nat → Bool) (t e : Nat)
    (he : e ∈ physicalIdentityOutput c newAcc t) : e + c.length ≤ t := by
  rw [physical_identity_output_exact] at he
  exact contribution_before_output c newAcc t e he

theorem physical_identity_first_delivery (c : Config) (newAcc : Nat → Bool) (t : Nat) :
    t ∈ physicalIdentityOutput c newAcc (t + c.length) := by
  rw [physical_identity_output_refinement]
  exact identity_first_delivery c newAcc t

theorem physical_identity_first_occurrence (c : Config) (newAcc : Nat → Bool) (e : Nat) :
    e ∈ physicalIdentityOutput c newAcc (e + c.length) ∧
      ∀ t, t < e + c.length → e ∉ physicalIdentityOutput c newAcc t := by
  refine ⟨physical_identity_first_delivery c newAcc e, ?_⟩
  intro t ht he
  have hb := physical_identity_before_output c newAcc t e he
  omega

theorem physical_identity_newest (c : Config) (newAcc : Nat → Bool) (t : Nat) :
    (physicalIdentityOutput c newAcc (t + c.length)).getLast? = some t := by
  rw [physical_identity_output_refinement]
  exact identity_newest c newAcc t

theorem physical_identity_first_delivery_order (c : Config) (newAcc : Nat → Bool) (s t : Nat) :
    s ∈ physicalIdentityOutput c newAcc (s + c.length) ∧
      t ∈ physicalIdentityOutput c newAcc (t + c.length) ∧
      (s + c.length < t + c.length ↔ s < t) :=
  ⟨physical_identity_first_delivery c newAcc s, physical_identity_first_delivery c newAcc t,
    first_delivery_order c s t⟩

structure PhysicalIdentityContract (c : Config) (input : Nat → Sample)
    (newAcc : Nat → Bool) : Prop where
  erasure : ∀ t, erasePhysicalIdentity c input (physicalIdentityRun c newAcc t) =
    physicalRun c (fun _ => 0) input newAcc t
  logical : ∀ t, DataCorrespondence [] c.memorySize (identityRun c newAcc t).data
    (physicalIdentityRun c newAcc t).data ∧
    (identityRun c newAcc t).control = (physicalIdentityRun c newAcc t).control
  events : ∀ t, physicalIdentityOutput c newAcc t = contributors c newAcc t
  memory : ∀ t i, i < c.memorySize →
    (physicalIdentityRun c newAcc t).data.memory
      (((physicalIdentityRun c newAcc t).data.address + i) % c.memorySize) =
    contributors c newAcc (t + (i + 2))
  unique : ∀ t, (physicalIdentityOutput c newAcc t).Nodup
  ordered : ∀ t, (physicalIdentityOutput c newAcc t).Pairwise (fun a b => a < b)
  lane : ∀ t e, e ∈ physicalIdentityOutput c newAcc t → e % c.length = t % c.length
  delivered : ∀ t, t ∈ physicalIdentityOutput c newAcc (t + c.length)
  earliest : ∀ e, e ∈ physicalIdentityOutput c newAcc (e + c.length) ∧
    ∀ t, t < e + c.length → e ∉ physicalIdentityOutput c newAcc t
  current : ∀ t, (physicalIdentityOutput c newAcc (t + c.length)).getLast? = some t

/-- Physical provenance includes full-state erasure, address-indexed event
lists, exact first occurrence, uniqueness, chronological order, and lane
preservation for every prefix of arbitrary input and control histories. -/
theorem complete_physical_identity_contract (c : Config) (input : Nat → Sample)
    (newAcc : Nat → Bool) : PhysicalIdentityContract c input newAcc :=
  ⟨physical_identity_erasure c input newAcc, physical_identity_refinement c newAcc,
    physical_identity_output_exact c newAcc, physical_identity_memory_events c newAcc,
    physical_identity_nodup c newAcc, physical_identity_ordered c newAcc,
    physical_identity_lane c newAcc, physical_identity_first_delivery c newAcc,
    physical_identity_first_occurrence c newAcc, physical_identity_newest c newAcc⟩

end Casper.SimpleBramVacc
