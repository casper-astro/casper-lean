import CasperLean.Blocks.SimpleBramVaccModel

/-! Physical-address read-before-write RAM and the represented cyclic-memory
datapath. This bridge uses actual point writes at the source counter address;
the desired delay law is not a premise. The full memory may be deeper than
the active ring, and all unaddressed locations retain their initial contents. -/

namespace Casper.SimpleBramVacc

/-- One synchronous count-limited step, with upper count N-1. -/
def ramCounterStep (N q : Nat) : Nat := if q + 1 = N then 0 else q + 1

theorem ramCounterStep_mod (N q : Nat) (hq : q < N) :
    ramCounterStep N q = (q + 1) % N := by
  by_cases h : q + 1 = N
  · simp [ramCounterStep, h]
  · have hl : q + 1 < N := by omega
    simp [ramCounterStep, h, Nat.mod_eq_of_lt hl]

theorem ramCounterStep_bound (N q : Nat) (hq : q < N) :
    ramCounterStep N q < N := by
  rw [ramCounterStep_mod N q hq]
  exact Nat.mod_lt _ (by omega)

def ramCounterRun (N : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => ramCounterStep N (ramCounterRun N t)

theorem ramCounterRun_mod (N : Nat) (hN : 0 < N) (t : Nat) :
    ramCounterRun N t = t % N := by
  induction t with
  | zero => simp [ramCounterRun]
  | succ t ih =>
    rw [ramCounterRun, ih, ramCounterStep_mod N _ (Nat.mod_lt _ hN)]
    exact Nat.mod_add_mod t N 1

theorem ramCounterRun_period (N : Nat) (hN : 0 < N) (t : Nat) :
    ramCounterRun N (t + N) = ramCounterRun N t := by
  simp [ramCounterRun_mod N hN]

/-- Two distinct offsets in one complete tour cannot name the same cell. -/
theorem ring_offset_ne (N q k : Nat) (hN : 0 < N) (hk : 0 < k) (hkN : k < N) :
    (q + k) % N ≠ q % N := by
  have hb := Nat.mod_lt q hN
  rw [← Nat.mod_add_mod]
  by_cases hsmall : q % N + k < N
  · rw [Nat.mod_eq_of_lt hsmall]
    omega
  · have hle : N ≤ q % N + k := by omega
    rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega : q % N + k - N < N)]
    omega

/-- Native point-write semantics, defined for every physical location. -/
def memoryWrite (memory : Nat → α) (address : Nat) (word : α) : Nat → α :=
  fun location => if location = address then word else memory location

theorem memoryWrite_at (memory : Nat → α) (address : Nat) (word : α) :
    memoryWrite memory address word address = word := by simp [memoryWrite]

theorem memoryWrite_away (memory : Nat → α) (address location : Nat) (word : α)
    (hne : location ≠ address) :
    memoryWrite memory address word location = memory location := by
  simp [memoryWrite, hne]

/-- The abstraction relates physical addresses to logical read-order slots.
It is a state representation relation, not an assumed output contract. -/
def RingRelation (zero : α) (N address : Nat) (logical : List α)
    (physical : Nat → α) : Prop :=
  logical.length = N ∧
    ∀ i, i < N → slot zero logical i = physical ((address + i) % N)

/-- Advancing the native address and performing one point write corresponds
to rotating the read-order list and replacing its last cell. -/
theorem ring_relation_step (zero : α) (N address : Nat) (logical : List α)
    (physical : Nat → α) (word : α) (hN : 0 < N) (hq : address < N)
    (h : RingRelation zero N address logical physical) :
    RingRelation zero N (ramCounterStep N address) (queueStep logical word)
      (memoryWrite physical address word) := by
  have hlen := h.1
  constructor
  · have hne : logical ≠ [] := by intro he; rw [he] at hlen; simp at hlen; omega
    cases logical with
    | nil => exact False.elim (hne rfl)
    | cons head rest => simp [queueStep] at *; omega
  · intro i hi
    rw [slot_queueStep zero logical word i (by omega), hlen]
    have haddr : (ramCounterStep N address + i) % N = (address + (i + 1)) % N := by
      rw [ramCounterStep_mod N address hq, Nat.mod_add_mod]
      congr 1
      omega
    rw [haddr]
    by_cases hlast : i + 1 = N
    · simp [hlast, Nat.mod_eq_of_lt hq, memoryWrite]
    · have hnext : i + 1 < N := by omega
      rw [ite_eq_left hnext, h.2 (i + 1) hnext]
      have hne : (address + (i + 1)) % N ≠ address := by
        simpa only [Nat.mod_eq_of_lt hq] using
          ring_offset_ne N address (i + 1) hN (by omega) hnext
      simp [memoryWrite, hne]

/-- Four explicit pipeline registers with physical RAM and its address counter. -/
structure PhysicalDataState (α : Type) where
  adder0 : α
  adder1 : α
  ram0 : α
  ram1 : α
  address : Nat
  memory : Nat → α

def PhysicalDataState.initial (zero : α) (initialMemory : Nat → α) : PhysicalDataState α :=
  ⟨zero, zero, zero, zero, 0, initialMemory⟩

/-- The read uses the old memory. The point write uses the old second adder
register, and only then does the source counter advance to its next address. -/
def PhysicalDataState.advance (N : Nat) (s : PhysicalDataState α)
    (injected : α) : PhysicalDataState α :=
  ⟨injected, s.adder0, s.memory s.address, s.ram0,
    ramCounterStep N s.address, memoryWrite s.memory s.address s.adder1⟩

structure DataCorrespondence (zero : α) (N : Nat) (logical : DataState α)
    (physical : PhysicalDataState α) : Prop where
  address : physical.address < N
  adder0 : logical.adder0 = physical.adder0
  adder1 : logical.adder1 = physical.adder1
  ram0 : logical.ram0 = physical.ram0
  ram1 : logical.ram1 = physical.ram1
  memory : RingRelation zero N physical.address logical.memory physical.memory

theorem physical_initial_correspondence (zero : α) (N : Nat) (hN : 0 < N)
    (initialMemory : Nat → α) (hzero : ∀ i, i < N → initialMemory i = zero) :
    DataCorrespondence zero N (DataState.initial zero N)
      (PhysicalDataState.initial zero initialMemory) := by
  refine ⟨hN, rfl, rfl, rfl, rfl, ?_⟩
  constructor
  · simp [DataState.initial]
  · intro i hi
    simpa [DataState.initial, PhysicalDataState.initial, slot_replicate,
      Nat.mod_eq_of_lt hi] using (hzero i hi).symm

theorem physical_data_step (zero : α) (N : Nat) (hN : 0 < N)
    (logical : DataState α) (physical : PhysicalDataState α) (word : α)
    (h : DataCorrespondence zero N logical physical) :
    DataCorrespondence zero N (logical.advance zero word) (physical.advance N word) := by
  have hlen := h.memory.1
  have hne : logical.memory ≠ [] := by
    intro he
    rw [he] at hlen
    simp at hlen
    omega
  have hread : slot zero logical.memory 0 = physical.memory physical.address := by
    simpa only [Nat.add_zero, Nat.mod_eq_of_lt h.address] using h.memory.2 0 hN
  have hqueue : (logical.advance zero word).memory = queueStep logical.memory logical.adder1 := by
    cases hm : logical.memory with
    | nil => exact False.elim (hne hm)
    | cons old rest => simp [DataState.advance, queueStep, hm]
  refine ⟨ramCounterStep_bound N physical.address h.address, ?_, ?_, ?_, ?_, ?_⟩
  · cases hm : logical.memory <;> simp [DataState.advance, PhysicalDataState.advance, hm]
  · cases hm : logical.memory <;> simpa [DataState.advance, PhysicalDataState.advance, hm] using h.adder0
  · cases hm : logical.memory with
    | nil => exact False.elim (hne hm)
    | cons old rest =>
      simpa [DataState.advance, PhysicalDataState.advance, hm, slot] using hread
  · cases hm : logical.memory <;> simpa [DataState.advance, PhysicalDataState.advance, hm] using h.ram0
  · change RingRelation zero N (ramCounterStep N physical.address)
      (logical.advance zero word).memory (memoryWrite physical.memory physical.address physical.adder1)
    rw [hqueue, h.adder1]
    exact ring_relation_step zero N physical.address logical.memory physical.memory
      physical.adder1 hN h.address h.memory

/-- Independent physical-address accumulator state, with the same source
edge detector and counter control but no logical memory list. -/
structure PhysicalState (c : Config) where
  data : PhysicalDataState (BitVec c.width)
  control : Control

def PhysicalState.initial (c : Config) (initialMemory : Nat → BitVec c.width) : PhysicalState c :=
  ⟨PhysicalDataState.initial 0 initialMemory, initialControl⟩

def physicalStep (c : Config) (s : PhysicalState c) (x : Sample) (newAcc : Bool) : PhysicalState c :=
  let feedback := if valid c.length s.control then 0 else s.data.ram1
  ⟨s.data.advance c.memorySize (addWord c x feedback), controlStep c.length s.control newAcc⟩

def physicalRun (c : Config) (initialMemory : Nat → BitVec c.width)
    (input : Nat → Sample) (newAcc : Nat → Bool) : Nat → PhysicalState c
  | 0 => PhysicalState.initial c initialMemory
  | t + 1 => physicalStep c (physicalRun c initialMemory input newAcc t) (input t) (newAcc t)

/-- Unbounded refinement follows from a proved one-step simulation, including
the accumulator's feedback-dependent arithmetic injections. Only the stated
zero initialization of the active RAM cells is an environmental premise. -/
theorem physical_circuit_refinement (c : Config) (initialMemory : Nat → BitVec c.width)
    (hzero : ∀ i, i < c.memorySize → initialMemory i = 0)
    (input : Nat → Sample) (newAcc : Nat → Bool) (t : Nat) :
    DataCorrespondence 0 c.memorySize (run c input newAcc t).data
      (physicalRun c initialMemory input newAcc t).data ∧
      (run c input newAcc t).control = (physicalRun c initialMemory input newAcc t).control := by
  induction t with
  | zero =>
    exact ⟨physical_initial_correspondence 0 c.memorySize c.memoryPositive initialMemory hzero, rfl⟩
  | succ t ih =>
    have hfeedback :
        (if valid c.length (run c input newAcc t).control then 0 else (run c input newAcc t).data.ram1) =
        (if valid c.length (physicalRun c initialMemory input newAcc t).control then 0
          else (physicalRun c initialMemory input newAcc t).data.ram1) := by
      rw [ih.2, ih.1.ram1]
    constructor
    · simp only [run, step, physicalRun, physicalStep]
      rw [hfeedback]
      exact physical_data_step 0 c.memorySize c.memoryPositive _ _ _ ih.1
    · simpa only [run, step, physicalRun, physicalStep] using
        congrArg (fun q => controlStep c.length q (newAcc t)) ih.2

/-- No unvisited location changes, even in a memory deeper than the ring. -/
theorem unused_memory_unchanged (c : Config) (initialMemory : Nat → BitVec c.width)
    (input : Nat → Sample) (newAcc : Nat → Bool) (t location : Nat)
    (hlocation : c.memorySize ≤ location) :
    (physicalRun c initialMemory input newAcc t).data.memory location = initialMemory location := by
  have haddr : ∀ s, (physicalRun c initialMemory input newAcc s).data.address < c.memorySize := by
    intro s
    induction s with
    | zero => exact c.memoryPositive
    | succ s ih => exact ramCounterStep_bound _ _ ih
  induction t with
  | zero => rfl
  | succ t ih =>
    change memoryWrite (physicalRun c initialMemory input newAcc t).data.memory
      (physicalRun c initialMemory input newAcc t).data.address
      (physicalRun c initialMemory input newAcc t).data.adder1 location = _
    rw [memoryWrite_away _ _ _ _ (by have := haddr t; omega)]
    exact ih

theorem physical_address_schedule (c : Config) (initialMemory : Nat → BitVec c.width)
    (input : Nat → Sample) (newAcc : Nat → Bool) (t : Nat) :
    (physicalRun c initialMemory input newAcc t).data.address = t % c.memorySize := by
  have hrun : (physicalRun c initialMemory input newAcc t).data.address = ramCounterRun c.memorySize t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      simpa only [physicalRun, physicalStep, PhysicalDataState.advance, ramCounterRun] using
        (congrArg (ramCounterStep c.memorySize) ih)
  rw [hrun, ramCounterRun_mod c.memorySize c.memoryPositive]

/-- The source requests max(ceil(log2(L-2)),2) address bits. Since L=N+4
and N>0, ceil(log2(N+2)) is log2(N+1)+1; the capacity interval below
proves the exact integer interpretation without floating-point logarithms. -/
def bramAddressWidth (c : Config) : Nat := max (Nat.log2 (c.memorySize + 1) + 1) 2

def bramDepth (c : Config) : Nat := 2 ^ bramAddressWidth c

theorem bram_address_width_capacity (c : Config) :
    2 ≤ bramAddressWidth c ∧
      2 ^ (bramAddressWidth c - 1) < c.length - 2 ∧
      c.length - 2 ≤ bramDepth c := by
  have hn := c.memoryPositive
  have hlog : 1 ≤ Nat.log2 (c.memorySize + 1) := by
    rw [Nat.log2_def]
    split <;> omega
  have hmax : max (Nat.log2 (c.memorySize + 1) + 1) 2 = Nat.log2 (c.memorySize + 1) + 1 :=
    Nat.max_eq_left (by omega)
  have hcap := counter_width_capacity (c.memorySize + 1) (by omega)
  simp only [counterWidth] at hcap
  simp only [bramAddressWidth, bramDepth, hmax, Config.length]
  omega

/-- Every executed address is physically in range, and the source really
allocates at least two extra unused locations beyond the active ring. -/
theorem physical_address_in_depth (c : Config) (initialMemory : Nat → BitVec c.width)
    (input : Nat → Sample) (newAcc : Nat → Bool) (t : Nat) :
    (physicalRun c initialMemory input newAcc t).data.address < bramDepth c ∧
      c.memorySize + 2 ≤ bramDepth c := by
  have hcap := (bram_address_width_capacity c).2.2
  have hmod := Nat.mod_lt t c.memoryPositive
  rw [physical_address_schedule]
  simp only [Config.length] at hcap
  omega

def physicalOutput (c : Config) (input : Nat → Sample) (newAcc : Nat → Bool) (t : Nat) : Output c :=
  let s := physicalRun c (fun _ => 0) input newAcc t
  ⟨s.data.ram1, valid c.length s.control⟩

/-- Public outputs of the physical-address circuit equal the represented
list-memory circuit on every input/control history and clock. -/
theorem physical_output_refinement (c : Config) (input : Nat → Sample)
    (newAcc : Nat → Bool) (t : Nat) :
    physicalOutput c input newAcc t = output c input newAcc t := by
  have h := physical_circuit_refinement c (fun _ => 0) (by intros; rfl) input newAcc t
  dsimp only [physicalOutput, output]
  rw [← h.1.ram1, ← h.2]

end Casper.SimpleBramVacc
