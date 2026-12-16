import CasperLean.Blocks.AddrBramVaccDatapath
import CasperLean.Blocks.AddrBramVaccWidths

/-!
# Physical memory refinement and useful datapath witnesses

The source allocates a power-of-two BRAM but visits only `length - 6` addresses.
The represented ring is a view of those active physical addresses relative to
the count-limited cursor.  The coordinate maps below are inverse, and the ring
transition changes exactly the old cursor's physical memory cell.  The read
register observes that cell before its write.  All remaining physical addresses
retain their initial zero value.
-/

namespace Casper.AddrBramVacc

def physicalRamWidth (length : Nat) : Nat := max (nextPowerWidth (length - 4)) 2

def physicalRamDepth (length : Nat) : Nat := 2 ^ physicalRamWidth length

theorem physicalRamDepth_sufficient (length : Nat) :
    length - 6 ≤ physicalRamDepth length := by
  have hcapacity := nextPowerPeriod_ge (length - 4)
  have hwidth : nextPowerWidth (length - 4) ≤ physicalRamWidth length :=
    Nat.le_max_left _ _
  have hpower : 2 ^ nextPowerWidth (length - 4) ≤ 2 ^ physicalRamWidth length :=
    Nat.pow_le_pow_right (by decide) hwidth
  unfold nextPowerPeriod at hcapacity
  unfold physicalRamDepth
  omega

/-- The physical address of a cursor-relative cell; this branch form makes the
inverse map executable without any search. Both coordinates are below size. -/
def ringPhysicalAddress (size cursor offset : Nat) : Nat :=
  if cursor + offset < size then cursor + offset else cursor + offset - size

/-- The inverse cursor-relative coordinate of an active physical address. -/
def ringRelativeAddress (size cursor address : Nat) : Nat :=
  if cursor ≤ address then address - cursor else address + size - cursor

theorem ringPhysicalAddress_bounded (size cursor offset : Nat)
    (hc : cursor < size) (ho : offset < size) :
    ringPhysicalAddress size cursor offset < size := by
  unfold ringPhysicalAddress
  split <;> omega

theorem ringRelativeAddress_bounded (size cursor address : Nat)
    (hc : cursor < size) (ha : address < size) :
    ringRelativeAddress size cursor address < size := by
  unfold ringRelativeAddress
  split <;> omega

theorem ringPhysicalAddress_mod (size cursor offset : Nat)
    (hc : cursor < size) (ho : offset < size) :
    ringPhysicalAddress size cursor offset = (cursor + offset) % size := by
  unfold ringPhysicalAddress
  split
  next h => exact (Nat.mod_eq_of_lt h).symm
  next h =>
    have hb : cursor + offset - size < size := by omega
    have he : (cursor + offset - size) + size = cursor + offset := by omega
    have hm : ((cursor + offset - size) + size) % size = cursor + offset - size := by
      simp [Nat.mod_eq_of_lt hb]
    rw [he] at hm
    exact hm.symm

/-- Each logical cell corresponds to exactly one active physical address. -/
theorem ring_coordinates_left_inverse (size cursor offset : Nat)
    (hc : cursor < size) (ho : offset < size) :
    ringRelativeAddress size cursor (ringPhysicalAddress size cursor offset) = offset := by
  unfold ringPhysicalAddress
  split
  next h =>
    have hle : cursor ≤ cursor + offset := by omega
    simp only [ringRelativeAddress, hle, ite_true]
    omega
  next h =>
    have hlt : ¬cursor ≤ cursor + offset - size := by omega
    simp only [ringRelativeAddress, hlt, ite_false]
    omega

/-- Every active physical address has a logical cell; no memory address is
duplicated or omitted by the cursor-relative representation. -/
theorem ring_coordinates_right_inverse (size cursor address : Nat)
    (hc : cursor < size) (ha : address < size) :
    ringPhysicalAddress size cursor (ringRelativeAddress size cursor address) = address := by
  unfold ringRelativeAddress
  split
  next h =>
    have hsum : cursor + (address - cursor) = address := by omega
    simp only [ringPhysicalAddress, hsum, ha, ite_true]
  next h =>
    have hsum : cursor + (address + size - cursor) = address + size := by omega
    have hnot : ¬address + size < size := by omega
    simp only [ringPhysicalAddress, hsum, hnot, ite_false]
    omega

theorem ring_physical_addresses_injective (size cursor i j : Nat)
    (hc : cursor < size) (hi : i < size) (hj : j < size)
    (he : ringPhysicalAddress size cursor i = ringPhysicalAddress size cursor j) : i = j := by
  have hi' := ring_coordinates_left_inverse size cursor i hc hi
  have hj' := ring_coordinates_left_inverse size cursor j hc hj
  rw [he] at hi'
  exact hi'.symm.trans hj'

/-- Advance changes each nonwritten cell's relative index by one; the old cursor
becomes the new last cell. This explicitly covers cursor wrap and size one. -/
theorem ring_relative_after_advance (size cursor address : Nat)
    (hc : cursor < size) (ha : address < size) :
    if address = cursor then
      ringRelativeAddress size ((cursor + 1) % size) address + 1 = size
    else
      ringRelativeAddress size ((cursor + 1) % size) address + 1 =
        ringRelativeAddress size cursor address := by
  by_cases hnext : cursor + 1 < size
  · rw [Nat.mod_eq_of_lt hnext]
    by_cases heq : address = cursor
    · subst address
      have hn : ¬cursor + 1 ≤ cursor := by omega
      simp only [ite_true, ringRelativeAddress, hn, ite_false]
      omega
    · by_cases hca : cursor ≤ address
      · have hn : cursor + 1 ≤ address := by omega
        simp only [heq, ite_false, ringRelativeAddress, hn, hca, ite_true]
        omega
      · have hn : ¬cursor + 1 ≤ address := by omega
        simp only [heq, ite_false, ringRelativeAddress, hn, hca]
        omega
  · have he : cursor + 1 = size := by omega
    rw [he, Nat.mod_self]
    by_cases heq : address = cursor
    · subst address
      simp only [ite_true, ringRelativeAddress, Nat.zero_le, ite_true, Nat.sub_zero]
      omega
    · have hca : ¬cursor ≤ address := by omega
      simp only [heq, ite_false, ringRelativeAddress, Nat.zero_le, ite_true,
        Nat.sub_zero, hca]
      omega

/-- Complete zero-initialized physical-memory view. The allocated but unvisited
addresses at or above the active ring size remain zero. -/
def ringPhysicalMemory (size : Nat) (state : RingState) (address : Nat) : Int :=
  if address < size then state.cells (ringRelativeAddress size state.cursor address) else 0

theorem ringPhysicalMemory_initial (size address : Nat) :
    ringPhysicalMemory size ringInit address = 0 := by
  simp [ringPhysicalMemory, ringInit]

theorem ringPhysicalMemory_read (size : Nat) (state : RingState)
    (hc : state.cursor < size) :
    ringPhysicalMemory size state state.cursor = state.cells 0 := by
  simp [ringPhysicalMemory, hc, ringRelativeAddress]

theorem ringPhysicalMemory_inactive (size address : Nat) (state : RingState)
    (ha : size ≤ address) : ringPhysicalMemory size state address = 0 := by
  simp [ringPhysicalMemory, show ¬address < size by omega]

theorem ringStep_physical_cell (size : Nat) (value : Int) (state : RingState)
    (address : Nat) (hc : state.cursor < size) (ha : address < size) :
    ringPhysicalMemory size (ringStep size value state) address =
      if address = state.cursor then value else ringPhysicalMemory size state address := by
  have hindex := ring_relative_after_advance size state.cursor address hc ha
  have hbound := ringRelativeAddress_bounded size state.cursor address hc ha
  simp only [ringPhysicalMemory, ha, ite_true, ringStep]
  by_cases heq : address = state.cursor
  · rw [ite_eq_left heq] at hindex
    rw [ite_eq_left heq]
    have hlast : ¬ringRelativeAddress size ((state.cursor + 1) % size) address + 1 < size := by
      omega
    simp only [hlast, ite_false]
  · rw [ite_eq_right heq] at hindex
    rw [ite_eq_right heq]
    have hnext : ringRelativeAddress size ((state.cursor + 1) % size) address + 1 < size := by
      omega
    rw [ite_eq_left hnext, hindex]

/-- A complete physical-memory refinement: exactly one physical cell is written
per clock. The argument is a representation invariant, not a desired child
delay contract supplied as a hypothesis. -/
theorem ringStep_physical_refinement (size : Nat) (value : Int) (state : RingState)
    (hc : state.cursor < size) :
    ringPhysicalMemory size (ringStep size value state) =
      fun address => if address = state.cursor then value else ringPhysicalMemory size state address := by
  funext address
  by_cases ha : address < size
  · exact ringStep_physical_cell size value state address hc ha
  · have hne : address ≠ state.cursor := by omega
    simp [ringPhysicalMemory, ha, hne]

/-- A second executable memory representation indexes cells by physical address
and performs a literal single-address write. It does not rotate memory cells. -/
structure PhysicalRingState where
  memory : Nat → Int
  cursor : Nat

def physicalRingInitial : PhysicalRingState :=
  { memory := fun _ => 0, cursor := 0 }

def physicalRingStep (size : Nat) (value : Int)
    (state : PhysicalRingState) : PhysicalRingState where
  memory := fun address => if address = state.cursor then value else state.memory address
  cursor := (state.cursor + 1) % size

def physicalRingRun (size : Nat) (input : Nat → Int) : Nat → PhysicalRingState
  | 0 => physicalRingInitial
  | t + 1 => physicalRingStep size (input t) (physicalRingRun size input t)

def physicalRingView (size : Nat) (state : RingState) : PhysicalRingState where
  memory := ringPhysicalMemory size state
  cursor := state.cursor

theorem physicalRingView_initial (size : Nat) :
    physicalRingView size ringInit = physicalRingInitial := by
  have hm : ringPhysicalMemory size ringInit = (fun _ => 0) := by
    funext address
    exact ringPhysicalMemory_initial size address
  exact congrArg (fun memory => ({ memory := memory, cursor := 0 } : PhysicalRingState)) hm

/-- The two independent memory transitions commute with the representation map. -/
theorem physicalRingStep_refinement (size : Nat) (value : Int) (state : RingState)
    (hc : state.cursor < size) :
    physicalRingView size (ringStep size value state) =
      physicalRingStep size value (physicalRingView size state) := by
  have hm := ringStep_physical_refinement size value state hc
  exact congrArg (fun memory =>
    ({ memory := memory, cursor := (state.cursor + 1) % size } : PhysicalRingState)) hm

/-- Unbounded execution equivalence between the relative ring and literal
physical single-address RAM. No state-correctness hypothesis is assumed. -/
theorem physicalRingRun_refinement (size : Nat) (input : Nat → Int)
    (t : Nat) (hsize : 0 < size) :
    physicalRingView size (ringRun size input t) = physicalRingRun size input t := by
  induction t with
  | zero => exact physicalRingView_initial size
  | succ t ih =>
    rw [ringRun, physicalRingRun,
      physicalRingStep_refinement size (input t) (ringRun size input t)
        (ring_cursor_bounded size input t hsize), ih]

theorem physicalRingRead_refinement (size : Nat) (input : Nat → Int)
    (t : Nat) (hsize : 0 < size) :
    (physicalRingRun size input t).memory (physicalRingRun size input t).cursor =
      (ringRun size input t).cells 0 := by
  rw [← physicalRingRun_refinement size input t hsize]
  exact ringPhysicalMemory_read size (ringRun size input t)
    (ring_cursor_bounded size input t hsize)

theorem physicalRingRead_delay (size : Nat) (input : Nat → Int)
    (t : Nat) (hsize : 0 < size) :
    (physicalRingRun size input (t + size)).memory
      (physicalRingRun size input (t + size)).cursor = input t := by
  rw [physicalRingRead_refinement size input (t + size) hsize,
    ring_read_delay size input t hsize]

theorem datapath_cursor_within_memory (length width : Nat) (input : Nat → Int)
    (pulse : Nat → Bool) (t : Nat) (hLength : 7 ≤ length) :
    (datapathRun length width input pulse t).bram.cursor < length - 6 ∧
    (datapathRun length width input pulse t).bram.cursor < physicalRamDepth length := by
  have hsize : 0 < length - 6 := by omega
  have hcursor : (datapathRun length width input pulse t).bram.cursor < length - 6 := by
    rw [datapath_bram_eq_ring]
    exact ring_cursor_bounded _ _ _ hsize
  have hdepth := physicalRamDepth_sufficient length
  constructor <;> omega

/-- The represented RAM's first output register reads the old physical cursor
cell, while that very cell is independently overwritten by the same step. -/
theorem datapath_physical_read_before_write (length width : Nat) (input : Nat → Int)
    (pulse : Nat → Bool) (t : Nat) (hLength : 7 ≤ length) :
    (datapathRun length width input pulse (t + 1)).ramFirst =
      ringPhysicalMemory (length - 6) (datapathRun length width input pulse t).bram
        (datapathRun length width input pulse t).bram.cursor := by
  have hc := (datapath_cursor_within_memory length width input pulse t hLength).1
  rw [ringPhysicalMemory_read _ _ hc]
  rfl

theorem datapath_physical_write (length width : Nat) (input : Nat → Int)
    (pulse : Nat → Bool) (t : Nat) (hLength : 7 ≤ length) :
    ringPhysicalMemory (length - 6) (datapathRun length width input pulse (t + 1)).bram =
      fun address =>
        if address = (datapathRun length width input pulse t).bram.cursor then
          (datapathRun length width input pulse t).adderSecond
        else ringPhysicalMemory (length - 6) (datapathRun length width input pulse t).bram address := by
  have hc := (datapath_cursor_within_memory length width input pulse t hLength).1
  exact ringStep_physical_refinement _ _ _ hc

theorem minimum_physical_ram :
    physicalRamDepth 8 = 4 ∧
    ringPhysicalAddress 2 0 1 = 1 ∧ ringRelativeAddress 2 0 1 = 1 := by decide

theorem wrap_one (width : Nat) (hw : 1 ≤ width) : wrap width 1 = 1 := by
  have hp : (1 : Int) < 2 ^ width := by
    cases width with
    | zero => omega
    | succ k =>
      have hk : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)
      simp only [Int.pow_succ]
      omega
  exact Int.emod_eq_of_lt (by decide) hp

/-- Every positive-width/positive-size configuration has a nonzero productive
input witness; controls are arbitrary, so this does not rely on favorable resets. -/
theorem datapath_productive_witness (length width : Nat) (input : Nat → Int)
    (pulse : Nat → Bool) (hLength : 7 ≤ length) (hWidth : 1 ≤ width)
    (hinput : input 0 = 1) :
    dataOut length width input pulse length = 0 ∧
    dataOut length width input pulse (length + 1) = 1 := by
  constructor
  · exact dataOut_startup length width input pulse length hLength (by omega)
  · rw [dataOut_first_input length width input pulse hLength, hinput, wrap_one width hWidth]

theorem datapath_accumulation_witness (length : Nat) (hLength : 7 ≤ length) :
    dataOut length 3 (fun _ => 1) (fun _ => false) (length + length + 1) = 2 := by
  have hfirst := feedback_recurrence length 3 (fun _ => 1) (fun _ => false) 0 hLength
  have hf : feedback length 3 (fun _ => 1) (fun _ => false) length = 1 := by
    simpa [feedback, datapathRun, datapathInit, wrap] using hfirst
  have hsecond := dataOut_recurrence length 3 (fun _ => 1) (fun _ => false) length hLength
  simpa [hf, wrap] using hsecond

theorem datapath_clearing_witness (length : Nat) (hLength : 7 ≤ length) :
    dataOut length 3 (fun _ => 1) (fun _ => true) (length + length + 1) = 1 := by
  have hsecond := dataOut_recurrence length 3 (fun _ => 1) (fun _ => true) length hLength
  simpa [wrap] using hsecond

theorem datapath_wrap_witness (length : Nat) (hLength : 7 ≤ length) :
    dataOut length 1 (fun _ => 1) (fun _ => false) (length + length + 1) = 0 := by
  have hfirst := feedback_recurrence length 1 (fun _ => 1) (fun _ => false) 0 hLength
  have hf : feedback length 1 (fun _ => 1) (fun _ => false) length = 1 := by
    simpa [feedback, datapathRun, datapathInit, wrap] using hfirst
  have hsecond := dataOut_recurrence length 1 (fun _ => 1) (fun _ => false) length hLength
  simpa [hf, wrap] using hsecond

theorem datapath_negative_input_witness (length : Nat) (hLength : 7 ≤ length) :
    dataOut length 3 (fun _ => -1) (fun _ => true) (length + 1) = 7 := by
  simpa [wrap] using dataOut_first_input length 3 (fun _ => -1) (fun _ => true) hLength

end Casper.AddrBramVacc
