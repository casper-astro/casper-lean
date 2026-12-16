import Std

/-!
# Pipelined datapath of `casper_library_accumulators/addr_bram_vacc`

The represented circuit follows `system_1`, `system_12` of the pinned
`casper_library_accumulators.slx`.  The BRAM's active memory ring has `length - 6`
cells, read-before-write behavior, and two output registers.  Memory coordinates
are relative to the current physical cursor: advancing the cursor rotates this
view, and writes its last cell.  The address lemmas below establish that the
rotation preserves every other physical address and writes the old cursor.

All registers and memory cells start at zero.  This is the explicitly represented
primitive initialization convention; the source snapshot records RAM initialization
and counter starts, while external Xilinx primitive execution is a separate bridge.

The input stream consists of integer codes already quantized into output binary-
point units.  `width`-bit addition wraps modulo `2^width`; signed decoding and the
input-format quantizer are defined by the public family contract.
-/

namespace Casper.AddrBramVacc

/-- The adder's exact integer-code wrap operation. -/
def wrap (width : Nat) (value : Int) : Int := value % (2 ^ width : Int)

/-- Active RAM cells in cursor-relative coordinates, together with its physical
count-limited cursor. Only cell indices strictly below the ring size are used. -/
structure RingState where
  cells : Nat → Int
  cursor : Nat

def ringInit : RingState := { cells := fun _ => 0, cursor := 0 }

/-- Read-before-write ring update. Reading is performed from `state.cells 0`
before this update. The last new relative cell is the address just written. -/
def ringStep (size : Nat) (value : Int) (state : RingState) : RingState where
  cells := fun i => if i + 1 < size then state.cells (i + 1) else value
  cursor := (state.cursor + 1) % size

def ringRun (size : Nat) (input : Nat → Int) : Nat → RingState
  | 0 => ringInit
  | t + 1 => ringStep size (input t) (ringRun size input t)

theorem ring_step_preserves_cell (size : Nat) (value : Int)
    (state : RingState) (i : Nat) (hi : i + 1 < size) :
    (ringStep size value state).cells i = state.cells (i + 1) := by
  simp [ringStep, hi]

theorem ring_step_writes_last (size : Nat) (value : Int)
    (state : RingState) (hsize : 0 < size) :
    (ringStep size value state).cells (size - 1) = value := by
  have h : ¬size - 1 + 1 < size := by omega
  simp [ringStep, h]

/-- The same logical cell before/after cursor advancement has the same physical
address, including when the count-limited cursor wraps. -/
theorem ring_address_advance (size cursor i : Nat) :
    (((cursor + 1) % size) + i) % size = (cursor + (i + 1)) % size := by
  rw [Nat.add_mod ((cursor + 1) % size) i size]
  rw [Nat.mod_mod]
  rw [← Nat.add_mod (cursor + 1) i size]
  congr 1
  omega

/-- The last relative cell after rotation is exactly the old cursor's physical
address. Together with `ring_step_preserves_cell`, this is the single-write
interpretation of the cursor-relative memory implementation. -/
theorem ring_write_address (size cursor : Nat) (hsize : 0 < size)
    (hcursor : cursor < size) :
    (((cursor + 1) % size) + (size - 1)) % size = cursor := by
  rw [ring_address_advance]
  have h : size - 1 + 1 = size := by omega
  rw [h]
  simp [Nat.mod_eq_of_lt hcursor]

theorem ring_cursor_bounded (size : Nat) (input : Nat → Int)
    (t : Nat) (hsize : 0 < size) :
    (ringRun size input t).cursor < size := by
  cases t with
  | zero => exact hsize
  | succ t => exact Nat.mod_lt _ hsize

/-- Every active cell has a fully determined input-event identity. This proves
the memory obligation from the explicit ring writes, without assuming a delay
contract or equality between implementation and specification. -/
theorem ring_cell (size : Nat) (input : Nat → Int) (t i : Nat)
    (hi : i < size) :
    (ringRun size input t).cells i =
      if t + i < size then 0 else input (t + i - size) := by
  induction t generalizing i with
  | zero => simp [ringRun, ringInit, hi]
  | succ t ih =>
      change (if i + 1 < size then (ringRun size input t).cells (i + 1)
              else input t) =
        if t + 1 + i < size then 0 else input (t + 1 + i - size)
      by_cases hnext : i + 1 < size
      · rw [ite_eq_left hnext, ih (i + 1) hnext]
        have hsum : t + (i + 1) = t + 1 + i := by omega
        rw [hsum]
      · rw [ite_eq_right hnext]
        have hfill : ¬t + 1 + i < size := by omega
        have hindex : t + 1 + i - size = t := by omega
        simp only [hfill, ite_false, hindex]

theorem ring_read_startup (size : Nat) (input : Nat → Int) (t : Nat)
    (ht : t < size) : (ringRun size input t).cells 0 = 0 := by
  have hsize : 0 < size := by omega
  rw [ring_cell size input t 0 hsize]
  simp [ht]

/-- A read observes the value from exactly one complete address traversal ago.
This includes size=1, where reading before writing is essential. -/
theorem ring_read_delay (size : Nat) (input : Nat → Int) (t : Nat)
    (hsize : 0 < size) :
    (ringRun size input (t + size)).cells 0 = input t := by
  rw [ring_cell size input (t + size) 0 hsize]
  have hfill : ¬t + size + 0 < size := by omega
  have hindex : t + size + 0 - size = t := by omega
  simp only [hfill, ite_false, hindex]

/-- Registers of the represented source datapath. `ramSecond` is the feedback
wire, and `dout` is the separate one-cycle public output register. -/
structure DatapathState where
  dinFirst : Int
  dinSecond : Int
  muxFirst : Int
  muxSecond : Int
  adderFirst : Int
  adderSecond : Int
  bram : RingState
  ramFirst : Int
  ramSecond : Int
  dout : Int

def datapathInit : DatapathState where
  dinFirst := 0
  dinSecond := 0
  muxFirst := 0
  muxSecond := 0
  adderFirst := 0
  adderSecond := 0
  bram := ringInit
  ramFirst := 0
  ramSecond := 0
  dout := 0

/-- Every source node advances on every clock. `pulse` controls only the Mux;
it does not stall or reset memory, the input delays, or the output register. -/
def datapathStep (length width : Nat) (input : Int) (pulse : Bool)
    (state : DatapathState) : DatapathState where
  dinFirst := input
  dinSecond := state.dinFirst
  muxFirst := if pulse then 0 else state.ramSecond
  muxSecond := state.muxFirst
  adderFirst := wrap width (state.dinSecond + state.muxSecond)
  adderSecond := state.adderFirst
  bram := ringStep (length - 6) state.adderSecond state.bram
  ramFirst := state.bram.cells 0
  ramSecond := state.ramFirst
  dout := state.ramSecond

def datapathRun (length width : Nat) (input : Nat → Int)
    (pulse : Nat → Bool) : Nat → DatapathState
  | 0 => datapathInit
  | t + 1 => datapathStep length width (input t) (pulse t)
      (datapathRun length width input pulse t)

def feedback (length width : Nat) (input : Nat → Int)
    (pulse : Nat → Bool) (t : Nat) : Int :=
  (datapathRun length width input pulse t).ramSecond

def dataOut (length width : Nat) (input : Nat → Int)
    (pulse : Nat → Bool) (t : Nat) : Int :=
  (datapathRun length width input pulse t).dout

theorem datapath_reads_before_write (length width : Nat) (input : Int)
    (pulse : Bool) (state : DatapathState) :
    (datapathStep length width input pulse state).ramFirst = state.bram.cells 0 := rfl

theorem datapath_dinSecond_two (length width : Nat) (input : Nat → Int)
    (pulse : Nat → Bool) (t : Nat) :
    (datapathRun length width input pulse (t + 2)).dinSecond = input t := rfl

theorem datapath_muxSecond_two (length width : Nat) (input : Nat → Int)
    (pulse : Nat → Bool) (t : Nat) :
    (datapathRun length width input pulse (t + 2)).muxSecond =
      if pulse t then 0 else feedback length width input pulse t := rfl

theorem datapath_adderSecond_four (length width : Nat) (input : Nat → Int)
    (pulse : Nat → Bool) (t : Nat) :
    (datapathRun length width input pulse (t + 4)).adderSecond =
      wrap width (input t + (if pulse t then 0 else feedback length width input pulse t)) := rfl

theorem datapath_ramSecond_two (length width : Nat) (input : Nat → Int)
    (pulse : Nat → Bool) (t : Nat) :
    (datapathRun length width input pulse (t + 2)).ramSecond =
      (datapathRun length width input pulse t).bram.cells 0 := rfl

/-- The circuit's explicit memory state is exactly the generic proved ring fed
by the circuit's actual two-register adder output. -/
theorem datapath_bram_eq_ring (length width : Nat) (input : Nat → Int)
    (pulse : Nat → Bool) (t : Nat) :
    (datapathRun length width input pulse t).bram =
      ringRun (length - 6)
        (fun j => (datapathRun length width input pulse j).adderSecond) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simp only [datapathRun, datapathStep, ringRun]
      rw [ih]

theorem datapath_adderSecond_startup (length width : Nat) (input : Nat → Int)
    (pulse : Nat → Bool) (t : Nat) (ht : t < 4) :
    (datapathRun length width input pulse t).adderSecond = 0 := by
  have hcases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
    simp [datapathRun, datapathStep, datapathInit, wrap]

theorem feedback_startup (length width : Nat) (input : Nat → Int)
    (pulse : Nat → Bool) (t : Nat) (hLength : 7 ≤ length) (ht : t < length) :
    feedback length width input pulse t = 0 := by
  have hsize : 0 < length - 6 := by omega
  cases t with
  | zero => rfl
  | succ t =>
      cases t with
      | zero => rfl
      | succ t =>
          change (datapathRun length width input pulse (t + 2)).ramSecond = 0
          rw [datapath_ramSecond_two, datapath_bram_eq_ring]
          rw [ring_cell (length - 6)
            (fun j => (datapathRun length width input pulse j).adderSecond) t 0 hsize]
          simp only [Nat.add_zero]
          by_cases hfill : t < length - 6
          · simp only [hfill, ite_true]
          · rw [ite_eq_right hfill]
            have hsmall : t - (length - 6) < 4 := by omega
            exact datapath_adderSecond_startup length width input pulse _ hsmall

/-- Exact source-pipeline feedback equation for every time and arbitrary input
and control history. The BRAM read-before-write lemma and each actual register
stage are discharged above; no desired recurrence is an input hypothesis. -/
theorem feedback_recurrence (length width : Nat) (input : Nat → Int)
    (pulse : Nat → Bool) (t : Nat) (hLength : 7 ≤ length) :
    feedback length width input pulse (t + length) =
      wrap width (input t + (if pulse t then 0 else feedback length width input pulse t)) := by
  have hsize : 0 < length - 6 := by omega
  have htime : t + length = (t + 4 + (length - 6)) + 2 := by omega
  unfold feedback
  rw [htime, datapath_ramSecond_two, datapath_bram_eq_ring]
  rw [ring_read_delay (length - 6)
    (fun j => (datapathRun length width input pulse j).adderSecond) (t + 4) hsize]
  exact datapath_adderSecond_four length width input pulse t

theorem dataOut_zero (length width : Nat) (input : Nat → Int)
    (pulse : Nat → Bool) : dataOut length width input pulse 0 = 0 := rfl

theorem dataOut_succ (length width : Nat) (input : Nat → Int)
    (pulse : Nat → Bool) (t : Nat) :
    dataOut length width input pulse (t + 1) = feedback length width input pulse t := rfl

theorem dataOut_startup (length width : Nat) (input : Nat → Int)
    (pulse : Nat → Bool) (t : Nat) (hLength : 7 ≤ length) (ht : t ≤ length) :
    dataOut length width input pulse t = 0 := by
  cases t with
  | zero => rfl
  | succ t =>
      rw [dataOut_succ]
      exact feedback_startup length width input pulse t hLength (by omega)

theorem dataOut_recurrence (length width : Nat) (input : Nat → Int)
    (pulse : Nat → Bool) (t : Nat) (hLength : 7 ≤ length) :
    dataOut length width input pulse (t + length + 1) =
      wrap width (input t + (if pulse t then 0 else feedback length width input pulse t)) := by
  rw [dataOut_succ, feedback_recurrence length width input pulse t hLength]

theorem dataOut_first_input (length width : Nat) (input : Nat → Int)
    (pulse : Nat → Bool) (hLength : 7 ≤ length) :
    dataOut length width input pulse (length + 1) = wrap width (input 0) := by
  have h := dataOut_recurrence length width input pulse 0 hLength
  have hz := feedback_startup length width input pulse 0 hLength (by omega)
  simpa [hz] using h

/-- Arbitrarily long finite executions are consistent prefixes of executions on
infinite streams. No future input or control affects an earlier circuit state. -/
theorem datapathRun_prefix (length width : Nat) (input₁ input₂ : Nat → Int)
    (pulse₁ pulse₂ : Nat → Bool) (t : Nat) :
    (∀ j, j < t → input₁ j = input₂ j) →
    (∀ j, j < t → pulse₁ j = pulse₂ j) →
    datapathRun length width input₁ pulse₁ t =
      datapathRun length width input₂ pulse₂ t := by
  induction t with
  | zero => intro _ _; rfl
  | succ t ih =>
      intro hinput hpulse
      have hstate := ih (fun j hj => hinput j (by omega))
        (fun j hj => hpulse j (by omega))
      rw [datapathRun, datapathRun, hstate,
        hinput t (by omega), hpulse t (by omega)]

end Casper.AddrBramVacc
