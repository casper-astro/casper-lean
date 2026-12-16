import CasperLean.Mathlib

/-!
# The pinned `casper_library_reorder/dbl_buffer` circuit

This is a family-local interpreter of the eleven Xilinx primitive instances in
`casper_library_reorder.slx`, SID 2. It is deliberately not `Netlist.run`.
The source has no initializer. Its two mask expressions are resolved outside
this interpreter. Memory cells carry a ghost writer clock, and observations
carry a ghost read clock; neither is a physical sideband.
-/

namespace Casper.DblBuffer

universe u

/-- The five public input ports, after type propagation and address checking. -/
structure Input (depth : Nat) (α : Type u) where
  rwMode : Bool
  wrAddr : Fin depth
  rdAddr : Fin depth
  din : α
  we : Bool
  deriving DecidableEq, Repr

/-- A word and the identity of its last write; `none` means initialized storage. -/
structure Cell (α : Type u) where
  value : α
  writer : Option Nat
  deriving DecidableEq, Repr

abbrev Memory (depth : Nat) (α : Type u) := Fin depth → Cell α
abbrev State (depth : Nat) (α : Type u) := Bool → Memory depth α

def initial (zero : α) : State depth α := fun _ _ => ⟨zero, none⟩

/-- Full-precision two-input mux: false selects d0, true selects d1. -/
def mux (select : Bool) (d0 d1 : α) : α := if select then d1 else d0

/-- `Mux4` and `Mux2`: false is bank 0; true is bank 1. -/
def bankAddress (bank : Bool) (i : Input depth α) : Fin depth :=
  if bank then mux i.rwMode i.rdAddr i.wrAddr
  else mux i.rwMode i.wrAddr i.rdAddr

/-- `Mux3` and `Mux1` route Boolean `zero` to the reading bank. -/
def bankWriteEnable (bank : Bool) (i : Input depth α) : Bool :=
  if bank then mux i.rwMode false i.we
  else mux i.rwMode i.we false

/-- The state transition of one single-port RAM. Read-before-write is separate. -/
def ramWrite (m : Memory depth α) (addr : Fin depth) (value : Cell α)
    (we : Bool) : Memory depth α :=
  fun a => if we then if a = addr then value else m a else m a

/-- Both RAMs execute in parallel, using the four routed control/address muxes. -/
def commit (s : State depth α) (clock : Nat) (i : Input depth α) : State depth α :=
  fun bank => ramWrite (s bank) (bankAddress bank i) ⟨i.din, some clock⟩
    (bankWriteEnable bank i)

/-- Executable event-indexed memory, used to state the circuit invariant. -/
def eventState (zero : α) (input : Nat → Input depth α) : Nat → State depth α
  | 0 => initial zero
  | n + 1 => commit (eventState zero input n) n (input n)

/-- A clocked delay primitive. Absence denotes unfilled modeled pipeline state. -/
def delay (latency : Nat) (input : Nat → Option α) (clock : Nat) : Option α :=
  if clock < latency then none else input (clock - latency)

/-- The four input mux registers and the two one-cycle data delays align here. -/
def front (input : Nat → Input depth α) (clock : Nat) : Option (Nat × Input depth α) :=
  delay 1 (fun n => some (n, input n)) clock

/-- Physical-clock memory state before the RAM action on that clock. -/
def memoryAt (zero : α) (input : Nat → Input depth α) : Nat → State depth α
  | 0 => initial zero
  | n + 1 =>
    match front input n with
    | none => memoryAt zero input n
    | some (event, i) => commit (memoryAt zero input n) event i

/-- An instrumented read. Only `cell.value` is a physical data output. -/
structure Observation (depth : Nat) (α : Type u) where
  readEvent : Nat
  bank : Bool
  address : Fin depth
  cell : Cell α
  deriving DecidableEq, Repr

/-- A RAM reads its old state even on a write clock (Read Before Write). -/
def ramRead (zero : α) (input : Nat → Input depth α) (bank : Bool)
    (clock : Nat) : Option (Observation depth α) :=
  match front input clock with
  | none => none
  | some (event, i) =>
    some ⟨event, bank, bankAddress bank i,
      memoryAt zero input clock bank (bankAddress bank i)⟩

/-- Both RAM output pipelines have exactly `csp_latency` stages. -/
def ramOut (zero : α) (latency : Nat) (input : Nat → Input depth α)
    (bank : Bool) : Nat → Option (Observation depth α) :=
  delay latency (ramRead zero input bank)

/-- `Delay2`, including the input-mux cycle. -/
def delayedMode (latency : Nat) (input : Nat → Input depth α) : Nat → Option Bool :=
  delay (latency + 1) (fun n => some (input n).rwMode)

/-- `Mux5` selects bram1 on false and bram0 on true, then registers once. -/
def run (zero : α) (latency : Nat) (input : Nat → Input depth α) :
    Nat → Option (Observation depth α) :=
  delay 1 (fun clock =>
    match delayedMode latency input clock with
    | none => none
    | some mode => mux mode (ramOut zero latency input true clock)
        (ramOut zero latency input false clock))

/-- Projection to the public payload. This does not invent a hardware valid port. -/
def output (zero : α) (latency : Nat) (input : Nat → Input depth α)
    (clock : Nat) : Option α :=
  (run zero latency input clock).map (fun o => o.cell.value)

/-- A total initialized-data view; startup `none` is represented by the zero word. -/
def dout (zero : α) (latency : Nat) (input : Nat → Input depth α) (clock : Nat) : α :=
  (output zero latency input clock).getD zero

theorem bankAddress_read (i : Input depth α) :
    bankAddress (!i.rwMode) i = i.rdAddr := by
  cases h : i.rwMode <;> simp [bankAddress, mux, h]

theorem bankAddress_write (i : Input depth α) :
    bankAddress i.rwMode i = i.wrAddr := by
  cases h : i.rwMode <;> simp [bankAddress, mux, h]

theorem bankWriteEnable_read (i : Input depth α) :
    bankWriteEnable (!i.rwMode) i = false := by
  cases h : i.rwMode <;> simp [bankWriteEnable, mux, h]

theorem bankWriteEnable_write (i : Input depth α) :
    bankWriteEnable i.rwMode i = i.we := by
  cases h : i.rwMode <;> simp [bankWriteEnable, mux, h]

theorem commit_cell (s : State depth α) (clock : Nat) (i : Input depth α)
    (bank : Bool) (addr : Fin depth) :
    commit s clock i bank addr =
      if i.we = true ∧ i.rwMode = bank ∧ i.wrAddr = addr
      then ⟨i.din, some clock⟩ else s bank addr := by
  cases bank <;> cases hm : i.rwMode <;> cases hw : i.we <;>
    simp [commit, ramWrite, bankAddress, bankWriteEnable, mux, hm, hw, eq_comm]

theorem front_zero (input : Nat → Input depth α) : front input 0 = none := rfl

theorem front_succ (input : Nat → Input depth α) (n : Nat) :
    front input (n + 1) = some (n, input n) := by
  simp [front, delay]

/-- The explicit one-clock front-end state bridge. -/
theorem memoryAt_succ (zero : α) (input : Nat → Input depth α) (n : Nat) :
    memoryAt zero input (n + 1) = eventState zero input n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (match front input (n + 1) with
      | none => memoryAt zero input (n + 1)
      | some (event, i) => commit (memoryAt zero input (n + 1)) event i) =
        commit (eventState zero input n) n (input n)
    rw [front_succ]
    exact congrArg (fun state => commit state n (input n)) ih

theorem reading_bank_unchanged (s : State depth α) (clock : Nat) (i : Input depth α) :
    commit s clock i (!i.rwMode) = s (!i.rwMode) := by
  funext a
  simp [commit, ramWrite, bankWriteEnable_read]

theorem write_disabled (s : State depth α) (clock : Nat) (i : Input depth α)
    (h : i.we = false) : commit s clock i = s := by
  funext b a
  simp [commit_cell, h]

end Casper.DblBuffer
