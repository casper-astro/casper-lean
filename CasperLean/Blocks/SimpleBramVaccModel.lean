import CasperLean.Blocks.SimpleBramVaccControl

/-! Executable, clocked scalar circuit for the exact simple_bram_vacc family.
The BRAM store is held in cyclic read order. Its first entry is read BEFORE
being replaced, after which the address order advances by one. Two explicit
adder registers and two explicit RAM output registers are retained. -/

namespace Casper.SimpleBramVacc

/-- Decoded upstream fixed-point input: `code * 2^(-binaryPoint)`.
The input format is inherited in the source; it is not an output-mask parameter.
Every finite binary fixed-point input, of either signedness, has this form. -/
structure Sample where
  code : Int
  binaryPoint : Int
  deriving DecidableEq, Repr

/-- Truncation toward minus infinity at the output binary point. -/
def scaledInput (c : Config) (x : Sample) : Int :=
  if x.binaryPoint ≤ c.binaryPoint then
    x.code * (2 : Int) ^ (c.binaryPoint - x.binaryPoint).toNat
  else x.code / (2 : Int) ^ (x.binaryPoint - c.binaryPoint).toNat

def decode (c : Config) (w : BitVec c.width) : Int :=
  match c.arithmetic with
  | .signed => w.toInt
  | .unsigned => w.toNat

/-- Xilinx AddSub user-defined output precision: Truncate, Wrap, no carry port. -/
def addWord (c : Config) (x : Sample) (feedback : BitVec c.width) : BitVec c.width :=
  BitVec.ofInt c.width (scaledInput c x + decode c feedback)

/-- All four primitive pipeline registers are explicit. `memory` is ordered
by the next cyclic BRAM read, not a cache of the public specification. -/
structure DataState (α : Type) where
  adder0 : α
  adder1 : α
  ram0 : α
  ram1 : α
  memory : List α
  deriving Repr

def DataState.initial (zero : α) (size : Nat) : DataState α :=
  ⟨zero, zero, zero, zero, List.replicate size zero⟩

/-- The empty branch is totalization only; positive-size invariance rules it
out for every resolved configuration and every reachable clock. -/
def DataState.advance (zero : α) (s : DataState α) (injected : α) : DataState α :=
  match s.memory with
  | [] => ⟨injected, s.adder0, zero, s.ram0, []⟩
  | old :: rest => ⟨injected, s.adder0, old, s.ram0, rest ++ [s.adder1]⟩

def DataState.flatten (s : DataState α) : List α :=
  s.ram1 :: s.ram0 :: (s.memory ++ [s.adder1, s.adder0])

def queueStep (q : List α) (x : α) : List α := q.tail ++ [x]

/-- Read-before-write and register composition, with no assumed delay law. -/
theorem flatten_advance (zero : α) (s : DataState α) (x : α)
    (hne : s.memory ≠ []) :
    (s.advance zero x).flatten = queueStep s.flatten x := by
  cases s with
  | mk a0 a1 r0 r1 mem =>
    cases mem with
    | nil => exact False.elim (hne rfl)
    | cons old rest => simp [DataState.advance, DataState.flatten, queueStep, List.append_assoc]

theorem memory_size_advance (zero : α) (s : DataState α) (x : α) :
    (s.advance zero x).memory.length = s.memory.length := by
  cases hm : s.memory <;> simp [DataState.advance, hm]

theorem flatten_size (s : DataState α) : s.flatten.length = s.memory.length + 4 := by
  simp [DataState.flatten]

/-- An actual machine state includes the pulse extender and its edge memory. -/
structure State (c : Config) where
  data : DataState (BitVec c.width)
  control : Control

def State.initial (c : Config) : State c :=
  ⟨DataState.initial 0 c.memorySize, initialControl⟩

def step (c : Config) (s : State c) (x : Sample) (newAcc : Bool) : State c :=
  let feedback := if valid c.length s.control then 0 else s.data.ram1
  ⟨s.data.advance 0 (addWord c x feedback), controlStep c.length s.control newAcc⟩

def run (c : Config) (input : Nat → Sample) (newAcc : Nat → Bool) : Nat → State c
  | 0 => State.initial c
  | t + 1 => step c (run c input newAcc t) (input t) (newAcc t)

structure Output (c : Config) where
  dout : BitVec c.width
  valid : Bool

def output (c : Config) (input : Nat → Sample) (newAcc : Nat → Bool) (t : Nat) : Output c :=
  let s := run c input newAcc t
  ⟨s.data.ram1, valid c.length s.control⟩

/-- Public words are continuous; an option is never used to suppress invalid data. -/
def observe (c : Config) (input : Nat → Sample) (newAcc : Nat → Bool) (t : Nat) :
    Option (Output c) := some (output c input newAcc t)

theorem control_projection (c : Config) (input : Nat → Sample) (newAcc : Nat → Bool) (t : Nat) :
    (run c input newAcc t).control = controlRun c.length newAcc t := by
  induction t with
  | zero => rfl
  | succ t ih => simpa [run, step, controlRun] using congrArg (fun q => controlStep c.length q (newAcc t)) ih

theorem memory_size (c : Config) (input : Nat → Sample) (newAcc : Nat → Bool) (t : Nat) :
    (run c input newAcc t).data.memory.length = c.memorySize := by
  induction t with
  | zero => simp [run, State.initial, DataState.initial]
  | succ t ih => simpa [run, step, memory_size_advance] using ih

theorem memory_nonempty (c : Config) (input : Nat → Sample) (newAcc : Nat → Bool) (t : Nat) :
    (run c input newAcc t).data.memory ≠ [] := by
  intro h
  have hs := memory_size c input newAcc t
  rw [h] at hs
  have hp := c.memoryPositive
  simp at hs
  omega

def injected (c : Config) (input : Nat → Sample) (newAcc : Nat → Bool) (t : Nat) : BitVec c.width :=
  let s := run c input newAcc t
  addWord c (input t) (if valid c.length s.control then 0 else s.data.ram1)

theorem flattened_transition (c : Config) (input : Nat → Sample) (newAcc : Nat → Bool) (t : Nat) :
    (run c input newAcc (t + 1)).data.flatten =
      queueStep (run c input newAcc t).data.flatten (injected c input newAcc t) := by
  exact flatten_advance 0 (run c input newAcc t).data _ (memory_nonempty c input newAcc t)

/-- Family-local list lookup, avoiding any optional-value hardware convention. -/
def slot (zero : α) : List α → Nat → α
  | [], _ => zero
  | x :: _, 0 => x
  | _ :: xs, k + 1 => slot zero xs k

theorem slot_append_left (zero : α) (xs ys : List α) (i : Nat) (hi : i < xs.length) :
    slot zero (xs ++ ys) i = slot zero xs i := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using hi)

theorem slot_append_boundary (zero : α) (xs : List α) (x : α) :
    slot zero (xs ++ [x]) xs.length = x := by
  induction xs with
  | nil => rfl
  | cons y ys ih => exact ih

theorem slot_queueStep (zero : α) (xs : List α) (x : α) (i : Nat) (hi : i < xs.length) :
    slot zero (queueStep xs x) i =
      if i + 1 < xs.length then slot zero xs (i + 1) else x := by
  cases xs with
  | nil => simp at hi
  | cons y ys =>
    by_cases h : i < ys.length
    · simpa [queueStep, slot, h, show i + 1 < (y :: ys).length by simpa using h] using
        slot_append_left zero ys [x] i h
    · have he : i = ys.length := by simp at hi; omega
      subst i
      simp [queueStep, slot_append_boundary]

theorem slot_replicate (zero : α) (n i : Nat) : slot zero (List.replicate n zero) i = zero := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => cases i <;> simp [List.replicate_succ, slot, ih]

/-- Circular address order is explicit and independent of payload values. -/
def addressOrder (size start : Nat) : List Nat := (List.range size).map (fun i => (start + i) % size)

/-- Every source block node and public edge is retained in the resolved graph.
Vendor execution is outside this syntax-level description. -/
def publicInputs : List String := ["new_acc", "din"]
def publicOutputs : List String := ["dout", "valid"]
def nodeKinds : List (String × String) :=
  [("1002", "AddSub"), ("1003", "Constant"), ("1004", "Mux"),
   ("1005", "delay_bram"), ("1006", "pulse_ext")]
def wiring : List (String × String) :=
  [("new_acc", "pulse_ext.in"), ("din", "Adder.a"),
   ("pulse_ext.out", "Mux.sel"), ("pulse_ext.out", "valid"),
   ("Constant.out", "Mux.d1"), ("delay_bram.out", "Mux.d0"),
   ("Mux.out", "Adder.b"), ("Adder.out", "delay_bram.in"),
   ("delay_bram.out", "dout")]

theorem interface_shape : publicInputs.length = 2 ∧ publicOutputs.length = 2 ∧
    nodeKinds.length = 5 ∧ wiring.length = 9 := by decide

/-- The embedded extender and its edge detector, with each fanout expanded. -/
def pulseNodes : List (String × String × String × String) := [
  ("system_1006", "1007", "in", "Inport"),
  ("system_1006", "1008", "Constant5", "xbsIndex_r4/Constant"),
  ("system_1006", "1009", "Counter3", "xbsIndex_r4/Counter"),
  ("system_1006", "1010", "Relational5", "xbsIndex_r4/Relational"),
  ("system_1006", "1011", "posedge", "SubSystem"),
  ("system_1006", "1245", "Armed", "xbsIndex_r4/Register"),
  ("system_1006", "1246", "Gate", "xbsIndex_r4/Logical"),
  ("system_1006", "1017", "out", "Outport"),
  ("system_1011", "1012", "In", "Inport"),
  ("system_1011", "1013", "Delay", "xbsIndex_r4/Delay"),
  ("system_1011", "1014", "Inverter", "xbsIndex_r4/Inverter"),
  ("system_1011", "1015", "Logical", "xbsIndex_r4/Logical"),
  ("system_1011", "1016", "Out", "Outport")]

def pulseWires : List (String × String) := [
  ("1011#out:1", "1009#in:1"),
  ("1011#out:1", "1245#in:1"),
  ("1011#out:1", "1245#in:2"),
  ("1007#out:1", "1011#in:1"),
  ("1010#out:1", "1246#in:1"),
  ("1245#out:1", "1246#in:2"),
  ("1246#out:1", "1017#in:1"),
  ("1246#out:1", "1009#in:2"),
  ("1008#out:1", "1010#in:2"),
  ("1009#out:1", "1010#in:1"),
  ("1015#out:1", "1016#in:1"),
  ("1012#out:1", "1015#in:2"),
  ("1012#out:1", "1013#in:1"),
  ("1014#out:1", "1015#in:1"),
  ("1013#out:1", "1014#in:1")]

theorem pulse_wiring :
    (pulseNodes.map (fun n => n.2.1)).Nodup ∧
    (pulseWires.map Prod.snd).Nodup ∧ pulseWires.length = 15 ∧
    (pulseWires.filter (fun w => w.1 == "1011#out:1")).map Prod.snd =
      ["1009#in:1", "1245#in:1", "1245#in:2"] ∧
    (pulseWires.filter (fun w => w.1 == "1246#out:1")).map Prod.snd =
      ["1017#in:1", "1009#in:2"] := by decide

/-- Saved control masks by SID. Logical blocks use full precision, so their
inactive numeric format fields do not override Boolean inputs. -/
def controlSettings : List (String × List (String × String)) := [
  ("1006", [("mask:pulse_len", "double(vec_len)"), ("mask_initialization", "bits = ceil(log2(pulse_len+1));")]),
  ("1008", [("const", "pulse_len"),
          ("arith_type", "Unsigned"), ("n_bits", "bits"), ("bin_pt", "0")]),
  ("1009", [("cnt_type", "Free Running"), ("cnt_to", "1023"), ("operation", "Up"),
          ("start_count", "0"), ("cnt_by_val", "1"),
          ("arith_type", "Unsigned"), ("n_bits", "bits"), ("bin_pt", "0"), ("load_pin", "off"), ("rst", "on"), ("en", "on")]),
  ("1010", [("mode", "a!=b"), ("op_type", "Bool"), ("en", "off"), ("latency", "0")]),
  ("1245", [("init", "0"), ("rst", "off"), ("en", "on")]),
  ("1246", [("logical_function", "AND"), ("inputs", "2"), ("en", "off"), ("latency", "0"), ("precision", "Full"),
          ("arith_type", "Unsigned"), ("n_bits", "8"), ("bin_pt", "2")]),
  ("1013", [("rst", "off"), ("en", "off"), ("latency", "1")]),
  ("1014", [("en", "off"), ("latency", "0")]),
  ("1015", [("logical_function", "AND"), ("inputs", "2"), ("en", "off"), ("latency", "0"), ("precision", "Full"),
          ("arith_type", "Unsigned"), ("n_bits", "8"), ("bin_pt", "2")])]

def controlSetting (sid key : String) : Option String :=
  (controlSettings.lookup sid).bind (fun fields => fields.lookup key)

theorem gate_settings :
    controlSetting "1245" "init" = some "0" ∧ controlSetting "1245" "en" = some "on" ∧
    controlSetting "1245" "rst" = some "off" ∧ controlSetting "1246" "latency" = some "0" ∧
    controlSetting "1246" "logical_function" = some "AND" ∧
    controlSetting "1246" "precision" = some "Full" ∧
    controlSettings.lookup "1246" = controlSettings.lookup "1015" := by decide

theorem composed_storage (c : Config) : c.memorySize + 2 + 2 = c.length := by
  simp [Config.length, Nat.add_assoc]

end Casper.SimpleBramVacc
