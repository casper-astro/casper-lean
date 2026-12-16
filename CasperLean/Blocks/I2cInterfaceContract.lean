import CasperLean.Core.Ports
import CasperLean.Blocks.I2cInterface
import CasperLean.Blocks.I2cInterfaceLineage
import CasperLean.Blocks.I2cInterfaceWitnesses

/-!
Full resolved family contract. The independent relation fixes every next-state
field and every public output; uniqueness rules out unmodeled internal choices.
The universal finite-prefix theorems cover arbitrary operation and controls.
Progress statements distinguish bus service from conditional serial service.
-/
namespace Casper.Blocks.I2cInterface

theorem stepWithMode_spec_unique (wbPulsed : Bool) (s : State) (i : Input) (a b : State)
    (ha : StepSpecWithMode wbPulsed s i a) (hb : StepSpecWithMode wbPulsed s i b) : a = b := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9,
    ha10, ha11, ha12, ha13, ha14, ha15⟩
  rcases hb with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9,
    hb10, hb11, hb12, hb13, hb14, hb15⟩
  have hbyte : a.byte = b.byte :=
    ((byteStep_spec_iff _ _ _).mp ha15).trans ((byteStep_spec_iff _ _ _).mp hb15).symm
  cases a
  cases b
  simp_all

theorem stepWithMode_spec_iff (wbPulsed : Bool) (s : State) (i : Input) (n : State) :
    StepSpecWithMode wbPulsed s i n ↔ n = stepWithMode wbPulsed s i := by
  constructor
  · intro h
    exact stepWithMode_spec_unique wbPulsed s i n (stepWithMode wbPulsed s i)
      h (stepWithMode_refines wbPulsed s i)
  · intro h; subst n; exact stepWithMode_refines wbPulsed s i

theorem step_spec_unique (s : State) (i : Input) (a b : State)
    (ha : StepSpec s i a) (hb : StepSpec s i b) : a = b :=
  stepWithMode_spec_unique true s i a b ha hb

theorem step_spec_iff (s : State) (i : Input) (n : State) :
    StepSpec s i n ↔ n = step s i := stepWithMode_spec_iff true s i n

theorem trace_spec_unique (initial : State) (input : Nat → Input)
    (trace : Nat → State) (h : TraceSpec initial input trace) :
    ∀ t, trace t = stateAt initial input t := by
  intro t
  induction t with
  | zero => exact h.1
  | succ t ih =>
    have hs := (step_spec_iff _ _ _).mp (h.2 t)
    simpa [stateAt, ih] using hs

theorem trace_spec_iff (initial : State) (input : Nat → Input)
    (trace : Nat → State) :
    TraceSpec initial input trace ↔ trace = stateAt initial input := by
  constructor
  · intro h; exact funext (trace_spec_unique initial input trace h)
  · intro h; subst trace; exact arbitrary_history_contract initial input

def ackSpecification (initial : Bool) (input : Nat → Input) : Nat → Bool
  | 0 => initial
  | t + 1 => if (input t).reset then false
      else (input t).cyc && (input t).stb && !ackSpecification initial input t

theorem ack_history (initial : State) (input : Nat → Input) (t : Nat) :
    (stateAt initial input t).wbAck = ackSpecification initial.wbAck input t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [stateAt, step, stepWithMode, wbRequest, wbActive, ackSpecification, ih]

theorem recurring_bus_progress (initial : State) (input : Nat → Input) (t : Nat)
    (hc0 : (input t).cyc = true) (hs0 : (input t).stb = true)
    (hc1 : (input (t + 1)).cyc = true) (hs1 : (input (t + 1)).stb = true)
    (hr0 : (input t).reset = false) (hr1 : (input (t + 1)).reset = false) :
    (run initial input (t + 1)).acknowledge = true ∨
    (run initial input (t + 2)).acknowledge = true := by
  cases h : (stateAt initial input t).wbAck <;>
    simp [run, observe, stateAt, step, stepWithMode, wbRequest, wbActive,
      hc0, hs0, hc1, hs1, hr0, hr1, h]

theorem held_request_period_two (s : State) (i j : Input)
    (hi : i.cyc = true ∧ i.stb = true) (hj : j.cyc = true ∧ j.stb = true)
    (hri : i.reset = false) (hrj : j.reset = false) :
    (step (step s i) j).wbAck = s.wbAck := by
  simp [step, stepWithMode, wbRequest, wbActive, hi.1, hi.2, hj.1, hj.2, hri, hrj]

inductive Register where
  | prescaleLow | prescaleHigh | control | transmit
  deriving DecidableEq

def registerNumber : Register → Nat
  | .prescaleLow => 0 | .prescaleHigh => 1 | .control => 2 | .transmit => 3

def registerValue (s : State) : Register → BitVec 8
  | .prescaleLow => s.preLo | .prescaleHigh => s.preHi
  | .control => s.control | .transmit => s.transmit

def resetValue : Register → BitVec 8
  | .prescaleLow | .prescaleHigh => 255
  | .control | .transmit => 0

/-- Independent history of the last source event affecting a byte register. -/
inductive RegisterEvent where
  | initial
  | reset (tick : Nat)
  | write (tick : Nat) (value : BitVec 8)
  deriving DecidableEq

def eventValue (r : Register) (initial : BitVec 8) : RegisterEvent → BitVec 8
  | .initial => initial | .reset _ => resetValue r | .write _ value => value

/-- Independent saved-request recurrence. Initial saved bits remain explicit;
no top-state execution is called when reconstructing request history. -/
structure CapturedWrite where
  selected : Bool
  address : BitVec 3
  data : BitVec 8
  deriving DecidableEq

def savedWrite (s : State) : CapturedWrite :=
  ⟨s.writeSelected, s.writeAddress, s.writeData⟩

def writeCaptureSpecification (initial : State) (input : Nat → Input) : Nat → CapturedWrite
  | 0 => ⟨initial.writeSelected, initial.writeAddress, initial.writeData⟩
  | t + 1 =>
      if (input t).reset then ⟨false, 0, 0⟩
      else if (input t).cyc && (input t).stb && !ackSpecification initial.wbAck input t then
        ⟨(input t).we && (input t).select.getLsbD 0,
          BitVec.ofNat 3 ((input t).address.toNat / 4), BitVec.ofNat 8 (input t).data.toNat⟩
      else writeCaptureSpecification initial input t

theorem captured_write_history (initial : State) (input : Nat → Input) (t : Nat) :
    savedWrite (stateAt initial input t) = writeCaptureSpecification initial input t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    by_cases hr : (input t).reset = true
    · simp [stateAt, step, stepWithMode, savedWrite, writeCaptureSpecification, hr]
    · have hr' : (input t).reset = false := by
        cases h : (input t).reset <;> simp_all
      by_cases hq : ((input t).cyc && (input t).stb &&
          !ackSpecification initial.wbAck input t) = true
      · simp [stateAt, step, stepWithMode, savedWrite, writeCaptureSpecification,
          wbRequest, wbActive, ack_history, hr', hq, capturedAddress, writeByte]
      · simpa [stateAt, step, stepWithMode, savedWrite, writeCaptureSpecification,
          wbRequest, wbActive, ack_history, hr', hq] using ih

def registerEvent (r : Register) (initial : State) (input : Nat → Input) : Nat → RegisterEvent
  | 0 => .initial
  | t + 1 =>
      let captured := writeCaptureSpecification initial input t
      if (input t).reset then .reset t
      else if ackSpecification initial.wbAck input t && captured.selected &&
          captured.address.toNat == registerNumber r
      then .write t captured.data
      else registerEvent r initial input t

theorem register_event_origin (r : Register) (initial : State) (input : Nat → Input) (t : Nat) :
    registerValue (stateAt initial input t) r =
    eventValue r (registerValue initial r) (registerEvent r initial input t) := by
  induction t with
  | zero => cases r <;> rfl
  | succ t ih =>
    simp only [registerEvent]
    rw [← captured_write_history initial input t]
    cases r <;>
      simp_all [registerValue, eventValue, registerNumber, resetValue,
        stateAt, step, stepWithMode, writeAccepted, writeAddressWithMode,
        writeDataWithMode, savedWrite, ack_history]
    all_goals split <;> simp_all
    all_goals split <;> simp_all

theorem register_event_is_prior (r : Register) (initial : State)
    (input : Nat → Input) (t k : Nat) (value : BitVec 8)
    (h : registerEvent r initial input t = .write k value) : k < t := by
  induction t with
  | zero => simp [registerEvent] at h
  | succ t ih =>
    simp only [registerEvent] at h
    split at h
    · contradiction
    · split at h
      · cases h; omega
      · exact Nat.lt_trans (ih h) (Nat.lt_succ_self t)

theorem equal_payload_distinct_write_events (a b : Nat) (word : BitVec 8) (h : a ≠ b) :
    RegisterEvent.write a word ≠ RegisterEvent.write b word := by
  intro he; cases he; exact h rfl

theorem input_prefix_determines_state (initial : State) (a b : Nat → Input) (n : Nat)
    (h : ∀ k, k < n → a k = b k) : stateAt initial a n = stateAt initial b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp : ∀ k, k < n → a k = b k := fun k hk => h k (by omega)
    simp [stateAt, ih hp, h n (by omega)]

/-- Upper byte-select bits are irrelevant, while bit zero is preserved.
This replaces the baseline's false all-selects-ignored assertion. -/
theorem upper_byte_select_is_ignored (wbPulsed : Bool) (s : State) (i : Input)
    (sel : BitVec 4) (h : sel.getLsbD 0 = i.select.getLsbD 0) :
    stepWithMode wbPulsed s { i with select := sel } = stepWithMode wbPulsed s i := by
  simp_all [stepWithMode, nextCommandWithMode, writeAccepted, writeAddressWithMode,
    writeDataWithMode, wbRequest, wbActive, registerIndex, writeByte,
    capturedAddress, childInput]

theorem address_decode_range (i : Input) : registerIndex i < 8 := by
  exact Nat.mod_lt _ (by decide)

theorem word_address_alias (a b : Input)
    (h : (a.address.toNat / 4) % 8 = (b.address.toNat / 4) % 8) :
    registerIndex a = registerIndex b := h

theorem reserved_read_is_zero (s : State) : readByte s 7 = 0 := rfl

theorem status_reserved_bits_zero (s : State) :
    (statusWord s).getLsbD 2 = false ∧ (statusWord s).getLsbD 3 = false ∧
    (statusWord s).getLsbD 4 = false := by
  cases h0 : s.rxAck <;> cases h1 : s.byte.bit.busy <;>
    cases h2 : s.arbitration <;> cases h3 : s.transfer <;> cases h4 : s.irqFlag <;>
    simp [statusWord, h0, h1, h2, h3, h4]

/-- A two-valued pulled-up open-drain abstraction, not vendor/analog evidence. -/
def resolvedPad (release externalRelease : Bool) : Bool := release && externalRelease

theorem open_drain_resolution (release externalRelease : Bool) :
    resolvedPad release externalRelease = true ↔ release = true ∧ externalRelease = true := by
  simp [resolvedPad]

def closedStep (s : State) (i : Input) : State :=
  step s { i with
    scl := resolvedPad s.byte.bit.sclOen i.scl,
    sda := resolvedPad s.byte.bit.sdaOen i.sda }

theorem closed_step_contract (s : State) (i : Input) :
    StepSpec s { i with
      scl := s.byte.bit.sclOen && i.scl,
      sda := s.byte.bit.sdaOen && i.sda } (closedStep s i) :=
  step_refines _ _

/-- Chosen initial digital state: explicit read/ACK seeds and an empty saved
request. Synchronous reset subsequently clears ACK as well as all saved bits;
this initializer is not a cold-power-up assertion. -/
def initialState (ackSeed : Bool) (dataSeed : BitVec 32)
    (doutSeed delayedSclSeed : Bool) : State :=
  ⟨255, 255, 0, 0, 0, false, false, false, false, ackSeed, false, 0, 0,
    false, dataSeed, byteInitial doutSeed delayedSclSeed⟩

def idleInput : Input := ⟨false, false, false, false, 15, 0, 0, true, true⟩

theorem productive_bus_witness_for_every_config (c : Config) (seed : State) :
    PlanContract c (generatePlan c) ∧
    (step (step seed idleInput) { idleInput with cyc := true, stb := true }).wbAck = true := by
  constructor
  · exact planner_contract c
  · simp [step, stepWithMode, wbRequest, wbActive, idleInput]

/-- The actual top-state sequence supplies the child's complete input history. -/
def childInputHistory (initial : State) (input : Nat → Input) (n : Nat) : ByteInput :=
  childInput (stateAt initial input n) (input n)

theorem child_history_exact (initial : State) (input : Nat → Input) (n : Nat) :
    lineageStateAt initial.byte (childInputHistory initial input) n =
      (stateAt initial input n).byte := by
  induction n with
  | zero => rfl
  | succ n ih => simp [lineageStateAt, childInputHistory, stateAt, step, stepWithMode, ih]

/-- Serial event tags reconstruct the real integrated sample and byte payload. -/
theorem top_byte_lineage_consistent (initial : State) (input : Nat → Input) (n : Nat) :
    LineageConsistent (stateAt initial input n).byte
      (lineageAt initial.byte (childInputHistory initial input) n) := by
  simpa [child_history_exact] using
    lineage_consistent initial.byte (childInputHistory initial input) n

/-- Every captured token in the integrated RX register names an actual earlier
filtered SCL edge and that edge's SDA sample, even when payloads are equal. -/
theorem top_byte_capture_source (initial : State) (input : Nat → Input)
    (n clock : Nat) (token : TaggedBit)
    (member : token ∈ taggedOctetTokens
      (lineageAt initial.byte (childInputHistory initial input) n).word)
    (origin : token.origin = .capture clock) :
    clock < n ∧
    ((stateAt initial input clock).byte.bit.sampledScl &&
      !(stateAt initial input clock).byte.bit.delayedScl) = true ∧
    token.value = (stateAt initial input clock).byte.bit.sampledSda := by
  simpa [child_history_exact] using
    lineage_word_capture_source initial.byte (childInputHistory initial input)
      n clock token member origin

/-- Every committed pulsed write after the initial edge has a selected real
request as its immediate predecessor, with exactly that request's payload. -/
theorem pulsed_write_trace_origin (initial : State) (input : Nat → Input) (t : Nat)
    (h : writeAccepted true (stateAt initial input (t + 1)) (input (t + 1)) = true) :
    (input t).reset = false ∧ (input t).cyc = true ∧ (input t).stb = true ∧
    (stateAt initial input t).wbAck = false ∧
    (input t).we = true ∧ (input t).select.getLsbD 0 = true ∧
    writeAddressWithMode true (stateAt initial input (t + 1)) (input (t + 1)) =
      registerIndex (input t) ∧
    writeDataWithMode true (stateAt initial input (t + 1)) (input (t + 1)) =
      writeByte (input t) :=
  pulsed_write_has_request_source (stateAt initial input t) (input t) (input (t + 1)) h

theorem complete_contract (c : Config) (initial : State) (input : Nat → Input) :
    PlanContract c (generatePlan c) ∧
    TraceSpec initial input (stateAt initial input) ∧
    (∀ trace, TraceSpec initial input trace → trace = stateAt initial input) ∧
    (∀ n, (runPrefix initial input n).length = n) ∧
    (∀ n, runPrefix initial input (n + 1) =
      runPrefix initial input n ++ [run initial input n]) ∧
    (∀ t, (run initial input t).error = some false ∧
      (run initial input t).sclDrive = false ∧ (run initial input t).sdaDrive = false) ∧
    (∀ t, OutputSpec (stateAt initial input t) (run initial input t)) ∧
    (∀ r t, registerValue (stateAt initial input t) r =
      eventValue r (registerValue initial r) (registerEvent r initial input t)) := by
  refine ⟨planner_contract c, arbitrary_history_contract initial input, ?_,
    prefix_length initial input, prefix_extension initial input, ?_,
    fun t => observe_refines (stateAt initial input t),
    fun r t => register_event_origin r initial input t⟩
  · intro trace h; exact (trace_spec_iff initial input trace).mp h
  · intro t; simp [run, observe]

end Casper.Blocks.I2cInterface

namespace Casper.Blocks.I2cInterface
namespace Simulink
open Casper.Simulink

inductive InPin where
  | reset | cyc | stb | we | select | address | data | scl | sda

inductive OutPin where
  | acknowledge | data | error | sclDrive | sdaDrive | sclRelease | sdaRelease | interrupt

def inputs : Ports :=
  ⟨InPin, fun
    | .select => packed 4
    | .address => unsignedTy 32
    | .data => packed 32
    | _ => flagTy, false⟩

def outputs : Ports := ⟨OutPin, fun | .data => packed 32 | _ => flagTy, false⟩

def readPins (x : PortFrame inputs) : Input :=
  ⟨(x.data .reset).getLsbD 0, (x.data .cyc).getLsbD 0, (x.data .stb).getLsbD 0,
   (x.data .we).getLsbD 0, x.data .select, x.data .address, x.data .data,
   (x.data .scl).getLsbD 0, (x.data .sda).getLsbD 0⟩

def frame (o : Output) : PortFrame outputs where
  data
    | .acknowledge => BitVec.ofBool o.acknowledge
    | .data => o.data
    | .error => BitVec.ofBool (o.error.getD false)
    | .sclDrive => BitVec.ofBool o.sclDrive
    | .sdaDrive => BitVec.ofBool o.sdaDrive
    | .sclRelease => BitVec.ofBool o.sclRelease
    | .sdaRelease => BitVec.ofBool o.sdaRelease
    | .interrupt => BitVec.ofBool o.interruptInternal
  pulse := false

def block (initial : State) : SimulinkBlock inputs outputs :=
  ⟨fun x t => frame (run initial (readPins ∘ x) t)⟩

theorem spec (c : Config) (initial : State) (x : Stream inputs) (t : Nat) :
    ∃ o, (block initial).run x t = frame o ∧
      OutputSpec (stateAt initial (readPins ∘ x) t) o :=
  ⟨_, rfl, (complete_contract c initial (readPins ∘ x)).2.2.2.2.2.2.1 t⟩

end Simulink
end Casper.Blocks.I2cInterface
