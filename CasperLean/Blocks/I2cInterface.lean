import CasperLean.Blocks.I2cInterfaceConfig
import CasperLean.Blocks.I2cInterfaceByte

/-!
Simultaneous-edge model of the repaired OpenCores register bank and its internal
byte/bit controller at 399af2dbf3766648359443b6389f79f72bb1368b.
`stateAt ... t` is the state before edge t; all RHS values are old values.
The yellow block ties the asynchronous reset inactive and sets WB_PULSED=1.
`step` is that generated configuration. `stepWithMode` also describes the
classic WB_PULSED=0 register path; its unused saved-request fields are inert.
The initial state is explicit because the source does not reset the read-data
register and because arbitrary pre-reset digital states are modeled.
-/
namespace Casper.Blocks.I2cInterface

structure Input where
  reset : Bool
  cyc : Bool
  stb : Bool
  we : Bool
  select : BitVec 4
  address : BitVec 32
  data : BitVec 32
  scl : Bool
  sda : Bool
  deriving DecidableEq

structure State where
  preLo : BitVec 8
  preHi : BitVec 8
  control : BitVec 8
  transmit : BitVec 8
  command : BitVec 8
  rxAck : Bool
  transfer : Bool
  irqFlag : Bool
  arbitration : Bool
  wbAck : Bool
  writeSelected : Bool
  writeAddress : BitVec 3
  writeData : BitVec 8
  wbInterrupt : Bool
  readData : BitVec 32
  byte : ByteState

def registerIndex (i : Input) : Nat := (i.address.toNat / 4) % 8

def writeByte (i : Input) : BitVec 8 := BitVec.ofNat 8 i.data.toNat

def capturedAddress (i : Input) : BitVec 3 := BitVec.ofNat 3 (i.address.toNat / 4)

theorem capturedAddress_toNat (i : Input) : (capturedAddress i).toNat = registerIndex i := rfl

def wbActive (i : Input) : Bool := i.cyc && i.stb

def wbRequest (s : State) (i : Input) : Bool := wbActive i && !s.wbAck

/-- The two generate branches use different request lifetimes. Pulsed mode
commits the saved selection; classic mode requires a still-active request. -/
def writeAccepted (wbPulsed : Bool) (s : State) (i : Input) : Bool :=
  if wbPulsed then s.wbAck && s.writeSelected
  else s.wbAck && wbActive i && i.we && i.select.getLsbD 0

def writeAddressWithMode (wbPulsed : Bool) (s : State) (i : Input) : Nat :=
  if wbPulsed then s.writeAddress.toNat else registerIndex i

def writeDataWithMode (wbPulsed : Bool) (s : State) (i : Input) : BitVec 8 :=
  if wbPulsed then s.writeData else writeByte i

def prescaleWord (s : State) : BitVec 16 :=
  BitVec.ofNat 16 (s.preLo.toNat + 256 * s.preHi.toNat)

def statusWord (s : State) : BitVec 8 :=
  BitVec.ofNat 8 ((if s.rxAck then 128 else 0) +
    (if s.byte.bit.busy then 64 else 0) + (if s.arbitration then 32 else 0) +
    (if s.transfer then 2 else 0) + (if s.irqFlag then 1 else 0))

def readByte (s : State) : Nat → BitVec 8
  | 0 => s.preLo
  | 1 => s.preHi
  | 2 => s.control
  | 3 => s.byte.sr
  | 4 => statusWord s
  | 5 => s.transmit
  | 6 => s.command
  | _ => 0

def childInput (s : State) (i : Input) : ByteInput where
  rst := i.reset
  nReset := true
  ena := s.control.getLsbD 7
  prescale := prescaleWord s
  start := s.command.getLsbD 7
  stop := s.command.getLsbD 6
  read := s.command.getLsbD 5
  write := s.command.getLsbD 4
  ackIn := s.command.getLsbD 3
  din := s.transmit
  scl := i.scl
  sda := i.sda

def commandAfterIdle (s : State) : BitVec 8 :=
  if s.byte.cmdAck || s.byte.bit.al then s.command &&& 8
  else s.command &&& 248

def nextCommandWithMode (wbPulsed : Bool) (s : State) (i : Input) : BitVec 8 :=
  if i.reset then 0
  else if writeAccepted wbPulsed s i && s.control.getLsbD 7 &&
      writeAddressWithMode wbPulsed s i == 4
    then writeDataWithMode wbPulsed s i
  else commandAfterIdle s

def nextCommand (s : State) (i : Input) : BitVec 8 := nextCommandWithMode true s i

/-- Every always block updates from the old state, including ACK, the saved
request, and the byte controller. No child-output oracle is used. -/
def stepWithMode (wbPulsed : Bool) (s : State) (i : Input) : State where
  preLo := if i.reset then 255
    else if writeAccepted wbPulsed s i && writeAddressWithMode wbPulsed s i == 0
      then writeDataWithMode wbPulsed s i else s.preLo
  preHi := if i.reset then 255
    else if writeAccepted wbPulsed s i && writeAddressWithMode wbPulsed s i == 1
      then writeDataWithMode wbPulsed s i else s.preHi
  control := if i.reset then 0
    else if writeAccepted wbPulsed s i && writeAddressWithMode wbPulsed s i == 2
      then writeDataWithMode wbPulsed s i else s.control
  transmit := if i.reset then 0
    else if writeAccepted wbPulsed s i && writeAddressWithMode wbPulsed s i == 3
      then writeDataWithMode wbPulsed s i else s.transmit
  command := nextCommandWithMode wbPulsed s i
  rxAck := if i.reset then false else s.byte.ackOut
  transfer := if i.reset then false else s.command.getLsbD 5 || s.command.getLsbD 4
  irqFlag := if i.reset then false
    else (s.byte.cmdAck || s.byte.bit.al || s.irqFlag) && !s.command.getLsbD 0
  arbitration := if i.reset then false
    else s.byte.bit.al || (s.arbitration && !s.command.getLsbD 7)
  wbAck := if i.reset then false else wbRequest s i
  writeSelected := if wbPulsed then
      if i.reset then false else if wbRequest s i then i.we && i.select.getLsbD 0
      else s.writeSelected
    else s.writeSelected
  writeAddress := if wbPulsed then
      if i.reset then 0 else if wbRequest s i then capturedAddress i else s.writeAddress
    else s.writeAddress
  writeData := if wbPulsed then
      if i.reset then 0 else if wbRequest s i then writeByte i else s.writeData
    else s.writeData
  wbInterrupt := if i.reset then false else s.irqFlag && s.control.getLsbD 6
  readData := BitVec.ofNat 32 (readByte s (registerIndex i)).toNat
  byte := byteStep s.byte (childInput s i)

/-- The generator always instantiates the pulsed branch. -/
def step (s : State) (i : Input) : State := stepWithMode true s i

/-- Independently stated all-field recurrence, including every saved-request
field and the complete byte-controller relation. -/
def StepSpecWithMode (wbPulsed : Bool) (s : State) (i : Input) (n : State) : Prop :=
  let accepted := s.wbAck = true ∧
    (if wbPulsed then s.writeSelected = true
     else i.cyc = true ∧ i.stb = true ∧ i.we = true ∧ i.select.getLsbD 0 = true)
  let address := if wbPulsed then s.writeAddress.toNat else (i.address.toNat / 4) % 8
  let data := if wbPulsed then s.writeData else BitVec.ofNat 8 i.data.toNat
  n.preLo = (if i.reset then 255 else
    if accepted ∧ address = 0 then data else s.preLo) ∧
  n.preHi = (if i.reset then 255 else
    if accepted ∧ address = 1 then data else s.preHi) ∧
  n.control = (if i.reset then 0 else
    if accepted ∧ address = 2 then data else s.control) ∧
  n.transmit = (if i.reset then 0 else
    if accepted ∧ address = 3 then data else s.transmit) ∧
  n.command = (if i.reset then 0 else
    if accepted ∧ s.control.getLsbD 7 = true ∧ address = 4 then data
    else if s.byte.cmdAck = true ∨ s.byte.bit.al = true
      then s.command &&& 8 else s.command &&& 248) ∧
  n.rxAck = (if i.reset then false else s.byte.ackOut) ∧
  n.transfer = (if i.reset then false else s.command.getLsbD 5 || s.command.getLsbD 4) ∧
  n.irqFlag = (if i.reset then false else
    (s.byte.cmdAck || s.byte.bit.al || s.irqFlag) && !s.command.getLsbD 0) ∧
  n.arbitration = (if i.reset then false else
    s.byte.bit.al || (s.arbitration && !s.command.getLsbD 7)) ∧
  n.wbAck = (if i.reset then false else i.cyc && i.stb && !s.wbAck) ∧
  n.writeSelected = (if wbPulsed then
    if i.reset then false
    else if i.cyc = true ∧ i.stb = true ∧ s.wbAck = false
      then i.we && i.select.getLsbD 0 else s.writeSelected
    else s.writeSelected) ∧
  n.writeAddress = (if wbPulsed then
    if i.reset then 0
    else if i.cyc = true ∧ i.stb = true ∧ s.wbAck = false
      then BitVec.ofNat 3 (i.address.toNat / 4) else s.writeAddress
    else s.writeAddress) ∧
  n.writeData = (if wbPulsed then
    if i.reset then 0
    else if i.cyc = true ∧ i.stb = true ∧ s.wbAck = false
      then BitVec.ofNat 8 i.data.toNat else s.writeData
    else s.writeData) ∧
  n.wbInterrupt = (if i.reset then false else s.irqFlag && s.control.getLsbD 6) ∧
  n.readData = BitVec.ofNat 32 (match (i.address.toNat / 4) % 8 with
    | 0 => s.preLo.toNat
    | 1 => s.preHi.toNat
    | 2 => s.control.toNat
    | 3 => s.byte.sr.toNat
    | 4 => (BitVec.ofNat 8 ((if s.rxAck then 128 else 0) +
        (if s.byte.bit.busy then 64 else 0) + (if s.arbitration then 32 else 0) +
        (if s.transfer then 2 else 0) + (if s.irqFlag then 1 else 0))).toNat
    | 5 => s.transmit.toNat
    | 6 => s.command.toNat
    | _ => 0) ∧
  ByteStepSpec s.byte
    ⟨i.reset, true, s.control.getLsbD 7,
      BitVec.ofNat 16 (s.preLo.toNat + 256 * s.preHi.toNat),
      s.command.getLsbD 7, s.command.getLsbD 6, s.command.getLsbD 5,
      s.command.getLsbD 4, s.command.getLsbD 3, s.transmit, i.scl, i.sda⟩ n.byte

def StepSpec (s : State) (i : Input) (n : State) : Prop := StepSpecWithMode true s i n

theorem stepWithMode_refines (wbPulsed : Bool) (s : State) (i : Input) :
    StepSpecWithMode wbPulsed s i (stepWithMode wbPulsed s i) := by
  have hread : (readByte s (registerIndex i)).toNat =
      (match (i.address.toNat / 4) % 8 with
       | 0 => s.preLo.toNat | 1 => s.preHi.toNat | 2 => s.control.toNat
       | 3 => s.byte.sr.toNat | 4 => (statusWord s).toNat
       | 5 => s.transmit.toNat | 6 => s.command.toNat | _ => 0) := by
    unfold registerIndex readByte
    split <;> rfl
  have hc := byteStep_refines s.byte (childInput s i)
  cases wbPulsed <;>
    simp_all [StepSpecWithMode, stepWithMode, nextCommandWithMode, commandAfterIdle,
      writeAccepted, writeAddressWithMode, writeDataWithMode, wbRequest, wbActive,
      registerIndex, writeByte, capturedAddress, childInput, prescaleWord,
      Bool.and_eq_true, Bool.or_eq_true, and_assoc, statusWord]

theorem step_refines (s : State) (i : Input) : StepSpec s i (step s i) :=
  stepWithMode_refines true s i

structure Output where
  acknowledge : Bool
  data : BitVec 32
  error : Option Bool
  sclDrive : Bool
  sdaDrive : Bool
  sclRelease : Bool
  sdaRelease : Bool
  interruptInternal : Bool
  deriving DecidableEq

/-- The repaired RTL drives the error output low in both generate branches. -/
def observe (s : State) : Output :=
  ⟨s.wbAck, s.readData, some false, false, false, s.byte.bit.sclOen,
    s.byte.bit.sdaOen, s.wbInterrupt⟩

def OutputSpec (s : State) (o : Output) : Prop :=
  o.acknowledge = s.wbAck ∧ o.data = s.readData ∧ o.error = some false ∧
  o.sclDrive = false ∧ o.sdaDrive = false ∧
  o.sclRelease = s.byte.bit.sclOen ∧ o.sdaRelease = s.byte.bit.sdaOen ∧
  o.interruptInternal = s.wbInterrupt

theorem observe_refines (s : State) : OutputSpec s (observe s) := by
  simp [OutputSpec, observe]

def stateAt (initial : State) (input : Nat → Input) : Nat → State
  | 0 => initial
  | t + 1 => step (stateAt initial input t) (input t)

def run (initial : State) (input : Nat → Input) (t : Nat) : Output :=
  observe (stateAt initial input t)

def runPrefix (initial : State) (input : Nat → Input) (n : Nat) : List Output :=
  (List.range n).map (run initial input)

def TraceSpec (initial : State) (input : Nat → Input) (trace : Nat → State) : Prop :=
  trace 0 = initial ∧ ∀ t, StepSpec (trace t) (input t) (trace (t + 1))

theorem arbitrary_history_contract (initial : State) (input : Nat → Input) :
    TraceSpec initial input (stateAt initial input) :=
  ⟨rfl, fun _ => step_refines _ _⟩

theorem prefix_length (initial : State) (input : Nat → Input) (n : Nat) :
    (runPrefix initial input n).length = n := by simp [runPrefix]

theorem prefix_extension (initial : State) (input : Nat → Input) (n : Nat) :
    runPrefix initial input (n + 1) =
      runPrefix initial input n ++ [run initial input n] := by
  simp [runPrefix, List.range_succ]

/-- Positive replacement of the baseline undriven-error witness (CASPER-307). -/
theorem outputs_and_driven_error (s : State) :
    (observe s).error = some false ∧ (observe s).sclDrive = false ∧
    (observe s).sdaDrive = false ∧ (observe s).sclRelease = s.byte.bit.sclOen ∧
    (observe s).sdaRelease = s.byte.bit.sdaOen := by simp [observe]

theorem acknowledgement_reset (wbPulsed : Bool) (s : State) (i : Input) :
    (stepWithMode wbPulsed s { i with reset := true }).wbAck = false := rfl

theorem inactive_request_clears_ack (s : State) (i : Input) (h : i.cyc = false) :
    (step s i).wbAck = false := by simp [step, stepWithMode, wbRequest, wbActive, h]

theorem held_request_toggles_ack (s : State) (i : Input)
    (hr : i.reset = false) (hc : i.cyc = true) (hs : i.stb = true) :
    (step s i).wbAck = !s.wbAck := by
  simp [step, stepWithMode, wbRequest, wbActive, hr, hc, hs]

theorem held_request_delivers_within_two_edges (s : State) (i : Input)
    (hr : i.reset = false) (hc : i.cyc = true) (hs : i.stb = true) :
    (step s i).wbAck = true ∨ (step (step s i) i).wbAck = true := by
  cases h : s.wbAck <;> simp [step, stepWithMode, wbRequest, wbActive, hr, hc, hs, h]

theorem reset_register_priority (s : State) (i : Input) (h : i.reset = true) :
    (step s i).preLo = 255 ∧ (step s i).preHi = 255 ∧
    (step s i).control = 0 ∧ (step s i).transmit = 0 ∧
    (step s i).command = 0 ∧ (step s i).irqFlag = false ∧
    (step s i).wbInterrupt = false ∧ (step s i).wbAck = false ∧
    (step s i).writeSelected = false ∧ (step s i).writeAddress = 0 ∧
    (step s i).writeData = 0 := by
  simp [step, stepWithMode, nextCommandWithMode, h]

theorem unrelated_write_preserves_command_clear (wbPulsed : Bool) (s : State) (i : Input)
    (hr : i.reset = false) (hn : writeAddressWithMode wbPulsed s i ≠ 4) :
    (stepWithMode wbPulsed s i).command = commandAfterIdle s := by
  simp [stepWithMode, nextCommandWithMode, hr, hn]

theorem disabled_core_preserves_command_clear (wbPulsed : Bool) (s : State) (i : Input)
    (hr : i.reset = false) (he : s.control.getLsbD 7 = false) :
    (stepWithMode wbPulsed s i).command = commandAfterIdle s := by
  simp_all [stepWithMode, nextCommandWithMode]

theorem interrupt_ack_has_priority (s : State) (i : Input)
    (h : s.command.getLsbD 0 = true) : (step s i).irqFlag = false := by
  simp [step, stepWithMode, h]

theorem interrupt_uses_old_flag (s : State) (i : Input) (h : i.reset = false) :
    (step s i).wbInterrupt = (s.irqFlag && s.control.getLsbD 6) := by
  simp [step, stepWithMode, h]

theorem read_samples_old_register (s : State) (i : Input) :
    (step s i).readData = BitVec.ofNat 32 (readByte s (registerIndex i)).toNat := rfl

/-- Pulsed writes consume the saved low byte, not the live payload. -/
theorem low_byte_write (s : State) (i : Input) (hr : i.reset = false)
    (hw : s.writeSelected = true) (ha : s.wbAck = true) (hd : s.writeAddress.toNat = 0) :
    (step s i).preLo = s.writeData := by
  simp [step, stepWithMode, writeAccepted, writeAddressWithMode, writeDataWithMode,
    hr, hw, ha, hd]

/-- Exact acceptance condition of the repaired classic branch. -/
theorem classic_write_acceptance (s : State) (i : Input) :
    writeAccepted false s i = true ↔
    s.wbAck = true ∧ i.cyc = true ∧ i.stb = true ∧ i.we = true ∧
      i.select.getLsbD 0 = true := by
  simp [writeAccepted, wbActive, Bool.and_eq_true, and_assoc]

theorem pulsed_write_acceptance (s : State) (i : Input) :
    writeAccepted true s i = true ↔ s.wbAck = true ∧ s.writeSelected = true := by
  simp [writeAccepted]

/-- A rejected bus write leaves the four ordinary byte registers unchanged;
command-register completion/IRQ housekeeping remains active. -/
theorem no_write_preserves_registers (wbPulsed : Bool) (s : State) (i : Input)
    (hr : i.reset = false) (hw : writeAccepted wbPulsed s i = false) :
    (stepWithMode wbPulsed s i).preLo = s.preLo ∧
    (stepWithMode wbPulsed s i).preHi = s.preHi ∧
    (stepWithMode wbPulsed s i).control = s.control ∧
    (stepWithMode wbPulsed s i).transmit = s.transmit ∧
    (stepWithMode wbPulsed s i).command = commandAfterIdle s := by
  simp [stepWithMode, nextCommandWithMode, hr, hw]

/-- CASPER-449, classic branch: either inactive request line suppresses all
bus-register writes, even when the old ACK is high. Command housekeeping still runs. -/
theorem classic_aborted_request_suppresses_write (s : State) (i : Input)
    (hr : i.reset = false) (hi : i.cyc = false ∨ i.stb = false) :
    (stepWithMode false s i).preLo = s.preLo ∧
    (stepWithMode false s i).preHi = s.preHi ∧
    (stepWithMode false s i).control = s.control ∧
    (stepWithMode false s i).transmit = s.transmit ∧
    (stepWithMode false s i).command = commandAfterIdle s ∧
    (stepWithMode false s i).wbAck = false := by
  rcases hi with hi | hi <;>
    simp [stepWithMode, nextCommandWithMode, writeAccepted, wbRequest, wbActive, hr, hi]

/-- CASPER-308, classic branch: selecting any combination of upper bytes cannot
write the byte register bank without low-byte selection. -/
theorem classic_low_byte_select_gates_write (s : State) (i : Input)
    (hr : i.reset = false) (hs : i.select.getLsbD 0 = false) :
    (stepWithMode false s i).preLo = s.preLo ∧
    (stepWithMode false s i).preHi = s.preHi ∧
    (stepWithMode false s i).control = s.control ∧
    (stepWithMode false s i).transmit = s.transmit ∧
    (stepWithMode false s i).command = commandAfterIdle s := by
  simp_all [stepWithMode, nextCommandWithMode, writeAccepted]

theorem pulsed_captures_request (s : State) (i : Input)
    (hr : i.reset = false) (ha : s.wbAck = false)
    (hc : i.cyc = true) (hs : i.stb = true) :
    (step s i).wbAck = true ∧
    (step s i).writeSelected = (i.we && i.select.getLsbD 0) ∧
    (step s i).writeAddress.toNat = registerIndex i ∧
    (step s i).writeData = writeByte i := by
  simp [step, stepWithMode, wbRequest, wbActive, hr, ha, hc, hs, capturedAddress_toNat]

/-- CASPER-308, pulsed branch: an unselected request cannot become a write on
its ACK edge, regardless of the new live write/select/address/data inputs. -/
theorem pulsed_low_byte_select_gates_write (s : State) (request live : Input)
    (hr : request.reset = false) (ha : s.wbAck = false)
    (hc : request.cyc = true) (ht : request.stb = true)
    (hs : request.select.getLsbD 0 = false) :
    writeAccepted true (step s request) live = false := by
  simp_all [writeAccepted, step, stepWithMode, wbRequest, wbActive]

theorem pulsed_unselected_request_suppresses_register_write (s : State) (request live : Input)
    (hr : request.reset = false) (ha : s.wbAck = false)
    (hc : request.cyc = true) (ht : request.stb = true)
    (hs : request.select.getLsbD 0 = false) (hl : live.reset = false) :
    (step (step s request) live).preLo = (step s request).preLo ∧
    (step (step s request) live).preHi = (step s request).preHi ∧
    (step (step s request) live).control = (step s request).control ∧
    (step (step s request) live).transmit = (step s request).transmit ∧
    (step (step s request) live).command = commandAfterIdle (step s request) :=
  no_write_preserves_registers true (step s request) live hl
    (pulsed_low_byte_select_gates_write s request live hr ha hc ht hs)

theorem pulsed_read_request_cannot_write (s : State) (request live : Input)
    (hr : request.reset = false) (ha : s.wbAck = false)
    (hc : request.cyc = true) (ht : request.stb = true) (hw : request.we = false) :
    writeAccepted true (step s request) live = false := by
  simp [writeAccepted, step, stepWithMode, wbRequest, wbActive, hr, ha, hc, ht, hw]

/-- Every high ACK produced by the model names an actual request on the
immediately preceding edge and carries that edge's saved payload. -/
theorem pulsed_ack_has_request_source (s : State) (request : Input)
    (h : (step s request).wbAck = true) :
    request.reset = false ∧ request.cyc = true ∧ request.stb = true ∧
    s.wbAck = false ∧
    (step s request).writeSelected = (request.we && request.select.getLsbD 0) ∧
    (step s request).writeAddress.toNat = registerIndex request ∧
    (step s request).writeData = writeByte request := by
  have hr : request.reset = false := by
    cases he : request.reset <;> simp_all [step, stepWithMode]
  have hb : request.cyc = true ∧ request.stb = true ∧ s.wbAck = false := by
    simpa [step, stepWithMode, wbRequest, wbActive, hr, Bool.and_eq_true, and_assoc] using h
  exact ⟨hr, hb.1, hb.2.1, hb.2.2,
    (pulsed_captures_request s request hr hb.2.2 hb.1 hb.2.1).2⟩

/-- CASPER-449, pulsed branch: after any modeled edge, a committed write is
attributable to the selected preceding request, never to live stale bus values.
The first arbitrary pre-reset state remains an explicit initial-state boundary. -/
theorem pulsed_write_has_request_source (s : State) (request live : Input)
    (h : writeAccepted true (step s request) live = true) :
    request.reset = false ∧ request.cyc = true ∧ request.stb = true ∧
    s.wbAck = false ∧ request.we = true ∧ request.select.getLsbD 0 = true ∧
    writeAddressWithMode true (step s request) live = registerIndex request ∧
    writeDataWithMode true (step s request) live = writeByte request := by
  rcases (pulsed_write_acceptance _ _).mp h with ⟨ha, hw⟩
  rcases pulsed_ack_has_request_source s request ha with ⟨hr, hc, ht, old, sel, addr, data⟩
  have selected : request.we = true ∧ request.select.getLsbD 0 = true := by
    rw [sel] at hw
    simpa only [Bool.and_eq_true] using hw
  exact ⟨hr, hc, ht, old, selected.1, selected.2, addr, data⟩

/-- Complete byte-register effect of a pulsed request and its following edge.
The follow-up CYC/STB, WE, SEL, address and data are unrestricted. -/
theorem pulsed_request_completion (s : State) (request live : Input)
    (hr : request.reset = false) (ha : s.wbAck = false)
    (hc : request.cyc = true) (ht : request.stb = true) (hl : live.reset = false) :
    (step (step s request) live).preLo =
      (if request.we && request.select.getLsbD 0 && registerIndex request == 0
       then writeByte request else s.preLo) ∧
    (step (step s request) live).preHi =
      (if request.we && request.select.getLsbD 0 && registerIndex request == 1
       then writeByte request else s.preHi) ∧
    (step (step s request) live).control =
      (if request.we && request.select.getLsbD 0 && registerIndex request == 2
       then writeByte request else s.control) ∧
    (step (step s request) live).transmit =
      (if request.we && request.select.getLsbD 0 && registerIndex request == 3
       then writeByte request else s.transmit) ∧
    (step (step s request) live).command =
      (if request.we && request.select.getLsbD 0 && s.control.getLsbD 7 &&
          registerIndex request == 4
       then writeByte request else commandAfterIdle (step s request)) := by
  simp [step, stepWithMode, nextCommandWithMode, writeAccepted,
    writeAddressWithMode, writeDataWithMode,
    wbRequest, wbActive, hr, ha, hc, ht, hl, capturedAddress_toNat]

theorem pulsed_live_bus_cannot_redirect_write (s : State) (a b : Input)
    (hr : a.reset = b.reset) :
    (step s a).preLo = (step s b).preLo ∧
    (step s a).preHi = (step s b).preHi ∧
    (step s a).control = (step s b).control ∧
    (step s a).transmit = (step s b).transmit ∧
    (step s a).command = (step s b).command := by
  simp [step, stepWithMode, nextCommandWithMode, writeAccepted,
    writeAddressWithMode, writeDataWithMode, hr]

end Casper.Blocks.I2cInterface
