import Std

/-!
The fixed, typed gateway wrapper of the pinned `onehundred_gbe` subsystem.

This module models the fourteen incoming pipelines and the nine outgoing
gateway signals. The tenth public input, `debug_rst`, has a terminator and is
used only by optional instrumentation outside this module. The external MAC,
raw Simulink type assertions, and optional debug/snapshot circuits are not
implemented here; their repaired semantics are in OneHundredGbeDebug.

Each represented register has an arbitrary initial value. The source pipeline
initializer does not set the vendor register initialization value. Registers
clock unconditionally: public `rst`, acknowledgement, valid and backpressure
signals are payload/control ports, not an enable or reset of these pipelines.
-/

namespace Casper.OneHundredGbe

universe u

/-- Exact typed public input boundary, in source port order 1 through 10.
The unasserted debug-reset value has arbitrary type `Debug`. -/
structure WrapperInput (Debug : Type u) where
  rst : Bool
  txData : BitVec 512
  txValid : Bool
  txDestIp : BitVec 32
  txDestPort : BitVec 16
  txEndOfFrame : Bool
  rxAck : Bool
  rxOverrunAck : Bool
  debugRst : Debug
  txByteEnable : BitVec 64

/-- Incoming gateway bundle, in the fourteen public output port positions. -/
structure GatewayInput where
  ledUp : Bool
  ledRx : Bool
  ledTx : Bool
  txAfull : Bool
  txOverflow : Bool
  rxData : BitVec 512
  rxValid : BitVec 4
  rxSourceIp : BitVec 32
  rxSourcePort : BitVec 16
  rxEndOfFrame : Bool
  rxBadFrame : Bool
  rxOverrun : Bool
  rxDestIp : BitVec 32
  rxDestPort : BitVec 16

/-- The nine outgoing hardware gateway values. There is no debug-reset gateway. -/
structure GatewayOutput where
  rst : Bool
  txData : BitVec 512
  txValid : BitVec 4
  txDestIp : BitVec 32
  txDestPort : BitVec 16
  txEndOfFrame : Bool
  rxAck : Bool
  rxOverrunAck : Bool
  txByteEnable : BitVec 64

variable {Debug : Type u}

/-- The four repeated one-bit lanes, with bit weights made explicit. -/
def txValidWord (value : Bool) : BitVec 4 :=
  BitVec.ofNat 4 ((if value then 1 else 0) * (1 + 2 + 4 + 8))

theorem txValidWord_contract (value : Bool) :
    txValidWord value = (if value then BitVec.ofNat 4 15 else BitVec.ofNat 4 0) := by
  cases value <;> rfl

theorem txValidWord_four_lanes (value : Bool) :
    ∀ lane : Fin 4, (txValidWord value).getLsbD lane.val = value := by
  cases value <;> decide

/-- Combinational typed execution of the Assert, replication and gateway paths. -/
def sendOutput (input : WrapperInput Debug) : GatewayOutput where
  rst := input.rst
  txData := input.txData
  txValid := txValidWord input.txValid
  txDestIp := input.txDestIp
  txDestPort := input.txDestPort
  txEndOfFrame := input.txEndOfFrame
  rxAck := input.rxAck
  rxOverrunAck := input.rxOverrunAck
  txByteEnable := input.txByteEnable

/-- Independent outgoing port-value specification. -/
def sendSpec (input : WrapperInput Debug) : GatewayOutput where
  rst := input.rst
  txData := input.txData
  txValid := if input.txValid then BitVec.ofNat 4 15 else BitVec.ofNat 4 0
  txDestIp := input.txDestIp
  txDestPort := input.txDestPort
  txEndOfFrame := input.txEndOfFrame
  rxAck := input.rxAck
  rxOverrunAck := input.rxOverrunAck
  txByteEnable := input.txByteEnable

theorem sendOutput_contract (input : WrapperInput Debug) : sendOutput input = sendSpec input := by
  simp only [sendOutput, sendSpec, txValidWord_contract]

theorem sendOutput_debug_terminated (input : WrapperInput Debug) (reset : Debug) :
    sendOutput { input with debugRst := reset } = sendOutput input := by
  rfl

theorem sendOutput_exact_fields (input : WrapperInput Debug) :
    (sendOutput input).rst = input.rst ∧
    (sendOutput input).txData = input.txData ∧
    (sendOutput input).txDestIp = input.txDestIp ∧
    (sendOutput input).txDestPort = input.txDestPort ∧
    (sendOutput input).txEndOfFrame = input.txEndOfFrame ∧
    (sendOutput input).rxAck = input.rxAck ∧
    (sendOutput input).rxOverrunAck = input.rxOverrunAck ∧
    (sendOutput input).txByteEnable = input.txByteEnable ∧
    (∀ lane : Fin 4, (sendOutput input).txValid.getLsbD lane.val = input.txValid) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, txValidWord_four_lanes input.txValid⟩

/-- Stage zero is nearest the incoming gateway. Only stages below latency are used. -/
abbrev RegisterState (α : Type u) := Nat → α

/-- Simultaneous unconditional register load. There is no reset/enable argument. -/
def registerStep {α : Type u} (state : RegisterState α) (input : α) : RegisterState α
  | 0 => input
  | stage + 1 => state stage

/-- State immediately before clock `time`, obtained only by repeated transitions. -/
def registerRun {α : Type u} (initial : RegisterState α) (input : Nat → α) :
    Nat → RegisterState α
  | 0 => initial
  | time + 1 => registerStep (registerRun initial input time) (input time)

theorem registerRun_initial {α : Type u} (initial : RegisterState α) (input : Nat → α) :
    registerRun initial input 0 = initial := by
  rfl

theorem registerRun_step {α : Type u} (initial : RegisterState α) (input : Nat → α)
    (time : Nat) :
    registerRun initial input (time + 1) =
      registerStep (registerRun initial input time) (input time) := by
  rfl

/-- Closed form of every register, proved from the transition recurrence. -/
theorem registerRun_history {α : Type u} (initial : RegisterState α) (input : Nat → α)
    (time stage : Nat) :
    registerRun initial input time stage =
      if stage < time then input (time - stage - 1) else initial (stage - time) := by
  induction time generalizing stage with
  | zero => simp [registerRun]
  | succ time ih =>
    cases stage with
    | zero => simp [registerRun, registerStep]
    | succ stage => simpa [registerRun, registerStep] using ih stage

/-- The actual source bypass at zero latency and last-register output otherwise. -/
def receiveOutput {α : Type u} (latency : Nat) (initial : RegisterState α)
    (input : Nat → α) (time : Nat) : α :=
  match latency with
  | 0 => input time
  | depth + 1 => registerRun initial input time depth

/-- Independent clock-index specification, including symbolic startup values. -/
def receiveSpec {α : Type u} (latency : Nat) (initial : RegisterState α)
    (input : Nat → α) (time : Nat) : α :=
  if time < latency then initial (latency - time - 1) else input (time - latency)

theorem receiveOutput_contract {α : Type u} (latency : Nat) (initial : RegisterState α)
    (input : Nat → α) (time : Nat) :
    receiveOutput latency initial input time = receiveSpec latency initial input time := by
  cases latency with
  | zero => simp [receiveOutput, receiveSpec]
  | succ depth =>
    rw [receiveOutput, registerRun_history]
    unfold receiveSpec
    by_cases h : time < depth + 1
    · have h' : ¬ depth < time := by omega
      have hi : depth - time = depth + 1 - time - 1 := by omega
      simp [h, h', hi]
    · have h' : depth < time := by omega
      have hi : time - depth - 1 = time - (depth + 1) := by omega
      simp [h, h', hi]

theorem receiveOutput_zero {α : Type u} (initial : RegisterState α) (input : Nat → α)
    (time : Nat) : receiveOutput 0 initial input time = input time := by
  rfl

theorem receiveOutput_startup {α : Type u} (latency : Nat) (initial : RegisterState α)
    (input : Nat → α) (time : Nat) (h : time < latency) :
    receiveOutput latency initial input time = initial (latency - time - 1) := by
  rw [receiveOutput_contract]
  simp [receiveSpec, h]

/-- Every gateway sample is delivered, with no output-side service assumption. -/
theorem receiveOutput_delivery {α : Type u} (latency : Nat) (initial : RegisterState α)
    (input : Nat → α) (sourceTime : Nat) :
    receiveOutput latency initial input (sourceTime + latency) = input sourceTime := by
  rw [receiveOutput_contract]
  have h : ¬ sourceTime + latency < latency := by omega
  simp [receiveSpec, h]

theorem receiveOutput_progress {α : Type u} (latency : Nat) (initial : RegisterState α)
    (input : Nat → α) (sourceTime : Nat) :
    ∃ outputTime, outputTime = sourceTime + latency ∧
      receiveOutput latency initial input outputTime = input sourceTime := by
  exact ⟨sourceTime + latency, rfl, receiveOutput_delivery latency initial input sourceTime⟩

theorem receiveOutput_prefix {α : Type u} (latency : Nat) (initial : RegisterState α)
    (left right : Nat → α) (horizon time : Nat) (ht : time < horizon)
    (h : ∀ k, k < horizon → left k = right k) :
    receiveOutput latency initial left time = receiveOutput latency initial right time := by
  rw [receiveOutput_contract, receiveOutput_contract]
  unfold receiveSpec
  by_cases early : time < latency
  · simp [early]
  · simp only [early, ↓reduceIte]
    exact h (time - latency) (by omega)

/-- Registers beyond the physical chain cannot affect its public output. -/
theorem receiveOutput_initial_scope {α : Type u} (latency : Nat)
    (left right : RegisterState α) (input : Nat → α) (time : Nat)
    (h : ∀ stage, stage < latency → left stage = right stage) :
    receiveOutput latency left input time = receiveOutput latency right input time := by
  rw [receiveOutput_contract, receiveOutput_contract]
  unfold receiveSpec
  by_cases early : time < latency
  · simp only [early, ↓reduceIte]
    exact h (latency - time - 1) (by omega)
  · simp [early]

/-- A ghost clock identity keeps equal payloads from concealing duplication. -/
structure Tagged (α : Type u) where
  value : α
  origin : Option Nat

def taggedInput {α : Type u} (input : Nat → α) (time : Nat) : Tagged α :=
  ⟨input time, some time⟩

def taggedInitial {α : Type u} (initial : RegisterState α) (stage : Nat) : Tagged α :=
  ⟨initial stage, none⟩

def receiveOrigin (latency time : Nat) : Option Nat :=
  if time < latency then none else some (time - latency)

theorem receiveOutput_origin {α : Type u} (latency : Nat) (initial : RegisterState α)
    (input : Nat → α) (time : Nat) :
    (receiveOutput latency (taggedInitial initial) (taggedInput input) time).origin =
      receiveOrigin latency time := by
  rw [receiveOutput_contract]
  by_cases early : time < latency
  · simp [receiveSpec, receiveOrigin, early, taggedInitial]
  · simp [receiveSpec, receiveOrigin, early, taggedInput]

theorem receiveOutput_tagged_delivery {α : Type u} (latency : Nat)
    (initial : RegisterState α) (input : Nat → α) (sourceTime : Nat) :
    receiveOutput latency (taggedInitial initial) (taggedInput input) (sourceTime + latency) =
      ⟨input sourceTime, some sourceTime⟩ := by
  exact receiveOutput_delivery latency (taggedInitial initial) (taggedInput input) sourceTime

theorem receiveOrigin_no_duplication (latency first second sourceTime : Nat)
    (hfirst : receiveOrigin latency first = some sourceTime)
    (hsecond : receiveOrigin latency second = some sourceTime) : first = second := by
  unfold receiveOrigin at hfirst hsecond
  by_cases h₁ : first < latency
  · simp [h₁] at hfirst
  · by_cases h₂ : second < latency
    · simp [h₂] at hsecond
    · simp only [h₁, h₂, ↓reduceIte, Option.some.injEq] at hfirst hsecond
      omega

theorem receiveOrigin_order (latency first second firstOrigin secondOrigin : Nat)
    (hfirst : receiveOrigin latency first = some firstOrigin)
    (hsecond : receiveOrigin latency second = some secondOrigin) :
    firstOrigin < secondOrigin ↔ first < second := by
  unfold receiveOrigin at hfirst hsecond
  by_cases h₁ : first < latency
  · simp [h₁] at hfirst
  · by_cases h₂ : second < latency
    · simp [h₂] at hsecond
    · simp only [h₁, h₂, ↓reduceIte, Option.some.injEq] at hfirst hsecond
      omega

structure WrapperOutput where
  userOutputs : GatewayInput
  hardware : GatewayOutput

/-- Typed wrapper execution. Incoming data is independent of public controls. -/
def wrapperRun (latency : Nat) (initial : RegisterState GatewayInput)
    (gateways : Nat → GatewayInput) (inputs : Nat → WrapperInput Debug) (time : Nat) :
    WrapperOutput where
  userOutputs := receiveOutput latency initial gateways time
  hardware := sendOutput (inputs time)

/-- Independent public contract for the represented fixed paths only. -/
def wrapperSpec (latency : Nat) (initial : RegisterState GatewayInput)
    (gateways : Nat → GatewayInput) (inputs : Nat → WrapperInput Debug) (time : Nat) :
    WrapperOutput where
  userOutputs := if time < latency then initial (latency - time - 1) else gateways (time - latency)
  hardware := sendSpec (inputs time)

theorem fixedWrapper_contract (latency : Nat) (initial : RegisterState GatewayInput)
    (gateways : Nat → GatewayInput) (inputs : Nat → WrapperInput Debug) (time : Nat) :
    wrapperRun latency initial gateways inputs time =
      wrapperSpec latency initial gateways inputs time := by
  simp only [wrapperRun, wrapperSpec, receiveOutput_contract, receiveSpec, sendOutput_contract]

theorem fixedWrapper_delivery (latency : Nat) (initial : RegisterState GatewayInput)
    (gateways : Nat → GatewayInput) (inputs : Nat → WrapperInput Debug) (sourceTime : Nat) :
    (wrapperRun latency initial gateways inputs (sourceTime + latency)).userOutputs =
      gateways sourceTime := by
  exact receiveOutput_delivery latency initial gateways sourceTime

theorem fixedWrapper_all_public_fields (latency : Nat) (initial : RegisterState GatewayInput)
    (gateways : Nat → GatewayInput) (inputs : Nat → WrapperInput Debug) (sourceTime : Nat) :
    let output := (wrapperRun latency initial gateways inputs (sourceTime + latency)).userOutputs
    let source := gateways sourceTime
    output.ledUp = source.ledUp ∧ output.ledRx = source.ledRx ∧
    output.ledTx = source.ledTx ∧ output.txAfull = source.txAfull ∧
    output.txOverflow = source.txOverflow ∧ output.rxData = source.rxData ∧
    output.rxValid = source.rxValid ∧ output.rxSourceIp = source.rxSourceIp ∧
    output.rxSourcePort = source.rxSourcePort ∧ output.rxEndOfFrame = source.rxEndOfFrame ∧
    output.rxBadFrame = source.rxBadFrame ∧ output.rxOverrun = source.rxOverrun ∧
    output.rxDestIp = source.rxDestIp ∧ output.rxDestPort = source.rxDestPort := by
  simp [fixedWrapper_delivery]

theorem fixedWrapper_controls_do_not_stall_or_reset (latency : Nat)
    (initial : RegisterState GatewayInput) (gateways : Nat → GatewayInput)
    (left right : Nat → WrapperInput Debug) (time : Nat) :
    (wrapperRun latency initial gateways left time).userOutputs =
      (wrapperRun latency initial gateways right time).userOutputs := by
  rfl

theorem fixedWrapper_numeric_identity (latency : Nat) (initial : RegisterState GatewayInput)
    (gateways : Nat → GatewayInput) (inputs : Nat → WrapperInput Debug) (sourceTime : Nat) :
    (wrapperRun latency initial gateways inputs (sourceTime + latency)).userOutputs.rxData.toNat =
      (gateways sourceTime).rxData.toNat ∧
    (wrapperRun latency initial gateways inputs (sourceTime + latency)).userOutputs.rxValid.toNat =
      (gateways sourceTime).rxValid.toNat ∧
    (sendOutput (inputs sourceTime)).txData.toNat = (inputs sourceTime).txData.toNat ∧
    (sendOutput (inputs sourceTime)).txByteEnable.toNat = (inputs sourceTime).txByteEnable.toNat := by
  simp [fixedWrapper_delivery, sendOutput]

/-- The Simulink fixture drives the incoming gateways from constant zero sources. -/
def simulationGatewayInput : GatewayInput where
  ledUp := false
  ledRx := false
  ledTx := false
  txAfull := false
  txOverflow := false
  rxData := 0
  rxValid := 0
  rxSourceIp := 0
  rxSourcePort := 0
  rxEndOfFrame := false
  rxBadFrame := false
  rxOverrun := false
  rxDestIp := 0
  rxDestPort := 0

theorem fixedWrapper_simulation_delivery (latency : Nat)
    (initial : RegisterState GatewayInput) (inputs : Nat → WrapperInput Debug) (sourceTime : Nat) :
    (wrapperRun latency initial (fun _ => simulationGatewayInput) inputs
      (sourceTime + latency)).userOutputs = simulationGatewayInput := by
  exact fixedWrapper_delivery latency initial (fun _ => simulationGatewayInput) inputs sourceTime

/-- A symbolic startup witness distinguishes zero delay from every positive delay. -/
theorem receiveOutput_latency_witness (depth : Nat) :
    receiveOutput 0 (fun _ => false) (fun _ => true) 0 = true ∧
    receiveOutput (depth + 1) (fun _ => false) (fun _ => true) 0 = false := by
  exact ⟨rfl, rfl⟩

/-- Equal values at distinct clocks still have distinct delivered identities. -/
theorem receiveOutput_equal_payload_distinct_origins (latency : Nat) :
    (receiveOutput latency (taggedInitial (fun _ => false))
      (taggedInput (fun _ => true)) latency).origin = some 0 ∧
    (receiveOutput latency (taggedInitial (fun _ => false))
      (taggedInput (fun _ => true)) (1 + latency)).origin = some 1 := by
  constructor
  · simpa using congrArg Tagged.origin
      (receiveOutput_tagged_delivery latency (fun _ => false) (fun _ => true) 0)
  · simpa using congrArg Tagged.origin
      (receiveOutput_tagged_delivery latency (fun _ => false) (fun _ => true) 1)

end Casper.OneHundredGbe
