import CasperLean.Core.Ports
import CasperLean.Blocks.SnapshotFamily

namespace Casper.Blocks.SnapshotFamily

theorem truth_flag (b : Bool) : truth (flag b) = b := by cases b <;> rfl
theorem truth_scalar_zero : truth (scalar 0) = false := rfl
theorem truth_scalar_one : truth (scalar 1) = true := rfl
theorem flag_false : flag false = scalar 0 := rfl
theorem flag_true : flag true = scalar 1 := rfl
theorem flag_bits_ne_zero (b : Bool) : ((flag b).bits != 0) = b := truth_flag b

/-- Scalar source equations, independent of Expr, eval, nextExpr and machineStep. -/
def controlBit (i : Inputs) (b : Nat) : Nat := ((i.control % 2^32) / 2^b) % 2
def sourceArm (c : CircuitConfig) (i : Inputs) : Bool :=
  (controlBit i 0 != 0) || (c.raw.extArm && i.arm)
def sourceCirc (c : CircuitConfig) (i : Inputs) : Bool :=
  (controlBit i 3 != 0) || (c.raw.extCirc && i.circular)
def sourceStopCirc (c : CircuitConfig) (i : Inputs) (b : Bank) : Signal :=
  if c.raw.offset then b .offsetCirc5 else flag (sourceCirc c i)
def sourceInit (b : Bank) : Bool := truth (b .armD1) && !truth (b .armD2)
def sourceWrite (b : Bank) (i : Inputs) : Bool := if truth (b .validMode) then true else i.write
def sourceTrigger (b : Bank) (i : Inputs) : Bool := if truth (b .triggerMode) then true else i.trigger
def sourceData (c : CircuitConfig) (t : Nat) (i : Inputs) : Signal :=
  ⟨(i.data % 2^i.dataWidth) % 2^dataBits c, [t]⟩
/-- Independent scalar equation for the added 64-bit DRAM sample conversion. -/
def sourceControllerData (c : CircuitConfig) (t : Nat) (i : Inputs) : Signal :=
  if isDram c.raw then
    ⟨((i.data % 2^i.dataWidth) % 2^dataBits c) % 2^64, [t]⟩
  else sourceData c t i
def sourceValue (c : CircuitConfig) (t : Nat) (i : Inputs) : Signal :=
  if c.raw.value then ⟨i.value,[t]⟩ else scalar 0

structure Frame where
  data : Signal
  value : Signal
  write : Signal
  go : Signal
  stop : Signal
  init : Signal

def sourceBasic (c : CircuitConfig) (t : Nat) (i : Inputs) (b : Bank) : Frame where
  data := if isDram c.raw then narrow 144 (b .dramPair) else sourceData c t i
  value := if isDram c.raw then b .dramValue else sourceValue c t i
  write := if isDram c.raw then b .dramWe else flag (sourceWrite b i)
  go := b .go
  stop := flag (effectiveCircular c.raw && i.stop)
  init := flag (sourceInit b)

def sourceOffset (c : CircuitConfig) (t : Nat) (i : Inputs) (b : Bank) : Frame :=
  if c.raw.offset then
    ⟨b .offsetData5,b .offsetValue5,b .offsetWe5,b .offsetGo,b .offsetStop5,b .offsetInit5⟩
  else sourceBasic c t i b

def sourceAddressInput (c : CircuitConfig) (t : Nat) (i : Inputs) (b : Bank) : Frame :=
  if effectiveCircular c.raw then
    ⟨b .stopData2,b .stopValue2,b .stopWe2,b .stopGo2,b .stopCont,b .stopInit2⟩
  else sourceOffset c t i b

def sourceWrap (c : CircuitConfig) (b : Bank) : Bool :=
  ((b .count).bits / 2^boundaryBit c) % 2 != (b .wrapPrev).bits
def sourceRequest (c : CircuitConfig) (b : Bank) : Bool :=
  truth (b .active) && ((truth (b .contD1) || !sourceWrap c b) && truth (b .writeGate))
def sourceAddress (c : CircuitConfig) (b : Bank) : Nat :=
  ((b .count).bits / 2^(byteBits c + (dimensions c.raw).burstSize.toNat)) % 2^addressBits c
def sourceStatus (c : CircuitConfig) (b : Bank) : Nat :=
  (b .activeD1).bits * 2^31 + ((b .inactiveD1).bits * 2^boundaryBit c + (b .countLowD1).bits)

/-- Source scalar recurrence. All reset/enable priorities and every pipeline stage
are stated explicitly, including the source's un-gated DRAM capture registers. -/
def equationNext (c : CircuitConfig) (t : Nat) (i : Inputs) (b : Bank) (r : Register) : Signal :=
  @Register.casesOn (fun _ => Signal) r
    (flag (sourceArm c i))  -- .armD1
    (b .armD1)  -- .armD2
    (scalar (controlBit i 1))  -- .triggerMode
    (scalar (controlBit i 2))  -- .validMode
    (if sourceTrigger b i && !sourceInit b then scalar 0  -- .armed
      else if sourceInit b then scalar 1 else b .armed)
    (if sourceInit b then scalar 0 else if truth (b .armed)  -- .go
      then flag (sourceTrigger b i) else b .go)
    (if sourceInit b then scalar 0 else if sourceWrite b i  -- .dramPhase
      then scalar (((b .dramPhase).bits+1)%4) else b .dramPhase)
    (if sourceInit b then scalar 0  -- .dramSelect
      else if truth (b .dramPulse) || truth (b .dramPulseD1)
        then scalar (((b .dramSelect).bits+1)%2) else b .dramSelect)
    (if (b .dramPhase).bits == 0 then sourceControllerData c t i else b .dramR0)  -- .dramR0
    (if (b .dramPhase).bits == 1 then sourceControllerData c t i else b .dramR1)  -- .dramR1
    (if (b .dramPhase).bits == 2 then sourceControllerData c t i else b .dramR2)  -- .dramR2
    (if (b .dramPhase).bits == 3 then sourceControllerData c t i else b .dramR3)  -- .dramR3
    (if truth (b .dramSelect)  -- .dramPair
      then ⟨(b .dramR2).bits*2^((if isDram c.raw then 64 else dataBits c)+8)+(b .dramR3).bits,
        (b .dramR2).origins++(b .dramR3).origins⟩
      else ⟨(b .dramR0).bits*2^((if isDram c.raw then 64 else dataBits c)+8)+(b .dramR1).bits,
        (b .dramR0).origins++(b .dramR1).origins⟩)
    (flag ((b .dramPhase).bits == 3 && sourceWrite b i))  -- .dramPulse
    (b .dramPulse)  -- .dramPulseD1
    (flag (truth (b .dramPulse) || truth (b .dramPulseD1)))  -- .dramWe
    (if sourceWrite b i then scalar 0 else if sourceInit b  -- .dramFirst
      then flag (sourceInit b) else b .dramFirst)
    (if truth (b .dramFirst) && sourceWrite b i then sourceValue c t i else b .dramValue)  -- .dramValue
    (if truth (b .offsetInit1) then scalar 0 else if truth (b .offsetEnable)  -- .offsetCount
      then scalar (((b .offsetCount).bits+byteStep c)%2^32) else b .offsetCount)
    (b .offsetCount)  -- .offsetCountD1
    (scalar (i.triggerOffset%2^32))  -- .offsetParamD1
    (flag (truth (sourceBasic c t i b).go && truth (sourceBasic c t i b).write))  -- .offsetEnable
    (flag ((b .offsetCountD1).bits > (b .offsetParamD1).bits))  -- .offsetCompare
    (if truth (b .offsetInit4) then scalar 0  -- .offsetGo
      else if truth (b .offsetCompare) then scalar 1 else b .offsetGo)
    (sourceStopCirc c i b)  -- .stopModeD1
    (if truth (sourceOffset c t i b).init then b .stopModeD1 else b .stopMode)  -- .stopMode
    (if truth (sourceOffset c t i b).init then scalar 0  -- .stopSeen
      else if truth (sourceOffset c t i b).go && truth (sourceOffset c t i b).stop
        then scalar 1 else b .stopSeen)
    (flag (!truth (b .stopSeen) && truth (b .stopMode)))  -- .stopCont
    (if truth (b .initD1) then scalar 0 else if sourceRequest c b  -- .count
      then scalar (((b .count).bits+byteStep c)%2^counterBits c) else b .count)
    (if truth (b .initD2) then scalar 1 else if sourceWrap c b then b .contD1 else b .active)  -- .active
    (if sourceRequest c b then scalar 0  -- .firstWrite
      else if truth (b .initD1) then b .initD1 else b .firstWrite)
    (flag (truth (sourceAddressInput c t i b).write && truth (sourceAddressInput c t i b).go))  -- .writeGate
    ((sourceAddressInput c t i b).init)  -- .initD1
    (b .initD1)  -- .initD2
    ((sourceAddressInput c t i b).stop)  -- .contD1
    (b .count)  -- .countD1
    (scalar ((b .count).bits % 2^boundaryBit c))  -- .countLowD1
    (b .active)  -- .activeD1
    (flag (!truth (b .active)))  -- .inactiveD1
    (scalar (((b .count).bits / 2^boundaryBit c)%2))  -- .wrapPrev
    (b .active)  -- .activePrev
    ((sourceAddressInput c t i b).value)  -- .valueD1
    (b .valueD1)  -- .valueD2
    (flag (sourceRequest c b && truth (b .firstWrite)))  -- .valueEnable
    (if truth (b .valueEnable) then b .valueD2 else b .capturedValue)  -- .capturedValue
    ((sourceAddressInput c t i b).data)  -- .addressData
    (scalar (sourceAddress c b))  -- .storageAddress
    (b .addressData)  -- .storageData
    (flag (sourceRequest c b))  -- .storageWrite
    (if sourceRequest c b then  -- .outputCompare
      flag (compareValue c.comparator (sourceAddress c b) (2^sampleBits c-1)) else b .outputCompare)
    (scalar (sourceStatus c b % 2^32))  -- .cpuStatus
    (narrow 32 (b .countD1))  -- .cpuCount
    (narrow 32 (b .capturedValue))  -- .cpuValue
    ((sourceBasic c t i b).data)  -- .offsetData1
    (b .offsetData1)  -- .offsetData2
    (b .offsetData2)  -- .offsetData3
    (b .offsetData3)  -- .offsetData4
    (b .offsetData4)  -- .offsetData5
    ((sourceBasic c t i b).value)  -- .offsetValue1
    (b .offsetValue1)  -- .offsetValue2
    (b .offsetValue2)  -- .offsetValue3
    (b .offsetValue3)  -- .offsetValue4
    (b .offsetValue4)  -- .offsetValue5
    ((sourceBasic c t i b).write)  -- .offsetWe1
    (b .offsetWe1)  -- .offsetWe2
    (b .offsetWe2)  -- .offsetWe3
    (b .offsetWe3)  -- .offsetWe4
    (b .offsetWe4)  -- .offsetWe5
    ((sourceBasic c t i b).stop)  -- .offsetStop1
    (b .offsetStop1)  -- .offsetStop2
    (b .offsetStop2)  -- .offsetStop3
    (b .offsetStop3)  -- .offsetStop4
    (b .offsetStop4)  -- .offsetStop5
    ((sourceBasic c t i b).init)  -- .offsetInit1
    (b .offsetInit1)  -- .offsetInit2
    (b .offsetInit2)  -- .offsetInit3
    (b .offsetInit3)  -- .offsetInit4
    (b .offsetInit4)  -- .offsetInit5
    (flag (sourceCirc c i))  -- .offsetCirc1
    (b .offsetCirc1)  -- .offsetCirc2
    (b .offsetCirc2)  -- .offsetCirc3
    (b .offsetCirc3)  -- .offsetCirc4
    (b .offsetCirc4)  -- .offsetCirc5
    ((sourceOffset c t i b).data)  -- .stopData1
    (b .stopData1)  -- .stopData2
    ((sourceOffset c t i b).value)  -- .stopValue1
    (b .stopValue1)  -- .stopValue2
    ((sourceOffset c t i b).write)  -- .stopWe1
    (b .stopWe1)  -- .stopWe2
    ((sourceOffset c t i b).go)  -- .stopGo1
    (b .stopGo1)  -- .stopGo2
    ((sourceOffset c t i b).init)  -- .stopInit1
    (b .stopInit1)  -- .stopInit2
    (sourceData c t i)  -- .publicData1
    (b .publicData1)  -- .publicData2
    (b .publicData2)  -- .publicData3
    (b .publicData3)  -- .publicData4
    (b .publicData4)  -- .publicData5
    (b .publicData5)  -- .publicData6
    (b .publicData6)  -- .publicData7
    (b .publicData7)  -- .publicData8
    (flag i.write)  -- .publicWe1
    (b .publicWe1)  -- .publicWe2
    (b .publicWe2)  -- .publicWe3
    (b .publicWe3)  -- .publicWe4
    (b .publicWe4)  -- .publicWe5
    (b .publicWe5)  -- .publicWe6
    (b .publicWe6)  -- .publicWe7
    (b .publicWe7)  -- .publicWe8

def evalFrame (b : Bank) (u : InputPort → Signal) (f : FrameExpr) : Frame :=
  ⟨eval b u f.data,eval b u f.value,eval b u f.write,
    eval b u f.go,eval b u f.stop,eval b u f.init⟩

theorem basic_refinement (c : CircuitConfig) (t : Nat) (i : Inputs) (b : Bank) :
    evalFrame b (inputSignal t i) (basicFrame c) = sourceBasic c t i b := by
  cases hd : isDram c.raw <;> cases hc : effectiveCircular c.raw <;>
    cases hv : c.raw.value <;> cases hw : truth (b .validMode) <;>
    simp [evalFrame,basicFrame,sourceBasic,sourceData,sourceValue,sourceWrite,
      eval,castInput,extraInput,selectedWrite,initSignal,inputSignal,narrow,sourceInit,
      truth_flag,flag_false,flag_true,hd,hc,hv,hw]

theorem offset_refinement (c : CircuitConfig) (t : Nat) (i : Inputs) (b : Bank) :
    evalFrame b (inputSignal t i) (offsetFrame c) = sourceOffset c t i b := by
  cases ho : c.raw.offset
  · simpa [offsetFrame,sourceOffset,ho] using basic_refinement c t i b
  · simp [offsetFrame,sourceOffset,ho,evalFrame,eval]

theorem address_input_refinement (c : CircuitConfig) (t : Nat) (i : Inputs) (b : Bank) :
    evalFrame b (inputSignal t i) (addressFrame c) = sourceAddressInput c t i b := by
  cases hc : effectiveCircular c.raw
  · simpa [addressFrame,sourceAddressInput,hc] using offset_refinement c t i b
  · simp [addressFrame,sourceAddressInput,hc,evalFrame,eval]

theorem stopCircular_refinement (c : CircuitConfig) (t : Nat) (i : Inputs) (b : Bank) :
    eval b (inputSignal t i) (stopCircularInput c) = sourceStopCirc c i b := by
  cases ho : c.raw.offset <;> cases hc : c.raw.extCirc <;>
    simp [stopCircularInput, sourceStopCirc, circularSignal, sourceCirc, controlBit,
      eval, inputSignal, truth_flag, flag_false, flag_true, truth, flag, scalar, ho, hc]

set_option maxHeartbeats 800000 in
/-- Interpreting the source-wired expression circuit gives the independent scalar equations. -/
theorem expr_refinement (c : CircuitConfig) (t : Nat) (i : Inputs) (b : Bank) (r : Register) :
    eval b (inputSignal t i) (nextExpr c r) = equationNext c t i b r := by
  have hb := basic_refinement c t i b
  have ho := offset_refinement c t i b
  have ha := address_input_refinement c t i b
  have hbD := congrArg Frame.data hb
  have hbV := congrArg Frame.value hb
  have hbW := congrArg Frame.write hb
  have hbG := congrArg Frame.go hb
  have hbS := congrArg Frame.stop hb
  have hbI := congrArg Frame.init hb
  have hoD := congrArg Frame.data ho
  have hoV := congrArg Frame.value ho
  have hoW := congrArg Frame.write ho
  have hoG := congrArg Frame.go ho
  have hoS := congrArg Frame.stop ho
  have hoI := congrArg Frame.init ho
  have haD := congrArg Frame.data ha
  have haV := congrArg Frame.value ha
  have haW := congrArg Frame.write ha
  have haG := congrArg Frame.go ha
  have haS := congrArg Frame.stop ha
  have haI := congrArg Frame.init ha
  dsimp only [evalFrame] at hbD hbV hbW hbG hbS hbI hoD hoV hoW hoG hoS hoI haD haV haW haG haS haI
  cases r <;> try rfl
  all_goals
    cases hd : isDram c.raw <;>
    cases hv : truth (b .validMode) <;> cases ht : truth (b .triggerMode) <;>
      cases hx : c.raw.value <;>
    dsimp only [nextExpr,equationNext,registerRE,eval] <;>
    simp [armSignal,circularSignal,stopCircular_refinement,initSignal,selectedWrite,selectedTrigger,castInput,controllerInput,controllerDataBits,extraInput,
      writeRequest,wrapEdge,addressSignal,statusSignal,dramBurst,eval,inputSignal,
      sourceArm,sourceCirc,sourceInit,sourceWrite,sourceTrigger,sourceData,sourceControllerData,sourceValue,
      sourceRequest,sourceWrap,sourceAddress,sourceStatus,controlBit,narrow,scalar,
      truth_flag,truth_scalar_zero,truth_scalar_one,compareValue,hbD,hbV,hbW,hbG,hbS,hbI,
      hoD,hoV,hoW,hoG,hoS,hoI,haD,haV,haW,haG,haS,haI,hd,hv,ht,hx,
      flag_false,flag_true] <;>
    first
    | solve | simp [truth,flag,scalar]
    | split <;> simp_all [truth_flag,flag_bits_ne_zero,flag_false,flag_true,scalar,truth,eval,inputSignal]

/-- Explicit scalar clock history; it does not call the expression evaluator or machine. -/
def equationRun (c : CircuitConfig) (u : Nat → Inputs) : Nat → Bank
  | 0 => fun r => if r = .active then scalar 1 else scalar 0
  | n+1 => equationNext c n (u n) (equationRun c u n)

/-- Independent named public and processor interface over the scalar state history. -/
def observationSpec (c : CircuitConfig) (t : Nat) (i : Inputs) (b : Bank) : Observation where
  arm := sourceArm c i
  ready := if isDram c.raw then some i.dramReady else none
  status := (b .cpuStatus).bits
  count := if effectiveCircular c.raw then some (b .cpuCount).bits else none
  value := if c.raw.value then some (b .cpuValue) else none
  address := (b .storageAddress).bits
  data := b .storageData
  write := truth (b .storageWrite)
  writeBytes := if isDram c.raw then 2^18-1 else 2^(byteStep c)-1
  reset := false
  readNotWrite := false
  tag := 0
  readAck := true
  outData := if c.raw.provideOutputs then some (b (publicDataRegister (publicLatency c))) else none
  outWrite := if c.raw.provideOutputs then some (truth (b (publicWriteRegister (publicLatency c)))) else none
  outDone := if c.raw.provideOutputs then some (truth (b .outputCompare)) else none
  internalDone := (b .active).bits != (b .activePrev).bits

theorem observation_refinement (c : CircuitConfig) (t : Nat) (i : Inputs) (s : MachineState) :
    observe c t i s = observationSpec c t i s.bank := by
  have h := expr_refinement c t i s.bank .armD1
  change eval s.bank (inputSignal t i) (armSignal c) = flag (sourceArm c i) at h
  simp [observe,observationSpec,h,truth_flag,compareValue]

/-- Latest-write semantics over the independently specified command stream.
Only FPGA writes occur in this logical memory. CPU mutation is an external boundary. -/
def memorySpec (c : CircuitConfig) (u : Nat → Inputs) : Nat → Nat → Signal
  | 0, a => scalar ((a % 2^sampleBits c) % 2^dataBits c)
  | n+1, a =>
    if !isDram c.raw && truth (equationRun c u n .storageWrite) &&
        (a == (equationRun c u n .storageAddress).bits % 2^sampleBits c) then
      narrow (dataBits c) (equationRun c u n .storageData)
    else memorySpec c u n a

/-- All registers and logical-memory cells satisfy the independent finite-history contract. -/
def traceContract (c : CircuitConfig) (u : Nat → Inputs) (s : Nat → MachineState) : Prop :=
  (∀ t r, (s t).bank r = equationRun c u t r) ∧
  (∀ t a, (s t).memory a = memorySpec c u t a)

theorem bank_contract (c : CircuitConfig) (u : Nat → Inputs) (t : Nat) :
    (machineRun c u t).bank = equationRun c u t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext r
    simp only [machineRun,machineStep,equationRun,ih]
    exact expr_refinement c t (u t) (equationRun c u t) r

/-- Every named public output and every processor sideband agrees with the independent spec. -/
theorem public_contract (c : CircuitConfig) (u : Nat → Inputs) (t : Nat) :
    outputTrace c u t = observationSpec c t (u t) (equationRun c u t) := by
  simp only [outputTrace,observation_refinement,bank_contract]

/-- The final value is exactly the latest enabled write to that address, or its initial value. -/
theorem memory_last_write (c : CircuitConfig) (u : Nat → Inputs) (t a : Nat) :
    (machineRun c u t).memory a = memorySpec c u t a := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [machineRun,machineStep,memorySpec,bank_contract]
    split <;> simp_all [store]

/-- Principal unbounded-prefix theorem; no desired behavior or child correctness is assumed. -/
theorem full_contract (c : CircuitConfig) (u : Nat → Inputs) :
    traceContract c u (machineRun c u) := by
  constructor
  · intro t r
    exact congrFun (bank_contract c u t) r
  · exact memory_last_write c u

/-- Full represented wiring: every register transition, every public/processor output,
the logical memory, and the generated port plan are connected to independent specs.
No correctness or connectivity hypothesis is supplied by the caller. -/
theorem circuit_graph_contract (c : CircuitConfig) (u : Nat → Inputs) :
    PlanContract c.raw (plan c.raw) ∧
    (∀ t i b r, eval b (inputSignal t i) (nextExpr c r) = equationNext c t i b r) ∧
    (∀ t i s, observe c t i s = observationSpec c t i s.bank) ∧
    traceContract c u (machineRun c u) :=
  ⟨plan_contract c.raw, expr_refinement c, observation_refinement c, full_contract c u⟩

theorem run_prefix (c : CircuitConfig) (u v : Nat → Inputs) (t : Nat)
    (h : ∀ k, k < t → u k = v k) : machineRun c u t = machineRun c v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hp : ∀ k, k < t → u k = v k := by intro k hk; exact h k (by omega)
    rw [machineRun,machineRun,h t (by omega),ih hp]

/-- BRAM data and event identity pass through the exact clock pipeline, independent of stalls. -/
theorem storage_latency (c : CircuitConfig) (u : Nat → Inputs) (t : Nat)
    (hd : isDram c.raw = false) :
    (outputTrace c u (t + (plan c.raw).delayToStorage)).data = sourceData c t (u t) := by
  cases ho : c.raw.offset <;> cases hc : effectiveCircular c.raw <;>
    simp [outputTrace,observe,plan,boolNat,ho,hc,machineRun,machineStep,nextExpr,
      addressFrame,offsetFrame,basicFrame,hd,eval,castInput,inputSignal,sourceData,narrow]

/-- Input clock labels distinguish equal data payloads; pipeline output never relabels them. -/
theorem storage_identity (c : CircuitConfig) (u : Nat → Inputs) (t : Nat)
    (hd : isDram c.raw = false) :
    (outputTrace c u (t+(plan c.raw).delayToStorage)).data.origins = [t] := by
  rw [storage_latency c u t hd]
  rfl

theorem storage_no_event_duplication (c : CircuitConfig) (u : Nat → Inputs) (t v : Nat)
    (hd : isDram c.raw = false)
    (h : (outputTrace c u (t+(plan c.raw).delayToStorage)).data.origins =
      (outputTrace c u (v+(plan c.raw).delayToStorage)).data.origins) : t = v := by
  simpa [storage_identity c u t hd,storage_identity c u v hd] using h

theorem storage_event_order (c : CircuitConfig) (a b : Nat) (h : a < b) :
    a+(plan c.raw).delayToStorage < b+(plan c.raw).delayToStorage := by omega

theorem source_data_width (c : CircuitConfig) (t : Nat) (i : Inputs) :
    (sourceData c t i).bits < 2^dataBits c := by
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem storage_numeric (c : CircuitConfig) (u : Nat → Inputs) (t : Nat)
    (hd : isDram c.raw = false) :
    (outputTrace c u (t+(plan c.raw).delayToStorage)).data.bits =
      (u t).data % 2^(u t).dataWidth % 2^dataBits c ∧
    (outputTrace c u (t+(plan c.raw).delayToStorage)).data.bits < 2^dataBits c := by
  rw [storage_latency c u t hd]
  exact ⟨rfl,source_data_width c t (u t)⟩

/-- A request is produced at the next clock whenever input-side go/write and capture service
are present. This is a local service condition, not an assumption of output delivery. -/
theorem request_progress (c : CircuitConfig) (t : Nat) (i : Inputs) (s : MachineState)
    (h : truth (s.bank .active) = true)
    (hw : truth (s.bank .writeGate) = true)
    (hc : truth (s.bank .contD1) = true ∨ sourceWrap c s.bank = false) :
    truth ((machineStep c t i s).bank .storageWrite) = true := by
  rw [show (machineStep c t i s).bank .storageWrite =
    equationNext c t i s.bank .storageWrite from expr_refinement c t i s.bank .storageWrite]
  rcases hc with hc | hc <;> simp [equationNext,sourceRequest,truth_flag,h,hw,hc]

theorem memory_write_delivery (c : CircuitConfig) (t : Nat) (i : Inputs) (s : MachineState)
    (hd : isDram c.raw = false) (hw : truth (s.bank .storageWrite) = true) :
    (machineStep c t i s).memory ((s.bank .storageAddress).bits % 2^sampleBits c) =
      narrow (dataBits c) (s.bank .storageData) := by
  simp [machineStep,hd,hw,store]

theorem memory_preserves_other_addresses (c : CircuitConfig) (t a : Nat) (i : Inputs)
    (s : MachineState) (h : a ≠ (s.bank .storageAddress).bits % 2^sampleBits c) :
    (machineStep c t i s).memory a = s.memory a := by
  simp only [machineStep]
  split <;> simp [store,h]

end Casper.Blocks.SnapshotFamily

namespace Casper.Blocks.SnapshotFamily
namespace Simulink
open Casper.Simulink

/-- Processor and DRAM gateway signals are external to the Simulink port list. -/
structure Gateways where
  control : BitVec 32
  offset : BitVec 32
  ready : Bool

inductive Pin (c : CircuitConfig)
  | din | we | trig
  | stop (h : effectiveCircular c.raw = true) | vin (h : c.raw.value = true)
  | arm (h : c.raw.extArm = true) | circ (h : c.raw.extCirc = true)

inductive OutPin (c : CircuitConfig)
  | armOut | ready (h : isDram c.raw = true)
  | outData (h : c.raw.provideOutputs = true)
  | outWe (h : c.raw.provideOutputs = true)
  | outDone (h : c.raw.provideOutputs = true)

def inputs (c : CircuitConfig) (ty : Casper.HW.Ty) : Ports :=
  ⟨Pin c, fun
    | .din => ty
    | .vin _ => packed 32
    | _ => flagTy, c.raw.provideOutputs⟩

def outputs (c : CircuitConfig) : Ports :=
  ⟨OutPin c, fun
    | .outData _ => packed (dataBits c)
    | _ => flagTy, c.raw.provideOutputs⟩

def pins {c : CircuitConfig} {ty : Casper.HW.Ty} (g : Nat → Gateways)
    (x : Stream (inputs c ty)) (t : Nat) : Inputs where
  data := ((x t).data .din).toNat
  dataWidth := ty.w
  dataSigned := ty.arith == .signed
  dataBinaryPoint := ty.bp
  value := if h : c.raw.value then ((x t).data (.vin h)).toNat else 0
  write := (x t).data .we == 1
  trigger := (x t).data .trig == 1
  stop := if h : effectiveCircular c.raw then (x t).data (.stop h) == 1 else false
  arm := if h : c.raw.extArm then (x t).data (.arm h) == 1 else false
  circular := if h : c.raw.extCirc then (x t).data (.circ h) == 1 else false
  control := (g t).control.toNat
  triggerOffset := (g t).offset.toNat
  dramReady := (g t).ready

def frame (c : CircuitConfig) (pulse : Nat → Bool) (o : Observation) : PortFrame (outputs c) :=
  ⟨fun
    | .armOut => BitVec.ofBool o.arm
    | .ready _ => BitVec.ofBool (o.ready.getD false)
    | .outData _ => BitVec.ofNat _ ((o.outData.map Signal.bits).getD 0)
    | .outWe _ => BitVec.ofBool (o.outWrite.getD false)
    | .outDone _ => BitVec.ofBool (o.outDone.getD false),
    ((o.outData.bind (·.origins.head?)).map pulse).getD false⟩

def block (c : CircuitConfig) (ty : Casper.HW.Ty) (g : Nat → Gateways) :
    SimulinkBlock (inputs c ty) (outputs c) :=
  ⟨fun x t => frame c (pulses x) (outputTrace c (pins g x) t)⟩

theorem spec (c : CircuitConfig) (ty : Casper.HW.Ty) (g : Nat → Gateways) :
    Spec (block c ty g) (fun x t => frame c (pulses x)
      (observationSpec c t (pins g x t) (equationRun c (pins g x) t))) := by
  intro x
  funext t
  have hb := funext ((full_contract c (pins g x)).1 t)
  unfold block outputTrace
  simp only [observation_refinement, hb]

/-- Only the optional public data pipeline carries a fixed-latency sideband. -/
theorem sync (c : CircuitConfig) (ty : Casper.HW.Ty) (g : Nat → Gateways)
    (h : c.raw.provideOutputs = true) : SyncContract (block c ty g) (publicLatency c) := by
  refine ⟨h, h, fun x => ?_⟩
  rw [spec c ty g x]
  funext t
  let u := pins g x
  change (c.raw.provideOutputs && (((observationSpec c t (u t) (equationRun c u t)).outData.bind
    (·.origins.head?)).map (pulses x)).getD false) = _
  simp only [observationSpec, h, ↓reduceIte, Option.bind_some, Bool.true_and]
  have delay : publicLatency c ∈ [1, 3, 6, 8] := by
    cases ho : c.raw.offset <;> cases hc : effectiveCircular c.raw <;>
      simp [publicLatency, plan, boolNat, ho, hc]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at delay
  rcases delay with hd | hd | hd | hd <;> rw [hd]
  all_goals
    match t with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => rfl

end Simulink
end Casper.Blocks.SnapshotFamily
