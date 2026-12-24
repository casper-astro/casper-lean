import CasperLean.Core.Ports
import CasperLean.Blocks.SoftwareRegisterRuntime
import CasperLean.Blocks.SoftwareRegisterStructure

/-! Independent input-history contracts for every resolved mode and clock. -/
namespace Casper.SoftwareRegister

theorem encodeWord_spec (frame : Frame) : encodeWord frame = specificationWord frame := by
  simp [encodeWord, specificationWord, pack_spec]

theorem to_pipeline_history (c : Config) (input : Nat → Option Frame) (t : Nat) :
    (runToPipelineAt c input t).gateway =
      mapPacket specificationWord
        (if c.ioDelay + 1 ≤ t then tagInput input (t - (c.ioDelay + 1))
         else initialPacket (zeroFrame c.fields)) := by
  change delay 1 (mapPacket pad32 (initialPacket (pack (zeroFrame c.fields))))
    (fun k => mapPacket pad32 (delay c.ioDelay
      (initialPacket (pack (zeroFrame c.fields)))
      (fun j => mapPacket pack (tagInput input j)) k)) t = _
  rw [delay_map, delay_composition]
  change mapPacket pad32 (delay (1 + c.ioDelay)
    (mapPacket pack (initialPacket (zeroFrame c.fields)))
    (fun j => mapPacket pack (tagInput input j)) t) = _
  rw [delay_map, mapPacket_comp, delay_history]
  simp only [Nat.add_comm 1 c.ioDelay, pack_spec]
  rfl

theorem to_gateway_history (c : Config) (input : Nat → Option Frame) (t : Nat)
    (hne : c.fields ≠ []) :
    (runToAt c input t).gateway =
      mapPacket specificationWord
        (if c.ioDelay + 1 ≤ t then tagInput input (t - (c.ioDelay + 1))
         else initialPacket (zeroFrame c.fields)) := by
  simpa [runToAt, hne] using to_pipeline_history c input t

theorem to_simulation_history (c : Config) (input : Nat → Option Frame) (t : Nat)
    (hne : c.fields ≠ []) :
    (runToAt c input t).simulation =
      if c.simPort then
        (if c.ioDelay + 1 ≤ t then tagInput input (t - (c.ioDelay + 1))
         else initialPacket (zeroFrame c.fields)) else none := by
  simp [runToAt, runToPipelineAt, hne, delay_history]

theorem runToAt_refines (c : Config) (input : Nat → Option Frame) (t : Nat) :
    runToAt c input t = toSpecificationAt c input t := by
  by_cases he : c.fields = []
  · simp [runToAt, toSpecificationAt, he]
  · have hg := to_gateway_history c input t he
    have hs := to_simulation_history c input t he
    simpa only [toSpecificationAt, ite_eq_right he] using
      (congrArg (fun g => ToOutput.mk g (runToAt c input t).simulation) hg).trans
        (congrArg (fun s => ToOutput.mk _ s) hs)

/-- Whole finite output traces agree; the horizon is universally quantified. -/
theorem runTo_refines (c : Config) (input : Nat → Option Frame) (n : Nat) :
    runTo c input n = toSpecification c input n := by
  have h : runToAt c input = toSpecificationAt c input := funext (runToAt_refines c input)
  simp [runTo, toSpecification, h]

theorem from_signal_history (c : Config) (input : Signal Bits) (t : Nat)
    (hne : c.fields ≠ []) :
    runFromSignalAt c input t =
      mapPacket (unpackSpec c.fields)
        (if c.ioDelay ≤ t then input (t - c.ioDelay)
         else initialPacket (zeroBits 32)) := by
  have hu : unpack c.fields = unpackSpec c.fields := funext (unpack_spec c.fields)
  simp [runFromSignalAt, hne, delay_history, hu]

theorem from_gateway_history (c : Config) (input : Nat → Option Bits) (t : Nat)
    (hne : c.fields ≠ []) :
    runFromGatewayAt c input t =
      mapPacket (unpackSpec c.fields)
        (if c.ioDelay ≤ t then tagInput input (t - c.ioDelay)
         else initialPacket (zeroBits 32)) :=
  from_signal_history c (tagInput input) t hne

theorem runFromAt_refines (c : Config) (input : Signal Bits) (t : Nat) :
    runFromSignalAt c input t = fromSpecificationAt c input t := by
  by_cases he : c.fields = []
  · simp [runFromSignalAt, fromSpecificationAt, he]
  · simpa only [fromSpecificationAt, ite_eq_right he] using from_signal_history c input t he

theorem runFrom_refines (c : Config) (input : Signal Bits) (n : Nat) :
    runFrom c input n = fromSpecification c input n := by
  have h : runFromSignalAt c input = fromSpecificationAt c input :=
    funext (runFromAt_refines c input)
  simp [runFrom, fromSpecification, h]

theorem to_empty_interface (c : Config) (input : Nat → Option Frame) (t : Nat)
    (he : c.fields = []) : runToAt c input t = ⟨none, none⟩ := by
  simp [runToAt, he]

theorem from_empty_interface (c : Config) (input : Signal Bits) (t : Nat)
    (he : c.fields = []) : runFromSignalAt c input t = none := by
  simp [runFromSignalAt, he]

theorem to_alignment (c : Config) (input : Nat → Option Frame) (t : Nat)
    (hs : c.simPort = true) :
    (runToAt c input t).gateway =
      mapPacket specificationWord (runToAt c input t).simulation := by
  by_cases he : c.fields = []
  · simp [runToAt, he, mapPacket]
  · rw [to_gateway_history c input t he, to_simulation_history c input t he]
    simp [hs]

theorem to_simulation_disabled (c : Config) (input : Nat → Option Frame) (t : Nat)
    (hs : c.simPort = false) : (runToAt c input t).simulation = none := by
  by_cases he : c.fields = [] <;> simp [runToAt, runToPipelineAt, hs, he]

theorem from_simulation_history (c : Config) (input : Nat → Option Frame) (t : Nat)
    (hne : c.fields ≠ []) :
    runFromSimulationAt c input t = mapPacket (unpackSpec c.fields)
      (if c.ioDelay ≤ t then
        (if c.simPort then mapPacket specificationWord (tagInput input (t - c.ioDelay))
         else initSignal c)
       else initialPacket (zeroBits 32)) := by
  rw [runFromSimulationAt, from_signal_history c _ t hne]
  have hw : encodeWord = specificationWord := funext encodeWord_spec
  simp [fromSimulationSignal, hw]

theorem from_simulation_disabled (c : Config) (input : Nat → Option Frame) (t : Nat)
    (hs : c.simPort = false) (hne : c.fields ≠ []) (hc : totalWidth c.fields ≤ 32)
    (f : Frame) (h : initFrame c = some f) :
    runFromSimulationAt c input (t + c.ioDelay) = initialPacket f := by
  rw [from_simulation_history c input _ hne]
  simp only [hs, Bool.false_eq_true, ite_false, Nat.le_add_left, ite_true, initSignal, h,
    Option.bind_some, mapPacket_initial, encodeWord, ← unpack_spec]
  rw [unpack_pad32_pack _ _ (initFrame_shaped c f h hc) hc]

/-- Every real input event is delivered exactly at its specified output clock. -/
theorem to_event_delivery (c : Config) (input : Nat → Option Frame) (s : Nat)
    (value : Frame) (hne : c.fields ≠ []) (hin : input s = some value) :
    (runToAt c input (s + (c.ioDelay + 1))).gateway =
      some ⟨some s, specificationWord value⟩ := by
  rw [to_gateway_history c input _ hne]
  simp [tagInput, hin, mapPacket]

theorem from_event_delivery (c : Config) (input : Nat → Option Bits) (s : Nat)
    (value : Bits) (hne : c.fields ≠ []) (hin : input s = some value) :
    runFromGatewayAt c input (s + c.ioDelay) =
      some ⟨some s, unpackSpec c.fields value⟩ := by
  rw [from_gateway_history c input _ hne]
  simp [tagInput, hin, mapPacket]

/-- Absence is transported like a missing modeled value; it is not a stall. -/
theorem to_missing_delivery (c : Config) (input : Nat → Option Frame) (s : Nat)
    (hne : c.fields ≠ []) (hin : input s = none) :
    (runToAt c input (s + (c.ioDelay + 1))).gateway = none := by
  rw [to_gateway_history c input _ hne]
  simp [tagInput, hin, mapPacket]

theorem from_missing_delivery (c : Config) (input : Nat → Option Bits) (s : Nat)
    (hne : c.fields ≠ []) (hin : input s = none) :
    runFromGatewayAt c input (s + c.ioDelay) = none := by
  rw [from_gateway_history c input _ hne]
  simp [tagInput, hin, mapPacket]

def clockOf {α : Type} (p : Option (Packet α)) : Option Nat := p.bind Packet.origin

theorem clockOf_mapPacket {α β : Type} (f : α → β) (p : Option (Packet α)) :
    clockOf (mapPacket f p) = clockOf p := by cases p <;> rfl

theorem tagInput_clock_index {α : Type} (input : Nat → Option α) (t s : Nat)
    (h : clockOf (tagInput input t) = some s) : t = s := by
  cases hi : input t <;> simp [clockOf, tagInput, hi] at h
  exact h

theorem to_event_index (c : Config) (input : Nat → Option Frame) (t s : Nat)
    (h : clockOf (runToAt c input t).gateway = some s) : t = s + (c.ioDelay + 1) := by
  by_cases he : c.fields = []
  · simp [runToAt, he, clockOf] at h
  · rw [to_gateway_history c input t he, clockOf_mapPacket] at h
    by_cases ht : c.ioDelay + 1 ≤ t
    · rw [ite_eq_left ht] at h
      have hi := tagInput_clock_index input (t - (c.ioDelay + 1)) s h
      omega
    · simp [ht, clockOf, initialPacket] at h

theorem from_event_index (c : Config) (input : Nat → Option Bits) (t s : Nat)
    (h : clockOf (runFromGatewayAt c input t) = some s) : t = s + c.ioDelay := by
  by_cases he : c.fields = []
  · simp [runFromGatewayAt, runFromSignalAt, he, clockOf] at h
  · rw [from_gateway_history c input t he, clockOf_mapPacket] at h
    by_cases ht : c.ioDelay ≤ t
    · rw [ite_eq_left ht] at h
      have hi := tagInput_clock_index input (t - c.ioDelay) s h
      omega
    · simp [ht, clockOf, initialPacket] at h

theorem to_event_no_duplication (c : Config) (input : Nat → Option Frame) (t u s : Nat)
    (ht : clockOf (runToAt c input t).gateway = some s)
    (hu : clockOf (runToAt c input u).gateway = some s) : t = u := by
  rw [to_event_index c input t s ht, to_event_index c input u s hu]

theorem from_event_no_duplication (c : Config) (input : Nat → Option Bits) (t u s : Nat)
    (ht : clockOf (runFromGatewayAt c input t) = some s)
    (hu : clockOf (runFromGatewayAt c input u) = some s) : t = u := by
  rw [from_event_index c input t s ht, from_event_index c input u s hu]

theorem to_event_order (c : Config) (input : Nat → Option Frame) (t u s r : Nat)
    (ht : clockOf (runToAt c input t).gateway = some s)
    (hu : clockOf (runToAt c input u).gateway = some r) (hsr : s < r) : t < u := by
  have h1 := to_event_index c input t s ht
  have h2 := to_event_index c input u r hu
  omega

theorem from_event_order (c : Config) (input : Nat → Option Bits) (t u s r : Nat)
    (ht : clockOf (runFromGatewayAt c input t) = some s)
    (hu : clockOf (runFromGatewayAt c input u) = some r) (hsr : s < r) : t < u := by
  have h1 := from_event_index c input t s ht
  have h2 := from_event_index c input u r hu
  omega

theorem runToAt_prefix (c : Config) (input other : Nat → Option Frame) (n : Nat)
    (h : ∀ t, t < n → input t = other t) (t : Nat) (ht : t < n) :
    runToAt c input t = runToAt c other t := by
  rw [runToAt_refines, runToAt_refines]
  unfold toSpecificationAt
  by_cases he : c.fields = []
  · simp [he]
  · simp only [ite_eq_right he]
    by_cases hd : c.ioDelay + 1 ≤ t
    · have hi := h (t - (c.ioDelay + 1)) (by omega)
      simp [hd, tagInput, hi]
    · simp [hd]

theorem runTo_prefix (c : Config) (input other : Nat → Option Frame) (n : Nat)
    (h : ∀ t, t < n → input t = other t) : runTo c input n = runTo c other n := by
  unfold runTo
  apply List.map_congr_left
  intro t ht
  exact runToAt_prefix c input other n h t (List.mem_range.mp ht)

theorem runFromAt_prefix (c : Config) (input other : Signal Bits) (n : Nat)
    (h : ∀ t, t < n → input t = other t) (t : Nat) (ht : t < n) :
    runFromSignalAt c input t = runFromSignalAt c other t := by
  rw [runFromAt_refines, runFromAt_refines]
  unfold fromSpecificationAt
  by_cases he : c.fields = []
  · simp [he]
  · simp only [ite_eq_right he]
    by_cases hd : c.ioDelay ≤ t
    · have hi := h (t - c.ioDelay) (by omega)
      simp [hd, hi]
    · simp [hd]

theorem runFrom_prefix (c : Config) (input other : Signal Bits) (n : Nat)
    (h : ∀ t, t < n → input t = other t) : runFrom c input n = runFrom c other n := by
  unfold runFrom
  apply List.map_congr_left
  intro t ht
  exact runFromAt_prefix c input other n h t (List.mem_range.mp ht)

theorem runTo_shape (c : Config) (input : Nat → Option Frame) (n : Nat) :
    (runTo c input n).length = n := by simp [runTo]

theorem runFrom_shape (c : Config) (input : Signal Bits) (n : Nat) :
    (runFrom c input n).length = n := by simp [runFrom]

/-- Dispatch by the resolved mask direction, with each mode's public interface. -/
inductive PublicOutput where
  | toProcessor (output : ToOutput)
  | fromProcessor (output : Option (Packet Frame))
  deriving DecidableEq

def run (c : Config) (fields : Nat → Option Frame) (t : Nat) : PublicOutput :=
  match c.direction with
  | .toProcessor => .toProcessor (runToAt c fields t)
  | .fromProcessor => .fromProcessor (runFromSimulationAt c fields t)

def specification (c : Config) (fields : Nat → Option Frame) (t : Nat) : PublicOutput :=
  match c.direction with
  | .toProcessor => .toProcessor (toSpecificationAt c fields t)
  | .fromProcessor => .fromProcessor (fromSpecificationAt c
      (fun k => if c.simPort then mapPacket specificationWord (tagInput fields k)
        else initSignal c) t)

theorem complete_contract (c : Config) (fields : Nat → Option Frame) (t : Nat) :
    run c fields t = specification c fields t := by
  cases hd : c.direction
  · simp [run, specification, hd, runToAt_refines]
  · have hw : encodeWord = specificationWord := funext encodeWord_spec
    have hi : fromSimulationSignal c fields =
        (fun k => if c.simPort then mapPacket specificationWord (tagInput fields k)
          else initSignal c) := by
      funext k
      simp only [fromSimulationSignal, hw]
    simp only [run, specification, hd, runFromSimulationAt]
    rw [runFromAt_refines, hi]

end Casper.SoftwareRegister

namespace Casper.SoftwareRegister
namespace Simulink
open Casper.Simulink

def fieldType (f : Field) : Casper.HW.Ty :=
  match f.arith with
  | .boolean => flagTy
  | .signed => signedTy f.width f.binPoint
  | .unsigned => unsignedTy f.width f.binPoint

def fieldPorts (fs : List Field) : Ports :=
  ⟨Fin fs.length, fun i => fieldType (fs.get i), true⟩

def inputs (c : Config) : Ports :=
  fieldPorts (if c.direction = .toProcessor ∨ c.simPort then c.fields else [])

/-- Include the gateway word in the to-processor direction and only
expose the simulation copies when the mask enables them. -/
def outputs (c : Config) : Ports :=
  join (bus (Fin (if c.direction = .toProcessor ∧ c.fields ≠ [] then 1 else 0)) (unsignedTy 32))
    (fieldPorts (if c.direction = .fromProcessor ∨ c.simPort then c.fields else []))

def readPins (c : Config) (x : PortFrame (inputs c)) : Option Frame :=
  some (List.ofFn fun i : Fin (if c.direction = .toProcessor ∨ c.simPort then c.fields else []).length =>
    List.ofFn fun j : Fin ((inputs c).ty i).w => (x.data i).getLsbD j.val)

def latency (c : Config) := if c.direction = .toProcessor then c.ioDelay + 1 else c.ioDelay

def origin : PublicOutput → Option Nat
  | .toProcessor o => o.gateway.bind Packet.origin
  | .fromProcessor o => o.bind Packet.origin

def frame (c : Config) (output : PublicOutput) (pulse : Nat → Bool) : PortFrame (outputs c) :=
  let gateway := match output with
    | .toProcessor o => o.gateway
    | .fromProcessor _ => none
  let data := match output with
    | .toProcessor o => o.simulation
    | .fromProcessor o => o
  ⟨fun i => BitVec.ofNat _ (unsigned (match i with
    | .inl _ => (gateway.map Packet.value).getD []
    | .inr j => ((data.map Packet.value).getD [])[j.val]?.getD [])),
    ((origin output).map pulse).getD false⟩

def block (c : Config) : SimulinkBlock (inputs c) (outputs c) :=
  ⟨fun x t => frame c (run c (readPins c ∘ x) t) (pulses x)⟩

theorem spec (c : Config) :
    Spec (block c) (fun x t => frame c (specification c (readPins c ∘ x) t) (pulses x)) := by
  intro x
  funext t
  exact congrArg (fun o => frame c o (pulses x)) (complete_contract c (readPins c ∘ x) t)

/-- Only enabled, nonempty paths carry an input packet origin. -/
theorem sync (c : Config) (hne : c.fields ≠ []) (active : c.direction = .toProcessor ∨ c.simPort) :
    SyncContract (block c) (latency c) := by
  refine ⟨rfl, rfl, fun x => ?_⟩
  funext t
  change ((origin (run c (readPins c ∘ x) t)).map (pulses x)).getD false = _
  cases hd : c.direction with
  | toProcessor =>
    simp only [run, hd, origin, to_gateway_history c _ t hne, shift, latency, ite_true]
    split <;> rfl
  | fromProcessor =>
    have hs : c.simPort = true := active.resolve_left (by simp [hd])
    simp only [run, hd, origin, from_simulation_history c _ t hne, shift, latency,
      hs, ite_true, reduceCtorEq, ite_false]
    split <;> rfl

end Simulink

namespace WishboneCdc

/-- Wishbone slave bus inputs observed on a `wb_clk_i` rising edge. -/
structure WbBusInput where
  rst : Bool := false
  cyc : Bool := false
  stb : Bool := false
  we : Bool := false
  sel : BitVec 4 := 0xF
  datI : BitVec 32 := 0
  deriving DecidableEq, Repr

def laneMask (b : Bool) : BitVec 8 :=
  if b then 0xFF else 0x00

def byteMask (sel : BitVec 4) : BitVec 32 :=
  (laneMask (sel.getLsbD 3) ++ laneMask (sel.getLsbD 2)) ++
  (laneMask (sel.getLsbD 1) ++ laneMask (sel.getLsbD 0))

def mergeBytes (oldVal datI : BitVec 32) (sel : BitVec 4) : BitVec 32 :=
  let m := byteMask sel
  (oldVal &&& ~~~m) ||| (datI &&& m)

theorem byteMask_full : byteMask 15#4 = BitVec.allOnes 32 := by decide
theorem byteMask_zero : byteMask 0#4 = 0#32 := by decide

@[simp] theorem mergeBytes_full (oldVal datI : BitVec 32) :
    mergeBytes oldVal datI 15#4 = datI := by
  rw [mergeBytes, byteMask_full, BitVec.not_allOnes, BitVec.and_zero, BitVec.zero_or,
    BitVec.and_allOnes]

@[simp] theorem mergeBytes_zero (oldVal datI : BitVec 32) :
    mergeBytes oldVal datI 0#4 = oldVal := by
  rw [mergeBytes, byteMask_zero]
  have hnot : ~~~(0#32) = BitVec.allOnes 32 := by decide
  rw [hnot, BitVec.and_allOnes, BitVec.and_zero, BitVec.or_zero]

/-- Literal 4-stage Verilog shift-queue registers `(q0, q1, q2, q3, q_count)` in `wb_register_ppc2simulink.v`. -/
structure ShiftQueue where
  q0 : BitVec 32
  q1 : BitVec 32
  q2 : BitVec 32
  q3 : BitVec 32
  qCount : Nat
  deriving DecidableEq, Repr

def ShiftQueue.toList (q : ShiftQueue) : List (BitVec 32) :=
  [q.q0, q.q1, q.q2, q.q3].take q.qCount

def pushOrCoalesce4 (xs : List (BitVec 32)) (w : BitVec 32) : List (BitVec 32) :=
  if xs.length < 4 then xs ++ [w] else xs.dropLast ++ [w]

def shiftQueueNext (initVal cdcData nextReg : BitVec 32) (rst idle write : Bool)
    (q : ShiftQueue) : ShiftQueue :=
  if rst then
    if idle then { q with qCount := 0 }
    else if cdcData != initVal then { q with q0 := initVal, qCount := 1 }
    else { q with qCount := 0 }
  else if idle then
    if q.qCount != 0 then
      if write then
        { q0 := if q.qCount == 1 then nextReg else q.q1
          q1 := if q.qCount == 2 then nextReg else q.q2
          q2 := if q.qCount == 3 then nextReg else q.q3
          q3 := nextReg
          qCount := q.qCount }
      else
        { q with q0 := q.q1, q1 := q.q2, q2 := q.q3, qCount := q.qCount - 1 }
    else q
  else if write then
    if q.qCount == 0 then { q with q0 := nextReg, qCount := 1 }
    else if q.qCount == 1 then { q with q1 := nextReg, qCount := 2 }
    else if q.qCount == 2 then { q with q2 := nextReg, qCount := 3 }
    else if q.qCount == 3 then { q with q3 := nextReg, qCount := 4 }
    else { q with q3 := nextReg }
  else q

def listQueueNext (initVal cdcData nextReg : BitVec 32) (rst idle write : Bool)
    (pending : List (BitVec 32)) : List (BitVec 32) :=
  if rst then
    if idle then []
    else if cdcData != initVal then [initVal]
    else []
  else if idle then
    match pending with
    | [] => []
    | _ :: rest => if write then rest ++ [nextReg] else rest
  else if write then
    pushOrCoalesce4 pending nextReg
  else pending

/-- Exact register-level refinement between the Verilog 4-register shift queue `(q0..q3, q_count)`
and the abstract bounded list `listQueueNext` (`length ≤ 4`). -/
theorem shiftQueue_refines_listQueue (initVal cdcData nextReg : BitVec 32)
    (rst idle write : Bool) (q : ShiftQueue) (hq : q.qCount ≤ 4) :
    let q' := shiftQueueNext initVal cdcData nextReg rst idle write q
    q'.qCount ≤ 4 ∧
    q'.toList = listQueueNext initVal cdcData nextReg rst idle write q.toList ∧
    (idle = true → q.qCount ≠ 0 → q.toList.head? = some q.q0) := by
  rcases q with ⟨q0, q1, q2, q3, cnt⟩
  dsimp at hq
  have hcnt : cnt = 0 ∨ cnt = 1 ∨ cnt = 2 ∨ cnt = 3 ∨ cnt = 4 := by omega
  rcases hcnt with rfl | rfl | rfl | rfl | rfl <;>
    cases rst <;> cases idle <;> cases write <;> cases hneq : (cdcData != initVal) <;>
    simp [shiftQueueNext, listQueueNext, pushOrCoalesce4, ShiftQueue.toList, hneq]

/-- Exact state of non-blocking 4-deep queued + tail-coalescing 2-phase toggle `wb_register_ppc2simulink.v`. -/
structure CdcState where
  regBuffer : BitVec 32
  cdcData : BitVec 32
  userDataOut : BitVec 32
  pending : List (BitVec 32)
  reqToggle : Bool
  seenToggle : Bool
  wbAck : Bool
  reqSync1 : Bool
  reqSync2 : Bool
  ackSync1 : Bool
  ackSync2 : Bool
  deriving DecidableEq, Repr

def cdcInit (initVal : BitVec 32) : CdcState :=
  { regBuffer := initVal
    cdcData := initVal
    userDataOut := initVal
    pending := []
    reqToggle := false
    seenToggle := false
    wbAck := false
    reqSync1 := false
    reqSync2 := false
    ackSync1 := false
    ackSync2 := false }

def cdcIdle (s : CdcState) : Bool :=
  s.reqToggle == s.ackSync2

def wbReq (s : CdcState) (bus : WbBusInput) : Bool :=
  bus.cyc && bus.stb && !s.wbAck

/-- Zero byte-enable (`sel = 0`) still ACKs on Wishbone without mutating `reg_buffer` or queueing CDC. -/
def wbWriteAccepted (s : CdcState) (bus : WbBusInput) : Bool :=
  !bus.rst && wbReq s bus && bus.we && (bus.sel != 0#4)

def wbDatO (s : CdcState) : BitVec 32 :=
  if s.wbAck then s.regBuffer else 0

def wbLaunchedPayload (initVal : BitVec 32) (s : CdcState) (bus : WbBusInput) : Option (BitVec 32) :=
  let idle := cdcIdle s
  if bus.rst then
    if idle && (s.cdcData != initVal) then some initVal else none
  else
    let write := wbWriteAccepted s bus
    let nextReg := mergeBytes s.regBuffer bus.datI bus.sel
    if idle then
      match s.pending with
      | head :: _ => some head
      | [] => if write then some nextReg else none
    else
      none

/-- One rising edge of `wb_clk_i` in `wb_register_ppc2simulink.v`. -/
def wbStep (initVal : BitVec 32) (s : CdcState) (bus : WbBusInput) : CdcState :=
  let req := wbReq s bus
  let write := wbWriteAccepted s bus
  let idle := cdcIdle s
  let nextReg := mergeBytes s.regBuffer bus.datI bus.sel
  let launched := wbLaunchedPayload initVal s bus
  { s with
    ackSync1 := s.seenToggle
    ackSync2 := s.ackSync1
    wbAck := !bus.rst && req
    regBuffer := if bus.rst then initVal else if write then nextReg else s.regBuffer
    cdcData := launched.getD s.cdcData
    reqToggle := if launched.isSome then !s.reqToggle else s.reqToggle
    pending := listQueueNext initVal s.cdcData nextReg bus.rst idle write s.pending }

/-- One rising edge of `user_clk` in `wb_register_ppc2simulink.v`. -/
def userStep (s : CdcState) : CdcState :=
  let latch := s.reqSync2 != s.seenToggle
  { s with
    reqSync1 := s.reqToggle
    reqSync2 := s.reqSync1
    userDataOut := if latch then s.cdcData else s.userDataOut
    seenToggle := if latch then s.reqSync2 else s.seenToggle }

inductive CdcEvent where
  | wb (bus : WbBusInput)
  | user
  deriving DecidableEq, Repr

structure CdcTrace where
  state : CdcState
  committedWords : List (BitVec 32)
  launchedWords : List (BitVec 32)
  deliveredWrites : List (BitVec 32)
  deriving DecidableEq, Repr

def cdcTraceInit (initVal : BitVec 32) : CdcTrace :=
  ⟨cdcInit initVal, [], [], []⟩

def cdcTraceStep (initVal : BitVec 32) (tr : CdcTrace) : CdcEvent → CdcTrace
  | .wb bus =>
      let write := wbWriteAccepted tr.state bus
      let nextReg := mergeBytes tr.state.regBuffer bus.datI bus.sel
      let launched := wbLaunchedPayload initVal tr.state bus
      { state := wbStep initVal tr.state bus
        committedWords := if write then tr.committedWords ++ [nextReg] else tr.committedWords
        launchedWords := match launched with
          | some w => tr.launchedWords ++ [w]
          | none => tr.launchedWords
        deliveredWrites := tr.deliveredWrites }
  | .user =>
      let latch := tr.state.reqSync2 != tr.state.seenToggle
      { state := userStep tr.state
        committedWords := tr.committedWords
        launchedWords := tr.launchedWords
        deliveredWrites := if latch then tr.deliveredWrites ++ [tr.state.cdcData]
                           else tr.deliveredWrites }

def cdcRun (initVal : BitVec 32) (events : List CdcEvent) : CdcTrace :=
  events.foldl (cdcTraceStep initVal) (cdcTraceInit initVal)

theorem cdcRun_append (initVal : BitVec 32) (xs ys : List CdcEvent) :
    cdcRun initVal (xs ++ ys) = ys.foldl (cdcTraceStep initVal) (cdcRun initVal xs) := by
  simp [cdcRun, List.foldl_append]

def toggleFlags (base : Bool) : Fin 6 → Bool × Bool × Bool × Bool × Bool × Bool
  | ⟨0, _⟩ => (base,  base,  base,  base,  base,  base)
  | ⟨1, _⟩ => (!base, base,  base,  base,  base,  base)
  | ⟨2, _⟩ => (!base, !base, base,  base,  base,  base)
  | ⟨3, _⟩ => (!base, !base, !base, base,  base,  base)
  | ⟨4, _⟩ => (!base, !base, !base, !base, base,  base)
  | ⟨5, _⟩ => (!base, !base, !base, !base, !base, base)

def stateFlags (s : CdcState) : Bool × Bool × Bool × Bool × Bool × Bool :=
  (s.reqToggle, s.reqSync1, s.reqSync2, s.seenToggle, s.ackSync1, s.ackSync2)

def lastDelivered (initVal : BitVec 32) (xs : List (BitVec 32)) : BitVec 32 :=
  xs.getLast?.getD initVal

theorem lastDelivered_append_singleton (initVal x : BitVec 32) (xs : List (BitVec 32)) :
    lastDelivered initVal (xs ++ [x]) = x := by
  simp [lastDelivered]

theorem getLast?_mem : ∀ (xs : List (BitVec 32)) (z : BitVec 32),
    xs.getLast? = some z → z ∈ xs
  | [], _, h => by simp at h
  | [x], z, h => by simp at h; subst z; simp
  | x :: y :: ys, z, h => by
      have hm := getLast?_mem (y :: ys) z (by simpa using h)
      exact List.mem_cons_of_mem x hm

theorem mem_init_append_right (initVal x y : BitVec 32) (xs : List (BitVec 32))
    (h : x ∈ initVal :: xs) : x ∈ initVal :: (xs ++ [y]) := by
  simp at h ⊢
  rcases h with rfl | hmem
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hmem)

theorem dropLast_mem : ∀ (xs : List (BitVec 32)) (z : BitVec 32),
    z ∈ xs.dropLast → z ∈ xs
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | x :: y :: ys, z, h => by
      simp [List.dropLast] at h
      rcases h with rfl | htail
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem x (dropLast_mem (y :: ys) z htail)

theorem dropLast_length_le_four (w : BitVec 32) (xs : List (BitVec 32))
    (h : xs.length ≤ 4) (hge : ¬ xs.length < 4) :
    (xs.dropLast ++ [w]).length ≤ 4 := by
  cases xs with
  | nil => simp at hge
  | cons a t => simp [List.length_dropLast] at h hge ⊢; omega

/-- Inductive invariant across ALL asynchronous `wb_clk_i` and `user_clk` interleavings:
- `pending.length ≤ 4` (4-entry hardware queue bound);
- `pending.getLast?.getD cdcData = regBuffer` (unifies `pending = [] → cdcData = regBuffer` and
  `pending ≠ [] → pending.getLast? = some regBuffer` into one exact identity!);
- every word in `regBuffer`, `cdcData`, `pending`, and `deliveredWrites` comes untorn from
  `initVal :: committedWords`. -/
def CdcPhaseInvariant (initVal : BitVec 32) (tr : CdcTrace) (base : Bool) (p : Fin 6) : Prop :=
  stateFlags tr.state = toggleFlags base p ∧
  tr.state.pending.length ≤ 4 ∧
  tr.state.pending.getLast?.getD tr.state.cdcData = tr.state.regBuffer ∧
  tr.state.userDataOut = lastDelivered initVal tr.deliveredWrites ∧
  tr.state.regBuffer ∈ initVal :: tr.committedWords ∧
  tr.state.cdcData ∈ initVal :: tr.committedWords ∧
  (∀ w ∈ tr.state.pending, w ∈ initVal :: tr.committedWords) ∧
  (∀ w ∈ tr.deliveredWrites, w ∈ initVal :: tr.committedWords) ∧
  (if 1 ≤ p.val ∧ p.val ≤ 3 then
     tr.launchedWords = tr.deliveredWrites ++ [tr.state.cdcData]
   else
     tr.launchedWords = tr.deliveredWrites ∧
     tr.state.userDataOut = tr.state.cdcData)

def CdcInvariant (initVal : BitVec 32) (tr : CdcTrace) : Prop :=
  ∃ (base : Bool) (p : Fin 6), CdcPhaseInvariant initVal tr base p

theorem cdc_init_invariant (initVal : BitVec 32) :
    CdcInvariant initVal (cdcTraceInit initVal) := by
  refine ⟨false, ⟨0, by decide⟩, ?_⟩
  simp [CdcPhaseInvariant, cdcTraceInit, cdcInit, stateFlags, toggleFlags, lastDelivered]

/-- Zero-wait-state Wishbone ACK & zero-strobe (`sel = 0`) no-op protection:
1. Every Wishbone read or write outside reset ACKs in **1 `wb_clk_i` cycle** (even if `user_clk`
   is stopped at 0 Hz, and even if `bus.sel = 0` via `axi_wb_bridge`);
2. A zero-strobe write (`bus.sel = 0`) ACKs cleanly without modifying `reg_buffer` or queueing CDC;
3. `wb_ack_o` deasserts on the very next `wb_clk_i` edge (safe for classic held-`STB` masters);
4. Zero unsolicited/phantom ACKs whenever `rst || !cyc || !stb`. -/
theorem zero_wait_ack_and_no_phantom_ack (initVal : BitVec 32) (s : CdcState) (bus nextBus : WbBusInput) :
    (bus.rst = false → bus.cyc = true → bus.stb = true → s.wbAck = false →
      (wbStep initVal s bus).wbAck = true ∧
      (bus.we = false → wbDatO (wbStep initVal s bus) = s.regBuffer) ∧
      (bus.we = true → bus.sel = 0#4 → (wbStep initVal s bus).regBuffer = s.regBuffer) ∧
      (bus.we = true → bus.sel ≠ 0#4 →
        (wbStep initVal s bus).regBuffer = mergeBytes s.regBuffer bus.datI bus.sel) ∧
      (wbStep initVal (wbStep initVal s bus) nextBus).wbAck = false) ∧
    ((bus.rst = true ∨ bus.cyc = false ∨ bus.stb = false) →
      (wbStep initVal s bus).wbAck = false) := by
  constructor
  · intro hrst hcyc hstb hack
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [wbStep, wbReq, hrst, hcyc, hstb, hack]
    · intro hwe
      simp [wbStep, wbDatO, wbWriteAccepted, wbReq, hrst, hcyc, hstb, hack, hwe]
    · intro hwe hsel
      simp [wbStep, wbWriteAccepted, wbReq, hrst, hcyc, hstb, hack, hwe, hsel]
    · intro hwe hsel
      have hne : (bus.sel != 0#4) = true := by simpa using hsel
      simp [wbStep, wbWriteAccepted, wbReq, hrst, hcyc, hstb, hack, hwe, hne]
    · cases hnr : nextBus.rst <;>
        simp [wbStep, wbReq, hrst, hcyc, hstb, hack, hnr]
  · intro hno
    rcases hno with hr | hc | hs
    · simp [wbStep, hr]
    · cases hr : bus.rst <;> simp [wbStep, wbReq, hr, hc]
    · cases hr : bus.rst <;> simp [wbStep, wbReq, hr, hs]

/-- Tearing freedom: while `!cdcIdle`, `cdc_data` and `req_toggle` cannot change under any
Wishbone burst write or `wb_rst_i` reset. -/
theorem in_flight_freezes_cdc_data (initVal : BitVec 32) (s : CdcState) (bus : WbBusInput)
    (hbusy : cdcIdle s = false) :
    (wbStep initVal s bus).cdcData = s.cdcData ∧
    (wbStep initVal s bus).reqToggle = s.reqToggle := by
  cases hr : bus.rst <;> simp [wbStep, wbLaunchedPayload, hr, hbusy]

private theorem pushOrCoalesce4_props (initVal nextReg cdcDat : BitVec 32)
    (pend comm : List (BitVec 32))
    (hlen : pend.length ≤ 4)
    (hpMem : ∀ w ∈ pend, w ∈ initVal :: (comm ++ [nextReg])) :
    let pend' := pushOrCoalesce4 pend nextReg
    pend'.length ≤ 4 ∧
    pend'.getLast?.getD cdcDat = nextReg ∧
    (∀ w ∈ pend', w ∈ initVal :: (comm ++ [nextReg])) := by
  dsimp only
  by_cases hlt : pend.length < 4
  · refine ⟨by simp [pushOrCoalesce4, hlt]; omega,
            by simp [pushOrCoalesce4, hlt],
            ?_⟩
    intro w hw
    simp [pushOrCoalesce4, hlt] at hw
    rcases hw with hp | rfl
    · exact hpMem w hp
    · simp
  · refine ⟨by simpa [pushOrCoalesce4, hlt] using dropLast_length_le_four nextReg pend hlen hlt,
            by simp [pushOrCoalesce4, hlt],
            ?_⟩
    intro w hw
    simp [pushOrCoalesce4, hlt] at hw
    rcases hw with hdrop | rfl
    · exact hpMem w (dropLast_mem pend w hdrop)
    · simp

private theorem busy_wb_invariants
    (initVal regBuf cdcDat : BitVec 32)
    (wbAck : Bool)
    (pend comm deliv : List (BitVec 32))
    (bus : WbBusInput)
    (hlen : pend.length ≤ 4)
    (hlast : pend.getLast?.getD cdcDat = regBuf)
    (hregMem : regBuf ∈ initVal :: comm)
    (hcdcMem : cdcDat ∈ initVal :: comm)
    (hpMem : ∀ w ∈ pend, w ∈ initVal :: comm)
    (hdelMem : ∀ w ∈ deliv, w ∈ initVal :: comm) :
    let write := !bus.rst && (bus.cyc && bus.stb && !wbAck) && bus.we && (bus.sel != 0#4)
    let nextReg := mergeBytes regBuf bus.datI bus.sel
    let comm' := if write then comm ++ [nextReg] else comm
    let reg' := if bus.rst then initVal else if write then nextReg else regBuf
    let pend' := listQueueNext initVal cdcDat nextReg bus.rst false write pend
    pend'.length ≤ 4 ∧
    pend'.getLast?.getD cdcDat = reg' ∧
    reg' ∈ initVal :: comm' ∧
    cdcDat ∈ initVal :: comm' ∧
    (∀ w ∈ pend', w ∈ initVal :: comm') ∧
    (∀ w ∈ deliv, w ∈ initVal :: comm') := by
  cases hrst : bus.rst
  · cases hw : ((bus.cyc && bus.stb && !wbAck) && bus.we && (bus.sel != 0#4))
    · refine ⟨by simpa [listQueueNext, hw] using hlen,
              by simpa [listQueueNext, hw] using hlast,
              by simpa [hw] using hregMem,
              by simpa [hw] using hcdcMem,
              by simpa [listQueueNext, hw] using hpMem,
              by simpa [hw] using hdelMem⟩
    · have hpMem' : ∀ w ∈ pend, w ∈ initVal :: (comm ++ [mergeBytes regBuf bus.datI bus.sel]) :=
        fun w hw0 => mem_init_append_right initVal w _ comm (hpMem w hw0)
      have hpush := pushOrCoalesce4_props initVal (mergeBytes regBuf bus.datI bus.sel) cdcDat pend comm hlen hpMem'
      refine ⟨by simpa [listQueueNext, hw] using hpush.1,
              by simpa [listQueueNext, hw] using hpush.2.1,
              by simp [hw],
              by simpa [hw] using mem_init_append_right initVal cdcDat _ comm hcdcMem,
              by simpa [listQueueNext, hw] using hpush.2.2,
              fun w hw0 => by simpa [hw] using mem_init_append_right initVal w _ comm (hdelMem w hw0)⟩
  · cases hneq : (cdcDat != initVal)
    · have heq : cdcDat = initVal := by simpa using hneq
      subst heq
      refine ⟨by simp [listQueueNext],
              by simp [listQueueNext],
              by simp,
              by simp,
              by simp [listQueueNext],
              by simpa using hdelMem⟩
    · refine ⟨by simp [listQueueNext, hneq],
              by simp [listQueueNext, hneq],
              by simp,
              by simpa using hcdcMem,
              by intro w hw0; simp [listQueueNext, hneq] at hw0; subst hw0; simp,
              by simpa using hdelMem⟩

private theorem getLastD_cons (d x : BitVec 32) (xs : List (BitVec 32)) :
    (x :: xs).getLast?.getD d = xs.getLast?.getD x := by
  cases xs with
  | nil => simp
  | cons y ys =>
      have hne : y :: ys ≠ [] := List.cons_ne_nil y ys
      simp [List.getLast?_cons_cons, List.getLast?_eq_some_getLast hne]

private theorem idle_wb_step_preserves
    (initVal regBuf cdcDat uOut : BitVec 32)
    (wbAck base : Bool)
    (pend comm launchL deliv : List (BitVec 32))
    (bus : WbBusInput)
    (hlen : pend.length ≤ 4)
    (hlast : pend.getLast?.getD cdcDat = regBuf)
    (hout : uOut = lastDelivered initVal deliv)
    (hregMem : regBuf ∈ initVal :: comm)
    (hcdcMem : cdcDat ∈ initVal :: comm)
    (hpMem : ∀ w ∈ pend, w ∈ initVal :: comm)
    (hdelMem : ∀ w ∈ deliv, w ∈ initVal :: comm)
    (hphase : launchL = deliv ∧ uOut = cdcDat) :
    let tr : CdcTrace :=
      ⟨⟨regBuf, cdcDat, uOut, pend, base, base, wbAck, base, base, base, base⟩,
       comm, launchL, deliv⟩
    CdcInvariant initVal (cdcTraceStep initVal tr (.wb bus)) := by
  cases hrst : bus.rst
  · cases pend with
    | nil =>
      simp at hlast
      subst hlast
      cases hw : ((bus.cyc && bus.stb && !wbAck) && bus.we && (bus.sel != 0#4))
      · refine ⟨base, ⟨0, by decide⟩, ?_⟩
        refine ⟨by cases base <;> simp [cdcTraceStep, wbStep, wbLaunchedPayload, wbWriteAccepted, wbReq, cdcIdle, hrst, hw, stateFlags, toggleFlags],
                by simp [cdcTraceStep, wbStep, listQueueNext, cdcIdle, hrst],
                by simp [cdcTraceStep, wbStep, listQueueNext, wbLaunchedPayload, wbWriteAccepted, wbReq, cdcIdle, hrst, hw],
                by simpa [cdcTraceStep, wbStep] using hout,
                by simpa [cdcTraceStep, wbWriteAccepted, wbReq, wbStep, hrst, hw] using hcdcMem,
                by simpa [cdcTraceStep, wbWriteAccepted, wbReq, wbStep, wbLaunchedPayload, cdcIdle, hrst, hw] using hcdcMem,
                by simp [cdcTraceStep, wbStep, listQueueNext, cdcIdle, hrst],
                by simpa [cdcTraceStep, wbWriteAccepted, wbReq, hrst, hw] using hdelMem,
                by simpa [cdcTraceStep, wbLaunchedPayload, wbWriteAccepted, wbReq, wbStep, cdcIdle, hrst, hw] using hphase⟩
      · refine ⟨base, ⟨1, by decide⟩, ?_⟩
        refine ⟨by cases base <;> simp [cdcTraceStep, wbStep, wbLaunchedPayload, wbWriteAccepted, wbReq, cdcIdle, hrst, hw, stateFlags, toggleFlags],
                by simp [cdcTraceStep, wbStep, listQueueNext, cdcIdle, hrst],
                by simp [cdcTraceStep, wbStep, listQueueNext, wbLaunchedPayload, wbWriteAccepted, wbReq, cdcIdle, hrst, hw],
                by simpa [cdcTraceStep, wbStep] using hout,
                by simp [cdcTraceStep, wbWriteAccepted, wbReq, wbStep, hrst, hw],
                by simp [cdcTraceStep, wbWriteAccepted, wbReq, wbStep, wbLaunchedPayload, cdcIdle, hrst, hw],
                by simp [cdcTraceStep, wbStep, listQueueNext, cdcIdle, hrst],
                fun w hw0 => by
                  have hm := mem_init_append_right initVal w (mergeBytes cdcDat bus.datI bus.sel) comm (hdelMem w hw0)
                  simpa [cdcTraceStep, wbWriteAccepted, wbReq, hrst, hw] using hm,
                by simp [cdcTraceStep, wbLaunchedPayload, wbWriteAccepted, wbReq, wbStep, cdcIdle, hrst, hw, hphase.1]⟩
    | cons q0 rest =>
      have hq0Mem : q0 ∈ initVal :: comm := hpMem q0 (List.mem_cons_self ..)
      have hrestMem : ∀ w ∈ rest, w ∈ initVal :: comm :=
        fun w hw0 => hpMem w (List.mem_cons_of_mem q0 hw0)
      have hrestLen : rest.length ≤ 3 := by simp at hlen; omega
      have hrestLast : rest.getLast?.getD q0 = regBuf := by
        simpa [getLastD_cons] using hlast
      refine ⟨base, ⟨1, by decide⟩, ?_⟩
      cases hw : ((bus.cyc && bus.stb && !wbAck) && bus.we && (bus.sel != 0#4))
      · refine ⟨by cases base <;> simp [cdcTraceStep, wbStep, wbLaunchedPayload, wbWriteAccepted, wbReq, cdcIdle, hrst, hw, stateFlags, toggleFlags],
                by simp [cdcTraceStep, wbStep, listQueueNext, cdcIdle, hrst, wbWriteAccepted, wbReq, hw]; omega,
                by simpa [cdcTraceStep, wbStep, listQueueNext, wbLaunchedPayload, wbWriteAccepted, wbReq, cdcIdle, hrst, hw] using hrestLast,
                by simpa [cdcTraceStep, wbStep] using hout,
                by simpa [cdcTraceStep, wbWriteAccepted, wbReq, wbStep, hrst, hw] using hregMem,
                by simpa [cdcTraceStep, wbWriteAccepted, wbReq, wbStep, wbLaunchedPayload, cdcIdle, hrst, hw] using hq0Mem,
                by simpa [cdcTraceStep, wbWriteAccepted, wbReq, wbStep, listQueueNext, cdcIdle, hrst, hw] using hrestMem,
                by simpa [cdcTraceStep, wbWriteAccepted, wbReq, hrst, hw] using hdelMem,
                by simp [cdcTraceStep, wbLaunchedPayload, wbWriteAccepted, wbReq, wbStep, cdcIdle, hrst, hw, hphase.1]⟩
      · refine ⟨by cases base <;> simp [cdcTraceStep, wbStep, wbLaunchedPayload, wbWriteAccepted, wbReq, cdcIdle, hrst, hw, stateFlags, toggleFlags],
                by simp [cdcTraceStep, wbStep, listQueueNext, cdcIdle, hrst, wbWriteAccepted, wbReq, hw]; omega,
                by simp [cdcTraceStep, wbStep, listQueueNext, wbLaunchedPayload, wbWriteAccepted, wbReq, cdcIdle, hrst, hw],
                by simpa [cdcTraceStep, wbStep] using hout,
                by simp [cdcTraceStep, wbWriteAccepted, wbReq, wbStep, hrst, hw],
                by have hm := mem_init_append_right initVal q0 (mergeBytes regBuf bus.datI bus.sel) comm hq0Mem
                   simpa [cdcTraceStep, wbWriteAccepted, wbReq, wbStep, wbLaunchedPayload, cdcIdle, hrst, hw] using hm,
                fun w hw0 => by
                  simp [cdcTraceStep, wbStep, listQueueNext, wbWriteAccepted, wbReq, cdcIdle, hrst, hw] at hw0 ⊢
                  rcases hw0 with hr0 | rfl
                  · have hm := mem_init_append_right initVal w (mergeBytes regBuf bus.datI bus.sel) comm (hrestMem w hr0)
                    simpa using hm
                  · simp,
                fun w hw0 => by
                  have hm := mem_init_append_right initVal w (mergeBytes regBuf bus.datI bus.sel) comm (hdelMem w hw0)
                  simpa [cdcTraceStep, wbWriteAccepted, wbReq, hrst, hw] using hm,
                by simp [cdcTraceStep, wbLaunchedPayload, wbWriteAccepted, wbReq, wbStep, cdcIdle, hrst, hw, hphase.1]⟩
  · cases hneq : (cdcDat != initVal)
    · have heq : cdcDat = initVal := by simpa using hneq
      subst heq
      refine ⟨base, ⟨0, by decide⟩, ?_⟩
      refine ⟨by cases base <;> simp [cdcTraceStep, wbStep, wbLaunchedPayload, cdcIdle, hrst, stateFlags, toggleFlags],
              by simp [cdcTraceStep, wbStep, listQueueNext, cdcIdle, hrst],
              by simp [cdcTraceStep, wbStep, listQueueNext, wbLaunchedPayload, cdcIdle, hrst],
              by simpa [cdcTraceStep, wbStep] using hout,
              by simp [cdcTraceStep, wbWriteAccepted, wbStep, hrst],
              by simp [cdcTraceStep, wbWriteAccepted, wbStep, wbLaunchedPayload, cdcIdle, hrst],
              by simp [cdcTraceStep, wbStep, listQueueNext, cdcIdle, hrst],
              by simpa [cdcTraceStep, wbWriteAccepted, hrst] using hdelMem,
              by simpa [cdcTraceStep, wbLaunchedPayload, wbWriteAccepted, wbStep, cdcIdle, hrst] using hphase⟩
    · refine ⟨base, ⟨1, by decide⟩, ?_⟩
      refine ⟨by cases base <;> simp [cdcTraceStep, wbStep, wbLaunchedPayload, cdcIdle, hrst, hneq, stateFlags, toggleFlags],
              by simp [cdcTraceStep, wbStep, listQueueNext, cdcIdle, hrst],
              by simp [cdcTraceStep, wbStep, listQueueNext, wbLaunchedPayload, cdcIdle, hrst, hneq],
              by simpa [cdcTraceStep, wbStep] using hout,
              by simp [cdcTraceStep, wbWriteAccepted, wbStep, hrst],
              by simp [cdcTraceStep, wbWriteAccepted, wbStep, wbLaunchedPayload, cdcIdle, hrst, hneq],
              by simp [cdcTraceStep, wbStep, listQueueNext, cdcIdle, hrst],
              by simpa [cdcTraceStep, wbWriteAccepted, hrst] using hdelMem,
              by simp [cdcTraceStep, wbLaunchedPayload, wbWriteAccepted, wbStep, cdcIdle, hrst, hneq, hphase.1]⟩

private theorem busy_phase_wb_step
    (initVal regBuf cdcDat uOut : BitVec 32)
    (wbAck nextBase : Bool)
    (pend comm launchL deliv : List (BitVec 32))
    (nextP : Fin 6)
    (reqT rS1 rS2 seenT aS1 aS2 : Bool)
    (bus : WbBusInput)
    (hbusy : (reqT == aS2) = false)
    (hnextFlags : (reqT, rS1, rS2, seenT, seenT, aS1) = toggleFlags nextBase nextP)
    (hlen : pend.length ≤ 4)
    (hlast : pend.getLast?.getD cdcDat = regBuf)
    (hout : uOut = lastDelivered initVal deliv)
    (hregMem : regBuf ∈ initVal :: comm)
    (hcdcMem : cdcDat ∈ initVal :: comm)
    (hpMem : ∀ w ∈ pend, w ∈ initVal :: comm)
    (hdelMem : ∀ w ∈ deliv, w ∈ initVal :: comm)
    (hphaseNext : if 1 ≤ nextP.val ∧ nextP.val ≤ 3 then launchL = deliv ++ [cdcDat]
                  else launchL = deliv ∧ uOut = cdcDat) :
    let tr : CdcTrace :=
      ⟨⟨regBuf, cdcDat, uOut, pend, reqT, seenT, wbAck, rS1, rS2, aS1, aS2⟩,
       comm, launchL, deliv⟩
    CdcInvariant initVal (cdcTraceStep initVal tr (.wb bus)) := by
  have hb := busy_wb_invariants initVal regBuf cdcDat wbAck pend comm deliv bus
    hlen hlast hregMem hcdcMem hpMem hdelMem
  refine ⟨nextBase, nextP, ?_⟩
  cases hr : bus.rst
  · exact ⟨by simpa [cdcTraceStep, wbStep, wbLaunchedPayload, cdcIdle, hr, hbusy, stateFlags] using hnextFlags,
           by simpa [cdcTraceStep, wbStep, wbWriteAccepted, wbReq, cdcIdle, hr, hbusy] using hb.1,
           by simpa [cdcTraceStep, wbStep, wbLaunchedPayload, wbWriteAccepted, wbReq, cdcIdle, hr, hbusy] using hb.2.1,
           by simpa [cdcTraceStep, wbStep] using hout,
           by simpa [cdcTraceStep, wbWriteAccepted, wbReq, wbStep, cdcIdle, hr, hbusy] using hb.2.2.1,
           by simpa [cdcTraceStep, wbWriteAccepted, wbReq, wbStep, wbLaunchedPayload, cdcIdle, hr, hbusy] using hb.2.2.2.1,
           by simpa [cdcTraceStep, wbWriteAccepted, wbReq, wbStep, cdcIdle, hr, hbusy] using hb.2.2.2.2.1,
           by simpa [cdcTraceStep, wbWriteAccepted, wbReq, hr] using hb.2.2.2.2.2,
           by simpa [cdcTraceStep, wbLaunchedPayload, wbStep, cdcIdle, hr, hbusy] using hphaseNext⟩
  · exact ⟨by simpa [cdcTraceStep, wbStep, wbLaunchedPayload, cdcIdle, hr, hbusy, stateFlags] using hnextFlags,
           by simpa [cdcTraceStep, wbStep, wbWriteAccepted, wbReq, cdcIdle, hr, hbusy] using hb.1,
           by simpa [cdcTraceStep, wbStep, wbLaunchedPayload, wbWriteAccepted, wbReq, cdcIdle, hr, hbusy] using hb.2.1,
           by simpa [cdcTraceStep, wbStep] using hout,
           by simp [cdcTraceStep, wbWriteAccepted, wbReq, wbStep, cdcIdle, hr],
           by simpa [cdcTraceStep, wbWriteAccepted, wbReq, wbStep, wbLaunchedPayload, cdcIdle, hr, hbusy] using hb.2.2.2.1,
           by simpa [cdcTraceStep, wbWriteAccepted, wbReq, wbStep, cdcIdle, hr, hbusy] using hb.2.2.2.2.1,
           by simpa [cdcTraceStep, wbWriteAccepted, wbReq, hr] using hb.2.2.2.2.2,
           by simpa [cdcTraceStep, wbLaunchedPayload, wbStep, cdcIdle, hr, hbusy] using hphaseNext⟩

theorem cdc_step_preserves_invariant (initVal : BitVec 32) (tr : CdcTrace) (ev : CdcEvent)
    (hinv : CdcInvariant initVal tr) :
    CdcInvariant initVal (cdcTraceStep initVal tr ev) := by
  rcases hinv with ⟨base, ⟨p, hp⟩, hflags, hlen, hlast, hout, hregMem, hcdcMem, hpMem, hdelMem, hphase⟩
  have hcases : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
  rcases tr with ⟨⟨regBuf, cdcDat, uOut, pend, reqT, seenT, wbAck, rS1, rS2, aS1, aS2⟩, comm, launchL, deliv⟩
  dsimp [stateFlags] at hflags hlen hlast hout hregMem hcdcMem hpMem hdelMem hphase
  cases ev with
  | wb bus =>
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · cases base
        · simp [toggleFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; simp at hphase
          exact idle_wb_step_preserves initVal regBuf cdcDat uOut wbAck false pend comm launchL deliv bus
            hlen hlast hout hregMem hcdcMem hpMem hdelMem hphase
        · simp [toggleFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; simp at hphase
          exact idle_wb_step_preserves initVal regBuf cdcDat uOut wbAck true pend comm launchL deliv bus
            hlen hlast hout hregMem hcdcMem hpMem hdelMem hphase
      · cases base
        · simp [toggleFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          exact busy_phase_wb_step initVal regBuf cdcDat uOut wbAck false pend comm launchL deliv
            ⟨1, by decide⟩ _ _ _ _ _ _ bus rfl rfl hlen hlast hout hregMem hcdcMem hpMem hdelMem hphase
        · simp [toggleFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          exact busy_phase_wb_step initVal regBuf cdcDat uOut wbAck true pend comm launchL deliv
            ⟨1, by decide⟩ _ _ _ _ _ _ bus rfl rfl hlen hlast hout hregMem hcdcMem hpMem hdelMem hphase
      · cases base
        · simp [toggleFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          exact busy_phase_wb_step initVal regBuf cdcDat uOut wbAck false pend comm launchL deliv
            ⟨2, by decide⟩ _ _ _ _ _ _ bus rfl rfl hlen hlast hout hregMem hcdcMem hpMem hdelMem hphase
        · simp [toggleFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          exact busy_phase_wb_step initVal regBuf cdcDat uOut wbAck true pend comm launchL deliv
            ⟨2, by decide⟩ _ _ _ _ _ _ bus rfl rfl hlen hlast hout hregMem hcdcMem hpMem hdelMem hphase
      · cases base
        · simp [toggleFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          exact busy_phase_wb_step initVal regBuf cdcDat uOut wbAck false pend comm launchL deliv
            ⟨3, by decide⟩ _ _ _ _ _ _ bus rfl rfl hlen hlast hout hregMem hcdcMem hpMem hdelMem hphase
        · simp [toggleFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          exact busy_phase_wb_step initVal regBuf cdcDat uOut wbAck true pend comm launchL deliv
            ⟨3, by decide⟩ _ _ _ _ _ _ bus rfl rfl hlen hlast hout hregMem hcdcMem hpMem hdelMem hphase
      · cases base
        · simp [toggleFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          exact busy_phase_wb_step initVal regBuf cdcDat uOut wbAck false pend comm launchL deliv
            ⟨5, by decide⟩ _ _ _ _ _ _ bus rfl rfl hlen hlast hout hregMem hcdcMem hpMem hdelMem (by simpa using hphase)
        · simp [toggleFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          exact busy_phase_wb_step initVal regBuf cdcDat uOut wbAck true pend comm launchL deliv
            ⟨5, by decide⟩ _ _ _ _ _ _ bus rfl rfl hlen hlast hout hregMem hcdcMem hpMem hdelMem (by simpa using hphase)
      · cases base
        · simp [toggleFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          exact busy_phase_wb_step initVal regBuf cdcDat uOut wbAck true pend comm launchL deliv
            ⟨0, by decide⟩ _ _ _ _ _ _ bus rfl rfl hlen hlast hout hregMem hcdcMem hpMem hdelMem (by simpa using hphase)
        · simp [toggleFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          exact busy_phase_wb_step initVal regBuf cdcDat uOut wbAck false pend comm launchL deliv
            ⟨0, by decide⟩ _ _ _ _ _ _ bus rfl rfl hlen hlast hout hregMem hcdcMem hpMem hdelMem (by simpa using hphase)
  | user =>
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · cases base
        · simp [toggleFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          exact ⟨false, ⟨0, by decide⟩, by simp_all [CdcPhaseInvariant, cdcTraceStep, userStep, stateFlags, toggleFlags]⟩
        · simp [toggleFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          exact ⟨true, ⟨0, by decide⟩, by simp_all [CdcPhaseInvariant, cdcTraceStep, userStep, stateFlags, toggleFlags]⟩
      · cases base
        · simp [toggleFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          exact ⟨false, ⟨2, by decide⟩, by simp_all [CdcPhaseInvariant, cdcTraceStep, userStep, stateFlags, toggleFlags]⟩
        · simp [toggleFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          exact ⟨true, ⟨2, by decide⟩, by simp_all [CdcPhaseInvariant, cdcTraceStep, userStep, stateFlags, toggleFlags]⟩
      · cases base
        · simp [toggleFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          exact ⟨false, ⟨3, by decide⟩, by simp_all [CdcPhaseInvariant, cdcTraceStep, userStep, stateFlags, toggleFlags]⟩
        · simp [toggleFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          exact ⟨true, ⟨3, by decide⟩, by simp_all [CdcPhaseInvariant, cdcTraceStep, userStep, stateFlags, toggleFlags]⟩
      · cases base
        · simp [toggleFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          refine ⟨false, ⟨4, by decide⟩, ?_⟩
          refine ⟨by simp [cdcTraceStep, userStep, stateFlags, toggleFlags],
                  by simpa [cdcTraceStep, userStep] using hlen,
                  by simpa [cdcTraceStep, userStep] using hlast,
                  by simp [cdcTraceStep, userStep, lastDelivered_append_singleton],
                  by simpa [cdcTraceStep, userStep] using hregMem,
                  by simpa [cdcTraceStep, userStep] using hcdcMem,
                  by simpa [cdcTraceStep, userStep] using hpMem,
                  fun w hw0 => by
                    simp [cdcTraceStep] at hw0
                    rcases hw0 with hprev | rfl
                    · exact hdelMem w hprev
                    · exact hcdcMem,
                  by simp [cdcTraceStep, userStep] at hphase ⊢; exact hphase⟩
        · simp [toggleFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          refine ⟨true, ⟨4, by decide⟩, ?_⟩
          refine ⟨by simp [cdcTraceStep, userStep, stateFlags, toggleFlags],
                  by simpa [cdcTraceStep, userStep] using hlen,
                  by simpa [cdcTraceStep, userStep] using hlast,
                  by simp [cdcTraceStep, userStep, lastDelivered_append_singleton],
                  by simpa [cdcTraceStep, userStep] using hregMem,
                  by simpa [cdcTraceStep, userStep] using hcdcMem,
                  by simpa [cdcTraceStep, userStep] using hpMem,
                  fun w hw0 => by
                    simp [cdcTraceStep] at hw0
                    rcases hw0 with hprev | rfl
                    · exact hdelMem w hprev
                    · exact hcdcMem,
                  by simp [cdcTraceStep, userStep] at hphase ⊢; exact hphase⟩
      · cases base
        · simp [toggleFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          exact ⟨false, ⟨4, by decide⟩, by simp_all [CdcPhaseInvariant, cdcTraceStep, userStep, stateFlags, toggleFlags]⟩
        · simp [toggleFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          exact ⟨true, ⟨4, by decide⟩, by simp_all [CdcPhaseInvariant, cdcTraceStep, userStep, stateFlags, toggleFlags]⟩
      · cases base
        · simp [toggleFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          exact ⟨false, ⟨5, by decide⟩, by simp_all [CdcPhaseInvariant, cdcTraceStep, userStep, stateFlags, toggleFlags]⟩
        · simp [toggleFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          exact ⟨true, ⟨5, by decide⟩, by simp_all [CdcPhaseInvariant, cdcTraceStep, userStep, stateFlags, toggleFlags]⟩

theorem cdc_foldl_preserves_invariant (initVal : BitVec 32) (events : List CdcEvent)
    (tr : CdcTrace) (hinv : CdcInvariant initVal tr) :
    CdcInvariant initVal (events.foldl (cdcTraceStep initVal) tr) := by
  induction events generalizing tr with
  | nil => exact hinv
  | cons e es ih =>
      exact ih (cdcTraceStep initVal tr e) (cdc_step_preserves_invariant initVal tr e hinv)

theorem cdcRun_invariant (initVal : BitVec 32) (events : List CdcEvent) :
    CdcInvariant initVal (cdcRun initVal events) :=
  cdc_foldl_preserves_invariant initVal events (cdcTraceInit initVal) (cdc_init_invariant initVal)

/-- One 6-edge drain round `(3 user_clk + 3 idle wb_clk)`:
- finishes any in-flight handshake (`p ∈ 1..5 -> p = 0`), and
- pops and launches one queued entry from `pending` (`pend = q0 :: rest -> p = 1, pend = rest`),
  while keeping `p = 0, pend = []` as a fixed point! -/
def round6 : List CdcEvent :=
  [.user, .user, .user, .wb {}, .wb {}, .wb {}]

/-- 29-edge universal quiescent drain schedule: 4 `round6` rounds pop up to all 4 `pending` queue
entries, followed by `3 user_clk + 2 idle wb_clk` to finish the last launched word back to
`p = 0, pending = []`. -/
def quiescentDrain : List CdcEvent :=
  round6 ++ round6 ++ round6 ++ round6 ++ [.user, .user, .user, .wb {}, .wb {}]

private structure DrainState (regBuf : BitVec 32) (tr : CdcTrace) : Prop where
  hasBase : ∃ base : Bool,
    (stateFlags tr.state = toggleFlags base ⟨0, by decide⟩ ∧
      tr.state.pending = [] ∧
      tr.state.userDataOut = regBuf ∧
      tr.state.cdcData = regBuf) ∨
    (stateFlags tr.state = toggleFlags base ⟨1, by decide⟩ ∧
      tr.state.pending.getLast?.getD tr.state.cdcData = regBuf)
  regEq : tr.state.regBuffer = regBuf

private theorem round6_pop (initVal regBuf : BitVec 32) (tr : CdcTrace) (k : Nat)
    (hinv : CdcInvariant initVal tr)
    (hreg : tr.state.regBuffer = regBuf)
    (hk : tr.state.pending.length ≤ k + 1) :
    let next := round6.foldl (cdcTraceStep initVal) tr
    next.state.regBuffer = regBuf ∧
    next.state.pending.length ≤ k ∧
    ((next.state.pending = [] ∧ cdcIdle next.state = true ∧
      next.state.userDataOut = regBuf ∧ next.state.cdcData = regBuf) ∨
     (∃ base : Bool, stateFlags next.state = toggleFlags base ⟨1, by decide⟩ ∧
      next.state.pending.getLast?.getD next.state.cdcData = regBuf)) := by
  rcases hinv with ⟨base, ⟨p, hp⟩, hflags, hlen, hlast, _, _, _, _, _, hphase⟩
  have hcases : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
  rcases tr with ⟨⟨rB, cdcDat, uOut, pend, reqT, seenT, wbAck, rS1, rS2, aS1, aS2⟩, comm, launchL, deliv⟩
  dsimp [stateFlags] at hflags hlen hlast hreg hk hphase ⊢
  subst hreg
  cases pend with
  | nil =>
      simp at hlast
      subst hlast
      refine ⟨?_, ?_, Or.inl ?_⟩
      · rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
          cases base <;> simp [toggleFlags] at hflags <;>
          rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
          simp [round6, cdcTraceStep, wbStep, userStep, wbLaunchedPayload, wbWriteAccepted, wbReq, listQueueNext, cdcIdle]
      · rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
          cases base <;> simp [toggleFlags] at hflags <;>
          rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
          simp [round6, cdcTraceStep, wbStep, userStep, wbLaunchedPayload, wbWriteAccepted, wbReq, listQueueNext, cdcIdle]
      · rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
          cases base <;> simp [toggleFlags] at hflags <;>
          rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
          simp_all [round6, cdcTraceStep, wbStep, userStep, wbLaunchedPayload, wbWriteAccepted, wbReq, listQueueNext, cdcIdle]
  | cons q0 rest =>
      have hrlen : rest.length ≤ k := by simp at hk; omega
      have hrlast : rest.getLast?.getD q0 = rB := by simpa [getLastD_cons] using hlast
      refine ⟨?_, ?_, Or.inr ?_⟩
      · rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
          cases base <;> simp [toggleFlags] at hflags <;>
          rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
          simp [round6, cdcTraceStep, wbStep, userStep, wbLaunchedPayload, wbWriteAccepted, wbReq, listQueueNext, cdcIdle]
      · rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
          cases base <;> simp [toggleFlags] at hflags <;>
          rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
          simpa [round6, cdcTraceStep, wbStep, userStep, wbLaunchedPayload, wbWriteAccepted, wbReq, listQueueNext, cdcIdle] using hrlen
      · rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
          cases base <;> simp [toggleFlags] at hflags <;>
          rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · exact ⟨false, by simp [round6, cdcTraceStep, wbStep, userStep, wbLaunchedPayload, wbWriteAccepted, wbReq, listQueueNext, cdcIdle, toggleFlags], by simpa [round6, cdcTraceStep, wbStep, userStep, wbLaunchedPayload, wbWriteAccepted, wbReq, listQueueNext, cdcIdle] using hrlast⟩
        · exact ⟨true, by simp [round6, cdcTraceStep, wbStep, userStep, wbLaunchedPayload, wbWriteAccepted, wbReq, listQueueNext, cdcIdle, toggleFlags], by simpa [round6, cdcTraceStep, wbStep, userStep, wbLaunchedPayload, wbWriteAccepted, wbReq, listQueueNext, cdcIdle] using hrlast⟩
        · exact ⟨true, by simp [round6, cdcTraceStep, wbStep, userStep, wbLaunchedPayload, wbWriteAccepted, wbReq, listQueueNext, cdcIdle, toggleFlags], by simpa [round6, cdcTraceStep, wbStep, userStep, wbLaunchedPayload, wbWriteAccepted, wbReq, listQueueNext, cdcIdle] using hrlast⟩
        · exact ⟨false, by simp [round6, cdcTraceStep, wbStep, userStep, wbLaunchedPayload, wbWriteAccepted, wbReq, listQueueNext, cdcIdle, toggleFlags], by simpa [round6, cdcTraceStep, wbStep, userStep, wbLaunchedPayload, wbWriteAccepted, wbReq, listQueueNext, cdcIdle] using hrlast⟩
        · exact ⟨true, by simp [round6, cdcTraceStep, wbStep, userStep, wbLaunchedPayload, wbWriteAccepted, wbReq, listQueueNext, cdcIdle, toggleFlags], by simpa [round6, cdcTraceStep, wbStep, userStep, wbLaunchedPayload, wbWriteAccepted, wbReq, listQueueNext, cdcIdle] using hrlast⟩
        · exact ⟨false, by simp [round6, cdcTraceStep, wbStep, userStep, wbLaunchedPayload, wbWriteAccepted, wbReq, listQueueNext, cdcIdle, toggleFlags], by simpa [round6, cdcTraceStep, wbStep, userStep, wbLaunchedPayload, wbWriteAccepted, wbReq, listQueueNext, cdcIdle] using hrlast⟩
        · exact ⟨true, by simp [round6, cdcTraceStep, wbStep, userStep, wbLaunchedPayload, wbWriteAccepted, wbReq, listQueueNext, cdcIdle, toggleFlags], by simpa [round6, cdcTraceStep, wbStep, userStep, wbLaunchedPayload, wbWriteAccepted, wbReq, listQueueNext, cdcIdle] using hrlast⟩
        · exact ⟨false, by simp [round6, cdcTraceStep, wbStep, userStep, wbLaunchedPayload, wbWriteAccepted, wbReq, listQueueNext, cdcIdle, toggleFlags], by simpa [round6, cdcTraceStep, wbStep, userStep, wbLaunchedPayload, wbWriteAccepted, wbReq, listQueueNext, cdcIdle] using hrlast⟩
        · exact ⟨true, by simp [round6, cdcTraceStep, wbStep, userStep, wbLaunchedPayload, wbWriteAccepted, wbReq, listQueueNext, cdcIdle, toggleFlags], by simpa [round6, cdcTraceStep, wbStep, userStep, wbLaunchedPayload, wbWriteAccepted, wbReq, listQueueNext, cdcIdle] using hrlast⟩
        · exact ⟨false, by simp [round6, cdcTraceStep, wbStep, userStep, wbLaunchedPayload, wbWriteAccepted, wbReq, listQueueNext, cdcIdle, toggleFlags], by simpa [round6, cdcTraceStep, wbStep, userStep, wbLaunchedPayload, wbWriteAccepted, wbReq, listQueueNext, cdcIdle] using hrlast⟩
        · exact ⟨true, by simp [round6, cdcTraceStep, wbStep, userStep, wbLaunchedPayload, wbWriteAccepted, wbReq, listQueueNext, cdcIdle, toggleFlags], by simpa [round6, cdcTraceStep, wbStep, userStep, wbLaunchedPayload, wbWriteAccepted, wbReq, listQueueNext, cdcIdle] using hrlast⟩
        · exact ⟨false, by simp [round6, cdcTraceStep, wbStep, userStep, wbLaunchedPayload, wbWriteAccepted, wbReq, listQueueNext, cdcIdle, toggleFlags], by simpa [round6, cdcTraceStep, wbStep, userStep, wbLaunchedPayload, wbWriteAccepted, wbReq, listQueueNext, cdcIdle] using hrlast⟩

private theorem finish5_empty (initVal regBuf : BitVec 32) (tr : CdcTrace)
    (hinv : CdcInvariant initVal tr)
    (hreg : tr.state.regBuffer = regBuf)
    (hemp : tr.state.pending = []) :
    let done := ([CdcEvent.user, .user, .user, .wb {}, .wb {}]).foldl (cdcTraceStep initVal) tr
    done.state.userDataOut = regBuf ∧
    done.state.cdcData = regBuf ∧
    done.state.pending = [] ∧
    cdcIdle done.state = true := by
  rcases hinv with ⟨base, ⟨p, hp⟩, hflags, _, hlast, _, _, _, _, _, hphase⟩
  have hcases : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
  rcases tr with ⟨⟨rB, cdcDat, uOut, pend, reqT, seenT, wbAck, rS1, rS2, aS1, aS2⟩, comm, launchL, deliv⟩
  dsimp [stateFlags] at hflags hlast hreg hemp hphase ⊢
  subst hreg hemp
  simp at hlast
  subst hlast
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases base <;> simp [toggleFlags] at hflags <;>
    rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
    simp_all [cdcTraceStep, wbStep, userStep, wbLaunchedPayload, wbWriteAccepted, wbReq, listQueueNext, cdcIdle]

theorem drain_from_invariant (initVal : BitVec 32) (tr : CdcTrace)
    (hinv : CdcInvariant initVal tr) :
    let drained := quiescentDrain.foldl (cdcTraceStep initVal) tr
    tr.state.userDataOut ∈ initVal :: tr.committedWords ∧
    drained.state.userDataOut = tr.state.regBuffer ∧
    drained.state.cdcData = tr.state.regBuffer ∧
    drained.state.pending = [] ∧
    cdcIdle drained.state = true := by
  have hmem : tr.state.userDataOut ∈ initVal :: tr.committedWords := by
    rcases hinv with ⟨_, _, _, _, _, hout, _, _, _, hdelMem, _⟩
    rw [hout]
    cases h : tr.deliveredWrites.getLast? with
    | none => simp [lastDelivered, h]
    | some z => simpa [lastDelivered, h] using hdelMem z (getLast?_mem tr.deliveredWrites z h)
  have hlen4 : tr.state.pending.length ≤ 3 + 1 := by
    rcases hinv with ⟨_, _, _, hlen, _⟩; omega
  let t1 := round6.foldl (cdcTraceStep initVal) tr
  have hi1 : CdcInvariant initVal t1 := cdc_foldl_preserves_invariant initVal round6 tr hinv
  have hs1 := round6_pop initVal tr.state.regBuffer tr 3 hinv rfl hlen4
  let t2 := round6.foldl (cdcTraceStep initVal) t1
  have hi2 : CdcInvariant initVal t2 := cdc_foldl_preserves_invariant initVal round6 t1 hi1
  have hs2 := round6_pop initVal tr.state.regBuffer t1 2 hi1 hs1.1 hs1.2.1
  let t3 := round6.foldl (cdcTraceStep initVal) t2
  have hi3 : CdcInvariant initVal t3 := cdc_foldl_preserves_invariant initVal round6 t2 hi2
  have hs3 := round6_pop initVal tr.state.regBuffer t2 1 hi2 hs2.1 hs2.2.1
  let t4 := round6.foldl (cdcTraceStep initVal) t3
  have hi4 : CdcInvariant initVal t4 := cdc_foldl_preserves_invariant initVal round6 t3 hi3
  have hs4 := round6_pop initVal tr.state.regBuffer t3 0 hi3 hs3.1 hs3.2.1
  have hemp4 : t4.state.pending = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hs4.2.1)
  have hfin := finish5_empty initVal tr.state.regBuffer t4 hi4 hs4.1 hemp4
  dsimp only [quiescentDrain]
  simp only [List.foldl_append]
  exact ⟨hmem, hfin⟩

/-- Top-level non-blocking tearing-free 4-deep queued + tail-coalescing Wishbone CDC contract:
Across EVERY asynchronous interleaving `events` (including arbitrary burst writes at 0 Hz `user_clk`,
zero-strobe and partial byte-enable `wb_sel_i` writes, and mid-transfer `wb_rst_i` resets):
1. `user_data_out` is ALWAYS an untorn 32-bit word from `initVal :: tr.committedWords`;
2. `launchedWords` has at most 1 in-flight word beyond `deliveredWrites`, frozen in `cdcData`,
   and `pending.length ≤ 4`;
3. After `quiescentDrain`, `userDataOut = regBuffer` (`= initVal` if the last `wb_clk` action was
   `wb_rst_i`, or the exact latest byte-merged Wishbone `reg_buffer` snapshot), with
   `pending = []` and `cdcIdle = true`. -/
theorem nonblocking_coalescing_cdc_contract (initVal : BitVec 32) (events : List CdcEvent) :
    let tr := cdcRun initVal events
    let drained := cdcRun initVal (events ++ quiescentDrain)
    (tr.launchedWords = tr.deliveredWrites ∨
      tr.launchedWords = tr.deliveredWrites ++ [tr.state.cdcData]) ∧
    tr.state.pending.length ≤ 4 ∧
    tr.state.userDataOut ∈ initVal :: tr.committedWords ∧
    drained.state.userDataOut = tr.state.regBuffer ∧
    drained.state.pending = [] ∧
    cdcIdle drained.state = true := by
  dsimp only
  have hinv := cdcRun_invariant initVal events
  have hdr := drain_from_invariant initVal (cdcRun initVal events) hinv
  rcases hinv with ⟨base, ⟨p, hp⟩, _, hlen, _, _, _, _, _, _, hphase⟩
  have hq :
      (cdcRun initVal events).launchedWords = (cdcRun initVal events).deliveredWrites ∨
      (cdcRun initVal events).launchedWords =
        (cdcRun initVal events).deliveredWrites ++ [(cdcRun initVal events).state.cdcData] := by
    by_cases h13 : 1 ≤ p ∧ p ≤ 3
    · simp [h13] at hphase; exact Or.inr hphase
    · simp [h13] at hphase; exact Or.inl hphase.1
  rw [cdcRun_append]
  exact ⟨hq, hlen, hdr.1, hdr.2.1, hdr.2.2.2.1, hdr.2.2.2.2⟩

def writeRequest (word : BitVec 32) : WbBusInput :=
  { cyc := true, stb := true, we := true, sel := 15#4, datI := word }

/-- Single write from an idle empty mailbox delivers to `user_data_out` in 3 `user_clk` edges. -/
theorem idle_write_flushes_in_three_user_clks (initVal w : BitVec 32) (tr : CdcTrace)
    (hinv : CdcInvariant initVal tr)
    (hidle : cdcIdle tr.state = true) (hempty : tr.state.pending = [])
    (hack : tr.state.wbAck = false) :
    let afterWrite := [CdcEvent.wb (writeRequest w), .user, .user, .user].foldl
      (cdcTraceStep initVal) tr
    afterWrite.state.userDataOut = w ∧
    afterWrite.deliveredWrites = tr.deliveredWrites ++ [w] := by
  rcases hinv with ⟨base, ⟨p, hp⟩, hflags, _, _, _, _, _, _, _, hphase⟩
  have hcases : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
  rcases tr with ⟨⟨regBuf, cdcDat, uOut, pend, reqT, seenT, wbAck, rS1, rS2, aS1, aS2⟩, comm, launchL, deliv⟩
  dsimp [stateFlags] at hflags hidle hempty hack hphase ⊢
  subst hempty hack
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases base <;> simp [toggleFlags] at hflags <;>
    rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
    simp_all [cdcIdle, cdcTraceStep, wbStep, userStep, writeRequest,
      wbReq, wbWriteAccepted, wbLaunchedPayload, listQueueNext]

/-- Three-write control-pulse sequence preservation (e.g. `casperfpga` `snap.arm()` `0 -> 1 -> 0`!):
even if three full-word Wishbone writes `[w1, w2, w3]` execute back-to-back with ZERO `user_clk`
edges during the entire burst, `w1` is frozen in `cdcData` while `[w2, w3]` are losslessly queued
in `pending`, and `quiescentDrain` delivers ALL THREE `[w1, w2, w3]` to `user_data_out` in exact
FIFO order! -/
theorem three_write_arm_pulse_delivered_in_order (initVal w1 w2 w3 : BitVec 32) (tr : CdcTrace)
    (hinv : CdcInvariant initVal tr)
    (hidle : cdcIdle tr.state = true) (hempty : tr.state.pending = [])
    (hack : tr.state.wbAck = false) :
    let burst := [CdcEvent.wb (writeRequest w1), .wb {},
                  .wb (writeRequest w2), .wb {},
                  .wb (writeRequest w3)] ++ quiescentDrain
    let done := burst.foldl (cdcTraceStep initVal) tr
    done.deliveredWrites = tr.deliveredWrites ++ [w1, w2, w3] ∧
    done.state.userDataOut = w3 := by
  rcases hinv with ⟨base, ⟨p, hp⟩, hflags, _, _, _, _, _, _, _, hphase⟩
  have hcases : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
  rcases tr with ⟨⟨regBuf, cdcDat, uOut, pend, reqT, seenT, wbAck, rS1, rS2, aS1, aS2⟩, comm, launchL, deliv⟩
  dsimp [stateFlags] at hflags hidle hempty hack hphase ⊢
  subst hempty hack
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases base <;> simp [toggleFlags] at hflags <;>
    rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
    simp_all [cdcIdle, quiescentDrain, round6, cdcTraceStep, wbStep, userStep, writeRequest,
      wbReq, wbWriteAccepted, wbLaunchedPayload, listQueueNext, pushOrCoalesce4]

/-- Five-write lossless burst theorem (`1` in `cdcData` + `4` in `q0..q3`):
up to FIVE back-to-back Wishbone writes `[w1, w2, w3, w4, w5]` with ZERO `user_clk` edges during
the burst are 100% losslessly queued and delivered to `user_data_out` in exact FIFO order! -/
theorem five_write_burst_delivered_in_order (initVal w1 w2 w3 w4 w5 : BitVec 32) (tr : CdcTrace)
    (hinv : CdcInvariant initVal tr)
    (hidle : cdcIdle tr.state = true) (hempty : tr.state.pending = [])
    (hack : tr.state.wbAck = false) :
    let burst := [CdcEvent.wb (writeRequest w1), .wb {},
                  .wb (writeRequest w2), .wb {},
                  .wb (writeRequest w3), .wb {},
                  .wb (writeRequest w4), .wb {},
                  .wb (writeRequest w5)] ++ quiescentDrain
    let done := burst.foldl (cdcTraceStep initVal) tr
    done.deliveredWrites = tr.deliveredWrites ++ [w1, w2, w3, w4, w5] ∧
    done.state.userDataOut = w5 := by
  rcases hinv with ⟨base, ⟨p, hp⟩, hflags, _, _, _, _, _, _, _, hphase⟩
  have hcases : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
  rcases tr with ⟨⟨regBuf, cdcDat, uOut, pend, reqT, seenT, wbAck, rS1, rS2, aS1, aS2⟩, comm, launchL, deliv⟩
  dsimp [stateFlags] at hflags hidle hempty hack hphase ⊢
  subst hempty hack
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases base <;> simp [toggleFlags] at hflags <;>
    rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
    simp_all [cdcIdle, quiescentDrain, round6, cdcTraceStep, wbStep, userStep, writeRequest,
      wbReq, wbWriteAccepted, wbLaunchedPayload, listQueueNext, pushOrCoalesce4]

end WishboneCdc

end Casper.SoftwareRegister
