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
  datI : BitVec 32 := 0
  deriving DecidableEq, Repr

/-- Mailbox and ACK state of `wb_register_ppc2simulink.v` across `wb_clk_i` and `user_clk`. -/
structure CdcState where
  regBuffer : BitVec 32
  wbAck : Bool
  ready : Bool
  readyR : Bool
  readyRR : Bool
  done : Bool
  doneR : Bool
  doneRR : Bool
  userDataOut : BitVec 32
  deriving DecidableEq, Repr

def cdcInit (initVal : BitVec 32) : CdcState :=
  ⟨initVal, false, false, false, false, false, false, false, initVal⟩

def cdcBusy (s : CdcState) : Bool :=
  s.ready || s.doneRR

def wbDatO (s : CdcState) : BitVec 32 :=
  if !s.wbAck then 0 else s.regBuffer

def wbWriteAccepted (s : CdcState) (bus : WbBusInput) : Bool :=
  !bus.rst && bus.stb && bus.cyc && !s.wbAck && bus.we && !cdcBusy s

/-- One rising edge of `wb_clk_i` in `wb_register_ppc2simulink.v`. -/
def wbStep (_initVal : BitVec 32) (s : CdcState) (bus : WbBusInput) : CdcState :=
  if bus.rst then
    { s with
      wbAck := false
      doneR := s.done
      doneRR := s.doneR
      ready := s.ready && !s.doneRR }
  else
    let readyCleared := if s.doneRR then false else s.ready
    let req := bus.stb && bus.cyc && !s.wbAck
    let acceptRead := req && !bus.we
    let acceptWrite := req && bus.we && !cdcBusy s
    { s with
      wbAck := acceptRead || acceptWrite
      doneR := s.done
      doneRR := s.doneR
      ready := if acceptWrite then true else readyCleared
      regBuffer := if acceptWrite then bus.datI else s.regBuffer }

/-- One rising edge of `user_clk` in `wb_register_ppc2simulink.v`. -/
def userStep (s : CdcState) : CdcState :=
  { s with
    readyR := s.ready
    readyRR := s.readyR
    done := s.readyRR
    userDataOut := if s.readyRR && !s.done then s.regBuffer else s.userDataOut }

/-- Asynchronous dual-clock interleaving event: either a `wb_clk_i` edge or a `user_clk` edge. -/
inductive CdcEvent where
  | wb (bus : WbBusInput)
  | user
  deriving DecidableEq, Repr

/-- Replay an arbitrary asynchronous sequence of `wb_clk_i` and `user_clk` edges, recording:
- the hardware register state `state`,
- the exact FIFO list `ackedWrites` of 32-bit payloads ACKed on Wishbone writes, and
- the exact FIFO list `deliveredWrites` of 32-bit payloads latched into `user_data_out_reg`. -/
structure CdcTrace where
  state : CdcState
  ackedWrites : List (BitVec 32)
  deliveredWrites : List (BitVec 32)
  deriving DecidableEq, Repr

def cdcTraceInit (initVal : BitVec 32) : CdcTrace :=
  ⟨cdcInit initVal, [], []⟩

def cdcTraceStep (initVal : BitVec 32) (tr : CdcTrace) : CdcEvent → CdcTrace
  | .wb bus =>
      let acc := wbWriteAccepted tr.state bus
      ⟨wbStep initVal tr.state bus,
       if acc then tr.ackedWrites ++ [bus.datI] else tr.ackedWrites,
       tr.deliveredWrites⟩
  | .user =>
      let latch := tr.state.readyRR && !tr.state.done
      ⟨userStep tr.state,
       tr.ackedWrites,
       if latch then tr.deliveredWrites ++ [tr.state.regBuffer] else tr.deliveredWrites⟩

def cdcRun (initVal : BitVec 32) (events : List CdcEvent) : CdcTrace :=
  events.foldl (cdcTraceStep initVal) (cdcTraceInit initVal)

def nonResetEvent : CdcEvent → Prop
  | .wb bus => bus.rst = false
  | .user => True

/-- The 12 exact 4-phase handshake states `(ready, readyR, readyRR, done, doneR, doneRR)`. -/
def phaseFlags : Fin 12 → Bool × Bool × Bool × Bool × Bool × Bool
  | ⟨0, _⟩  => (false, false, false, false, false, false)
  | ⟨1, _⟩  => (true,  false, false, false, false, false)
  | ⟨2, _⟩  => (true,  true,  false, false, false, false)
  | ⟨3, _⟩  => (true,  true,  true,  false, false, false)
  | ⟨4, _⟩  => (true,  true,  true,  true,  false, false)
  | ⟨5, _⟩  => (true,  true,  true,  true,  true,  false)
  | ⟨6, _⟩  => (true,  true,  true,  true,  true,  true)
  | ⟨7, _⟩  => (false, true,  true,  true,  true,  true)
  | ⟨8, _⟩  => (false, false, true,  true,  true,  true)
  | ⟨9, _⟩  => (false, false, false, true,  true,  true)
  | ⟨10, _⟩ => (false, false, false, false, true,  true)
  | ⟨11, _⟩ => (false, false, false, false, false, true)

def stateFlags (s : CdcState) : Bool × Bool × Bool × Bool × Bool × Bool :=
  (s.ready, s.readyR, s.readyRR, s.done, s.doneR, s.doneRR)

def lastDelivered (initVal : BitVec 32) (xs : List (BitVec 32)) : BitVec 32 :=
  xs.getLast?.getD initVal

theorem lastDelivered_append_singleton (initVal x : BitVec 32) (xs : List (BitVec 32)) :
    lastDelivered initVal (xs ++ [x]) = x := by
  simp [lastDelivered]

/-- Exact inductive invariant of the 4-phase Wishbone CDC state machine under arbitrary
asynchronous `wb_clk_i` / `user_clk` interleavings. -/
def CdcPhaseInvariant (initVal : BitVec 32) (tr : CdcTrace) (p : Fin 12) : Prop :=
  stateFlags tr.state = phaseFlags p ∧
  tr.state.userDataOut = lastDelivered initVal tr.deliveredWrites ∧
  (if 1 ≤ p.val ∧ p.val ≤ 3 then
     tr.ackedWrites = tr.deliveredWrites ++ [tr.state.regBuffer]
   else
     tr.ackedWrites = tr.deliveredWrites ∧
     tr.state.regBuffer = lastDelivered initVal tr.deliveredWrites)

def CdcInvariant (initVal : BitVec 32) (tr : CdcTrace) : Prop :=
  ∃ p : Fin 12, CdcPhaseInvariant initVal tr p

theorem cdc_init_invariant (initVal : BitVec 32) :
    CdcInvariant initVal (cdcTraceInit initVal) := by
  refine ⟨⟨0, by decide⟩, ?_⟩
  simp [CdcPhaseInvariant, cdcTraceInit, cdcInit, stateFlags, phaseFlags, lastDelivered]

/-- While any CDC handshake phase `1..11` is active (`cdcBusy = true`), `wbStep` never
modifies `regBuffer` and never ACKs a Wishbone write, though Wishbone reads still ACK in 1 cycle. -/
theorem cdc_busy_protects_reg_buffer (initVal : BitVec 32) (s : CdcState) (bus : WbBusInput)
    (hrst : bus.rst = false) (hbusy : cdcBusy s = true) :
    wbWriteAccepted s bus = false ∧
    (wbStep initVal s bus).regBuffer = s.regBuffer ∧
    (bus.we = true → (wbStep initVal s bus).wbAck = false) ∧
    (bus.stb = true → bus.cyc = true → s.wbAck = false → bus.we = false →
      (wbStep initVal s bus).wbAck = true ∧ wbDatO (wbStep initVal s bus) = s.regBuffer) := by
  refine ⟨by simp [wbWriteAccepted, hrst, hbusy], ?_, ?_, ?_⟩
  · simp [wbStep, hrst, hbusy]
  · intro hwe
    simp [wbStep, hrst, hbusy, hwe]
  · intro hstb hcyc hack hwe
    simp [wbStep, wbDatO, hrst, hbusy, hstb, hcyc, hack, hwe]

theorem cdc_step_preserves_invariant (initVal : BitVec 32) (tr : CdcTrace) (ev : CdcEvent)
    (hnr : nonResetEvent ev) (hinv : CdcInvariant initVal tr) :
    CdcInvariant initVal (cdcTraceStep initVal tr ev) := by
  rcases hinv with ⟨⟨p, hp⟩, hflags, hout, hqueues⟩
  have hcases :
      p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨
      p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 := by omega
  cases ev with
  | wb bus =>
      have hrst : bus.rst = false := hnr
      rcases tr with ⟨⟨regBuf, wbAck, ready, readyR, readyRR, done, doneR, doneRR, uOut⟩, acked, deliv⟩
      dsimp [stateFlags] at hflags
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- Phase 0: either accepts a new write (-> Phase 1) or stays in Phase 0
        simp [phaseFlags] at hflags
        rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        dsimp at hout hqueues
        by_cases hreq : (bus.stb && bus.cyc && !wbAck && bus.we) = true
        · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hreq
          rcases hreq with ⟨⟨⟨hstb, hcyc⟩, hack⟩, hwe⟩
          refine ⟨⟨1, by decide⟩, ?_⟩
          simp [CdcPhaseInvariant, cdcTraceStep, wbWriteAccepted, wbStep, cdcBusy,
            hrst, hstb, hcyc, hack, hwe, stateFlags, phaseFlags, hout, hqueues.1]
        · refine ⟨⟨0, by decide⟩, ?_⟩
          cases h1 : bus.stb <;> cases h2 : bus.cyc <;> cases h3 : wbAck <;> cases h4 : bus.we <;>
            simp_all [CdcPhaseInvariant, cdcTraceStep, wbWriteAccepted, wbStep, cdcBusy,
              stateFlags, phaseFlags]
      · simp [phaseFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        refine ⟨⟨1, by decide⟩, ?_⟩
        simp_all [CdcPhaseInvariant, cdcTraceStep, wbWriteAccepted, wbStep, cdcBusy, stateFlags, phaseFlags]
      · simp [phaseFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        refine ⟨⟨2, by decide⟩, ?_⟩
        simp_all [CdcPhaseInvariant, cdcTraceStep, wbWriteAccepted, wbStep, cdcBusy, stateFlags, phaseFlags]
      · simp [phaseFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        refine ⟨⟨3, by decide⟩, ?_⟩
        simp_all [CdcPhaseInvariant, cdcTraceStep, wbWriteAccepted, wbStep, cdcBusy, stateFlags, phaseFlags]
      · simp [phaseFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        refine ⟨⟨5, by decide⟩, ?_⟩
        simp_all [CdcPhaseInvariant, cdcTraceStep, wbWriteAccepted, wbStep, cdcBusy, stateFlags, phaseFlags]
      · simp [phaseFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        refine ⟨⟨6, by decide⟩, ?_⟩
        simp_all [CdcPhaseInvariant, cdcTraceStep, wbWriteAccepted, wbStep, cdcBusy, stateFlags, phaseFlags]
      · simp [phaseFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        refine ⟨⟨7, by decide⟩, ?_⟩
        simp_all [CdcPhaseInvariant, cdcTraceStep, wbWriteAccepted, wbStep, cdcBusy, stateFlags, phaseFlags]
      · simp [phaseFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        refine ⟨⟨7, by decide⟩, ?_⟩
        simp_all [CdcPhaseInvariant, cdcTraceStep, wbWriteAccepted, wbStep, cdcBusy, stateFlags, phaseFlags]
      · simp [phaseFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        refine ⟨⟨8, by decide⟩, ?_⟩
        simp_all [CdcPhaseInvariant, cdcTraceStep, wbWriteAccepted, wbStep, cdcBusy, stateFlags, phaseFlags]
      · simp [phaseFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        refine ⟨⟨9, by decide⟩, ?_⟩
        simp_all [CdcPhaseInvariant, cdcTraceStep, wbWriteAccepted, wbStep, cdcBusy, stateFlags, phaseFlags]
      · simp [phaseFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        refine ⟨⟨11, by decide⟩, ?_⟩
        simp_all [CdcPhaseInvariant, cdcTraceStep, wbWriteAccepted, wbStep, cdcBusy, stateFlags, phaseFlags]
      · simp [phaseFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        refine ⟨⟨0, by decide⟩, ?_⟩
        simp_all [CdcPhaseInvariant, cdcTraceStep, wbWriteAccepted, wbStep, cdcBusy, stateFlags, phaseFlags]
  | user =>
      rcases tr with ⟨⟨regBuf, wbAck, ready, readyR, readyRR, done, doneR, doneRR, uOut⟩, acked, deliv⟩
      dsimp [stateFlags] at hflags
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [phaseFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        refine ⟨⟨0, by decide⟩, ?_⟩
        simp_all [CdcPhaseInvariant, cdcTraceStep, userStep, stateFlags, phaseFlags]
      · simp [phaseFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        refine ⟨⟨2, by decide⟩, ?_⟩
        simp_all [CdcPhaseInvariant, cdcTraceStep, userStep, stateFlags, phaseFlags]
      · simp [phaseFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        refine ⟨⟨3, by decide⟩, ?_⟩
        simp_all [CdcPhaseInvariant, cdcTraceStep, userStep, stateFlags, phaseFlags]
      · simp [phaseFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        refine ⟨⟨4, by decide⟩, ?_⟩
        simp_all [CdcPhaseInvariant, cdcTraceStep, userStep, stateFlags, phaseFlags,
          lastDelivered_append_singleton]
      · simp [phaseFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        refine ⟨⟨4, by decide⟩, ?_⟩
        simp_all [CdcPhaseInvariant, cdcTraceStep, userStep, stateFlags, phaseFlags]
      · simp [phaseFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        refine ⟨⟨5, by decide⟩, ?_⟩
        simp_all [CdcPhaseInvariant, cdcTraceStep, userStep, stateFlags, phaseFlags]
      · simp [phaseFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        refine ⟨⟨6, by decide⟩, ?_⟩
        simp_all [CdcPhaseInvariant, cdcTraceStep, userStep, stateFlags, phaseFlags]
      · simp [phaseFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        refine ⟨⟨8, by decide⟩, ?_⟩
        simp_all [CdcPhaseInvariant, cdcTraceStep, userStep, stateFlags, phaseFlags]
      · simp [phaseFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        refine ⟨⟨9, by decide⟩, ?_⟩
        simp_all [CdcPhaseInvariant, cdcTraceStep, userStep, stateFlags, phaseFlags]
      · simp [phaseFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        refine ⟨⟨10, by decide⟩, ?_⟩
        simp_all [CdcPhaseInvariant, cdcTraceStep, userStep, stateFlags, phaseFlags]
      · simp [phaseFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        refine ⟨⟨10, by decide⟩, ?_⟩
        simp_all [CdcPhaseInvariant, cdcTraceStep, userStep, stateFlags, phaseFlags]
      · simp [phaseFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        refine ⟨⟨11, by decide⟩, ?_⟩
        simp_all [CdcPhaseInvariant, cdcTraceStep, userStep, stateFlags, phaseFlags]

theorem cdcRun_append (initVal : BitVec 32) (xs ys : List CdcEvent) :
    cdcRun initVal (xs ++ ys) = ys.foldl (cdcTraceStep initVal) (cdcRun initVal xs) := by
  simp [cdcRun, List.foldl_append]

theorem cdc_foldl_preserves_invariant (initVal : BitVec 32) (events : List CdcEvent)
    (tr : CdcTrace) (hnr : ∀ e ∈ events, nonResetEvent e) (hinv : CdcInvariant initVal tr) :
    CdcInvariant initVal (events.foldl (cdcTraceStep initVal) tr) := by
  induction events generalizing tr with
  | nil => exact hinv
  | cons e es ih =>
      apply ih (cdcTraceStep initVal tr e)
      · intro x hx
        exact hnr x (List.mem_cons_of_mem e hx)
      · exact cdc_step_preserves_invariant initVal tr e (hnr e (List.mem_cons_self ..)) hinv

theorem cdcRun_invariant (initVal : BitVec 32) (events : List CdcEvent)
    (hnr : ∀ e ∈ events, nonResetEvent e) :
    CdcInvariant initVal (cdcRun initVal events) :=
  cdc_foldl_preserves_invariant initVal events (cdcTraceInit initVal) hnr (cdc_init_invariant initVal)

theorem getLast?_mem : ∀ (xs : List (BitVec 32)) (z : BitVec 32),
    xs.getLast? = some z → z ∈ xs
  | [], _, h => by simp at h
  | [x], z, h => by simp at h; subst z; simp
  | x :: y :: ys, z, h => by
      have hm := getLast?_mem (y :: ys) z (by simpa using h)
      exact List.mem_cons_of_mem x hm

theorem lastDelivered_mem (initVal : BitVec 32) (xs : List (BitVec 32)) :
    lastDelivered initVal xs ∈ initVal :: xs := by
  unfold lastDelivered
  cases h : xs.getLast? with
  | none => simp
  | some z =>
      simp only [Option.getD_some]
      exact List.mem_cons_of_mem initVal (getLast?_mem xs z h)

/-- Invariant at any mailbox boundary, including the bus front end below. -/
theorem mailbox_delivery (initVal : BitVec 32) (tr : CdcTrace) (hinv : CdcInvariant initVal tr) :
    (tr.ackedWrites = tr.deliveredWrites ∨
      tr.ackedWrites = tr.deliveredWrites ++ [tr.state.regBuffer]) ∧
    tr.state.userDataOut ∈ initVal :: tr.ackedWrites ∧
    (tr.state.readyRR = true → ∀ bus : WbBusInput, bus.rst = false →
      (wbStep initVal tr.state bus).regBuffer = tr.state.regBuffer) ∧
    (let flushed := [CdcEvent.user, .user, .user].foldl (cdcTraceStep initVal) tr
     flushed.deliveredWrites = tr.ackedWrites ∧
     flushed.state.userDataOut = lastDelivered initVal tr.ackedWrites) := by
  rcases hinv with ⟨⟨p, hp⟩, hflags, hout, hqueues⟩
  have hcases :
      p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨
      p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 := by omega
  have hq :
      tr.ackedWrites = tr.deliveredWrites ∨
      tr.ackedWrites =
        tr.deliveredWrites ++ [tr.state.regBuffer] := by
    by_cases h13 : 1 ≤ p ∧ p ≤ 3
    · simp [h13] at hqueues; exact Or.inr hqueues
    · simp [h13] at hqueues; exact Or.inl hqueues.1
  have hmem : tr.state.userDataOut ∈
      initVal :: tr.ackedWrites := by
    rw [hout]
    have hm := lastDelivered_mem initVal tr.deliveredWrites
    rcases hq with heq | happ
    · simpa [heq] using hm
    · rw [happ]
      simp at hm ⊢
      rcases hm with heq0 | hdel
      · exact Or.inl heq0
      · exact Or.inr (Or.inl hdel)
  have hprot : tr.state.readyRR = true →
      ∀ bus : WbBusInput, bus.rst = false →
        (wbStep initVal tr.state bus).regBuffer =
          tr.state.regBuffer := by
    intro hrr bus hrst
    have hbusy : cdcBusy tr.state = true := by
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp_all [stateFlags, phaseFlags, cdcBusy]
    exact (cdc_busy_protects_reg_buffer initVal _ bus hrst hbusy).2.1
  refine ⟨hq, hmem, hprot, ?_⟩
  rcases tr with ⟨⟨regBuf, wbAck, ready, readyR, readyRR, done, doneR, doneRR, uOut⟩, acked, deliv⟩
  dsimp only [stateFlags] at hflags hout hqueues ⊢
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [phaseFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp_all [List.foldl, cdcTraceStep, userStep]
  · simp [phaseFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp_all [List.foldl, cdcTraceStep, userStep, lastDelivered_append_singleton]
  · simp [phaseFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp_all [List.foldl, cdcTraceStep, userStep, lastDelivered_append_singleton]
  · simp [phaseFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp_all [List.foldl, cdcTraceStep, userStep, lastDelivered_append_singleton]
  · simp [phaseFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp_all [List.foldl, cdcTraceStep, userStep]
  · simp [phaseFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp_all [List.foldl, cdcTraceStep, userStep]
  · simp [phaseFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp_all [List.foldl, cdcTraceStep, userStep]
  · simp [phaseFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp_all [List.foldl, cdcTraceStep, userStep]
  · simp [phaseFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp_all [List.foldl, cdcTraceStep, userStep]
  · simp [phaseFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp_all [List.foldl, cdcTraceStep, userStep]
  · simp [phaseFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp_all [List.foldl, cdcTraceStep, userStep]
  · simp [phaseFlags] at hflags; rcases hflags with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp_all [List.foldl, cdcTraceStep, userStep]

/-- Lossless & tearing-free asynchronous dual-clock Wishbone CDC theorem:
for EVERY arbitrary interleaving of `wb_clk_i` and `user_clk` edges:
1. `deliveredWrites` is an exact FIFO prefix of `ackedWrites` with at most 1 write in flight
   (zero ACKed writes are ever silently dropped, overwritten, or reordered);
2. `user_data_out` is ALWAYS either `initVal` or a complete, untorn 32-bit word from an ACKed
   Wishbone write (never a bit-torn hybrid);
3. throughout every state where `user_clk` samples `reg_buffer` (`readyRR = true`), `reg_buffer`
   is protected by `cdcBusy = true` against any concurrent `wb_clk_i` modification;
4. 3 `user_clk` edges flush any in-flight ACKed write completely to `user_data_out`. -/
theorem lossless_tearing_free_cdc_contract (initVal : BitVec 32) (events : List CdcEvent)
    (hnr : ∀ e ∈ events, nonResetEvent e) :
    let tr := cdcRun initVal events
    (tr.ackedWrites = tr.deliveredWrites ∨
      tr.ackedWrites = tr.deliveredWrites ++ [tr.state.regBuffer]) ∧
    tr.state.userDataOut ∈ initVal :: tr.ackedWrites ∧
    (tr.state.readyRR = true → ∀ bus : WbBusInput, bus.rst = false →
      (wbStep initVal tr.state bus).regBuffer = tr.state.regBuffer) ∧
    (let flushed := cdcRun initVal (events ++ [.user, .user, .user])
     flushed.deliveredWrites = tr.ackedWrites ∧
     flushed.state.userDataOut = lastDelivered initVal tr.ackedWrites) := by
  dsimp only
  rw [cdcRun_append]
  exact mailbox_delivery _ _ (cdcRun_invariant initVal events hnr)

/-- Bus front end for the one-cycle Jasper slave strobe. A queued request
has not yet been acknowledged. Reset cancels it and schedules INIT_VAL as
an internal mailbox transfer after the previous word drains. -/
structure Slave where
  mail : CdcTrace
  pending : Option (BitVec 32) := none
  restore : Bool := false

def withAck (tr : CdcTrace) (ack : Bool) : CdcTrace :=
  { tr with state := {tr.state with wbAck := ack} }

def writeRequest (word : BitVec 32) : WbBusInput :=
  { cyc := true, stb := true, we := true, datI := word }

/-- In this projection the mailbox log includes internal INIT_VAL transfers.
Only a bus launch or a read drives the external ACK. -/
def slaveWb (init : BitVec 32) (x : Slave) (b : WbBusInput) : Slave :=
  let s := x.mail.state
  let request := b.cyc && b.stb && !s.wbAck
  let read := request && !b.we && x.pending.isNone
  let queued := x.pending.or (if request && b.we then some b.datI else none)
  let launch := !b.rst && !s.wbAck && !cdcBusy s && !x.restore && queued.isSome
  let resetWrite := !b.rst && x.restore && !cdcBusy s
  let data := if resetWrite then init else queued.getD b.datI
  let cmd := if launch || resetWrite then writeRequest data else {}
  let next := cdcTraceStep init (withAck x.mail false) (.wb cmd)
  ⟨withAck next (!b.rst && (read || launch)), if b.rst || launch then none else queued,
   if b.rst then s.regBuffer != init else x.restore && cdcBusy s⟩

def slaveStep (init : BitVec 32) (x : Slave) : CdcEvent → Slave
  | .wb b => slaveWb init x b
  | .user => {x with mail := cdcTraceStep init x.mail .user}

theorem ack_irrelevant (init : BitVec 32) (tr : CdcTrace) (ack : Bool)
    (h : CdcInvariant init tr) : CdcInvariant init (withAck tr ack) := h

theorem slave_invariant (init : BitVec 32) (es : List CdcEvent) (x : Slave)
    (h : CdcInvariant init x.mail) :
    CdcInvariant init (es.foldl (slaveStep init) x).mail := by
  induction es generalizing x with
  | nil => exact h
  | cons e es ih =>
    apply ih
    cases e with
    | user => exact cdc_step_preserves_invariant init _ .user trivial h
    | wb b =>
      unfold slaveStep slaveWb
      dsimp only
      apply ack_irrelevant
      apply cdc_step_preserves_invariant
      · change WbBusInput.rst _ = false
        repeat
          first | rfl | split
      · exact ack_irrelevant _ _ _ h

/-- Includes queued pulses, reads and reset edges. The only internal
writes in this log are restores of the initial value. -/
theorem slave_delivery (init : BitVec 32) (es : List CdcEvent) :
    let x := es.foldl (slaveStep init) ⟨cdcTraceInit init, none, false⟩
    let drained := [CdcEvent.user, .user, .user].foldl (slaveStep init) x
    (x.mail.ackedWrites = x.mail.deliveredWrites ∨
      x.mail.ackedWrites = x.mail.deliveredWrites ++ [x.mail.state.regBuffer]) ∧
    x.mail.state.userDataOut ∈ init :: x.mail.ackedWrites ∧
    drained.mail.deliveredWrites = x.mail.ackedWrites ∧
    drained.mail.state.userDataOut = lastDelivered init x.mail.ackedWrites := by
  have h := mailbox_delivery init _ (slave_invariant init es
    ⟨cdcTraceInit init, none, false⟩ (cdc_init_invariant init))
  exact ⟨h.1, h.2.1, h.2.2.2⟩

def slaveData (init : BitVec 32) (x : Slave) : BitVec 32 :=
  if x.mail.state.wbAck then (if x.restore then init else x.mail.state.regBuffer) else 0

/-- A read returns the last bus word even while its handshake is active.
A reset immediately changes the bus view to INIT_VAL. -/
theorem read_during_cdc (init : BitVec 32) (x : Slave)
    (idle : x.pending = none) (ha : x.mail.state.wbAck = false) :
    let y := slaveWb init x {cyc := true, stb := true}
    y.mail.state.wbAck = true ∧
    slaveData init y = (if x.restore then init else x.mail.state.regBuffer) := by
  cases hr : x.restore <;> cases hc : cdcBusy x.mail.state <;>
    simp [slaveData, slaveWb, withAck, writeRequest, idle, ha, hr, hc, cdcTraceStep,
      wbStep, Option.or, show cdcBusy {x.mail.state with wbAck := false} =
        cdcBusy x.mail.state from rfl]

theorem pulse_retained (init d : BitVec 32) (x : Slave)
    (idle : x.pending = none) (ha : x.mail.state.wbAck = false)
    (hb : cdcBusy x.mail.state = true) :
    (slaveWb init x (writeRequest d)).pending = some d ∧
    (slaveWb init x (writeRequest d)).mail.state.wbAck = false ∧
    (slaveWb init x (writeRequest d)).mail.state.regBuffer = x.mail.state.regBuffer := by
  simp [slaveWb, writeRequest, idle, ha, hb, withAck, cdcTraceStep, wbStep, Option.or]

theorem reset_while_busy (init : BitVec 32) (x : Slave) (b : WbBusInput) (hr : b.rst = true) :
    (slaveWb init x b).pending = none ∧ (slaveWb init x b).mail.state.wbAck = false ∧
    (slaveWb init x b).mail.state.regBuffer = x.mail.state.regBuffer := by
  simp [slaveWb, hr, withAck, cdcTraceStep, wbStep]

/-- Service of a pending write outside reset. An event is true for a user
edge and false for a bus edge. Stop at the first ACK. -/
def waitTick (d : BitVec 32) (s : CdcState) (user : Bool) : CdcState :=
  if user then userStep s else wbStep 0 s (writeRequest d)

theorem queued_service (init d : BitVec 32) (x : Slave) (b : WbBusInput)
    (hp : x.pending = some d) (ha : x.mail.state.wbAck = false)
    (hr : x.restore = false) (hb : b.rst = false) :
    (slaveWb init x b).mail.state = waitTick d x.mail.state false ∧
    (slaveWb init x b).pending = (if cdcBusy x.mail.state then some d else none) := by
  cases hc : cdcBusy x.mail.state <;>
    simp [slaveWb, waitTick, hp, ha, hr, hb, hc, withAck, cdcTraceStep, wbStep,
      writeRequest, Option.or, show cdcBusy {x.mail.state with wbAck := false} =
        cdcBusy x.mail.state from rfl]
  exact (by decide : ∀ a b : Bool, (if a then false else b) = (!a && b)) _ _

def waitRun (d : BitVec 32) : CdcState → List Bool → CdcState
  | s, [] => s
  | s, e :: es => if s.wbAck then s else waitRun d (waitTick d s e) es

/-- 12 ticks remaining at phase 1, one at phase 0. The needed clock
changes after each three synchronizer/consumer edges. -/
def waitFlags (n : Nat) := phaseFlags ⟨(13 - n) % 12, by omega⟩
def needUser (n : Nat) : Bool := decide (10 ≤ n ∨ (4 ≤ n ∧ n ≤ 6))

theorem phase_progress (d : BitVec 32) (s : CdcState) (e : Bool) (n : Nat)
    (hn : 1 ≤ n) (hm : n ≤ 12) (ha : s.wbAck = false)
    (hf : stateFlags s = waitFlags n) :
    let y := waitTick d s e
    if e = needUser n then
      if n = 1 then y.wbAck = true ∧ y.regBuffer = d
      else y.wbAck = false ∧ stateFlags y = waitFlags (n-1)
    else y.wbAck = false ∧ stateFlags y = waitFlags n := by
  rcases s with ⟨buf, ack, r, a, b, z, w, v, u⟩
  change ack = false at ha
  subst ack
  have casesN : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨
      n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 := by omega
  rcases casesN with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [stateFlags, waitFlags, phaseFlags] at hf <;>
    rcases hf with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ <;>
    cases e <;> simp [waitTick, needUser, wbStep, userStep, writeRequest, cdcBusy, stateFlags, waitFlags, phaseFlags]

/-- At most B unrelated edges before each required clock edge. The
unrelated clock may run arbitrarily fast. A stopped clock cannot provide
a finite latency guarantee. -/
inductive Service (bound : Nat) : Nat → List Bool → Prop where
  | nil : Service bound 0 []
  | next {n : Nat} {xs : List Bool} (gap : Nat) (hg : gap ≤ bound)
      (tail : Service bound n xs) :
      Service bound (n+1) (List.replicate gap (!needUser (n+1)) ++ needUser (n+1) :: xs)

theorem service_cost (bound n : Nat) (xs : List Bool) (h : Service bound n xs) :
    xs.length ≤ n * (bound + 1) := by
  induction h with
  | nil => simp
  | next gap hg _ ih => simp [Nat.succ_mul]; omega

theorem bounded_wait_termination (d : BitVec 32) (s : CdcState) (bound n : Nat)
    (xs : List Bool) (h : Service bound n xs) (hn : 1 ≤ n) (hm : n ≤ 12)
    (ha : s.wbAck = false) (hf : stateFlags s = waitFlags n) :
    (waitRun d s xs).wbAck = true ∧ (waitRun d s xs).regBuffer = d ∧
    xs.length ≤ 12 * (bound+1) := by
  have cost := Nat.le_trans (service_cost _ _ _ h) (Nat.mul_le_mul_right (bound+1) hm)
  suffices ok : (waitRun d s xs).wbAck = true ∧ (waitRun d s xs).regBuffer = d from
    ⟨ok.1, ok.2, cost⟩
  clear cost
  induction h generalizing s with
    | nil => omega
    | @next n xs gap hg tail ih =>
      clear hg
      induction gap generalizing s with
      | succ g ig =>
        rw [List.replicate_succ, List.cons_append, waitRun, ite_eq_right (by simp [ha])]
        have p := phase_progress d s (!needUser (n+1)) (n+1) hn hm ha hf
        simp only [Bool.not_eq_self, ite_false] at p
        exact ig _ p.1 p.2
      | zero =>
        simp only [List.replicate_zero, List.nil_append, waitRun, ha, Bool.false_eq_true, ite_false]
        have p := phase_progress d s (needUser (n+1)) (n+1) hn hm ha hf
        simp only [ite_true] at p
        by_cases h0 : n = 0
        · subst n
          cases tail
          exact p
        · rw [ite_eq_right (by omega)] at p
          exact ih _ (by omega) (by omega) p.1 p.2

/-- Every reachable phase has a wait bound. Each service schedule may
insert up to B other-clock ticks before each of the required ticks. -/
theorem pending_ack_bound (init d : BitVec 32) (x : Slave)
    (inv : CdcInvariant init x.mail) (ha : x.mail.state.wbAck = false) :
    ∃ n, 1 ≤ n ∧ n ≤ 12 ∧ ∀ bound xs, Service bound n xs →
      (waitRun d x.mail.state xs).wbAck = true ∧
      (waitRun d x.mail.state xs).regBuffer = d ∧ xs.length ≤ 12 * (bound+1) := by
  obtain ⟨⟨p, hp⟩, hf, _⟩ := inv
  let n := if p = 0 then 1 else 13 - p
  have lo : 1 ≤ n := by unfold n; split <;> omega
  have hi : n ≤ 12 := by unfold n; split <;> omega
  refine ⟨n, lo, hi, fun bound xs h =>
    bounded_wait_termination d _ bound n xs h lo hi ha ?_⟩
  rw [hf, waitFlags]
  congr 1
  apply Fin.ext
  change p = (13 - n) % 12
  unfold n
  split <;> omega

end WishboneCdc

end Casper.SoftwareRegister
