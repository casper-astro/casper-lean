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
         else initialPacket (zeroBits 32))
       else initialPacket (zeroBits 32)) := by
  rw [runFromSimulationAt, from_signal_history c _ t hne]
  have hw : encodeWord = specificationWord := funext encodeWord_spec
  simp [fromSimulationSignal, hw]

theorem from_simulation_disabled (c : Config) (input : Nat → Option Frame) (t : Nat)
    (hs : c.simPort = false) (hne : c.fields ≠ []) :
    runFromSimulationAt c input t =
      initialPacket (unpackSpec c.fields (zeroBits 32)) := by
  rw [from_simulation_history c input t hne]
  simp [hs, mapPacket_initial]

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
        else initialPacket (zeroBits 32)) t)

theorem complete_contract (c : Config) (fields : Nat → Option Frame) (t : Nat) :
    run c fields t = specification c fields t := by
  cases hd : c.direction
  · simp [run, specification, hd, runToAt_refines]
  · have hw : encodeWord = specificationWord := funext encodeWord_spec
    have hi : fromSimulationSignal c fields =
        (fun k => if c.simPort then mapPacket specificationWord (tagInput fields k)
          else initialPacket (zeroBits 32)) := by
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
end Casper.SoftwareRegister
