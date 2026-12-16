import CasperLean.Blocks.SoftwareRegisterContract
import CasperLean.Blocks.SoftwareRegisterStructure

/-!
# Executing the source-directed software-register plan

This is a bridge inside Lean: the actual lists emitted by `sourcePlan` and
`lanePlan` are interpreted, rather than merely listed beside unrelated proofs.
Unsupported primitives fail with `none`.  Input assertions check field widths;
typed reinterpretation preserves stored bits. Shared concat/Delay/Convert nodes have
their actual represented packing/register semantics.  To observation ends at
the hardware Gateway Out, before its simulation terminator.  From observation
begins at Gateway In, after the external RWV simulation prelude or processor
backend boundary.  No MATLAB, vendor, `Netlist.run` or recursive-eval bridge is
asserted by these results.
-/

namespace Casper.SoftwareRegister

/-- Combinational stored-bit semantics for field paths; unsupported nodes reject. -/
def evalFieldPrimitive : Primitive → Bits → Option Bits
  | .fieldInput _, bits => some bits
  | .fieldOutput _, bits => some bits
  | .assertion f, bits => if bits.length = f.width then some bits else none
  | .reinterpret _ _, bits => some bits
  | .reinterpretRawCode _ _, bits => some bits
  | .slice width lowBit _, bits => some ((bits.drop lowBit).take width)
  | _, _ => none

def evalFieldPath : List Primitive → Bits → Option Bits
  | [], bits => some bits
  | p :: ps, bits => (evalFieldPrimitive p bits).bind (evalFieldPath ps)

theorem eval_to_lane (c : Config) (l : LayoutEntry) (bits : Bits)
    (hd : c.direction = .toProcessor) (hw : bits.length = l.field.width) :
    evalFieldPath (lanePlan c l).hardware bits = some bits := by
  simp [lanePlan, hd, evalFieldPath, evalFieldPrimitive, hw]

theorem eval_from_lane (c : Config) (l : LayoutEntry) (bits : Bits)
    (hd : c.direction = .fromProcessor) :
    evalFieldPath (lanePlan c l).hardware bits =
      some ((bits.drop l.lowBit).take l.field.width) := by
  by_cases hb : l.field.arith = .boolean <;>
    simp [lanePlan, hd, hb, evalFieldPath, evalFieldPrimitive, fromReinterpret]

/-- Check every actual To input/Assert/Reinterpret path, preserving index order. -/
def evalInputLanes (c : Config) : Nat → List Field → Frame → Option Frame
  | _, [], [] => some []
  | i, f :: fs, bits :: rest =>
      (evalFieldPath (lanePlan c ⟨i, f, totalWidth fs⟩).hardware bits).bind
        (fun head => (evalInputLanes c (i + 1) fs rest).map (head :: ·))
  | _, _, _ => none

theorem eval_input_lanes (c : Config) (i : Nat) (fs : List Field) (frame : Frame)
    (hd : c.direction = .toProcessor) (hshape : Shaped fs frame) :
    evalInputLanes c i fs frame = some frame := by
  induction fs generalizing i frame with
  | nil =>
      cases frame with
      | nil => rfl
      | cons bits rest => simp [Shaped] at hshape
  | cons f fs ih =>
      cases frame with
      | nil => simp [Shaped] at hshape
      | cons bits rest =>
          rcases (shaped_cons f fs bits rest).mp hshape with ⟨hw, hr⟩
          simp only [evalInputLanes]
          rw [eval_to_lane c ⟨i, f, totalWidth fs⟩ bits hd hw]
          simp only [Option.bind_some]
          rw [ih (i + 1) rest hr]
          rfl

def evalOutputLanes : List LanePlan → Bits → Option Frame
  | [], _ => some []
  | l :: ls, bits =>
      (evalFieldPath l.hardware bits).bind
        (fun head => (evalOutputLanes ls bits).map (head :: ·))

theorem eval_output_lanes (c : Config) (i : Nat) (fs : List Field) (bits : Bits)
    (hd : c.direction = .fromProcessor) :
    evalOutputLanes ((layoutFrom i fs).map (lanePlan c)) bits =
      some (unpackSpec fs bits) := by
  induction fs generalizing i with
  | nil => rfl
  | cons f fs ih =>
      simp only [layoutFrom, List.map_cons, evalOutputLanes]
      rw [eval_from_lane c ⟨i, f, totalWidth fs⟩ bits hd]
      simp only [Option.bind_some]
      rw [ih (i + 1)]
      rfl

/-- An explicit bundle/word distinction prevents concatenation from being treated as a wire. -/
inductive PathValue where
  | fields (arity : Nat) (initial : Option (Packet Frame)) (samples : Signal Frame)
  | word (initial : Option (Packet Bits)) (samples : Signal Bits)

def evalSharedPrimitive : Primitive → PathValue → Option PathValue
  | .concatenate n, .fields arity initial samples =>
      if n = arity then
        some (.word (mapPacket pack initial) (fun t => mapPacket pack (samples t)))
      else none
  | .delay d, .word initial samples =>
      some (.word initial (delay d initial samples))
  | .convertUnsigned32 d, .word initial samples =>
      let zero := mapPacket pad32 initial
      some (.word zero (delay d zero (fun t => mapPacket pad32 (samples t))))
  | .gatewayOut _, .word initial samples => some (.word initial samples)
  | .gatewayInUnsigned32 _, .word initial samples => some (.word initial samples)
  | _, _ => none

def evalSharedPath : List Primitive → PathValue → Option PathValue
  | [], value => some value
  | p :: ps, value => (evalSharedPrimitive p value).bind (evalSharedPath ps)

/-- Stop after the observed hardware gateway; its simulation terminator is not an output. -/
def throughGatewayOut : List Primitive → List Primitive
  | [] => []
  | .gatewayOut true :: _ => [.gatewayOut true]
  | p :: ps => p :: throughGatewayOut ps

/-- The synchronous gateway theorem starts at Gateway In, after its environment. -/
def fromGatewayIn : List Primitive → List Primitive
  | [] => []
  | .gatewayInUnsigned32 period :: ps => .gatewayInUnsigned32 period :: ps
  | _ :: ps => fromGatewayIn ps

def toPathInput (c : Config) (input : Nat → Option Frame) : PathValue :=
  if 1 < c.fields.length then
    .fields c.fields.length (initialPacket (zeroFrame c.fields)) (tagInput input)
  else
    .word (initialPacket (pack (zeroFrame c.fields)))
      (fun t => mapPacket pack (tagInput input t))

def observePath (path : Option PathValue) (t : Nat) : Option (Packet Bits) :=
  match path with
  | some (.word _ samples) => samples t
  | _ => none

def evalToSharedAt (c : Config) (input : Nat → Option Frame) (t : Nat) :
    Option (Packet Bits) :=
  if c.fields = [] then none else
    observePath
      (evalSharedPath (throughGatewayOut (sourcePlan c).shared) (toPathInput c input)) t

theorem eval_to_shared_refines (c : Config) (input : Nat → Option Frame) (t : Nat)
    (hd : c.direction = .toProcessor) :
    evalToSharedAt c input t = (runToAt c input t).gateway := by
  by_cases he : c.fields = []
  · simp [evalToSharedAt, runToAt, he]
  · by_cases hm : 1 < c.fields.length
    all_goals
      simp [evalToSharedAt, runToAt, he, sourcePlan, sharedPlan, hd, hm,
        throughGatewayOut, toPathInput, evalSharedPath, evalSharedPrimitive,
        observePath, mapPacket_initial, runToPipelineAt]

def checkedInput (c : Config) (input : Nat → Option Frame) : Nat → Option Frame :=
  fun t => (input t).bind (evalInputLanes c 0 c.fields)

theorem checked_input_eq (c : Config) (input : Nat → Option Frame)
    (hd : c.direction = .toProcessor)
    (hshape : ∀ t frame, input t = some frame → Shaped c.fields frame) :
    checkedInput c input = input := by
  funext t
  cases hi : input t with
  | none => simp [checkedInput, hi]
  | some frame =>
      simp only [checkedInput, hi, Option.bind_some]
      exact eval_input_lanes c 0 c.fields frame hd (hshape t frame hi)

def evalToDrawingAt (c : Config) (input : Nat → Option Frame) (t : Nat) :
    Option (Packet Bits) := evalToSharedAt c (checkedInput c input) t

/-- Both the per-field source nodes and shared source nodes execute to the public gateway runtime. -/
theorem eval_to_drawing_refines (c : Config) (input : Nat → Option Frame) (t : Nat)
    (hd : c.direction = .toProcessor)
    (hshape : ∀ s frame, input s = some frame → Shaped c.fields frame) :
    evalToDrawingAt c input t = (runToAt c input t).gateway := by
  rw [evalToDrawingAt, checked_input_eq c input hd hshape]
  exact eval_to_shared_refines c input t hd

theorem eval_from_shared (c : Config) (initial : Option (Packet Bits)) (input : Signal Bits)
    (hd : c.direction = .fromProcessor) :
    evalSharedPath (fromGatewayIn (sourcePlan c).shared) (.word initial input) =
      some (.word initial (delay c.ioDelay initial input)) := by
  by_cases hm : 1 < c.fields.length <;>
    simp [sourcePlan, sharedPlan, hd, hm, fromGatewayIn, evalSharedPath, evalSharedPrimitive]

def decodeOutputPacket (lanes : List LanePlan) (p : Option (Packet Bits)) :
    Option (Packet Frame) :=
  p.bind (fun packet => (evalOutputLanes lanes packet.value).map
    (fun frame => ⟨packet.origin, frame⟩))

theorem decode_output_packet (c : Config) (p : Option (Packet Bits))
    (hd : c.direction = .fromProcessor) :
    decodeOutputPacket (sourcePlan c).lanes p = mapPacket (unpackSpec c.fields) p := by
  cases p with
  | none => rfl
  | some packet =>
      simp only [decodeOutputPacket, sourcePlan, layout, Option.bind_some]
      rw [eval_output_lanes c 0 c.fields packet.value hd]
      rfl

def evalFromDrawingAt (c : Config) (input : Signal Bits) (t : Nat) :
    Option (Packet Frame) :=
  if c.fields = [] then none else
    decodeOutputPacket (sourcePlan c).lanes
      (observePath
        (evalSharedPath (fromGatewayIn (sourcePlan c).shared)
          (.word (initialPacket (zeroBits 32)) input)) t)

/-- The exact source-plan gateway suffix and field Slice/Reinterpret paths refine the runtime. -/
theorem eval_from_drawing_refines (c : Config) (input : Signal Bits) (t : Nat)
    (hd : c.direction = .fromProcessor) :
    evalFromDrawingAt c input t = runFromSignalAt c input t := by
  by_cases he : c.fields = []
  · simp [evalFromDrawingAt, runFromSignalAt, he]
  · simp only [evalFromDrawingAt, runFromSignalAt, he, ite_false]
    rw [eval_from_shared c (initialPacket (zeroBits 32)) input hd]
    simp only [observePath]
    rw [decode_output_packet c _ hd]
    have hu : unpackSpec c.fields = unpack c.fields := by
      funext bits
      exact (unpack_spec c.fields bits).symm
    rw [hu]

theorem unsupported_shared_primitive_rejected (state : PathValue) :
    evalSharedPrimitive (.sumUnsigned32 2) state = none := by cases state <;> rfl

theorem failed_width_assertion_rejected (f : Field) (bits : Bits)
    (h : bits.length ≠ f.width) : evalFieldPrimitive (.assertion f) bits = none := by
  simp [evalFieldPrimitive, h]

/-- Mathematical lane projection; absent list entries are empty bit lists, not extra ports. -/
def fieldAt : Nat → Frame → Bits
  | _, [] => []
  | 0, bits :: _ => bits
  | i + 1, _ :: rest => fieldAt i rest

theorem zero_frame_fieldAt (start : Nat) (fs : List Field) (l : LayoutEntry)
    (hl : l ∈ layoutFrom start fs) :
    fieldAt (l.index - start) (zeroFrame fs) = zeroBits l.field.width := by
  induction fs generalizing start with
  | nil => simp [layoutFrom] at hl
  | cons f fs ih =>
      simp only [layoutFrom, List.mem_cons] at hl
      rcases hl with rfl | hl
      · simp [fieldAt, zeroFrame]
      · have hi := layout_index_range (start + 1) fs l hl
        have hs : l.index - start = (l.index - (start + 1)) + 1 := by omega
        rw [hs]
        change fieldAt (l.index - (start + 1)) (zeroFrame fs) = zeroBits l.field.width
        exact ih (start + 1) hl

structure SimulationObservation where
  declaredPort : Nat
  samples : Signal Bits

/-- Interpret the actual To simulation Delay/Gateway/Outport chain.
No output node means no observation; every other primitive fails explicitly. -/
def evalSimulationPath : List Primitive → Option (Packet Bits) → Signal Bits →
    Option SimulationObservation
  | .delay d :: rest, initial, samples =>
      evalSimulationPath rest initial (delay d initial samples)
  | .gatewayOut false :: rest, initial, samples => evalSimulationPath rest initial samples
  | [.fieldOutput port], _, samples => some ⟨port, samples⟩
  | _, _, _ => none

def evalToSimulationLaneAt (c : Config) (l : LayoutEntry)
    (input : Nat → Option Frame) (t : Nat) : Option (Packet Bits) :=
  if c.fields = [] then none else
    match evalSimulationPath (lanePlan c l).simulation
      (initialPacket (zeroBits l.field.width))
      (fun s => mapPacket (fieldAt l.index) (tagInput input s)) with
    | some observation => observation.samples t
    | none => none

theorem eval_to_simulation_port (c : Config) (l : LayoutEntry)
    (initial : Option (Packet Bits)) (samples : Signal Bits)
    (hd : c.direction = .toProcessor) :
    (evalSimulationPath (lanePlan c l).simulation initial samples).map
      SimulationObservation.declaredPort = if c.simPort then some (l.index + 1) else none := by
  cases hs : c.simPort <;> simp [lanePlan, hd, hs, evalSimulationPath]

/-- Each source-indexed simulation branch equals that field of the runtime frame,
including zero startup, missing samples, disabled output and arbitrary histories. -/
theorem eval_to_simulation_lane_refines (c : Config) (l : LayoutEntry)
    (input : Nat → Option Frame) (t : Nat)
    (hd : c.direction = .toProcessor) (hl : l ∈ layout c) :
    evalToSimulationLaneAt c l input t =
      mapPacket (fieldAt l.index) (runToAt c input t).simulation := by
  have hne : c.fields ≠ [] := by
    intro he
    simp [layout, he] at hl
  cases hs : c.simPort with
  | false =>
      simp [evalToSimulationLaneAt, runToAt, hne, runToPipelineAt,
        lanePlan, hd, hs, evalSimulationPath, mapPacket]
  | true =>
      have hz : mapPacket (fieldAt l.index) (initialPacket (zeroFrame c.fields)) =
          initialPacket (zeroBits l.field.width) := by
        rw [mapPacket_initial]
        congr 1
        simpa only [Nat.sub_zero] using zero_frame_fieldAt 0 c.fields l hl
      have hh := delay_map (mapPacket (fieldAt l.index)) (c.ioDelay + 1)
        (initialPacket (zeroFrame c.fields)) (tagInput input) t
      rw [hz] at hh
      simpa [evalToSimulationLaneAt, runToAt, hne, runToPipelineAt,
        lanePlan, hd, hs, evalSimulationPath] using hh

/-- Both gateway and every source-indexed optional simulation output execute
from the represented source plan to the public runtime observations. -/
theorem eval_to_complete_drawing (c : Config) (input : Nat → Option Frame) (t : Nat)
    (hd : c.direction = .toProcessor)
    (hshape : ∀ s frame, input s = some frame → Shaped c.fields frame) :
    evalToDrawingAt c input t = (runToAt c input t).gateway ∧
    ∀ l ∈ layout c, evalToSimulationLaneAt c l input t =
      mapPacket (fieldAt l.index) (runToAt c input t).simulation := by
  constructor
  · exact eval_to_drawing_refines c input t hd hshape
  · intro l hl
    exact eval_to_simulation_lane_refines c l input t hd hl

/-- The From simulation arithmetic domain starts after external RWV conversion. -/
def fromStoredInteger : List Primitive → List Primitive
  | [] => []
  | .storedUnsignedInteger width saturates :: rest => .storedUnsignedInteger width saturates :: rest
  | _ :: rest => fromStoredInteger rest

/-- Exact unsigned stored-integer reinterpretation and power-of-two gain.
No rounding rule is selected: the input is already stored field bits. -/
def evalStoredGain : List Primitive → Bits → Option Nat
  | [.storedUnsignedInteger width false, .shiftGain shift], bits =>
      if bits.length = width then some (2 ^ shift * unsigned bits) else none
  | _, _ => none

theorem eval_from_stored_lane (c : Config) (l : LayoutEntry) (bits : Bits)
    (hd : c.direction = .fromProcessor) (hw : bits.length = l.field.width) :
    evalStoredGain (fromStoredInteger (lanePlan c l).simulation) bits =
      some (2 ^ l.lowBit * unsigned bits) := by
  cases hs : c.simPort <;> cases ha : l.field.arith <;>
    simp [lanePlan, hd, hs, ha, simulationConversion, storedConversionSaturates, fromStoredInteger, evalStoredGain, hw]

def storedSimulationSum : List Field → Frame → Nat
  | _ :: fs, bits :: rest =>
      2 ^ totalWidth fs * unsigned bits + storedSimulationSum fs rest
  | _, _ => 0

/-- Add the actual indexed gain outputs; mismatched lane counts fail. -/
def evalStoredLanes : List LanePlan → Frame → Option Nat
  | [], [] => some 0
  | l :: ls, bits :: rest =>
      (evalStoredGain (fromStoredInteger l.simulation) bits).bind
        (fun value => (evalStoredLanes ls rest).map (value + ·))
  | _, _ => none

theorem eval_stored_lanes (c : Config) (i : Nat) (fs : List Field) (frame : Frame)
    (hd : c.direction = .fromProcessor) (hshape : Shaped fs frame) :
    evalStoredLanes ((layoutFrom i fs).map (lanePlan c)) frame =
      some (storedSimulationSum fs frame) := by
  induction fs generalizing i frame with
  | nil =>
      cases frame with
      | nil => rfl
      | cons bits rest => simp [Shaped] at hshape
  | cons f fs ih =>
      cases frame with
      | nil => simp [Shaped] at hshape
      | cons bits rest =>
          rcases (shaped_cons f fs bits rest).mp hshape with ⟨hw, hr⟩
          simp only [layoutFrom, List.map_cons, evalStoredLanes]
          rw [eval_from_stored_lane c ⟨i, f, totalWidth fs⟩ bits hd hw]
          simp only [Option.bind_some]
          rw [ih (i + 1) rest hr]
          rfl

theorem stored_simulation_sum_exact (fs : List Field) (frame : Frame)
    (hshape : Shaped fs frame) :
    storedSimulationSum fs frame = unsigned (pack frame) := by
  induction fs generalizing frame with
  | nil =>
      cases frame with
      | nil => rfl
      | cons bits rest => simp [Shaped] at hshape
  | cons f fs ih =>
      cases frame with
      | nil => simp [Shaped] at hshape
      | cons bits rest =>
          rcases (shaped_cons f fs bits rest).mp hshape with ⟨_, hr⟩
          simp only [storedSimulationSum]
          rw [ih rest hr, packed_field_recurrence, pack_length fs rest hr]
          exact Nat.add_comm _ _

theorem stored_simulation_zero (fs : List Field) :
    storedSimulationSum fs (zeroFrame fs) = 0 := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
      change 2 ^ totalWidth fs * unsigned (zeroBits f.width) +
        storedSimulationSum fs (zeroFrame fs) = 0
      rw [unsigned_zeroBits, Nat.mul_zero, Nat.zero_add, ih]

/-- Exact post-RWV Gain/Add composition; the complete sum fits the 32-bit output. -/
theorem eval_from_stored_simulation_numeric (c : Config) (frame : Frame)
    (hd : c.direction = .fromProcessor) (hshape : Shaped c.fields frame)
    (hcap : totalWidth c.fields ≤ 32) :
    evalStoredLanes (sourcePlan c).lanes frame = some (unsigned (encodeWord frame)) := by
  have hlen : (pack frame).length ≤ 32 := by rw [pack_length c.fields frame hshape]; exact hcap
  change evalStoredLanes ((layoutFrom 0 c.fields).map (lanePlan c)) frame = _
  rw [eval_stored_lanes c 0 c.fields frame hd hshape,
    stored_simulation_sum_exact c.fields frame hshape]
  rw [encodeWord, pad32_exact_unsigned _ hlen]

def evalStoredSimulationAt (c : Config) (input : Nat → Option Frame) (t : Nat) :
    Option (Packet Nat) :=
  if c.simPort then
    (input t).bind (fun frame => (evalStoredLanes (sourcePlan c).lanes frame).map
      (fun value => ⟨some t, value⟩))
  else
    (evalStoredLanes (sourcePlan c).lanes (zeroFrame c.fields)).map
      (fun value => ⟨none, value⟩)

/-- Both enabled stored-bit inputs and disabled zero sources yield exactly the
unsigned 32-bit word consumed by the public From runtime. -/
theorem eval_from_stored_simulation_refines (c : Config) (input : Nat → Option Frame)
    (t : Nat) (hd : c.direction = .fromProcessor)
    (hshape : ∀ s frame, input s = some frame → Shaped c.fields frame)
    (hcap : totalWidth c.fields ≤ 32) :
    evalStoredSimulationAt c input t = mapPacket unsigned (fromSimulationSignal c input t) := by
  cases hs : c.simPort with
  | false =>
      simp only [evalStoredSimulationAt, fromSimulationSignal, hs, Bool.false_eq_true, ite_false]
      change (evalStoredLanes ((layoutFrom 0 c.fields).map (lanePlan c)) (zeroFrame c.fields)).map _ = _
      rw [eval_stored_lanes c 0 c.fields (zeroFrame c.fields) hd (zeroFrame_shaped c.fields),
        stored_simulation_zero]
      simp [mapPacket, initialPacket, unsigned_zeroBits]
  | true =>
      cases hi : input t with
      | none => simp [evalStoredSimulationAt, fromSimulationSignal, hs, hi, tagInput, mapPacket]
      | some frame =>
          simp only [evalStoredSimulationAt, fromSimulationSignal, hs, ite_true, hi, Option.bind_some]
          rw [eval_from_stored_simulation_numeric c frame hd (hshape t frame hi) hcap]
          simp [tagInput, hi, mapPacket]

end Casper.SoftwareRegister
