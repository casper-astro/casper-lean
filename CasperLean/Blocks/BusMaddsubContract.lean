import CasperLean.Blocks.BusMaddsubSemantics
import CasperLean.Blocks.BusMaddsubRouting

/-! State, useful-operation, shape and event-identity consequences. All delivery
premises concern resolved formats, input widths/presence, and enabling edges.
None assumes the desired output, primitive correctness, or a refinement. -/
namespace Casper.BusMaddsub

structure State where
  ab : List (Option (Casper.BusMultFamily.Packet (Word × Word)))
  mult : List (Option (Casper.BusMultFamily.Packet (List (Except EvalError Int))))
  cAlign : List (Option (Casper.BusMultFamily.Packet Word))
  cRep : List (Option (Casper.BusMultFamily.Packet Word))
  en : List (Option Bool)
  add : List (Option Packet)
  valid : List (Option Bool)
  abHold : Option (Casper.BusMultFamily.Packet (Word × Word))
  cHold : Option (Casper.BusMultFamily.Packet Word)

/-- Actual register state: enabled operand holds and free-running arithmetic,
C-alignment/replication, product-token, and result-token pipelines. -/
def stateAt (r : Resolved) (input : Inputs) (t : Nat) : State :=
  let enInput := fun k => some (input.enable k)
  let cAligned := Casper.BusMultFamily.registers (cFrames input) r.parameters.cAlignmentDelay
  { ab := Casper.BusMultFamily.bankState
      (Casper.BusMultFamily.mapStream (Casper.BusMultFamily.Packet.map (replicateAB r))
        (heldABFrames r input)) r.abDelay t,
    mult := Casper.BusMultFamily.bankState
      (Casper.BusMultFamily.mapStream (Casper.BusMultFamily.Packet.map (multiplyFrame r))
        (replicatedAB r input)) r.multDelay t,
    cAlign := Casper.BusMultFamily.bankState (cFrames input) r.parameters.cAlignmentDelay t,
    cRep := Casper.BusMultFamily.bankState
      (Casper.BusMultFamily.mapStream (Casper.BusMultFamily.Packet.map (replicateC r))
        cAligned) r.parameters.cReplicationDelay t,
    en := if r.asyncAdd then Casper.BusMultFamily.bankState enInput r.enDelay t else [],
    add := Casper.BusMultFamily.bankState (addInput r input) r.addDelay t,
    valid := if r.asyncAdd then Casper.BusMultFamily.bankState enInput r.validDelay t else [],
    abHold := if r.asyncAdd then enabledRegisters input.enable (abFrames input) t 1 else none,
    cHold := if r.asyncAdd then enabledRegisters (gate r input) (rawCPath r input) t 1 else none }

theorem state_shape (r : Resolved) (input : Inputs) (t : Nat) :
    (stateAt r input t).ab.length = r.abDelay ∧
    (stateAt r input t).mult.length = r.multDelay ∧
    (stateAt r input t).cAlign.length = r.parameters.cAlignmentDelay ∧
    (stateAt r input t).cRep.length = r.parameters.cReplicationDelay ∧
    (stateAt r input t).add.length = r.addDelay ∧
    (stateAt r input t).en.length = (if r.asyncAdd then r.enDelay else 0) ∧
    (stateAt r input t).valid.length = (if r.asyncAdd then r.validDelay else 0) := by
  cases h : r.asyncAdd <;> simp [stateAt, Casper.BusMultFamily.bankState_shape, h]

theorem clocked_state_initial (input : Stream α) (depth : Nat) :
    Casper.BusMultFamily.bankState input depth 0 = List.replicate depth none := by
  have constant (xs : List Nat) : xs.map (fun _ => (none : Option α)) =
      List.replicate xs.length none := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [List.replicate_succ, ih]
  simpa [Casper.BusMultFamily.bankState, Casper.BusMultFamily.registers]
    using constant (List.range depth)

theorem state_initial (r : Resolved) (input : Inputs) :
    (stateAt r input 0).ab = List.replicate r.abDelay none ∧
    (stateAt r input 0).mult = List.replicate r.multDelay none ∧
    (stateAt r input 0).cAlign = List.replicate r.parameters.cAlignmentDelay none ∧
    (stateAt r input 0).cRep = List.replicate r.parameters.cReplicationDelay none ∧
    (stateAt r input 0).add = List.replicate r.addDelay none ∧
    (stateAt r input 0).en = (if r.asyncAdd then List.replicate r.enDelay none else []) ∧
    (stateAt r input 0).valid = (if r.asyncAdd then List.replicate r.validDelay none else []) ∧
    (stateAt r input 0).abHold = none ∧ (stateAt r input 0).cHold = none := by
  cases h : r.asyncAdd <;> simp [stateAt, clocked_state_initial, enabledRegisters, h]

theorem state_stage_contract (r : Resolved) (input : Inputs) (t stage : Nat)
    (inside : stage < r.addDelay) :
    (stateAt r input t).add[stage]? =
      some (if stage + 1 ≤ t then sampleSpec r input (t - (stage + 1)) else none) := by
  change ((List.range r.addDelay).map fun s =>
    Casper.BusMultFamily.registers (addInput r input) (s + 1) t)[stage]? = _
  have index : (List.range r.addDelay)[stage]? = some stage := by simp [inside]
  rw [List.getElem?_map, index]
  simp only [Option.map_some, Casper.BusMultFamily.registers_clock, sample_contract]

theorem zero_depth_ignores_enable (r : Resolved) (input : Inputs) (t : Nat)
    (zero : r.addDelay = 0) : executeData r input t = sampleSpec r input t := by
  rw [executeData_contract]
  simp [dataSpec, sampleTime, zero]

/-- Outputs come from an earlier arithmetic sample when the adder has state.
An invalid bubble may repeat held data, so no admission is inferred here. -/
theorem no_spontaneous_sample (r : Resolved) (input : Inputs) (t : Nat) (p : Packet)
    (h : executeData r input t = some p) (positive : 0 < r.addDelay) : p.sampledAt < t := by
  have hi := (output_identity r input t p h).1
  unfold sampleTime at hi
  split at hi
  · simp only [Option.some.injEq] at hi
    omega
  · cases hi

theorem different_sample_clocks_distinguish_observations (r : Resolved) (input : Inputs)
    (s t : Nat) (p q : Packet) (hp : executeData r input s = some p)
    (hq : executeData r input t = some q) (different : p.sampledAt ≠ q.sampledAt) : s ≠ t := by
  intro eq
  subst t
  have eqp : p = q := Option.some.inj (hp.symm.trans hq)
  exact different (congrArg Packet.sampledAt eqp)

theorem output_no_reordering (r : Resolved) (input : Inputs) (t u : Nat)
    (p q : Packet) (ordered : t ≤ u)
    (hp : executeData r input t = some p) (hq : executeData r input u = some q) :
    p.sampledAt ≤ q.sampledAt ∧ p.abOrigin ≤ q.abOrigin ∧ p.cOrigin ≤ q.cOrigin := by
  have hi := output_identity r input t p hp
  have hj := output_identity r input u q hq
  have timeOrder : p.sampledAt ≤ q.sampledAt := by
    have left := hi.1
    have right := hj.1
    unfold sampleTime at left right
    split at left <;> split at right <;> simp_all <;> omega
  obtain ⟨a, ha, hab⟩ := ab_sample_time_monotone r input p.sampledAt q.sampledAt
    p.abOrigin timeOrder hi.2.1
  obtain ⟨c, hc, hcb⟩ := c_sample_time_monotone r input p.sampledAt q.sampledAt
    p.cOrigin timeOrder hi.2.2
  have ae : a = q.abOrigin := Option.some.inj (ha.symm.trans hj.2.1)
  have ce : c = q.cOrigin := Option.some.inj (hc.symm.trans hj.2.2)
  exact ⟨timeOrder, by omega, by omega⟩

/-- Universal source-resolved CASPER-025 contract. A token and its actual
operands arrive together after the declared fixed latency, regardless of any
later admission bubbles. -/
theorem resolved_admitted_delivery (p : Params) (r : Resolved)
    (success : resolve p = .ok (some r)) (input : Inputs) (k : Nat)
    (async : r.asyncAdd = true) (accepted : input.enable k = true)
    (readyC : r.cDelay ≤ k + r.multiplierDelay) (a b c : Word)
    (hasA : input.a k = some a) (hasB : input.b k = some b)
    (hasC : input.c (k + r.multiplierDelay - r.cDelay) = some c) :
    execute r input (k + r.multiplierDelay + r.addDelay) =
      ⟨some ⟨k, k + r.multiplierDelay - r.cDelay, k + r.multiplierDelay,
        busSpec r a b c⟩, some (some true)⟩ :=
  admitted_clocked_delivery r input k async (successful_enable_product_alignment p r success)
    accepted readyC a b c hasA hasB hasC

/-- CASPER-085 for every successfully generated aligned configuration and all
output samples, including repeated data on invalid bubbles. -/
theorem resolved_aligned_output_origins (p : Params) (r : Resolved)
    (success : resolve p = .ok (some r)) (aligned : p.alignC = true)
    (input : Inputs) (t : Nat) (packet : Packet)
    (present : executeData r input t = some packet) : packet.abOrigin = packet.cOrigin := by
  have identity := output_identity r input t packet present
  have alignedClocks := aligned_operand_clocks r input packet.sampledAt
    (successful_enable_product_alignment p r success) (successful_c_alignment p r success aligned)
  rw [identity.2.1, identity.2.2] at alignedClocks
  exact (Option.some.inj alignedClocks).symm

theorem replica_zero (width copies : Nat) :
    Casper.BusMultFamily.replicaBitsSpec width 0 copies = 0 := by
  induction copies with
  | zero => rfl
  | succ n ih => simp [Casper.BusMultFamily.replicaBitsSpec, ih]

theorem extract_zero (bus : String) (lane copies : Nat) (field : Field) (width : Nat)
    (fits : field.offset + field.width ≤ copies * width) :
    extractSpec bus lane copies field ⟨width, 0⟩ = .ok 0 := by
  simp [extractSpec, Casper.BusMultFamily.fieldSpec, fits, replica_zero,
    Casper.BusMultFamily.optionResult]

def ZeroFits (r : Resolved) (wa wb wc : Nat) : Prop :=
  ∀ lane ∈ r.lanes,
    lane.fieldA.offset + lane.fieldA.width ≤ r.replicationA * wa ∧
    lane.fieldB.offset + lane.fieldB.width ≤ r.replicationB * wb ∧
    lane.fieldC.offset + lane.fieldC.width ≤ r.replicationC * wc ∧
    0 < lane.widthOut

theorem lane_zero (r : Resolved) (lane : Lane) (wa wb wc : Nat)
    (fa : lane.fieldA.offset + lane.fieldA.width ≤ r.replicationA * wa)
    (fb : lane.fieldB.offset + lane.fieldB.width ≤ r.replicationB * wb)
    (fc : lane.fieldC.offset + lane.fieldC.width ≤ r.replicationC * wc)
    (width : 0 < lane.widthOut) :
    laneSpec r lane ⟨wa, 0⟩ ⟨wb, 0⟩ ⟨wc, 0⟩ = .ok 0 := by
  simp only [laneSpec, extract_zero "a" lane.index r.replicationA lane.fieldA wa fa,
    extract_zero "b" lane.index r.replicationB lane.fieldB wb fb,
    extract_zero "c" lane.index r.replicationC lane.fieldC wc fc, except_bind_ok]
  rw [← arithmetic_composition, arithmetic_zero_productive lane r.subtract width]
  rfl

theorem collect_zero (lanes : List Lane) :
    collectWords (lanes.map fun l => (l, Except.ok 0)) =
      .ok (lanes.map fun l => (⟨l.widthOut, 0⟩ : Word)) := by
  induction lanes with
  | nil => rfl
  | cons l ls ih => simp [collectWords, ih]

theorem pack_zero (lanes : List Lane) :
    Casper.BusMultFamily.packWordsSpec (lanes.map fun l => (⟨l.widthOut, 0⟩ : Word)) =
      ⟨(lanes.map Lane.widthOut).sum, 0⟩ := by
  have bits : Casper.BusMultFamily.packedBitsSpec
      (lanes.map fun l => (⟨l.widthOut, 0⟩ : Word)) = 0 := by
    induction lanes with
    | nil => rfl
    | cons l ls ih => simp [Casper.BusMultFamily.packedBitsSpec, ih]
  simp [Casper.BusMultFamily.packWordsSpec, bits, List.map_map, Function.comp_def]

/-- Useful operation for every output quantizer/overflow/sign combination and
every finite lane count. The only format premise is positive output widths;
the other premises size the supplied external input buses. -/
theorem all_formats_zero_productive (r : Resolved) (wa wb wc : Nat)
    (fits : ZeroFits r wa wb wc) :
    busSpec r ⟨wa, 0⟩ ⟨wb, 0⟩ ⟨wc, 0⟩ =
      .ok ⟨(r.lanes.map Lane.widthOut).sum, 0⟩ := by
  have lanes : r.lanes.map (fun l => (l, laneSpec r l ⟨wa, 0⟩ ⟨wb, 0⟩ ⟨wc, 0⟩)) =
      r.lanes.map (fun l => (l, Except.ok 0)) := by
    apply List.map_congr_left
    intro l hl
    rcases fits l hl with ⟨ha, hb, hc, hw⟩
    rw [lane_zero r l wa wb wc ha hb hc hw]
  simp only [busSpec, lanes, collect_zero]
  simp [pack_zero]

def zeroInputs (wa wb wc : Nat) (enable : Nat → Bool) : Inputs :=
  ⟨fun _ => some ⟨wa, 0⟩, fun _ => some ⟨wb, 0⟩, fun _ => some ⟨wc, 0⟩, enable⟩

theorem productive_sample (r : Resolved) (wa wb wc : Nat) (k : Nat)
    (readyAB : r.multiplierDelay ≤ k) (readyC : r.cDelay ≤ k)
    (readyEn : r.enDelay ≤ k) (fits : ZeroFits r wa wb wc) :
    sampleSpec r (zeroInputs wa wb wc (fun _ => true)) k =
      some ⟨k - r.multiplierDelay, k - r.cDelay, k,
        .ok ⟨(r.lanes.map Lane.widthOut).sum, 0⟩⟩ := by
  have gate : gateSpec r (zeroInputs wa wb wc (fun _ => true)) k = true := by
    simp [gateSpec, readyEn, zeroInputs]
  cases ha : r.asyncAdd <;>
    simp [sampleSpec, abSampleTime, cSampleTime, ha, readyAB, readyC, zeroInputs,
      heldTime, gateSpec, readyEn, all_formats_zero_productive r wa wb wc fits]

theorem productive_clocked_delivery (r : Resolved) (wa wb wc : Nat) (k : Nat)
    (readyAB : r.multiplierDelay ≤ k) (readyC : r.cDelay ≤ k)
    (readyEn : r.enDelay ≤ k) (fits : ZeroFits r wa wb wc) :
    executeData r (zeroInputs wa wb wc (fun _ => true)) (k + r.addDelay) =
      some ⟨k - r.multiplierDelay, k - r.cDelay, k,
        .ok ⟨(r.lanes.map Lane.widthOut).sum, 0⟩⟩ := by
  rw [arithmetic_pipeline_free_running]
  exact productive_sample r wa wb wc k readyAB readyC readyEn fits

/-- Arbitrary bubbles after admission do not delay useful zero-word arithmetic
or its validity token. The supplied bus widths come from the physical fields. -/
theorem productive_admitted_delivery (p : Params) (r : Resolved)
    (success : resolve p = .ok (some r)) (wa wb wc : Nat)
    (enable : Nat → Bool) (k : Nat) (async : r.asyncAdd = true)
    (admitted : enable k = true) (readyC : r.cDelay ≤ k + r.multiplierDelay)
    (fits : ZeroFits r wa wb wc) :
    execute r (zeroInputs wa wb wc enable) (k + r.multiplierDelay + r.addDelay) =
      ⟨some ⟨k, k + r.multiplierDelay - r.cDelay, k + r.multiplierDelay,
        .ok ⟨(r.lanes.map Lane.widthOut).sum, 0⟩⟩, some (some true)⟩ := by
  simpa [zeroInputs, all_formats_zero_productive r wa wb wc fits] using
    admitted_clocked_delivery r (zeroInputs wa wb wc enable) k async
      (successful_enable_product_alignment p r success) admitted readyC
      ⟨wa, 0⟩ ⟨wb, 0⟩ ⟨wc, 0⟩ rfl rfl rfl

theorem member_le_sum (xs : List Nat) (x : Nat) (h : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
      simp only [List.mem_cons] at h
      simp only [List.sum_cons]
      rcases h with eq | mem
      · omega
      · have bound := ih mem; omega

def sufficientA (r : Resolved) : Nat :=
  (r.lanes.map fun l => l.fieldA.offset + l.fieldA.width).sum
def sufficientB (r : Resolved) : Nat :=
  (r.lanes.map fun l => l.fieldB.offset + l.fieldB.width).sum
def sufficientC (r : Resolved) : Nat :=
  (r.lanes.map fun l => l.fieldC.offset + l.fieldC.width).sum

/-- Input widths are constructed from the actual circuit. Width and replication
facts are discharged from resolve, rather than assumed as output correctness. -/
theorem successful_zero_fits (p : Params) (r : Resolved)
    (success : resolve p = .ok (some r)) :
    ZeroFits r (sufficientA r) (sufficientB r) (sufficientC r) := by
  have copies := successful_resolve_replications p r success
  have formats := successful_resolve_formats p r success
  intro lane member
  have a : lane.fieldA.offset + lane.fieldA.width ≤ sufficientA r :=
    member_le_sum _ _ (List.mem_map.mpr ⟨lane, member, rfl⟩)
  have b : lane.fieldB.offset + lane.fieldB.width ≤ sufficientB r :=
    member_le_sum _ _ (List.mem_map.mpr ⟨lane, member, rfl⟩)
  have c : lane.fieldC.offset + lane.fieldC.width ≤ sufficientC r :=
    member_le_sum _ _ (List.mem_map.mpr ⟨lane, member, rfl⟩)
  have ma : sufficientA r ≤ r.replicationA * sufficientA r := by
    simpa using Nat.mul_le_mul_right (sufficientA r) (show 1 ≤ r.replicationA by omega)
  have mb : sufficientB r ≤ r.replicationB * sufficientB r := by
    simpa using Nat.mul_le_mul_right (sufficientB r) (show 1 ≤ r.replicationB by omega)
  have mc : sufficientC r ≤ r.replicationC * sufficientC r := by
    simpa using Nat.mul_le_mul_right (sufficientC r) (show 1 ≤ r.replicationC by omega)
  exact ⟨by omega, by omega, by omega, formats lane member⟩

/-- Every successful resolved configuration admits actual useful operation.
The witness supplies sufficiently wide zero words and continuously asserts the
public enable. The theorem does not assume any desired output observation. -/
theorem every_resolved_configuration_productive (p : Params) (r : Resolved)
    (success : resolve p = .ok (some r)) :
    ∃ input : Inputs, ∃ t packet,
      executeData r input t = some packet ∧
      packet.value = .ok ⟨(r.lanes.map Lane.widthOut).sum, 0⟩ := by
  let input := zeroInputs (sufficientA r) (sufficientB r) (sufficientC r) (fun _ => true)
  let k := max (max r.multiplierDelay r.cDelay) r.enDelay
  let packet : Packet := ⟨k - r.multiplierDelay, k - r.cDelay, k,
    .ok ⟨(r.lanes.map Lane.widthOut).sum, 0⟩⟩
  have hm : r.multiplierDelay ≤ k := by simp only [k]; omega
  have hc : r.cDelay ≤ k := by simp only [k]; omega
  have he : r.enDelay ≤ k := by simp only [k]; omega
  have fits := successful_zero_fits p r success
  refine ⟨input, k + r.addDelay, packet, ?_, rfl⟩
  exact productive_clocked_delivery r _ _ _ k hm hc he fits

-- BEGIN STRUCTURAL COMPLETENESS
/-! Universal structure of the complete generated graph. All legality facts
below are derived from successful source resolution. -/

theorem fixed_wire_endpoints (r : Resolved) :
    ∀ wire ∈ fixedWires r, WireConnected (fixedNodes r) wire := by
  simp only [fixedWires, List.forall_mem_append]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · cases ha : r.asyncAdd <;> cases hab : r.parameters.replicateAB <;>
      simp [abInput, ha, hab, WireConnected,
        fixedNodes, holdNodes, NodeKind.inputCount, NodeKind.outputCount]
  · by_cases hal : 0 < r.parameters.cAlignmentDelay <;>
      simp [hal, WireConnected,
        fixedNodes, holdNodes, NodeKind.inputCount, NodeKind.outputCount]
  · cases hc : r.parameters.replicateC <;>
      by_cases hal : 0 < r.parameters.cAlignmentDelay <;>
      simp [cAligned, hc, hal, WireConnected,
        fixedNodes, holdNodes, NodeKind.inputCount, NodeKind.outputCount]
  · cases ha : r.asyncAdd <;> cases hc : r.parameters.replicateC <;>
      by_cases hal : 0 < r.parameters.cAlignmentDelay <;>
      simp [ha, hc, hal, cReplicated, cAligned, WireConnected,
        fixedNodes, holdNodes, NodeKind.inputCount, NodeKind.outputCount]
  · cases ha : r.asyncAdd
    · simp
    · simp only [ite_true, List.forall_mem_append]
      refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · simp [WireConnected,
          fixedNodes, holdNodes, ha, NodeKind.inputCount, NodeKind.outputCount]
      · simp [holdWires, WireConnected,
          fixedNodes, holdNodes, ha, NodeKind.inputCount, NodeKind.outputCount]
      · simp [holdWires, WireConnected,
          fixedNodes, holdNodes, ha, NodeKind.inputCount, NodeKind.outputCount]
      · cases hc : r.parameters.replicateC <;>
          by_cases hal : 0 < r.parameters.cAlignmentDelay <;>
          by_cases hp : 0 < r.enDelay <;>
          simp [holdWires, cReplicated, cAligned, productValid, hc, hal, hp,
            WireConnected, fixedNodes, holdNodes, ha,
            NodeKind.inputCount, NodeKind.outputCount]
      · by_cases hp : 0 < r.enDelay <;>
          simp [hp, WireConnected,
            fixedNodes, holdNodes, ha, NodeKind.inputCount, NodeKind.outputCount]
      · by_cases hv : 0 < r.validDelay <;>
          simp [hv, WireConnected,
            fixedNodes, holdNodes, ha, NodeKind.inputCount, NodeKind.outputCount]
      · by_cases hv : 0 < r.validDelay <;>
          simp [resultValid, hv, WireConnected,
            fixedNodes, holdNodes, ha, NodeKind.inputCount, NodeKind.outputCount]

theorem generated_fixed_node (r : Resolved) (node : Node)
    (member : node ∈ fixedNodes r) : node ∈ (generate r).nodes :=
  List.mem_append_left _ member

theorem generated_lane_node (r : Resolved) (lane : Lane)
    (member : lane ∈ r.lanes) (node : Node) (inLane : node ∈ laneNodes r lane) :
    node ∈ (generate r).nodes :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨lane, member, inLane⟩)

theorem generated_fixed_wire (r : Resolved) (wire : Wire)
    (member : wire ∈ fixedWires r) : wire ∈ (generate r).wires :=
  List.mem_append_left _ member

theorem generated_lane_wire (r : Resolved) (lane : Lane)
    (member : lane ∈ r.lanes) (wire : Wire) (inLane : wire ∈ laneWires r lane) :
    wire ∈ (generate r).wires :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨lane, member, inLane⟩)

theorem generated_interface (r : Resolved) :
    (generate r).inputs = (if r.asyncAdd then ["a", "b", "c", "en"] else ["a", "b", "c"]) ∧
    (generate r).outputs = (if r.asyncAdd then [r.outputName, "dvalid"] else [r.outputName]) :=
  ⟨rfl, rfl⟩

theorem lane_multiply_add_wiring (r : Resolved) (l : Lane) (hl : l ∈ r.lanes) :
    Wire.mk (multName l.index) 1 (addName l.index) 1 ∈ (generate r).wires ∧
    Wire.mk "c_debus" (l.portC + 1) (addName l.index) 2 ∈ (generate r).wires ∧
    Wire.mk (addName l.index) 1 (packName r) (l.index + 1) ∈ (generate r).wires := by
  exact ⟨generated_lane_wire r l hl _ (by simp [laneWires]),
    generated_lane_wire r l hl _ (by simp [laneWires]),
    generated_lane_wire r l hl _ (by simp [laneWires])⟩

theorem lane_input_wiring (r : Resolved) (l : Lane) (hl : l ∈ r.lanes) :
    Wire.mk "a_debus" (l.portA + 1) (multName l.index) 1 ∈ (generate r).wires ∧
    Wire.mk "b_debus" (l.portB + 1) (multName l.index) 2 ∈ (generate r).wires := by
  exact ⟨generated_lane_wire r l hl _ (by simp [laneWires]),
    generated_lane_wire r l hl _ (by simp [laneWires])⟩

theorem generated_lane_wire_endpoints (p : Params) (r : Resolved) (lane : Lane)
    (success : resolve p = .ok (some r)) (member : lane ∈ r.lanes) :
    ∀ wire ∈ laneWires r lane, WireConnected (generate r).nodes wire := by
  let mult : Node := ⟨multName lane.index, .multiply r.multDelay
    (r.parameters.multiplierImplementation == "behavioral HDL")
    (r.parameters.multiplierImplementation == "embedded multiplier core")⟩
  let add : Node := ⟨addName lane.index, .addSub r.addDelay false r.subtract
    lane.widthOut lane.pointOut lane.signedOut lane.quant lane.overflow
    (r.parameters.addImplementation == "behavioral HDL")
    (r.parameters.addImplementation == "DSP48 core")⟩
  have multNode : mult ∈ (generate r).nodes :=
    generated_lane_node r lane member mult (by simp [mult, laneNodes])
  have addNode : add ∈ (generate r).nodes :=
    generated_lane_node r lane member add (by simp [add, laneNodes])
  have bounds := successful_lane_field_bounds p r lane success member
  have index := successful_lane_index_bound p r lane success member
  have aSource : SourcePort (generate r).nodes "a_debus" (lane.portA + 1) :=
    ⟨⟨"a_debus", .expand r.fieldsA⟩,
      generated_fixed_node r _ (by simp [fixedNodes]), rfl, by omega, by
        change lane.portA + 1 ≤ r.fieldsA.length; omega⟩
  have bSource : SourcePort (generate r).nodes "b_debus" (lane.portB + 1) :=
    ⟨⟨"b_debus", .expand r.fieldsB⟩,
      generated_fixed_node r _ (by simp [fixedNodes]), rfl, by omega, by
        change lane.portB + 1 ≤ r.fieldsB.length; omega⟩
  have cSource : SourcePort (generate r).nodes "c_debus" (lane.portC + 1) :=
    ⟨⟨"c_debus", .expand r.fieldsC⟩,
      generated_fixed_node r _ (by simp [fixedNodes]), rfl, by omega, by
        change lane.portC + 1 ≤ r.fieldsC.length; omega⟩
  have multSource : SourcePort (generate r).nodes (multName lane.index) 1 :=
    ⟨mult, multNode, rfl, by omega, by simp [mult, NodeKind.outputCount]⟩
  have addSource : SourcePort (generate r).nodes (addName lane.index) 1 :=
    ⟨add, addNode, rfl, by omega, by simp [add, NodeKind.outputCount]⟩
  have multTarget (port : Nat) (positive : 0 < port) (bounded : port ≤ 2) :
      TargetPort (generate r).nodes (multName lane.index) port :=
    ⟨mult, multNode, rfl, positive, bounded⟩
  have addTarget (port : Nat) (positive : 0 < port) (bounded : port ≤ 2) :
      TargetPort (generate r).nodes (addName lane.index) port :=
    ⟨add, addNode, rfl, positive, bounded⟩
  have packTarget : TargetPort (generate r).nodes (packName r) (lane.index + 1) :=
    ⟨⟨packName r, .pack r.lanes.length⟩,
      generated_fixed_node r _ (by simp [fixedNodes]), rfl, by omega, by
        change lane.index + 1 ≤ r.lanes.length; omega⟩
  intro wire included
  simp only [laneWires, List.mem_cons, List.not_mem_nil, or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl
  · exact ⟨aSource, multTarget 1 (by omega) (by omega)⟩
  · exact ⟨bSource, multTarget 2 (by omega) (by omega)⟩
  · exact ⟨multSource, addTarget 1 (by omega) (by omega)⟩
  · exact ⟨cSource, addTarget 2 (by omega) (by omega)⟩
  · exact ⟨addSource, packTarget⟩

/-- Every generated edge has two real endpoints and valid one-based ports,
including all optional alignment, replication, sample/hold and valid nodes. -/
theorem generated_wire_endpoints (p : Params) (r : Resolved)
    (success : resolve p = .ok (some r)) :
    ∀ wire ∈ (generate r).wires, WireConnected (generate r).nodes wire := by
  intro wire included
  change wire ∈ fixedWires r ++ r.lanes.flatMap (laneWires r) at included
  rcases List.mem_append.mp included with fixed | lanes
  · exact wireConnected_mono (generated_fixed_node r) (fixed_wire_endpoints r wire fixed)
  · obtain ⟨lane, member, inLane⟩ := List.mem_flatMap.mp lanes
    exact generated_lane_wire_endpoints p r lane success member wire inLane

theorem generated_pack_input_driver (p : Params) (r : Resolved)
    (success : resolve p = .ok (some r)) (port : Nat)
    (positive : 0 < port) (bounded : port ≤ r.lanes.length) :
    HasDriver (generate r).wires (packName r) port := by
  obtain ⟨lane, member, index⟩ := successful_lane_at p r (port - 1) success (by omega)
  exact ⟨⟨addName lane.index, 1, packName r, lane.index + 1⟩,
    (lane_multiply_add_wiring r lane member).2.2, rfl, by
      change lane.index + 1 = port; omega⟩

theorem generated_fixed_input_drivers (p : Params) (r : Resolved)
    (success : resolve p = .ok (some r)) :
    ∀ node ∈ fixedNodes r, NodeInputsDriven (generate r).wires node := by
  have pack : NodeInputsDriven (generate r).wires ⟨packName r, .pack r.lanes.length⟩ :=
    generated_pack_input_driver p r success
  simp only [fixedNodes, List.forall_mem_append]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp only [List.forall_mem_cons, pack]
    cases hab : r.parameters.replicateAB <;>
      simp [NodeInputsDriven, NodeKind.inputCount, generate, fixedWires, hab]
  · cases hab : r.parameters.replicateAB <;>
      simp [NodeInputsDriven, NodeKind.inputCount, generate, fixedWires, hab]
  · by_cases hal : 0 < r.parameters.cAlignmentDelay <;>
      simp [NodeInputsDriven, NodeKind.inputCount, generate, fixedWires, hal]
  · cases hc : r.parameters.replicateC <;>
      simp [NodeInputsDriven, NodeKind.inputCount, generate, fixedWires, hc]
  · cases ha : r.asyncAdd
    · simp
    · by_cases hp : 0 < r.enDelay <;> by_cases hv : 0 < r.validDelay <;>
        simp [NodeInputsDriven, NodeKind.inputCount, generate, fixedWires,
          holdNodes, holdWires, ha, hp, hv]

theorem generated_lane_input_drivers (r : Resolved) (lane : Lane)
    (member : lane ∈ r.lanes) :
    ∀ node ∈ laneNodes r lane, NodeInputsDriven (generate r).wires node := by
  have am := (lane_input_wiring r lane member).1
  have bm := (lane_input_wiring r lane member).2
  have ma := (lane_multiply_add_wiring r lane member).1
  have ca := (lane_multiply_add_wiring r lane member).2.1
  have d1 : HasDriver (generate r).wires (multName lane.index) 1 :=
    ⟨_, am, rfl, rfl⟩
  have d2 : HasDriver (generate r).wires (multName lane.index) 2 :=
    ⟨_, bm, rfl, rfl⟩
  have d3 : HasDriver (generate r).wires (addName lane.index) 1 :=
    ⟨_, ma, rfl, rfl⟩
  have d4 : HasDriver (generate r).wires (addName lane.index) 2 :=
    ⟨_, ca, rfl, rfl⟩
  simp [laneNodes, NodeInputsDriven, NodeKind.inputCount, d1, d2, d3, d4]

/-- Every required input of every actual generated node has a concrete edge.
Together with `generated_wire_endpoints`, its driver is an existing output port. -/
theorem generated_input_drivers (p : Params) (r : Resolved)
    (success : resolve p = .ok (some r)) :
    ∀ node ∈ (generate r).nodes, NodeInputsDriven (generate r).wires node := by
  intro node member
  change node ∈ fixedNodes r ++ r.lanes.flatMap (laneNodes r) at member
  rcases List.mem_append.mp member with fixed | lanes
  · exact generated_fixed_input_drivers p r success node fixed
  · obtain ⟨lane, included, inLane⟩ := List.mem_flatMap.mp lanes
    exact generated_lane_input_drivers r lane included node inLane

theorem generated_data_driver (r : Resolved) :
    Node.mk (packName r) (.pack r.lanes.length) ∈ (generate r).nodes ∧
    Node.mk r.outputName (.output 1) ∈ (generate r).nodes ∧
    Wire.mk (packName r) 1 r.outputName 1 ∈ (generate r).wires := by
  exact ⟨generated_fixed_node r _ (by simp [fixedNodes]),
    generated_fixed_node r _ (by simp [fixedNodes]),
    generated_fixed_wire r _ (by simp [fixedWires])⟩

/-- Productive resolution yields lanes and a nonempty public interface and
actual graph. These clauses cannot become vacuous when nodes or wires vanish. -/
theorem generated_structure_nonempty (p : Params) (r : Resolved)
    (success : resolve p = .ok (some r)) :
    0 < r.lanes.length ∧ (generate r).nodes ≠ [] ∧ (generate r).wires ≠ [] ∧
    (generate r).inputs ≠ [] ∧ (generate r).outputs ≠ [] := by
  refine ⟨successful_resolve_nonempty p r success,
    List.ne_nil_of_mem (generated_data_driver r).1,
    List.ne_nil_of_mem (generated_data_driver r).2.2, ?_, ?_⟩
  · cases ha : r.asyncAdd <;> simp [generate, Resolved.inputPorts, ha]
  · cases ha : r.asyncAdd <;> simp [generate, Resolved.outputPorts, ha]

theorem generated_ab_input_paths (r : Resolved) :
    GraphPath (generate r).wires "a" "a_debus" ∧
    GraphPath (generate r).wires "b" "b_debus" := by
  have edge (source target : String) (targetPort : Nat)
      (member : Wire.mk source 1 target targetPort ∈ fixedWires r) :
      GraphPath (generate r).wires source target :=
    .edge (generated_fixed_wire r _ member)
  cases ha : r.asyncAdd with
  | false =>
      cases hab : r.parameters.replicateAB with
      | false =>
          exact ⟨edge "a" "a_debus" 1 (by simp [fixedWires, abInput, ha, hab]),
            edge "b" "b_debus" 1 (by simp [fixedWires, abInput, ha, hab])⟩
      | true =>
          exact ⟨.trans (edge "a" "repa" 1 (by simp [fixedWires, abInput, ha, hab]))
              (edge "repa" "a_debus" 1 (by simp [fixedWires, ha, hab])),
            .trans (edge "b" "repb" 1 (by simp [fixedWires, abInput, ha, hab]))
              (edge "repb" "b_debus" 1 (by simp [fixedWires, ha, hab]))⟩
  | true =>
      have a := edge "a" "a_sample" 3 (by simp [fixedWires, holdWires, ha])
      have b := edge "b" "b_sample" 3 (by simp [fixedWires, holdWires, ha])
      cases hab : r.parameters.replicateAB with
      | false =>
          exact ⟨.trans a (edge "a_sample" "a_debus" 1 (by simp [fixedWires, abInput, ha, hab])),
            .trans b (edge "b_sample" "b_debus" 1 (by simp [fixedWires, abInput, ha, hab]))⟩
      | true =>
          exact ⟨.trans a (.trans
              (edge "a_sample" "repa" 1 (by simp [fixedWires, abInput, ha, hab]))
              (edge "repa" "a_debus" 1 (by simp [fixedWires, ha, hab]))),
            .trans b (.trans
              (edge "b_sample" "repb" 1 (by simp [fixedWires, abInput, ha, hab]))
              (edge "repb" "b_debus" 1 (by simp [fixedWires, ha, hab])))⟩

theorem generated_c_input_path (r : Resolved) :
    GraphPath (generate r).wires "c" "c_debus" := by
  have edge (source target : String) (targetPort : Nat)
      (member : Wire.mk source 1 target targetPort ∈ fixedWires r) :
      GraphPath (generate r).wires source target :=
    .edge (generated_fixed_wire r _ member)
  have cBeforeExpand : cReplicated r = "c" ∨ GraphPath (generate r).wires "c" (cReplicated r) := by
    cases hc : r.parameters.replicateC with
    | false =>
        by_cases hal : 0 < r.parameters.cAlignmentDelay
        · right
          simpa [cReplicated, cAligned, hc, hal] using
            edge "c" "c_align" 1 (by simp [fixedWires, hal])
        · left; simp [cReplicated, cAligned, hc, hal]
    | true =>
        right
        by_cases hal : 0 < r.parameters.cAlignmentDelay
        · have path := GraphPath.trans
            (edge "c" "c_align" 1 (by simp [fixedWires, hal]))
            (edge "c_align" "repc" 1 (by simp [fixedWires, cAligned, hc, hal]))
          simpa [cReplicated, hc] using path
        · simpa [cReplicated, hc] using
            edge "c" "repc" 1 (by simp [fixedWires, cAligned, hc, hal])
  have tail : GraphPath (generate r).wires (cReplicated r) "c_debus" := by
    cases ha : r.asyncAdd with
    | false => exact edge (cReplicated r) "c_debus" 1 (by simp [fixedWires, ha])
    | true =>
        exact .trans (edge (cReplicated r) "c_sample" 3 (by simp [fixedWires, holdWires, ha]))
          (edge "c_sample" "c_debus" 1 (by simp [fixedWires, ha]))
  rcases cBeforeExpand with same | path
  · simpa [same] using tail
  · exact .trans path tail

/-- The public data result is connected to all three real inputs through a
specific generated lane. Zero-lane configurations are excluded by resolve. -/
theorem generated_data_paths (p : Params) (r : Resolved)
    (success : resolve p = .ok (some r)) :
    GraphPath (generate r).wires "a" r.outputName ∧
    GraphPath (generate r).wires "b" r.outputName ∧
    GraphPath (generate r).wires "c" r.outputName := by
  obtain ⟨lane, member⟩ := List.exists_mem_of_length_pos (successful_resolve_nonempty p r success)
  have inputEdges := lane_input_wiring r lane member
  have arithmeticEdges := lane_multiply_add_wiring r lane member
  have tail : GraphPath (generate r).wires (addName lane.index) r.outputName :=
    .trans (.edge arithmeticEdges.2.2) (.edge (generated_data_driver r).2.2)
  exact ⟨.trans (generated_ab_input_paths r).1
      (.trans (.edge inputEdges.1) (.trans (.edge arithmeticEdges.1) tail)),
    .trans (generated_ab_input_paths r).2
      (.trans (.edge inputEdges.2) (.trans (.edge arithmeticEdges.1) tail)),
    .trans (generated_c_input_path r) (.trans (.edge arithmeticEdges.2.1) tail)⟩

/-- The enabled sideband is connected for every latency, including a direct
wire at zero latency. No predecessor delay or disconnected output is assumed. -/
theorem generated_valid_path (r : Resolved) (enabled : r.asyncAdd = true) :
    GraphPath (generate r).wires "en" "dvalid" := by
  by_cases latency : 0 < r.validDelay
  · exact .trans
      (.edge (generated_fixed_wire r _ (by simp [fixedWires, enabled, latency]) :
        Wire.mk "en" 1 "result_valid" 1 ∈ (generate r).wires))
      (.edge (generated_fixed_wire r _ (by simp [fixedWires, resultValid, enabled, latency]) :
        Wire.mk "result_valid" 1 "dvalid" 1 ∈ (generate r).wires))
  · exact .edge (generated_fixed_wire r _
      (by simp [fixedWires, resultValid, enabled, latency]) :
        Wire.mk "en" 1 "dvalid" 1 ∈ (generate r).wires)

/-- Every listed public output has an actual output node, an existing source
port driving it, and a nonempty path through real edges from a public input. -/
theorem generated_public_output_drivers (p : Params) (r : Resolved)
    (success : resolve p = .ok (some r)) :
    ∀ name ∈ (generate r).outputs, PublicOutputDriven (generate r) name := by
  have data : PublicOutputDriven (generate r) r.outputName := by
    have driver := (generated_data_driver r).2.2
    refine ⟨1, ⟨packName r, 1, r.outputName, 1⟩,
      (generated_data_driver r).2.1, driver, rfl, rfl,
      (generated_wire_endpoints p r success _ driver).1, "a", ?_, (generated_data_paths p r success).1⟩
    cases ha : r.asyncAdd <;> simp [generate, Resolved.inputPorts, ha]
  have valid (enabled : r.asyncAdd = true) : PublicOutputDriven (generate r) "dvalid" := by
    have driver : Wire.mk (resultValid r) 1 "dvalid" 1 ∈ (generate r).wires :=
      generated_fixed_wire r _ (by simp [fixedWires, enabled])
    refine ⟨2, ⟨resultValid r, 1, "dvalid", 1⟩,
      generated_fixed_node r _ (by simp [fixedNodes, enabled]), driver, rfl, rfl,
      (generated_wire_endpoints p r success _ driver).1, "en", ?_, generated_valid_path r enabled⟩
    simp [generate, Resolved.inputPorts, enabled]
  intro name member
  change name ∈ r.outputPorts at member
  cases enabled : r.asyncAdd with
  | false =>
      simp only [Resolved.outputPorts, enabled, Bool.false_eq_true, ite_false,
        List.mem_singleton] at member
      rcases member with rfl
      exact data
  | true =>
      simp only [Resolved.outputPorts, enabled, ite_true, List.mem_cons,
        List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact data
      · exact valid enabled

end Casper.BusMaddsub
