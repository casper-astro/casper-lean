import CasperLean.Blocks.MirrorSpectrumFullDrawing

/-! Public family contract. All statements concern the source-shaped clock
interpreter runDrawing/compile. The externally reordered buses are independent
inputs; no FFT-bin ordering relation is silently assumed for their producer.
-/
namespace CasperLean.MirrorSpectrumFull

/-! ## Generated graph completeness (Pilot Gate G1 §9.2)
These proofs inspect the generated lists independently of the clock equations.
Deleting a node, an internal wire, or a public driver cannot preserve this API.
-/

theorem generated_node_iff (c : Circuit) (node : GraphNode) :
    node ∈ (compile c).nodes ↔ NodePresent c node := by
  cases node <;>
    simp [compile, generatedNodes, controlNodes, asyncNodes, pathNodes,
      pathStaticNodes, replicaStageNodes, NodePresent, List.mem_flatMap,
      List.mem_map]

private theorem control_wire_present (c : Circuit) (w : GraphWire)
    (hw : w ∈ controlWires) : WirePresent c w := by
  simp only [controlWires, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases ha : c.async <;>
    simp [WirePresent, wire, NodePresent, inputArity, outputArity, ha]

private theorem async_wire_present (c : Circuit) (ha : c.async = true)
    (w : GraphWire) (hw : w ∈ asyncWires) : WirePresent c w := by
  simp only [asyncWires, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;>
    simp [WirePresent, wire, NodePresent, inputArity, outputArity, ha]

private theorem path_static_wire_present (c : Circuit) (k : Stream)
    (w : GraphWire) (hw : w ∈ pathStaticWires k) : WirePresent c w := by
  simp only [pathStaticWires, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [WirePresent, wire, NodePresent, inputArity, outputArity]

private theorem replica_predecessor_present (c : Circuit) (hc : c.Valid)
    (k : Stream) (stage node : Nat) (hs : stage < c.selectLatency) :
    NodePresent c (replicaPredecessor c k stage node) := by
  by_cases hz : stage = 0
  · simp [replicaPredecessor, hz, NodePresent]
  · have hp := fanout_parent_in_range c.count c.selectLatency stage node (count_pos c hc)
    have he : stage - 1 + 1 = stage := by omega
    simp [replicaPredecessor, hz, NodePresent, he, hp]
    omega

private theorem replica_stage_wire_present (c : Circuit) (hc : c.Valid)
    (k : Stream) (stage : Nat) (hs : stage < c.selectLatency)
    (w : GraphWire) (hw : w ∈ replicaStageWires c k stage) : WirePresent c w := by
  simp only [replicaStageWires, List.mem_map, List.mem_range] at hw
  obtain ⟨node, hn, rfl⟩ := hw
  have hp := replica_predecessor_present c hc k stage node hs
  have ho : outputArity c (replicaPredecessor c k stage node) = 1 := by
    unfold replicaPredecessor
    split <;> rfl
  refine ⟨hp, ?_, by simp [wire], ?_, by simp [wire], by simp [wire, inputArity]⟩
  · exact ⟨hs, hn⟩
  · simp [wire, ho]

private theorem replica_leaf_present (c : Circuit) (_hc : c.Valid)
    (k : Stream) (lane : Nat) (hl : lane < c.count) :
    NodePresent c (replicaLeaf c k lane) := by
  by_cases hz : c.selectLatency = 0
  · simp [replicaLeaf, hz, NodePresent]
  · have he : c.selectLatency - 1 + 1 = c.selectLatency := by omega
    simp [replicaLeaf, hz, NodePresent, he, fanoutWidth, hl]
    omega

private theorem lane_wire_present (c : Circuit) (hc : c.Valid)
    (k : Stream) (lane : Nat) (hl : lane < c.count)
    (w : GraphWire) (hw : w ∈ laneWires c k lane) : WirePresent c w := by
  have hp := replica_leaf_present c hc k lane hl
  have ho : outputArity c (replicaLeaf c k lane) = 1 := by
    unfold replicaLeaf
    split <;> rfl
  simp only [laneWires, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · refine ⟨hp, trivial, by simp [wire], ?_, by simp [wire], ?_⟩
    · simp [wire, ho]
    · simpa [wire, inputArity] using Nat.succ_le_of_lt hl
  all_goals simp [WirePresent, wire, NodePresent, hl, inputArity, outputArity]

private theorem path_wire_present (c : Circuit) (hc : c.Valid) (k : Stream)
    (w : GraphWire) (hw : w ∈ pathWires c k) : WirePresent c w := by
  simp only [pathWires, List.mem_append, List.mem_flatMap, List.mem_range] at hw
  rcases hw with (hw | ⟨stage, hs, hw⟩) | ⟨lane, hl, hw⟩
  · exact path_static_wire_present c k w hw
  · exact replica_stage_wire_present c hc k stage hs w hw
  · exact lane_wire_present c hc k lane hl w hw

theorem generated_wire_ports (c : Circuit) (hc : c.Valid) (w : GraphWire)
    (hw : w ∈ (compile c).wires) : WirePresent c w := by
  change w ∈ generatedWires c at hw
  simp only [generatedWires, List.mem_append, List.mem_flatMap] at hw
  rcases hw with (hw | hw) | ⟨k, _, hw⟩
  · exact control_wire_present c w hw
  · cases ha : c.async <;> simp only [ha, Bool.false_eq_true, ↓reduceIte,
      List.not_mem_nil] at hw
    exact async_wire_present c ha w hw
  · exact path_wire_present c hc k w hw

/-- Every source and target endpoint exists, including all internal fanout
registers, per-lane muxes, and enabled sideband ports. -/
theorem generated_wire_endpoints (c : Circuit) (hc : c.Valid) (w : GraphWire)
    (hw : w ∈ (compile c).wires) :
    w.source ∈ (compile c).nodes ∧ w.target ∈ (compile c).nodes := by
  have h := generated_wire_ports c hc w hw
  exact ⟨(generated_node_iff c _).mpr h.1, (generated_node_iff c _).mpr h.2.1⟩

private theorem control_edge (c : Circuit) (w : GraphWire) (h : w ∈ controlWires) :
    w ∈ (compile c).wires := by
  simp [compile, generatedWires, h]

private theorem async_edge (c : Circuit) (ha : c.async = true)
    (w : GraphWire) (h : w ∈ asyncWires) : w ∈ (compile c).wires := by
  simp [compile, generatedWires, ha, h]

private theorem path_static_edge (c : Circuit) (k : Stream) (w : GraphWire)
    (h : w ∈ pathStaticWires k) : w ∈ (compile c).wires := by
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  exact ⟨k, by simp, by simp [pathWires, h]⟩

private theorem lane_edge (c : Circuit) (k : Stream) (lane : Nat)
    (hl : lane < c.count) (w : GraphWire) (h : w ∈ laneWires c k lane) :
    w ∈ (compile c).wires := by
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨k, by simp, ?_⟩
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨lane, List.mem_range.mpr hl, h⟩

/-- All three mux inputs and each concatenation input are physically connected;
selector replication is connected even when its register depth is zero. -/
theorem internal_lane_wiring (c : Circuit) (k : Stream) (lane : Nat)
    (hl : lane < c.count) :
    wire (replicaLeaf c k lane) (.replicaJoin k) 1 (lane + 1) ∈ (compile c).wires ∧
    wire (.muxSelExpand k) (.muxLane k lane) (lane + 1) 1 ∈ (compile c).wires ∧
    wire (.muxDirectExpand k) (.muxLane k lane) (lane + 1) 2 ∈ (compile c).wires ∧
    wire (.muxReorderedExpand k) (.muxLane k lane) (lane + 1) 3 ∈ (compile c).wires ∧
    wire (.muxLane k lane) (.muxJoin k) 1 (lane + 1) ∈ (compile c).wires := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals apply lane_edge c k lane hl; simp [laneWires]

/-- Every generated register has its actual source-modulo predecessor wire. -/
theorem replica_register_wiring (c : Circuit) (k : Stream) (stage node : Nat)
    (hs : stage < c.selectLatency)
    (hn : node < fanoutWidth c.count c.selectLatency (stage + 1)) :
    wire (replicaPredecessor c k stage node) (.replicaReg k stage node) ∈
      (compile c).wires := by
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨k, by simp, ?_⟩
  apply List.mem_append_left
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨stage, List.mem_range.mpr hs, ?_⟩
  exact List.mem_map.mpr ⟨node, List.mem_range.mpr hn, rfl⟩

theorem wire_reachable_trans (wires : List GraphWire) (a b z : GraphNode)
    (hab : WireReachable wires a b) (hbz : WireReachable wires b z) :
    WireReachable wires a z := by
  induction hab with
  | refl => exact hbz
  | step sp tp edge _ ih => exact .step sp tp edge (ih hbz)

/-- A register cannot be certified by its final fanout wire alone: the route
traverses every preceding register level back to the replica input. -/
theorem replica_register_reachable (c : Circuit) (hc : c.Valid) (k : Stream)
    (stage node : Nat) (hs : stage < c.selectLatency)
    (hn : node < fanoutWidth c.count c.selectLatency (stage + 1)) :
    WireReachable (compile c).wires (.replicaIn k) (.replicaReg k stage node) := by
  induction stage generalizing node with
  | zero =>
    have hw := replica_register_wiring c k 0 node hs hn
    simpa [replicaPredecessor] using
      (WireReachable.step 1 1 hw (WireReachable.refl (.replicaReg k 0 node)))
  | succ stage ih =>
    have hs' : stage < c.selectLatency := by omega
    have hp := fanout_parent_in_range c.count c.selectLatency (stage + 1) node
      (count_pos c hc)
    have before := ih (node % fanoutWidth c.count c.selectLatency (stage + 1)) hs' hp
    have hw := replica_register_wiring c k (stage + 1) node hs hn
    have after : WireReachable (compile c).wires
        (.replicaReg k stage (node % fanoutWidth c.count c.selectLatency (stage + 1)))
        (.replicaReg k (stage + 1) node) := by
      simpa [replicaPredecessor] using
        (WireReachable.step 1 1 hw (WireReachable.refl (.replicaReg k (stage + 1) node)))
    exact wire_reachable_trans _ _ _ _ before after

theorem replica_leaf_reachable (c : Circuit) (hc : c.Valid) (k : Stream)
    (lane : Nat) (hl : lane < c.count) :
    WireReachable (compile c).wires (.replicaIn k) (replicaLeaf c k lane) := by
  by_cases hz : c.selectLatency = 0
  · simp only [replicaLeaf, hz, ↓reduceIte]
    exact .refl _
  · have hs : c.selectLatency - 1 < c.selectLatency := by omega
    have he : c.selectLatency - 1 + 1 = c.selectLatency := by omega
    have hn : lane < fanoutWidth c.count c.selectLatency (c.selectLatency - 1 + 1) := by
      simpa [he, fanoutWidth, hz] using hl
    simpa [replicaLeaf, hz] using
      replica_register_reachable c hc k (c.selectLatency - 1) lane hs hn

/-- Selector reachability includes the comparator input, every fanout level,
the selector concatenation/split, lane mux, and output concatenation. -/
theorem selector_output_path (c : Circuit) (hc : c.Valid) (k : Stream) :
    WireReachable (compile c).wires .relational (.dataOut k) := by
  have hw := internal_lane_wiring c k 0 (count_pos c hc)
  have static (w : GraphWire) (h : w ∈ pathStaticWires k) :
      w ∈ (compile c).wires := path_static_edge c k w h
  apply WireReachable.step (b := .replicaIn k) 1 1 (static _ (by simp [pathStaticWires]))
  apply wire_reachable_trans _ _ (replicaLeaf c k 0) _
    (replica_leaf_reachable c hc k 0 (count_pos c hc))
  apply WireReachable.step (b := .replicaJoin k) 1 1 hw.1
  apply WireReachable.step (b := .replicaOut k) 1 1 (static _ (by simp [pathStaticWires]))
  apply WireReachable.step (b := .muxSel k) 1 1 (static _ (by simp [pathStaticWires]))
  apply WireReachable.step (b := .muxSelExpand k) 1 1 (static _ (by simp [pathStaticWires]))
  apply WireReachable.step (b := .muxLane k 0) 1 1 hw.2.1
  apply WireReachable.step (b := .muxJoin k) 1 1 hw.2.2.2.2
  apply WireReachable.step (b := .muxOut k) 1 1 (static _ (by simp [pathStaticWires]))
  apply WireReachable.step (b := .dataOut k) 1 1 (static _ (by simp [pathStaticWires]))
  exact .refl _

/-- Both complex branches are present, including the real delay and imaginary
negator; the imported child proves the two munge permutations are inverse. -/
theorem conjugate_branch_wiring (c : Circuit) (k : Stream) :
    wire (.conjExpand k) (.conjRealDelay k) ∈ (compile c).wires ∧
    wire (.conjRealDelay k) (.conjJoin k) ∈ (compile c).wires ∧
    wire (.conjExpand k) (.conjImagNegate k) 2 ∈ (compile c).wires ∧
    wire (.conjImagNegate k) (.conjJoin k) 1 2 ∈ (compile c).wires := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals apply path_static_edge c k; simp [pathStaticWires]

/-- A concrete last driver and an input-to-output route for every public data
output. The route crosses a lane mux and the final concatenation. -/
theorem data_output_driver (c : Circuit) (hc : c.Valid) (k : Stream) :
    wire (.muxOut k) (.dataOut k) ∈ (compile c).wires ∧
    WireReachable (compile c).wires (.direct k) (.dataOut k) ∧
    WireReachable (compile c).wires (.reordered k) (.dataOut k) := by
  have hl : 0 < c.count := count_pos c hc
  have hw := internal_lane_wiring c k 0 hl
  have static (w : GraphWire) (h : w ∈ pathStaticWires k) :
      w ∈ (compile c).wires := path_static_edge c k w h
  constructor
  · exact static _ (by simp [pathStaticWires])
  constructor
  · apply WireReachable.step (b := .directDelay k) 1 1 (static _ (by simp [pathStaticWires]))
    apply WireReachable.step (b := .muxDirect k) 1 1 (static _ (by simp [pathStaticWires]))
    apply WireReachable.step (b := .muxDirectExpand k) 1 1 (static _ (by simp [pathStaticWires]))
    apply WireReachable.step (b := .muxLane k 0) 1 2 hw.2.2.1
    apply WireReachable.step (b := .muxJoin k) 1 1 hw.2.2.2.2
    apply WireReachable.step (b := .muxOut k) 1 1 (static _ (by simp [pathStaticWires]))
    apply WireReachable.step (b := .dataOut k) 1 1 (static _ (by simp [pathStaticWires]))
    exact WireReachable.refl _
  · apply WireReachable.step (b := .conjIn k) 1 1 (static _ (by simp [pathStaticWires]))
    apply WireReachable.step (b := .conjMungeIn k) 1 1 (static _ (by simp [pathStaticWires]))
    apply WireReachable.step (b := .conjExpand k) 1 1 (static _ (by simp [pathStaticWires]))
    apply WireReachable.step (b := .conjImagNegate k) 2 1 (static _ (by simp [pathStaticWires]))
    apply WireReachable.step (b := .conjJoin k) 1 2 (static _ (by simp [pathStaticWires]))
    apply WireReachable.step (b := .conjMungeOut k) 1 1 (static _ (by simp [pathStaticWires]))
    apply WireReachable.step (b := .conjOut k) 1 1 (static _ (by simp [pathStaticWires]))
    apply WireReachable.step (b := .muxReordered k) 1 1 (static _ (by simp [pathStaticWires]))
    apply WireReachable.step (b := .muxReorderedExpand k) 1 1 (static _ (by simp [pathStaticWires]))
    apply WireReachable.step (b := .muxLane k 0) 1 3 hw.2.2.2.1
    apply WireReachable.step (b := .muxJoin k) 1 1 hw.2.2.2.2
    apply WireReachable.step (b := .muxOut k) 1 1 (static _ (by simp [pathStaticWires]))
    apply WireReachable.step (b := .dataOut k) 1 1 (static _ (by simp [pathStaticWires]))
    exact WireReachable.refl _

theorem sync_output_driver (c : Circuit) :
    wire .syncDelay1 .syncOut ∈ (compile c).wires ∧
    WireReachable (compile c).wires .sync .syncOut := by
  constructor
  · exact control_edge c _ (by simp [controlWires])
  · apply WireReachable.step (b := .syncDelay0) 1 1 (control_edge c _ (by simp [controlWires]))
    apply WireReachable.step (b := .syncDelay1) 1 1 (control_edge c _ (by simp [controlWires]))
    apply WireReachable.step (b := .syncOut) 1 1 (control_edge c _ (by simp [controlWires]))
    exact WireReachable.refl _

theorem valid_output_driver (c : Circuit) (ha : c.async = true) :
    wire .enDelay1 .dvalid ∈ (compile c).wires ∧
    WireReachable (compile c).wires .en .dvalid := by
  constructor
  · exact async_edge c ha _ (by simp [asyncWires])
  · apply WireReachable.step (b := .enDelay0) 1 1 (async_edge c ha _ (by simp [asyncWires]))
    apply WireReachable.step (b := .enDelay1) 1 1 (async_edge c ha _ (by simp [asyncWires]))
    apply WireReachable.step (b := .dvalid) 1 1 (async_edge c ha _ (by simp [asyncWires]))
    exact WireReachable.refl _

/-- Counter reset, threshold comparison, and optional enable all have explicit
drivers; these edges must not disappear while the output delays remain intact. -/
theorem control_internal_wiring (c : Circuit) :
    wire .syncDelay0 .counter ∈ (compile c).wires ∧
    wire .counter .relational ∈ (compile c).wires ∧
    wire .threshold .relational 1 2 ∈ (compile c).wires ∧
    (c.async = true → wire .enDelay0 .counter 1 2 ∈ (compile c).wires) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact control_edge c _ (by simp [controlWires])
  · exact control_edge c _ (by simp [controlWires])
  · exact control_edge c _ (by simp [controlWires])
  · intro ha
    exact async_edge c ha _ (by simp [asyncWires])

def publicOutputNode : String → Option GraphNode
  | "sync_out" => some .syncOut
  | "dout0" => some (.dataOut 0)
  | "dout1" => some (.dataOut 1)
  | "dout2" => some (.dataOut 2)
  | "dout3" => some (.dataOut 3)
  | "dvalid" => some .dvalid
  | _ => none

/-- The actual exported port list, not a separate assumed list, is covered. -/
theorem public_output_drivers (c : Circuit) (hc : c.Valid)
    (name : String) (port : Nat) (hp : (name, port) ∈ (compile c).outputPorts) :
    ∃ output input driver, publicOutputNode name = some output ∧ input ≠ output ∧
      wire driver output ∈ (compile c).wires ∧
      WireReachable (compile c).wires input output := by
  simp only [compile, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at hp
  rcases hp with hp | hp
  · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨.syncOut, .sync, .syncDelay1, rfl, by decide, sync_output_driver c⟩
    · exact ⟨.dataOut 0, .direct 0, .muxOut 0, rfl, by decide,
        (data_output_driver c hc 0).1, (data_output_driver c hc 0).2.1⟩
    · exact ⟨.dataOut 1, .direct 1, .muxOut 1, rfl, by decide,
        (data_output_driver c hc 1).1, (data_output_driver c hc 1).2.1⟩
    · exact ⟨.dataOut 2, .direct 2, .muxOut 2, rfl, by decide,
        (data_output_driver c hc 2).1, (data_output_driver c hc 2).2.1⟩
    · exact ⟨.dataOut 3, .direct 3, .muxOut 3, rfl, by decide,
        (data_output_driver c hc 3).1, (data_output_driver c hc 3).2.1⟩
  · cases ha : c.async <;> simp only [ha, Bool.false_eq_true, ↓reduceIte,
      List.not_mem_nil, List.mem_singleton, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    exact ⟨.dvalid, .en, .enDelay1, rfl, by decide, valid_output_driver c ha⟩

theorem complete_structural_contract (c : Circuit) (hc : c.Valid) :
    (∀ w ∈ (compile c).wires,
      w.source ∈ (compile c).nodes ∧ w.target ∈ (compile c).nodes ∧
      WirePresent c w) ∧
    (∀ name port, (name, port) ∈ (compile c).outputPorts →
      ∃ output input driver, publicOutputNode name = some output ∧ input ≠ output ∧
        wire driver output ∈ (compile c).wires ∧
        WireReachable (compile c).wires input output) := by
  constructor
  · intro w hw
    have he := generated_wire_endpoints c hc w hw
    exact ⟨he.1, he.2, generated_wire_ports c hc w hw⟩
  · exact public_output_drivers c hc

instance (w : InputWidths) (c : Circuit) : Decidable (w.Compatible c) :=
  inferInstanceAs (Decidable (∀ k : Stream,
    c.totalWidth ≤ w.direct k ∧ c.child.totalWidth ≤ w.reordered k))

inductive RunError where
  | configuration (error : ConfigError)
  | inheritedWidth
  deriving DecidableEq, Repr

def executeResolved (r : RawConfig) (w : InputWidths) (x : Inputs) (t : Nat) :
    Except RunError (Option Outputs) :=
  match resolve r with
  | .error e => .error (.configuration e)
  | .ok none => .ok none
  | .ok (some c) => if w.Compatible c then .ok (some (run c w x t)) else .error .inheritedWidth

def resolvedSpecification (r : RawConfig) (w : InputWidths) (x : Inputs) (t : Nat) :
    Except RunError (Option Outputs) :=
  match resolve r with
  | .error e => .error (.configuration e)
  | .ok none => .ok none
  | .ok (some c) => if w.Compatible c then .ok (some (specification c w x t))
      else .error .inheritedWidth

/-- The whole resolved family, with no success premise: signed errors, empty
cleanup, inherited-width diagnostics and all successful clock histories. -/
theorem resolved_contract (r : RawConfig) (w : InputWidths) (x : Inputs) (t : Nat) :
    executeResolved r w x t = resolvedSpecification r w x t := by
  unfold executeResolved resolvedSpecification
  cases hr : resolve r with
  | error e => rfl
  | ok result =>
    cases result with
    | none => rfl
    | some c =>
      simp only
      split
      · rw [complete_contract c (resolve_valid r c hr)]
      · rfl

theorem empty_no_ports (r : RawConfig) (hz : r.nInputs = 0 ∨ r.fftSize = 0)
    (w : InputWidths) (x : Inputs) (t : Nat) : executeResolved r w x t = .ok none := by
  simp [executeResolved, zero_priority r hz]

theorem incompatible_width_rejected (r : RawConfig) (c : Circuit)
    (hr : resolve r = .ok (some c)) (w : InputWidths) (hw : ¬ w.Compatible c)
    (x : Inputs) (t : Nat) : executeResolved r w x t = .error .inheritedWidth := by
  simp [executeResolved, hr, hw]

theorem sync_timing (c : Circuit) (hc : c.Valid) (w : InputWidths) (x : Inputs) (t : Nat) :
    (run c w x t).sync =
      if c.totalLatency ≤ t then x.sync (t - c.totalLatency) else false := by
  rw [complete_contract c hc]
  rfl

theorem valid_timing (c : Circuit) (hc : c.Valid) (w : InputWidths) (x : Inputs) (t : Nat) :
    (run c w x t).valid =
      if c.async then some (if c.totalLatency ≤ t then x.en (t - c.totalLatency) else false)
      else none := by
  rw [complete_contract c hc]
  rfl

theorem sideband_delivery (c : Circuit) (hc : c.Valid) (w : InputWidths)
    (x : Inputs) (s : Nat) :
    (run c w x (s + c.totalLatency)).sync = x.sync s ∧
    (run c w x (s + c.totalLatency)).valid = (if c.async then some (x.en s) else none) := by
  simp [sync_timing c hc, valid_timing c hc]

/-- Only selection at the scheduled clock is required; enable never stalls
either data pipeline. The discarded input of each mux is intentionally unused. -/
theorem direct_delivery (c : Circuit) (hc : c.Valid) (w : InputWidths)
    (x : Inputs) (k : Stream) (s : Nat)
    (hs : selectionSpec c x (s + c.directLatency) = false) :
    (run c w x (s + c.totalLatency)).data k =
      ⟨some ⟨s, k, .direct⟩, .ok (cropMSB (w.direct k) c.totalWidth (x.direct s k))⟩ := by
  rw [complete_contract c hc]
  simp [specification, Circuit.totalLatency, dataSpec, hs,
    directSpec, normalizeDatum, cropMSB, Except.map]

theorem reordered_delivery (c : Circuit) (hc : c.Valid) (w : InputWidths)
    (x : Inputs) (k : Stream) (s : Nat)
    (hs : selectionSpec c x (s + c.child.latency) = true) :
    (run c w x (s + c.reorderLatency)).data k =
      normalizeDatum c.totalWidth ⟨some ⟨s, k, .reordered⟩,
        conjSpec (w.reordered k) c (x.reordered s k)⟩ := by
  rw [complete_contract c hc]
  simp [specification, Circuit.reorderLatency, dataSpec, hs, reorderedSpec]

/-- Any nonstartup output identifies its exact contributing physical port and
clock independently of data equality. Each side has its own latency. -/
theorem event_origin (c : Circuit) (hc : c.Valid) (w : InputWidths) (x : Inputs)
    (k : Stream) (t : Nat) (o : Origin) (h : ((run c w x t).data k).origin = some o) :
    o.stream = k ∧
      ((o.side = .direct ∧ t = o.clock + c.totalLatency) ∨
       (o.side = .reordered ∧ t = o.clock + c.reorderLatency)) := by
  rw [complete_contract c hc] at h
  change (dataSpec c w x k t).origin = some o at h
  cases t with
  | zero => simp [dataSpec, initialDatum] at h
  | succ t =>
    cases hs : selectionSpec c x t with
    | false =>
      simp only [dataSpec, hs, Bool.false_eq_true, ↓reduceIte, normalizeDatum] at h
      unfold directSpec at h
      split at h
      next hd =>
        have ho : (⟨t - c.directLatency, k, .direct⟩ : Origin) = o := Option.some.inj h
        subst o
        refine ⟨rfl, Or.inl ⟨rfl, ?_⟩⟩
        simp only [Circuit.totalLatency]
        omega
      next => simp [initialDatum] at h
    | true =>
      simp only [dataSpec, hs, ↓reduceIte, normalizeDatum] at h
      unfold reorderedSpec at h
      split at h
      next hd =>
        have ho : (⟨t - c.child.latency, k, .reordered⟩ : Origin) = o := Option.some.inj h
        subst o
        refine ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩
        simp only [Circuit.reorderLatency]
        omega
      next => simp [initialDatum] at h

theorem no_duplication (c : Circuit) (hc : c.Valid) (w : InputWidths) (x : Inputs)
    (i j : Stream) (t u : Nat) (o : Origin)
    (ht : ((run c w x t).data i).origin = some o)
    (hu : ((run c w x u).data j).origin = some o) : t = u ∧ i = j := by
  obtain ⟨hi, ha⟩ := event_origin c hc w x i t o ht
  obtain ⟨hj, hb⟩ := event_origin c hc w x j u o hu
  refine ⟨?_, hi.symm.trans hj⟩
  rcases ha with ⟨ha, hta⟩ | ⟨ha, hta⟩ <;>
    rcases hb with ⟨hb, hua⟩ | ⟨hb, hua⟩
  · omega
  · cases ha.symm.trans hb
  · cases ha.symm.trans hb
  · omega

/-- Selected events from each input side retain clock order. The two independent
input sides have different ages and no unsupported combined-order claim is made. -/
theorem event_order (c : Circuit) (hc : c.Valid) (w : InputWidths) (x : Inputs)
    (i j : Stream) (t u : Nat) (a b : Origin)
    (ht : ((run c w x t).data i).origin = some a)
    (hu : ((run c w x u).data j).origin = some b) (hs : a.side = b.side) :
    t < u ↔ a.clock < b.clock := by
  have ha := (event_origin c hc w x i t a ht).2
  have hb := (event_origin c hc w x j u b hu).2
  rcases ha with ⟨ha, hta⟩ | ⟨ha, hta⟩ <;>
    rcases hb with ⟨hb, hua⟩ | ⟨hb, hua⟩
  · omega
  · cases ha.symm.trans (hs.trans hb)
  · cases ha.symm.trans (hs.trans hb)
  · omega

theorem startup_no_event (c : Circuit) (hc : c.Valid) (w : InputWidths)
    (x : Inputs) (k : Stream) (t : Nat)
    (ht : t < min c.totalLatency c.reorderLatency) :
    ((run c w x t).data k).origin = none := by
  cases ho : ((run c w x t).data k).origin with
  | none => rfl
  | some o =>
    have h := (event_origin c hc w x k t o ho).2
    have h1 := lt_of_lt_of_le ht (Nat.min_le_left _ _)
    have h2 := lt_of_lt_of_le ht (Nat.min_le_right _ _)
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> omega

private theorem directSpec_total (c : Circuit) (w : InputWidths) (x : Inputs)
    (k : Stream) (t : Nat) : ∃ bits, (directSpec c w x k t).value = .ok bits := by
  unfold directSpec
  split <;> exact ⟨_, rfl⟩

private theorem reorderedSpec_total (c : Circuit) (hc : c.Valid) (w : InputWidths)
    (x : Inputs) (k : Stream) (t : Nat) :
    ∃ bits, (reorderedSpec c w x k t).value = .ok bits := by
  unfold reorderedSpec
  split
  · exact conj_spec_total _ c hc _
  · exact ⟨0, rfl⟩

theorem every_clock_produces (c : Circuit) (hc : c.Valid) (w : InputWidths)
    (x : Inputs) (k : Stream) (t : Nat) :
    ∃ bits, ((run c w x t).data k).value = .ok bits ∧ bits < 2 ^ c.totalWidth := by
  rw [complete_contract c hc]
  change ∃ bits, (dataSpec c w x k t).value = .ok bits ∧ bits < 2 ^ c.totalWidth
  cases t with
  | zero => exact ⟨0, rfl, by positivity⟩
  | succ t =>
    have hd : ∃ bits,
        (if selectionSpec c x t then reorderedSpec c w x k t else directSpec c w x k t).value = .ok bits := by
      split
      · exact reorderedSpec_total c hc w x k t
      · exact directSpec_total c w x k t
    obtain ⟨bits, hb⟩ := hd
    exact ⟨bits % 2 ^ c.totalWidth,
      by simp only [dataSpec, normalizeDatum, hb, Except.map], Nat.mod_lt _ (by positivity)⟩

theorem all_filled_outputs_have_origin (c : Circuit) (hc : c.Valid) (w : InputWidths)
    (x : Inputs) (k : Stream) (t : Nat)
    (ht : max c.totalLatency c.reorderLatency ≤ t) :
    ∃ o, ((run c w x t).data k).origin = some o := by
  rw [complete_contract c hc]
  cases t with
  | zero => simp [Circuit.totalLatency, Circuit.reorderLatency] at ht
  | succ t =>
    have hd : c.directLatency ≤ t := by
      have := Nat.le_trans (Nat.le_max_left _ _) ht
      simp only [Circuit.totalLatency] at this
      omega
    have hr : c.child.latency ≤ t := by
      have := Nat.le_trans (Nat.le_max_right _ _) ht
      simp only [Circuit.reorderLatency] at this
      omega
    cases hs : selectionSpec c x t <;>
      simp [specification, dataSpec, hs, normalizeDatum, directSpec, reorderedSpec, hd, hr]

def standardWidths (c : Circuit) : InputWidths :=
  ⟨fun _ => c.totalWidth, fun _ => c.child.totalWidth⟩

def productiveInputs : Inputs :=
  ⟨fun _ => false, fun _ => true, fun _ _ => 0, fun _ _ => 0⟩

/-- Each admissible size/mode/latency has an infinite legal productive history;
every sufficiently filled output has a real contributing input event. -/
theorem productive_operation (c : Circuit) (hc : c.Valid) :
    (standardWidths c).Compatible c ∧
      ∀ t k, (∃ bits, ((run c (standardWidths c) productiveInputs t).data k).value = .ok bits ∧
        bits < 2 ^ c.totalWidth) ∧
      (max c.totalLatency c.reorderLatency ≤ t →
        ∃ o, ((run c (standardWidths c) productiveInputs t).data k).origin = some o) := by
  refine ⟨?_, ?_⟩
  · intro k; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · intro t k
    exact ⟨every_clock_produces c hc _ _ k t, all_filled_outputs_have_origin c hc _ _ k t⟩

structure PublicWord where
  bits : Nat
  width : Nat
  binaryPoint : Int
  signed : Bool
  deriving DecidableEq, Repr

def publicData (c : Circuit) (d : Datum) : Except Nat PublicWord :=
  d.value.map (fun bits => ⟨bits, c.totalWidth, 0, false⟩)

theorem public_metadata (c : Circuit) (d : Datum) (bits : Nat) (h : d.value = .ok bits) :
    publicData c d = .ok ⟨bits, c.totalWidth, 0, false⟩ := by
  simp [publicData, h, Except.map]

/-- Equality of physical input prefixes, including both data sources and controls. -/
def AgreeThrough (x y : Inputs) (T : Nat) : Prop :=
  ∀ s ≤ T, x.sync s = y.sync s ∧ x.en s = y.en s ∧
    (∀ k, x.direct s k = y.direct s k) ∧ (∀ k, x.reordered s k = y.reordered s k)

theorem controls_prefix (c : Circuit) (x y : Inputs) (T s : Nat)
    (h : AgreeThrough x y T) (hs : s ≤ T) : inputControls c x s = inputControls c y s := by
  have he := h (s - c.preLatency) (by omega)
  simp [inputControls, he.1, he.2.1]

theorem selection_prefix (c : Circuit) (x y : Inputs) (T s : Nat)
    (h : AgreeThrough x y T) (hs : s ≤ T) : selectionSpec c x s = selectionSpec c y s := by
  unfold selectionSpec
  split
  · have he : counterSpec c.fftBits (inputControls c x) (s - c.selectLatency) =
        counterSpec c.fftBits (inputControls c y) (s - c.selectLatency) := by
      rw [← counter_correct, ← counter_correct]
      exact counter_prefix _ _ _ T _ (by omega)
        (fun u hu => controls_prefix c x y T u h (by omega))
    rw [he]
  · rfl

theorem data_prefix (c : Circuit) (w : InputWidths) (x y : Inputs) (T t : Nat)
    (h : AgreeThrough x y T) (ht : t ≤ T) (k : Stream) :
    dataSpec c w x k t = dataSpec c w y k t := by
  cases t with
  | zero => rfl
  | succ t =>
    have he := selection_prefix c x y T t h (by omega)
    have hd := (h (t - c.directLatency) (by omega)).2.2.1 k
    have hr := (h (t - c.child.latency) (by omega)).2.2.2 k
    simp [dataSpec, he, directSpec, reorderedSpec, hd, hr]

/-- No future reset, stall, input word or sideband can change an earlier output.
This gives consistency of arbitrary finite prefixes of an unbounded execution. -/
theorem prefix_consistency (c : Circuit) (hc : c.Valid) (w : InputWidths)
    (x y : Inputs) (T t : Nat) (ht : t ≤ T) (h : AgreeThrough x y T) :
    run c w x t = run c w y t := by
  rw [complete_contract c hc, complete_contract c hc]
  have he := h (t - c.totalLatency) (by omega)
  unfold specification
  simp only [he.1, he.2.1]
  congr 1
  funext k
  exact data_prefix c w x y T t h ht k

end CasperLean.MirrorSpectrumFull

