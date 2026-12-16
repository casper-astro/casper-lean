import CasperLean.Blocks.BusMaddsubConfig

/-! Port signatures and graph predicates for the fixed source. AddSub runs on
every clock; asynchronous acceptance is implemented by the input sample/hold
nodes and a free-running valid path. The graph-sensitive completeness proofs
are in `BusMaddsubContract`, so the disconnection test can compile this module
after mutating the generator and then require the Contract build to fail. -/
namespace Casper.BusMaddsub

def NodeKind.inputCount : NodeKind → Nat
  | .input _ => 0
  | .output _ => 1
  | .replicate _ _ => 1
  | .expand _ => 1
  | .expandEnable _ => 1
  | .multiply _ _ _ => 2
  | .addSub _ enabled _ _ _ _ _ _ _ _ => if enabled then 3 else 2
  | .delay _ => 1
  | .sliceBool => 1
  | .mux => 3
  | .holdRegister => 2
  | .pack inputs => inputs

def NodeKind.outputCount : NodeKind → Nat
  | .output _ => 0
  | .expand fields => fields.length
  | .expandEnable copies => copies
  | _ => 1

/-- Existence of an actual named node and a one-based output port. -/
def SourcePort (nodes : List Node) (name : String) (port : Nat) : Prop :=
  ∃ node ∈ nodes, node.name = name ∧ 0 < port ∧ port ≤ node.kind.outputCount

/-- Existence of an actual named node and a one-based input port. -/
def TargetPort (nodes : List Node) (name : String) (port : Nat) : Prop :=
  ∃ node ∈ nodes, node.name = name ∧ 0 < port ∧ port ≤ node.kind.inputCount

def WireConnected (nodes : List Node) (wire : Wire) : Prop :=
  SourcePort nodes wire.source wire.sourcePort ∧
  TargetPort nodes wire.target wire.targetPort

/-- A concrete edge, rather than a proposition attached to the output name. -/
def HasDriver (wires : List Wire) (target : String) (port : Nat) : Prop :=
  ∃ wire ∈ wires, wire.target = target ∧ wire.targetPort = port

def NodeInputsDriven (wires : List Wire) (node : Node) : Prop :=
  ∀ port, 0 < port → port ≤ node.kind.inputCount → HasDriver wires node.name port

@[simp] theorem bounded_ports_zero (property : Nat → Prop) :
    (∀ port, 0 < port → port ≤ 0 → property port) ↔ True := by
  constructor
  · intro _; trivial
  · intro _ port positive bounded; omega

@[simp] theorem positive_zero_port_elim (property : Nat → Prop) :
    (∀ port, 0 < port → port = 0 → property port) ↔ True := by
  constructor
  · intro _; trivial
  · intro _ port positive zero; omega

@[simp] theorem bounded_ports_one (property : Nat → Prop) :
    (∀ port, 0 < port → port ≤ 1 → property port) ↔ property 1 := by
  constructor
  · intro h; exact h 1 (by omega) (by omega)
  · intro h port positive bounded
    have same : port = 1 := by omega
    simpa [same] using h

@[simp] theorem bounded_ports_two (property : Nat → Prop) :
    (∀ port, 0 < port → port ≤ 2 → property port) ↔ property 1 ∧ property 2 := by
  constructor
  · intro h; exact ⟨h 1 (by omega) (by omega), h 2 (by omega) (by omega)⟩
  · rintro ⟨one, two⟩ port positive bounded
    have cases : port = 1 ∨ port = 2 := by omega
    rcases cases with rfl | rfl <;> assumption

@[simp] theorem bounded_ports_three (property : Nat → Prop) :
    (∀ port, 0 < port → port ≤ 3 → property port) ↔
      property 1 ∧ property 2 ∧ property 3 := by
  constructor
  · intro h
    exact ⟨h 1 (by omega) (by omega), h 2 (by omega) (by omega), h 3 (by omega) (by omega)⟩
  · rintro ⟨one, two, three⟩ port positive bounded
    have cases : port = 1 ∨ port = 2 ∨ port = 3 := by omega
    rcases cases with rfl | rfl | rfl <;> assumption

@[simp] theorem sourcePort_nil (name : String) (port : Nat) :
    SourcePort [] name port ↔ False := by simp [SourcePort]

@[simp] theorem sourcePort_cons (node : Node) (nodes : List Node)
    (name : String) (port : Nat) :
    SourcePort (node :: nodes) name port ↔
      (node.name = name ∧ 0 < port ∧ port ≤ node.kind.outputCount) ∨
      SourcePort nodes name port := by simp [SourcePort]

@[simp] theorem sourcePort_append (left right : List Node) (name : String) (port : Nat) :
    SourcePort (left ++ right) name port ↔
      SourcePort left name port ∨ SourcePort right name port := by
  simp [SourcePort, or_and_right, exists_or]

@[simp] theorem sourcePort_ite (condition : Prop) [Decidable condition]
    (left right : List Node) (name : String) (port : Nat) :
    SourcePort (if condition then left else right) name port ↔
      if condition then SourcePort left name port else SourcePort right name port := by
  split <;> rfl

@[simp] theorem targetPort_nil (name : String) (port : Nat) :
    TargetPort [] name port ↔ False := by simp [TargetPort]

@[simp] theorem targetPort_cons (node : Node) (nodes : List Node)
    (name : String) (port : Nat) :
    TargetPort (node :: nodes) name port ↔
      (node.name = name ∧ 0 < port ∧ port ≤ node.kind.inputCount) ∨
      TargetPort nodes name port := by simp [TargetPort]

@[simp] theorem targetPort_append (left right : List Node) (name : String) (port : Nat) :
    TargetPort (left ++ right) name port ↔
      TargetPort left name port ∨ TargetPort right name port := by
  simp [TargetPort, or_and_right, exists_or]

@[simp] theorem targetPort_ite (condition : Prop) [Decidable condition]
    (left right : List Node) (name : String) (port : Nat) :
    TargetPort (if condition then left else right) name port ↔
      if condition then TargetPort left name port else TargetPort right name port := by
  split <;> rfl

@[simp] theorem hasDriver_nil (name : String) (port : Nat) :
    HasDriver [] name port ↔ False := by simp [HasDriver]

@[simp] theorem hasDriver_cons (wire : Wire) (wires : List Wire)
    (name : String) (port : Nat) :
    HasDriver (wire :: wires) name port ↔
      (wire.target = name ∧ wire.targetPort = port) ∨ HasDriver wires name port := by
  simp [HasDriver]

@[simp] theorem hasDriver_append (left right : List Wire) (name : String) (port : Nat) :
    HasDriver (left ++ right) name port ↔ HasDriver left name port ∨ HasDriver right name port := by
  simp [HasDriver, or_and_right, exists_or]

@[simp] theorem hasDriver_ite (condition : Prop) [Decidable condition]
    (left right : List Wire) (name : String) (port : Nat) :
    HasDriver (if condition then left else right) name port ↔
      if condition then HasDriver left name port else HasDriver right name port := by
  split <;> rfl

/-- Nonempty directed path through actual generated edges. Endpoint port
validity is established independently by `generated_wire_endpoints`. -/
inductive GraphPath (wires : List Wire) : String → String → Prop where
  | edge {source target : String} {sourcePort targetPort : Nat}
      (member : Wire.mk source sourcePort target targetPort ∈ wires) :
      GraphPath wires source target
  | trans {source via target : String}
      (first : GraphPath wires source via) (second : GraphPath wires via target) :
      GraphPath wires source target

/-- An actual output node, a concrete wire with an existing source port, and
a nonempty path from an actual public input. -/
def PublicOutputDriven (graph : Graph) (name : String) : Prop :=
  ∃ ordinal wire,
    Node.mk name (.output ordinal) ∈ graph.nodes ∧ wire ∈ graph.wires ∧
    wire.target = name ∧ wire.targetPort = 1 ∧
    SourcePort graph.nodes wire.source wire.sourcePort ∧
    ∃ input ∈ graph.inputs, GraphPath graph.wires input name

theorem sourcePort_mono {small large : List Node}
    (included : ∀ n ∈ small, n ∈ large) {name : String} {port : Nat}
    (valid : SourcePort small name port) : SourcePort large name port := by
  obtain ⟨node, member, sameName, positive, bounded⟩ := valid
  exact ⟨node, included _ member, sameName, positive, bounded⟩

theorem targetPort_mono {small large : List Node}
    (included : ∀ n ∈ small, n ∈ large) {name : String} {port : Nat}
    (valid : TargetPort small name port) : TargetPort large name port := by
  obtain ⟨node, member, sameName, positive, bounded⟩ := valid
  exact ⟨node, included _ member, sameName, positive, bounded⟩

theorem wireConnected_mono {small large : List Node}
    (included : ∀ n ∈ small, n ∈ large) {wire : Wire}
    (valid : WireConnected small wire) : WireConnected large wire :=
  ⟨sourcePort_mono included valid.1, targetPort_mono included valid.2⟩

theorem hasDriver_mono {small large : List Wire}
    (included : ∀ w ∈ small, w ∈ large) {name : String} {port : Nat}
    (driver : HasDriver small name port) : HasDriver large name port := by
  obtain ⟨wire, member, target, targetPort⟩ := driver
  exact ⟨wire, included _ member, target, targetPort⟩

theorem graphPath_mono {small large : List Wire}
    (included : ∀ w ∈ small, w ∈ large) {source target : String}
    (path : GraphPath small source target) : GraphPath large source target := by
  induction path with
  | edge member => exact .edge (included _ member)
  | trans _ _ first second => exact .trans first second

theorem successful_lane_index_bound (p : Params) (r : Resolved) (lane : Lane)
    (success : resolve p = .ok (some r)) (member : lane ∈ r.lanes) :
    lane.index < r.lanes.length := by
  have included : lane.index ∈ r.lanes.map Lane.index :=
    List.mem_map.mpr ⟨lane, member, rfl⟩
  rw [successful_resolve_lane_order p r success] at included
  exact List.mem_range.mp included

theorem successful_lane_at (p : Params) (r : Resolved) (index : Nat)
    (success : resolve p = .ok (some r)) (inside : index < r.lanes.length) :
    ∃ lane ∈ r.lanes, lane.index = index := by
  have included : index ∈ r.lanes.map Lane.index := by
    rw [successful_resolve_lane_order p r success]
    exact List.mem_range.mpr inside
  exact List.mem_map.mp included

theorem successful_lane_field_bounds (p : Params) (r : Resolved) (lane : Lane)
    (success : resolve p = .ok (some r)) (member : lane ∈ r.lanes) :
    lane.portA < r.fieldsA.length ∧ lane.portB < r.fieldsB.length ∧
    lane.portC < r.fieldsC.length := by
  have fields := successful_resolve_fields p r success lane member
  exact ⟨(List.getElem?_eq_some_iff.mp fields.1).1,
    (List.getElem?_eq_some_iff.mp fields.2.1).1,
    (List.getElem?_eq_some_iff.mp fields.2.2).1⟩

end Casper.BusMaddsub
