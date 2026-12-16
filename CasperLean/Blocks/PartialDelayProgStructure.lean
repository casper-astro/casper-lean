import CasperLean.Blocks.PartialDelayProgModel

namespace CasperLean.PartialDelayProg

/-- Each constructor denotes a distinct source-generated node kind. -/
inductive Node (n : Nat) where
  | selector
  | din (i : Fin n)
  | delay (i : Fin n)
  | mux (i : Fin n)
  | dout (i : Fin n)
  deriving DecidableEq, Repr

structure Pin (n : Nat) where
  node : Node n
  port : Nat
  deriving DecidableEq, Repr

structure Edge (n : Nat) where
  source : Pin n
  target : Pin n
  deriving DecidableEq, Repr

/-- No coefficient, arithmetic, RAM, or CASPER child primitive occurs. -/
inductive Primitive where
  | input (port : Nat)
  | delay (latency : Nat) (enable reset : Bool)
  | fullPrecisionMux (inputs latency : Nat) (enable : Bool)
  | output (port : Nat)
  deriving DecidableEq, Repr

def primitive (c : Config) : Node c.lanes → Primitive
  | .selector => .input 1
  | .din i => .input ((generate c).inputPort i)
  | .delay i => .delay ((generate c).delayLatency i) false false
  | .mux i => .fullPrecisionMux c.lanes ((generate c).muxLatency i) false
  | .dout i => .output ((generate c).outputPort i)

def allNodes (c : Config) : List (Node c.lanes) :=
  .selector :: (List.finRange c.lanes).flatMap
    (fun i => [.din i, .delay i, .mux i, .dout i])

def wireNode : Wire n → Node n
  | .previous i => .delay i
  | .current i => .din i

def muxEdge (c : Config) (i s : Fin c.lanes) : Edge c.lanes :=
  ⟨⟨wireNode ((generate c).muxData i s), 1⟩, ⟨.mux i, s.val + 2⟩⟩

def laneEdges (c : Config) (i : Fin c.lanes) : List (Edge c.lanes) :=
  [⟨⟨.din i, 1⟩, ⟨.delay i, 1⟩⟩,
   ⟨⟨.selector, 1⟩, ⟨.mux i, 1⟩⟩,
   ⟨⟨.mux i, 1⟩, ⟨.dout i, 1⟩⟩] ++
  (List.finRange c.lanes).map (muxEdge c i)

def allEdges (c : Config) : List (Edge c.lanes) :=
  (List.finRange c.lanes).flatMap (laneEdges c)

theorem node_enumeration_length (c : Config) : (allNodes c).length = nodeCount c := by
  have count (xs : List (Fin c.lanes)) :
      (xs.flatMap (fun i => [Node.din i, .delay i, .mux i, .dout i])).length =
        4 * xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp [List.flatMap_cons, ih, Nat.mul_add, Nat.add_comm]
      omega
  simp [allNodes, count, nodeCount]
  omega

theorem laneEdges_length (c : Config) (i : Fin c.lanes) :
    (laneEdges c i).length = c.lanes + 3 := by
  simp [laneEdges, Nat.add_comm]
  omega

theorem edge_enumeration_length (c : Config) : (allEdges c).length = edgeCount c := by
  have count (xs : List (Fin c.lanes)) :
      (xs.flatMap (laneEdges c)).length = (c.lanes + 3) * xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp [List.flatMap_cons, laneEdges_length, ih, Nat.mul_add, Nat.add_comm]
  simp [allEdges, count, edgeCount, Nat.mul_comm]

theorem every_node_generated (c : Config) (node : Node c.lanes) : node ∈ allNodes c := by
  cases node <;> simp [allNodes, List.mem_flatMap]

theorem muxEdge_generated (c : Config) (i s : Fin c.lanes) :
    muxEdge c i s ∈ allEdges c := by
  apply List.mem_flatMap.mpr
  refine ⟨i, by simp, ?_⟩
  simp [laneEdges]

theorem delayEdge_generated (c : Config) (i : Fin c.lanes) :
    (⟨⟨Node.din i, 1⟩, ⟨Node.delay i, 1⟩⟩ : Edge c.lanes) ∈ allEdges c := by
  apply List.mem_flatMap.mpr
  exact ⟨i, by simp, by simp [laneEdges]⟩

theorem selectorEdge_generated (c : Config) (i : Fin c.lanes) :
    (⟨⟨Node.selector, 1⟩, ⟨Node.mux i, 1⟩⟩ : Edge c.lanes) ∈ allEdges c := by
  apply List.mem_flatMap.mpr
  exact ⟨i, by simp, by simp [laneEdges]⟩

theorem outputEdge_generated (c : Config) (i : Fin c.lanes) :
    (⟨⟨Node.mux i, 1⟩, ⟨Node.dout i, 1⟩⟩ : Edge c.lanes) ∈ allEdges c := by
  apply List.mem_flatMap.mpr
  exact ⟨i, by simp, by simp [laneEdges]⟩

/-- Node enumeration is exhaustive, including all port and canonical child attributes. -/
theorem primitive_inventory (c : Config) (node : Node c.lanes) :
    primitive c node = .input 1 ∨
    (∃ i : Fin c.lanes, primitive c node = .input (i.val + 2)) ∨
    primitive c node = .delay 1 false false ∨
    primitive c node = .fullPrecisionMux c.lanes c.latency false ∨
    (∃ i : Fin c.lanes, primitive c node = .output (i.val + 1)) := by
  cases node with
  | selector => exact Or.inl rfl
  | din i => exact Or.inr (Or.inl ⟨i, rfl⟩)
  | delay i => exact Or.inr (Or.inr (Or.inl rfl))
  | mux i => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | dout i => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)))

theorem complete_structure (c : Config) (i s : Fin c.lanes) :
    (allNodes c).length = 1 + 4 * c.lanes ∧
    (allEdges c).length = c.lanes * (c.lanes + 3) ∧
    muxEdge c i s ∈ allEdges c ∧
    WireContract i s ((generate c).muxData i s) ∧
    primitive c (.delay i) = .delay 1 false false ∧
    primitive c (.mux i) = .fullPrecisionMux c.lanes c.latency false := by
  exact ⟨node_enumeration_length c, edge_enumeration_length c,
    muxEdge_generated c i s, generatedWire_correct i s, rfl, rfl⟩

theorem mask_defaults_resolve : resolve maskDefaults = some ⟨4, 2⟩ := by decide

/-- Independent pin-by-pin specification, including which node drives each data pin. -/
def requiredEdge (c : Config) (i s : Fin c.lanes) : Edge c.lanes :=
  let driver : Node c.lanes :=
    if h : i.val + s.val < c.lanes then .delay ⟨i.val + s.val, h⟩
    else .din ⟨i.val + s.val - c.lanes, by omega⟩
  ⟨⟨driver, 1⟩, ⟨.mux i, s.val + 2⟩⟩

theorem previous_pin (c : Config) (i s : Fin c.lanes) (h : i.val + s.val < c.lanes) :
    muxEdge c i s = ⟨⟨.delay ⟨i.val + s.val, h⟩, 1⟩, ⟨.mux i, s.val + 2⟩⟩ := by
  simp only [muxEdge, generate, generatedWire_previous i s h, wireNode]

theorem current_pin (c : Config) (i s : Fin c.lanes) (h : c.lanes ≤ i.val + s.val) :
    muxEdge c i s = ⟨⟨.din ⟨i.val + s.val - c.lanes, by omega⟩, 1⟩, ⟨.mux i, s.val + 2⟩⟩ := by
  simp only [muxEdge, generate, generatedWire_current i s h, wireNode]

theorem exact_topology (c : Config) :
    allNodes c = .selector :: (List.finRange c.lanes).flatMap
      (fun i => [.din i, .delay i, .mux i, .dout i]) ∧
    allEdges c = (List.finRange c.lanes).flatMap (fun i =>
      [⟨⟨.din i, 1⟩, ⟨.delay i, 1⟩⟩,
       ⟨⟨.selector, 1⟩, ⟨.mux i, 1⟩⟩,
       ⟨⟨.mux i, 1⟩, ⟨.dout i, 1⟩⟩] ++
      (List.finRange c.lanes).map (requiredEdge c i)) := by
  have pins : muxEdge c = requiredEdge c := by
    funext i s
    unfold requiredEdge
    split
    · exact previous_pin c i s (by assumption)
    · exact current_pin c i s (by omega)
  exact ⟨rfl, by unfold allEdges laneEdges; rw [pins]⟩

theorem exact_primitives (c : Config) (i : Fin c.lanes) :
    primitive c .selector = .input 1 ∧
    primitive c (.din i) = .input (i.val + 2) ∧
    primitive c (.delay i) = .delay 1 false false ∧
    primitive c (.mux i) = .fullPrecisionMux c.lanes c.latency false ∧
    primitive c (.dout i) = .output (i.val + 1) := ⟨rfl, rfl, rfl, rfl, rfl⟩

end CasperLean.PartialDelayProg
