/-
Source-order graph expansion for cross_multiplier_init.m (6989d899ee09873333fdad1b6c182869bcfa027f),
lines 51--195. The model exposes the initializer's exact row/lane identity,
all widened parameter expressions, and complete child wiring.
-/
import CasperLean.Blocks.CrossMultiplierConfig

namespace Casper.Blocks.CrossMultiplier

def PairInRange (streams i j : Nat) : Prop := i ≤ j ∧ j < streams

/-- Remaining row lengths are n,n-1,...,1; row i uses y=i+d. -/
def pairRows (first : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | n+1 => (List.range (n+1)).map (fun d => (first, first+d)) ++ pairRows (first+1) n

def pairs (streams : Nat) : List (Nat × Nat) := pairRows 0 streams

theorem pairRows_membership (first n i j : Nat) :
    (i,j) ∈ pairRows first n ↔ first ≤ i ∧ i ≤ j ∧ j < first+n := by
  induction n generalizing first with
  | zero => simp [pairRows]; omega
  | succ n ih =>
    constructor
    · intro h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨d, hd, he⟩ := List.mem_map.mp h
        have hd' := List.mem_range.mp hd
        cases he
        omega
      · have hh := (ih (first+1)).mp h
        omega
    · intro h
      apply List.mem_append.mpr
      by_cases he : i = first
      · left
        apply List.mem_map.mpr
        refine ⟨j-first, List.mem_range.mpr (by omega), ?_⟩
        apply Prod.ext <;> simp_all
      · right
        apply (ih (first+1)).mpr
        omega

theorem pairs_membership (streams i j : Nat) :
    (i,j) ∈ pairs streams ↔ PairInRange streams i j := by
  simpa [pairs, PairInRange] using pairRows_membership 0 streams i j

/-- Iteration identity is independent of sample payloads. -/
theorem source_iteration_injective (i d i' d' : Nat)
    (h : (i,i+d) = (i',i'+d')) : i = i' ∧ d = d' := by
  have hi := congrArg Prod.fst h
  have hj := congrArg Prod.snd h
  dsimp only at hi hj
  omega

theorem map_nodup_injective {α β : Type} (f : α → β) (l : List α)
    (hl : l.Nodup) (hf : Function.Injective f) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rcases List.nodup_cons.mp hl with ⟨ha, ht⟩
    apply List.nodup_cons.mpr
    constructor
    · intro h
      obtain ⟨b, hb, he⟩ := List.mem_map.mp h
      have hba := hf he
      subst b
      exact ha hb
    · exact ih ht

theorem append_nodup_disjoint {α : Type} (a b : List α) (ha : a.Nodup)
    (hb : b.Nodup) (hd : ∀ x ∈ a, x ∉ b) : (a++b).Nodup := by
  induction a with
  | nil => simpa using hb
  | cons x xs ih =>
    rcases List.nodup_cons.mp ha with ⟨hx, ht⟩
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hx hm
      · exact hd x (by simp) hm
    · exact ih ht (by intro y hy; exact hd y (by simp [hy]))

theorem pairRows_nodup (first n : Nat) : (pairRows first n).Nodup := by
  induction n generalizing first with
  | zero => simp [pairRows]
  | succ n ih =>
    apply append_nodup_disjoint
    · apply map_nodup_injective _ _ List.nodup_range
      intro a b h
      have hh := congrArg Prod.snd h
      dsimp only at hh
      omega
    · exact ih (first+1)
    · intro p hp ht
      obtain ⟨d, _, he⟩ := List.mem_map.mp hp
      subst p
      have hh := (pairRows_membership (first+1) n first (first+d)).mp ht
      omega

theorem pairs_unique (streams : Nat) : (pairs streams).Nodup := pairRows_nodup 0 streams

def pairCount : Nat → Nat
  | 0 => 0
  | n+1 => n+1+pairCount n

theorem pairRows_length (first n : Nat) : (pairRows first n).length = pairCount n := by
  induction n generalizing first with
  | zero => rfl
  | succ n ih => simp [pairRows, pairCount, ih]

theorem pairs_length (streams : Nat) : (pairs streams).length = pairCount streams :=
  pairRows_length 0 streams

theorem pairCount_twice (streams : Nat) : 2*pairCount streams = streams*(streams+1) := by
  induction streams with
  | zero => rfl
  | succ n ih =>
    simp only [pairCount, Nat.mul_add, Nat.add_mul] at *
    omega

/-- The initializer's offset/aggregation after preceding rows. -/
def rowOffset (streams : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => rowOffset streams i + (streams-i)

def outputPort (streams i j : Nat) : Nat := 2 + rowOffset streams i + (j-i)

theorem rowOffset_monotone (streams i j : Nat) (h : i ≤ j) :
    rowOffset streams i ≤ rowOffset streams j := by
  induction j with
  | zero =>
    have hi : i=0 := by omega
    subst i
    exact Nat.le_refl _
  | succ j ih =>
    by_cases he : i=j+1
    · subst i; exact Nat.le_refl _
    · have hh := ih (by omega)
      simp only [rowOffset]
      omega

theorem outputPort_row_order (streams i j i' j' : Nat)
    (hp : PairInRange streams i j) (hq : PairInRange streams i' j') (hr : i < i') :
    outputPort streams i j < outputPort streams i' j' := by
  have hm := rowOffset_monotone streams (i+1) i' (by omega)
  simp only [rowOffset] at hm
  unfold PairInRange at hp hq
  unfold outputPort
  omega

theorem outputPort_unique (streams i j i' j' : Nat)
    (hp : PairInRange streams i j) (hq : PairInRange streams i' j')
    (h : outputPort streams i j = outputPort streams i' j') : i=i' ∧ j=j' := by
  have hr : i=i' := by
    by_contra hn
    by_cases hl : i<i'
    · have hh := outputPort_row_order streams i j i' j' hp hq hl
      omega
    · have hh := outputPort_row_order streams i' j' i j hq hp (by omega)
      omega
  subst i'
  unfold PairInRange at hp hq
  unfold outputPort at h
  exact ⟨rfl, by omega⟩

theorem outputPort_within_row (streams i j j' : Nat)
    (hp : PairInRange streams i j) (hq : PairInRange streams i j') (h : j<j') :
    outputPort streams i j < outputPort streams i j' := by
  unfold PairInRange at hp hq
  unfold outputPort
  omega

inductive Node
  | syncIn | syncDelay | syncOut
  | dataIn (stream : Nat) | unpack (stream : Nat) | split (stream lane : Nat)
  | mult (left right lane : Nat) | fanout (left right lane channel : Nat)
  | convert (left right lane : Nat) (imag : Bool)
  | combine (left right lane : Nat) | pack (left right : Nat) | dataOut (left right : Nat)
  deriving DecidableEq, Repr

def pairSuffix (i j : Nat) : String := toString i ++ "_" ++ toString (j-i)
def laneSuffix (i j k : Nat) : String := pairSuffix i j ++ "_" ++ toString k

def Node.name : Node → String
  | .syncIn => "sync_in" | .syncDelay => "sync_delay" | .syncOut => "sync_out"
  | .dataIn i => "din" ++ toString i
  | .unpack i => "unpack" ++ toString i
  | .split i k => "c_to_ri" ++ toString i ++ "_" ++ toString k
  | .mult i j k => "cmult" ++ laneSuffix i j k
  | .fanout i j k q => "delay" ++ laneSuffix i j k ++ "_" ++ toString q
  | .convert i j k imag => "cvrt" ++ laneSuffix i j k ++ (if imag then "_imag" else "_real")
  | .combine i j k => "ri_to_c" ++ laneSuffix i j k
  | .pack i j => "pack" ++ pairSuffix i j
  | .dataOut i j => "din" ++ toString i ++ "_x_din" ++ toString j ++ "*"

inductive BlockPrim
  | inport (port : Nat) | outport (port : Nat) | delay (latency : Nat)
  | busExpand (count width : Nat) | splitComplex (width : Nat) (point : Int)
  | conjugate (multLatency addLatency : Nat)
  | convert (config : Casper.ConvertOfFamily.Config)
  | combineComplex | busCreate (count : Nat)
  deriving DecidableEq, Repr

def BlockPrim.sourceBlock : BlockPrim → String
  | .inport _ => "built-in/inport" | .outport _ => "built-in/outport"
  | .delay _ => "xbsIndex_r4/Delay"
  | .busExpand .. => "casper_library_flow_control/bus_expand"
  | .splitComplex .. => "casper_library_misc/c_to_ri"
  | .conjugate .. => "casper_library_multipliers/cmult_4bit_hdl*"
  | .convert _ => "casper_library_misc/convert_of"
  | .combineComplex => "casper_library_misc/ri_to_c"
  | .busCreate _ => "casper_library_flow_control/bus_create"

def primitive (c : Config) : Node → BlockPrim
  | .syncIn => .inport 1 | .syncDelay => .delay c.latency | .syncOut => .outport 1
  | .dataIn i => .inport (i+2)
  | .unpack _ => .busExpand c.aggregation (2*c.inputWidth)
  | .split .. => .splitComplex c.inputWidth c.inputPoint
  | .mult .. => .conjugate c.multLatency c.addLatency
  | .fanout .. => .delay 1
  | .convert .. => .convert c.convertConfig
  | .combine .. => .combineComplex
  | .pack .. => .busCreate c.aggregation
  | .dataOut i j => .outport (outputPort c.streams i j)

/-- Only explicitly set parent parameters at `6989d899e` (including `double(...)` widening).
Vendor defaults are not fabricated. -/
def parameterExpressions : Node → List (String × String)
  | .syncIn | .syncOut => [("Port", "1")]
  | .syncDelay => [("latency", "double(mult_latency)+double(add_latency)+1+double(conv_latency)")]
  | .dataIn i => [("Port", toString (i+2))]
  | .unpack _ => [("mode", "divisions of equal size"), ("outputNum", "double(aggregation)"),
      ("outputWidth", "double(bit_width_in)*2"), ("outputBinaryPt", "0"), ("outputArithmeticType", "0")]
  | .split .. => [("n_bits", "bit_width_in"), ("bin_pt", "binary_point_in")]
  | .mult .. => [("mult_latency", "mult_latency"), ("add_latency", "add_latency")]
  | .fanout .. => [("latency", "1")]
  | .convert .. => [("bit_width_i", "bit_width_in*2+1"), ("binary_point_i", "binary_point_in*2"),
      ("bit_width_o", "bit_width_out"), ("binary_point_o", "binary_point_out"),
      ("overflow", "overflow"), ("quantization", "quantisation"), ("csp_latency", "conv_latency")]
  | .combine .. => []
  | .pack .. => [("inputNum", "double(aggregation)")]
  | .dataOut .. => [("Port", "(offset/aggregation)+mult+2")]

def laneNodes (i j k : Nat) : List Node :=
  [.mult i j k, .fanout i j k 0, .fanout i j k 1, .fanout i j k 2, .fanout i j k 3,
   .convert i j k false, .convert i j k true, .combine i j k]

def inputNodes (c : Config) (i : Nat) : List Node :=
  [.dataIn i, .unpack i] ++ (List.range c.aggregation).map (Node.split i)

def pairNodes (c : Config) (p : Nat × Nat) : List Node :=
  [.pack p.1 p.2, .dataOut p.1 p.2] ++
    (List.range c.aggregation).flatMap (laneNodes p.1 p.2)

def nodes (c : Config) : List Node :=
  ([.syncIn, .syncDelay, .syncOut] ++
  (List.range c.streams).flatMap (inputNodes c)) ++ (pairs c.streams).flatMap (pairNodes c)

structure Wire where
  src : Node
  srcPort : Nat
  dst : Node
  dstPort : Nat
  deriving DecidableEq, Repr

def syncWires : List Wire :=
  [⟨.syncIn, 1, .syncDelay, 1⟩, ⟨.syncDelay, 1, .syncOut, 1⟩]

def inputWires (c : Config) (i : Nat) : List Wire :=
  [⟨.dataIn i, 1, .unpack i, 1⟩] ++
  (List.range c.aggregation).map (fun k => ⟨.unpack i, k+1, .split i k, 1⟩)

def laneWires (i j k : Nat) : List Wire :=
  [⟨.split i k, 1, .fanout i j k 0, 1⟩, ⟨.fanout i j k 0, 1, .mult i j k, 1⟩,
   ⟨.split i k, 2, .fanout i j k 1, 1⟩, ⟨.fanout i j k 1, 1, .mult i j k, 2⟩,
   ⟨.split j k, 1, .fanout i j k 2, 1⟩, ⟨.fanout i j k 2, 1, .mult i j k, 3⟩,
   ⟨.split j k, 2, .fanout i j k 3, 1⟩, ⟨.fanout i j k 3, 1, .mult i j k, 4⟩,
   ⟨.mult i j k, 1, .convert i j k false, 1⟩,
   ⟨.mult i j k, 2, .convert i j k true, 1⟩,
   ⟨.convert i j k false, 1, .combine i j k, 1⟩,
   ⟨.convert i j k true, 1, .combine i j k, 2⟩,
   ⟨.combine i j k, 1, .pack i j, k+1⟩]

def pairWires (c : Config) (p : Nat × Nat) : List Wire :=
  [⟨.pack p.1 p.2, 1, .dataOut p.1 p.2, 1⟩] ++
  (List.range c.aggregation).flatMap (laneWires p.1 p.2)

def wires (c : Config) : List Wire :=
  (syncWires ++ (List.range c.streams).flatMap (inputWires c)) ++
    (pairs c.streams).flatMap (pairWires c)

structure Drawing where
  blocks : List (Node × BlockPrim)
  wires : List Wire

def drawing (c : Config) : Drawing where
  blocks := (nodes c).map (fun n => (n, primitive c n))
  wires := wires c

theorem flatMap_length_constant {α β : Type} (l : List α) (f : α → List β) (n : Nat)
    (h : ∀ a ∈ l, (f a).length = n) : (l.flatMap f).length = l.length*n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have ht := ih (by intro b hb; exact h b (by simp [hb]))
    simp [ha, ht, Nat.add_mul, Nat.add_comm]

theorem inputNodes_length (c : Config) (i : Nat) :
    (inputNodes c i).length = 2+c.aggregation := by
  simp [inputNodes]
  omega

theorem pairNodes_length (c : Config) (p : Nat × Nat) :
    (pairNodes c p).length = 2+c.aggregation*8 := by
  have h := flatMap_length_constant (List.range c.aggregation) (laneNodes p.1 p.2) 8
    (by intros; rfl)
  simp [pairNodes, h]
  omega

theorem graph_block_count (c : Config) :
    (drawing c).blocks.length =
      3 + c.streams*(2+c.aggregation) + pairCount c.streams*(2+c.aggregation*8) := by
  have hi := flatMap_length_constant (List.range c.streams) (inputNodes c) (2+c.aggregation)
    (by intro i _; exact inputNodes_length c i)
  have hp := flatMap_length_constant (pairs c.streams) (pairNodes c) (2+c.aggregation*8)
    (by intro p _; exact pairNodes_length c p)
  simp [drawing, nodes, hi, hp, pairs_length]
  omega

theorem inputWires_length (c : Config) (i : Nat) :
    (inputWires c i).length = 1+c.aggregation := by
  simp [inputWires]
  omega

theorem pairWires_length (c : Config) (p : Nat × Nat) :
    (pairWires c p).length = 1+c.aggregation*13 := by
  have h := flatMap_length_constant (List.range c.aggregation) (laneWires p.1 p.2) 13
    (by intros; rfl)
  simp [pairWires, h]
  omega

theorem graph_wire_count (c : Config) :
    (drawing c).wires.length =
      2 + c.streams*(1+c.aggregation) + pairCount c.streams*(1+c.aggregation*13) := by
  have hi := flatMap_length_constant (List.range c.streams) (inputWires c) (1+c.aggregation)
    (by intro i _; exact inputWires_length c i)
  have hp := flatMap_length_constant (pairs c.streams) (pairWires c) (1+c.aggregation*13)
    (by intro p _; exact pairWires_length c p)
  simp [drawing, wires, syncWires, hi, hp, pairs_length]
  omega

theorem lane_node_present (c : Config) (i j k : Nat) (hp : PairInRange c.streams i j)
    (hk : k<c.aggregation) (n : Node) (hn : n ∈ laneNodes i j k) : n ∈ nodes c := by
  apply List.mem_append.mpr
  right
  apply List.mem_flatMap.mpr
  refine ⟨(i,j), (pairs_membership c.streams i j).mpr hp, ?_⟩
  apply List.mem_append.mpr
  right
  exact List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, hn⟩

theorem lane_wire_present (c : Config) (i j k : Nat) (hp : PairInRange c.streams i j)
    (hk : k<c.aggregation) (w : Wire) (hw : w ∈ laneWires i j k) : w ∈ (drawing c).wires := by
  apply List.mem_append.mpr
  right
  apply List.mem_flatMap.mpr
  refine ⟨(i,j), (pairs_membership c.streams i j).mpr hp, ?_⟩
  apply List.mem_append.mpr
  right
  exact List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, hw⟩

theorem source_child_composition (c : Config) (i j k : Nat)
    (hp : PairInRange c.streams i j) (hk : k<c.aggregation) :
    (.mult i j k, .conjugate c.multLatency c.addLatency) ∈ (drawing c).blocks ∧
    (.convert i j k false, .convert c.convertConfig) ∈ (drawing c).blocks ∧
    (.convert i j k true, .convert c.convertConfig) ∈ (drawing c).blocks ∧
    (∀ q<4, (.fanout i j k q, .delay 1) ∈ (drawing c).blocks) := by
  have hm (n : Node) (hn : n ∈ laneNodes i j k) :
      (n, primitive c n) ∈ (drawing c).blocks :=
    List.mem_map.mpr ⟨n, lane_node_present c i j k hp hk n hn, rfl⟩
  refine ⟨hm _ (by simp [laneNodes]), hm _ (by simp [laneNodes]),
    hm _ (by simp [laneNodes]), ?_⟩
  intro q hq
  have hcases : q=0 ∨ q=1 ∨ q=2 ∨ q=3 := by omega
  rcases hcases with h|h|h|h <;> subst q <;> exact hm _ (by simp [laneNodes])

theorem exact_conjugating_child (c : Config) (i j k : Nat) :
    (primitive c (.mult i j k)).sourceBlock = "casper_library_multipliers/cmult_4bit_hdl*" ∧
    parameterExpressions (.mult i j k) =
      [("mult_latency", "mult_latency"), ("add_latency", "add_latency")] := ⟨rfl,rfl⟩

theorem four_component_wiring (c : Config) (i j k : Nat)
    (hp : PairInRange c.streams i j) (hk : k<c.aggregation) :
    (⟨.split i k, 1, .fanout i j k 0, 1⟩ : Wire) ∈ (drawing c).wires ∧
    (⟨.split i k, 2, .fanout i j k 1, 1⟩ : Wire) ∈ (drawing c).wires ∧
    (⟨.split j k, 1, .fanout i j k 2, 1⟩ : Wire) ∈ (drawing c).wires ∧
    (⟨.split j k, 2, .fanout i j k 3, 1⟩ : Wire) ∈ (drawing c).wires := by
  exact ⟨lane_wire_present c i j k hp hk _ (by simp [laneWires]),
    lane_wire_present c i j k hp hk _ (by simp [laneWires]),
    lane_wire_present c i j k hp hk _ (by simp [laneWires]),
    lane_wire_present c i j k hp hk _ (by simp [laneWires])⟩

theorem source_pair_order_witness :
    pairs 3 = [(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)] ∧
    outputPort 3 0 2 = 4 ∧ outputPort 3 1 1 = 5 := by decide

theorem empty_graph (c : Config) (h : c.streams=0) :
    (drawing c).blocks = [(.syncIn,.inport 1),(.syncDelay,.delay c.latency),(.syncOut,.outport 1)] ∧
    (drawing c).wires = syncWires := by
  simp [drawing, nodes, wires, pairs, pairRows, h, primitive]


/-- Independent connection specification for each generated node input.
It does not search the generated wire list. -/
def sourceDriver : Node → Nat → Option (Node × Nat)
  | .syncIn, _ | .dataIn _, _ => none
  | .syncDelay, 1 => some (.syncIn, 1)
  | .syncOut, 1 => some (.syncDelay, 1)
  | .unpack i, 1 => some (.dataIn i, 1)
  | .split i k, 1 => some (.unpack i, k+1)
  | .fanout i _ k 0, 1 => some (.split i k, 1)
  | .fanout i _ k 1, 1 => some (.split i k, 2)
  | .fanout _ j k 2, 1 => some (.split j k, 1)
  | .fanout _ j k 3, 1 => some (.split j k, 2)
  | .mult i j k, 1 => some (.fanout i j k 0, 1)
  | .mult i j k, 2 => some (.fanout i j k 1, 1)
  | .mult i j k, 3 => some (.fanout i j k 2, 1)
  | .mult i j k, 4 => some (.fanout i j k 3, 1)
  | .convert i j k imag, 1 => some (.mult i j k, if imag then 2 else 1)
  | .combine i j k, 1 => some (.convert i j k false, 1)
  | .combine i j k, 2 => some (.convert i j k true, 1)
  | .pack i j, p+1 => some (.combine i j p, 1)
  | .dataOut i j, 1 => some (.pack i j, 1)
  | _, _ => none

theorem sync_wire_driver (w : Wire) (h : w ∈ syncWires) :
    sourceDriver w.dst w.dstPort = some (w.src,w.srcPort) := by
  simp only [syncWires, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with h|h <;> subst w <;> rfl

theorem input_wire_driver (c : Config) (i : Nat) (w : Wire) (h : w ∈ inputWires c i) :
    sourceDriver w.dst w.dstPort = some (w.src,w.srcPort) := by
  rcases List.mem_append.mp h with h|h
  · have he : w = ⟨.dataIn i,1,.unpack i,1⟩ := by simpa using h
    subst w
    rfl
  · obtain ⟨k, _, he⟩ := List.mem_map.mp h
    subst w
    rfl

theorem lane_wire_driver (i j k : Nat) (w : Wire) (h : w ∈ laneWires i j k) :
    sourceDriver w.dst w.dstPort = some (w.src,w.srcPort) := by
  simp only [laneWires, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst w <;> rfl

theorem pair_wire_driver (c : Config) (p : Nat × Nat) (w : Wire)
    (h : w ∈ pairWires c p) :
    sourceDriver w.dst w.dstPort = some (w.src,w.srcPort) := by
  rcases List.mem_append.mp h with h|h
  · have he : w = ⟨.pack p.1 p.2,1,.dataOut p.1 p.2,1⟩ := by simpa using h
    subst w
    rfl
  · obtain ⟨k, _, hw⟩ := List.mem_flatMap.mp h
    exact lane_wire_driver p.1 p.2 k w hw

/-- Every generated edge satisfies the independent endpoint specification. -/
theorem graph_topology (c : Config) (w : Wire) (hw : w ∈ (drawing c).wires) :
    sourceDriver w.dst w.dstPort = some (w.src,w.srcPort) := by
  rcases List.mem_append.mp hw with h|h
  · rcases List.mem_append.mp h with h|h
    · exact sync_wire_driver w h
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
      exact input_wire_driver c i w hi
  · obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp h
    exact pair_wire_driver c p w hp

/-- Generated nodes never have competing drivers for the same input port. -/
theorem graph_driver_unique (c : Config) (w w' : Wire)
    (hw : w ∈ (drawing c).wires) (hw' : w' ∈ (drawing c).wires)
    (hd : w.dst=w'.dst) (hp : w.dstPort=w'.dstPort) :
    w.src=w'.src ∧ w.srcPort=w'.srcPort := by
  have h := graph_topology c w hw
  have h' := graph_topology c w' hw'
  rw [hd, hp, h'] at h
  have he : (w'.src,w'.srcPort) = (w.src,w.srcPort) := Option.some.inj h
  exact ⟨(congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩

theorem input_wire_present (c : Config) (i : Nat) (hi : i<c.streams)
    (w : Wire) (hw : w ∈ inputWires c i) : w ∈ (drawing c).wires := by
  apply List.mem_append.mpr
  left
  apply List.mem_append.mpr
  right
  exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hw⟩

theorem output_wire_present (c : Config) (i j : Nat) (hp : PairInRange c.streams i j) :
    (⟨.pack i j,1,.dataOut i j,1⟩ : Wire) ∈ (drawing c).wires := by
  apply List.mem_append.mpr
  right
  apply List.mem_flatMap.mpr
  refine ⟨(i,j), (pairs_membership c.streams i j).mpr hp, ?_⟩
  apply List.mem_append.mpr
  left
  simp

/-- Full data path: both public buses reach their lane splitters, every one of
the thirteen lane edges exists, and the resulting bus reaches the named output.
Together with graph_topology/graph_driver_unique this is a structural bridge to
the staged child execution, without assuming a child correctness proposition. -/
theorem complete_data_path (c : Config) (i j k : Nat)
    (hp : PairInRange c.streams i j) (hk : k<c.aggregation) :
    (⟨.dataIn i,1,.unpack i,1⟩ : Wire) ∈ (drawing c).wires ∧
    (⟨.dataIn j,1,.unpack j,1⟩ : Wire) ∈ (drawing c).wires ∧
    (⟨.unpack i,k+1,.split i k,1⟩ : Wire) ∈ (drawing c).wires ∧
    (⟨.unpack j,k+1,.split j k,1⟩ : Wire) ∈ (drawing c).wires ∧
    (∀ w ∈ laneWires i j k, w ∈ (drawing c).wires) ∧
    (⟨.pack i j,1,.dataOut i j,1⟩ : Wire) ∈ (drawing c).wires := by
  have hi : i<c.streams := by unfold PairInRange at hp; omega
  have hj : j<c.streams := hp.2
  refine ⟨input_wire_present c i hi _ ?_, input_wire_present c j hj _ ?_,
    input_wire_present c i hi _ ?_, input_wire_present c j hj _ ?_,
    ?_, output_wire_present c i j hp⟩
  · simp [inputWires]
  · simp [inputWires]
  · apply List.mem_append.mpr
    right
    exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
  · apply List.mem_append.mpr
    right
    exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
  · intro w hw
    exact lane_wire_present c i j k hp hk w hw


/-- Source accumulator before division by aggregation at output-port creation. -/
def sourceOffset (streams aggregation : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => sourceOffset streams aggregation i + (streams-i)*aggregation

theorem source_offset_factor (streams aggregation i : Nat) :
    sourceOffset streams aggregation i = rowOffset streams i * aggregation := by
  induction i with
  | zero => simp [sourceOffset, rowOffset]
  | succ i ih => simp [sourceOffset, rowOffset, ih, Nat.add_mul]

/-- The exact offset/aggregation expression in line 186 gives the represented
port number whenever the earlier bus_expand guard has admitted aggregation. -/
theorem source_output_number (streams aggregation i d : Nat) (ha : 0<aggregation) :
    sourceOffset streams aggregation i / aggregation + d + 2 =
      outputPort streams i (i+d) := by
  rw [source_offset_factor, Nat.mul_div_cancel _ ha]
  simp [outputPort, Nat.add_comm, Nat.add_left_comm]


theorem pairCount_formula (streams : Nat) :
    pairCount streams = streams*(streams+1)/2 := by
  have h := pairCount_twice streams
  omega

/-- Empty source expansion uses the raw resolved total delay, independently of
unused data-stage parameters. -/
def syncDrawing (latency : Nat) : Drawing where
  blocks := [(.syncIn,.inport 1),(.syncDelay,.delay latency),(.syncOut,.outport 1)]
  wires := syncWires

theorem sync_drawing_contract (latency : Nat) :
    (syncDrawing latency).blocks.length = 3 ∧
    (syncDrawing latency).wires.length = 2 ∧
    (∀ w ∈ (syncDrawing latency).wires,
      sourceDriver w.dst w.dstPort = some (w.src,w.srcPort)) := by
  exact ⟨rfl,rfl,fun w hw => sync_wire_driver w hw⟩


theorem input_node_present (c : Config) (i : Nat) (hi : i<c.streams)
    (n : Node) (hn : n ∈ inputNodes c i) : n ∈ nodes c := by
  apply List.mem_append.mpr
  left
  apply List.mem_append.mpr
  right
  exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hn⟩

theorem pair_node_present (c : Config) (i j : Nat) (hp : PairInRange c.streams i j)
    (n : Node) (hn : n ∈ pairNodes c (i,j)) : n ∈ nodes c := by
  apply List.mem_append.mpr
  right
  exact List.mem_flatMap.mpr ⟨(i,j), (pairs_membership c.streams i j).mpr hp, hn⟩

/-- Every node used by a complete source data path is actually generated.
This also supplies input/unpack/split/pack/output nodes, not only arithmetic
children, for every legal pair and lane. -/
theorem complete_node_path (c : Config) (i j k : Nat)
    (hp : PairInRange c.streams i j) (hk : k<c.aggregation) :
    ∀ n ∈ ([.dataIn i,.unpack i,.split i k,.dataIn j,.unpack j,.split j k,
      .pack i j,.dataOut i j] ++ laneNodes i j k : List Node), n ∈ nodes c := by
  have hi : i<c.streams := by unfold PairInRange at hp; omega
  have hj : j<c.streams := hp.2
  have split_mem (r : Nat) : Node.split r k ∈ inputNodes c r := by
    apply List.mem_append.mpr
    right
    exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
  intro n hn
  rcases List.mem_append.mp hn with h|h
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with h|h|h|h|h|h|h|h <;> subst n
    · exact input_node_present c i hi _ (by simp [inputNodes])
    · exact input_node_present c i hi _ (by simp [inputNodes])
    · exact input_node_present c i hi _ (split_mem i)
    · exact input_node_present c j hj _ (by simp [inputNodes])
    · exact input_node_present c j hj _ (by simp [inputNodes])
    · exact input_node_present c j hj _ (split_mem j)
    · exact pair_node_present c i j hp _ (by simp [pairNodes])
    · exact pair_node_present c i j hp _ (by simp [pairNodes])
  · exact lane_node_present c i j k hp hk n h

/-- All source path nodes occur with their actual primitive arguments. -/
theorem complete_primitive_path (c : Config) (i j k : Nat)
    (hp : PairInRange c.streams i j) (hk : k<c.aggregation) :
    ∀ n ∈ ([.dataIn i,.unpack i,.split i k,.dataIn j,.unpack j,.split j k,
      .pack i j,.dataOut i j] ++ laneNodes i j k : List Node),
      (n, primitive c n) ∈ (drawing c).blocks := by
  intro n hn
  exact List.mem_map.mpr ⟨n, complete_node_path c i j k hp hk n hn, rfl⟩


/-- Source enumeration is strictly increasing in its public output ports.
The relation concerns indices, so equal data values cannot conceal reordering. -/
theorem pairRows_ports_ordered (streams first n : Nat) (h : first+n≤streams) :
    (pairRows first n).Pairwise (fun p q =>
      outputPort streams p.1 p.2 < outputPort streams q.1 q.2) := by
  induction n generalizing first with
  | zero => simp [pairRows]
  | succ n ih =>
    apply List.pairwise_append.mpr
    refine ⟨?_, ih (first+1) (by omega), ?_⟩
    · rw [List.pairwise_map]
      apply List.Pairwise.imp _ List.pairwise_lt_range
      intro d d' hd
      simpa [outputPort] using
        Nat.add_lt_add_left hd (2+rowOffset streams first)
    · intro p hp q hq
      obtain ⟨d, hd, he⟩ := List.mem_map.mp hp
      have hd' := List.mem_range.mp hd
      subst p
      have ht := (pairRows_membership (first+1) n q.1 q.2).mp hq
      apply outputPort_row_order
      · unfold PairInRange
        omega
      · unfold PairInRange
        omega
      · omega

theorem pairs_ports_ordered (streams : Nat) :
    (pairs streams).Pairwise (fun p q =>
      outputPort streams p.1 p.2 < outputPort streams q.1 q.2) :=
  pairRows_ports_ordered streams 0 streams (by omega)

/-- Direct compilation-failure contract pinning every generated node name. -/
theorem node_names_exact (n : Node) :
    n.name = match n with
      | .syncIn => "sync_in" | .syncDelay => "sync_delay" | .syncOut => "sync_out"
      | .dataIn i => "din" ++ toString i
      | .unpack i => "unpack" ++ toString i
      | .split i k => "c_to_ri" ++ toString i ++ "_" ++ toString k
      | .mult i j k => "cmult" ++ toString i ++ "_" ++ toString (j-i) ++ "_" ++ toString k
      | .fanout i j k q => "delay" ++ toString i ++ "_" ++ toString (j-i) ++ "_" ++ toString k ++ "_" ++ toString q
      | .convert i j k imag => "cvrt" ++ toString i ++ "_" ++ toString (j-i) ++ "_" ++ toString k ++ (if imag then "_imag" else "_real")
      | .combine i j k => "ri_to_c" ++ toString i ++ "_" ++ toString (j-i) ++ "_" ++ toString k
      | .pack i j => "pack" ++ toString i ++ "_" ++ toString (j-i)
      | .dataOut i j => "din" ++ toString i ++ "_x_din" ++ toString j ++ "*" := by
  cases n <;> rfl

/-- Direct compilation-failure contract pinning every Simulink source block path. -/
theorem primitive_source_blocks_exact (p : BlockPrim) :
    p.sourceBlock = match p with
      | .inport _ => "built-in/inport"
      | .outport _ => "built-in/outport"
      | .delay _ => "xbsIndex_r4/Delay"
      | .busExpand .. => "casper_library_flow_control/bus_expand"
      | .splitComplex .. => "casper_library_misc/c_to_ri"
      | .conjugate .. => "casper_library_multipliers/cmult_4bit_hdl*"
      | .convert _ => "casper_library_misc/convert_of"
      | .combineComplex => "casper_library_misc/ri_to_c"
      | .busCreate _ => "casper_library_flow_control/bus_create" := by
  cases p <;> rfl

/-- Direct compilation-failure contract pinning every modeled block parameter
expression (including `double(...)` widening on `sync_delay`, `unpack`, and `pack`). -/
theorem parameter_expressions_exact (n : Node) :
    parameterExpressions n = match n with
      | .syncIn | .syncOut => [("Port", "1")]
      | .syncDelay => [("latency", "double(mult_latency)+double(add_latency)+1+double(conv_latency)")]
      | .dataIn i => [("Port", toString (i+2))]
      | .unpack _ => [("mode", "divisions of equal size"), ("outputNum", "double(aggregation)"),
          ("outputWidth", "double(bit_width_in)*2"), ("outputBinaryPt", "0"), ("outputArithmeticType", "0")]
      | .split .. => [("n_bits", "bit_width_in"), ("bin_pt", "binary_point_in")]
      | .mult .. => [("mult_latency", "mult_latency"), ("add_latency", "add_latency")]
      | .fanout .. => [("latency", "1")]
      | .convert .. => [("bit_width_i", "bit_width_in*2+1"), ("binary_point_i", "binary_point_in*2"),
          ("bit_width_o", "bit_width_out"), ("binary_point_o", "binary_point_out"),
          ("overflow", "overflow"), ("quantization", "quantisation"), ("csp_latency", "conv_latency")]
      | .combine .. => []
      | .pack .. => [("inputNum", "double(aggregation)")]
      | .dataOut .. => [("Port", "(offset/aggregation)+mult+2")] := by
  cases n <;> rfl

/-- Direct compilation-failure contract pinning every node's primitive instantiation. -/
theorem primitive_map_exact (c : Config) (n : Node) :
    primitive c n = match n with
      | .syncIn => .inport 1 | .syncDelay => .delay c.latency | .syncOut => .outport 1
      | .dataIn i => .inport (i+2)
      | .unpack _ => .busExpand c.aggregation (2*c.inputWidth)
      | .split .. => .splitComplex c.inputWidth c.inputPoint
      | .mult .. => .conjugate c.multLatency c.addLatency
      | .fanout .. => .delay 1
      | .convert .. => .convert c.convertConfig
      | .combine .. => .combineComplex
      | .pack .. => .busCreate c.aggregation
      | .dataOut i j => .outport (outputPort c.streams i j) := by
  cases n <;> rfl

/-- Direct compilation-failure contract pinning the complete ordered node and
block inventories of `drawing c`. -/
theorem node_inventory_exact (c : Config) (i j k : Nat) :
    laneNodes i j k =
      [.mult i j k, .fanout i j k 0, .fanout i j k 1, .fanout i j k 2, .fanout i j k 3,
       .convert i j k false, .convert i j k true, .combine i j k] ∧
    inputNodes c i =
      [.dataIn i, .unpack i] ++ (List.range c.aggregation).map (Node.split i) ∧
    pairNodes c (i, j) =
      [.pack i j, .dataOut i j] ++ (List.range c.aggregation).flatMap (laneNodes i j) ∧
    nodes c =
      ([.syncIn, .syncDelay, .syncOut] ++
        (List.range c.streams).flatMap (inputNodes c)) ++
        (pairs c.streams).flatMap (pairNodes c) ∧
    (drawing c).blocks = (nodes c).map (fun n => (n, primitive c n)) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Direct compilation-failure contract pinning every generated wire group and
every endpoint of `sourceDriver`. -/
theorem wire_routing_exact (c : Config) (i j k : Nat) (n : Node) (p : Nat) :
    syncWires = [⟨.syncIn, 1, .syncDelay, 1⟩, ⟨.syncDelay, 1, .syncOut, 1⟩] ∧
    inputWires c i =
      [⟨.dataIn i, 1, .unpack i, 1⟩] ++
      (List.range c.aggregation).map (fun l => ⟨.unpack i, l+1, .split i l, 1⟩) ∧
    laneWires i j k =
      [⟨.split i k, 1, .fanout i j k 0, 1⟩, ⟨.fanout i j k 0, 1, .mult i j k, 1⟩,
       ⟨.split i k, 2, .fanout i j k 1, 1⟩, ⟨.fanout i j k 1, 1, .mult i j k, 2⟩,
       ⟨.split j k, 1, .fanout i j k 2, 1⟩, ⟨.fanout i j k 2, 1, .mult i j k, 3⟩,
       ⟨.split j k, 2, .fanout i j k 3, 1⟩, ⟨.fanout i j k 3, 1, .mult i j k, 4⟩,
       ⟨.mult i j k, 1, .convert i j k false, 1⟩,
       ⟨.mult i j k, 2, .convert i j k true, 1⟩,
       ⟨.convert i j k false, 1, .combine i j k, 1⟩,
       ⟨.convert i j k true, 1, .combine i j k, 2⟩,
       ⟨.combine i j k, 1, .pack i j, k+1⟩] ∧
    pairWires c (i, j) =
      [⟨.pack i j, 1, .dataOut i j, 1⟩] ++
      (List.range c.aggregation).flatMap (laneWires i j) ∧
    (drawing c).wires =
      (syncWires ++ (List.range c.streams).flatMap (inputWires c)) ++
      (pairs c.streams).flatMap (pairWires c) ∧
    sourceDriver n p = match n, p with
      | .syncIn, _ | .dataIn _, _ => none
      | .syncDelay, 1 => some (.syncIn, 1)
      | .syncOut, 1 => some (.syncDelay, 1)
      | .unpack a, 1 => some (.dataIn a, 1)
      | .split a l, 1 => some (.unpack a, l+1)
      | .fanout a _ l 0, 1 => some (.split a l, 1)
      | .fanout a _ l 1, 1 => some (.split a l, 2)
      | .fanout _ b l 2, 1 => some (.split b l, 1)
      | .fanout _ b l 3, 1 => some (.split b l, 2)
      | .mult a b l, 1 => some (.fanout a b l 0, 1)
      | .mult a b l, 2 => some (.fanout a b l 1, 1)
      | .mult a b l, 3 => some (.fanout a b l 2, 1)
      | .mult a b l, 4 => some (.fanout a b l 3, 1)
      | .convert a b l imag, 1 => some (.mult a b l, if imag then 2 else 1)
      | .combine a b l, 1 => some (.convert a b l false, 1)
      | .combine a b l, 2 => some (.convert a b l true, 1)
      | .pack a b, q+1 => some (.combine a b q, 1)
      | .dataOut a b, 1 => some (.pack a b, 1)
      | _, _ => none := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  cases n <;> cases p <;> rfl

end Casper.Blocks.CrossMultiplier

