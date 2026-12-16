import CasperLean.Fixed.BusExpand.Layout

namespace Casper.Fixed.BusExpand

inductive Id where
  | bus | slice (k : Nat) | cast (k : Nat) | gateway (k : Nat) | sink (k : Nat) | out (k : Nat)
  deriving DecidableEq

/-- Both To Workspace references in the try/catch have these same properties. -/
structure Logging where
  variableName : String
  maxDataPoints : String
  decimation : Nat
  sampleTime : Int
  saveFormat : String
  fixptAsFi : Bool
  deriving DecidableEq

inductive Node where
  | input (port : Nat)
  | slice (k nbits : Nat) (upper : Int) (boolean : Bool)
  | cast (k : Nat) (forceType signed forceBP : Bool) (bp : Int)
  | gateway (k : Nat) (hdlPort : Bool)
  | sink (k : Nat) (settings : Logging)
  | output (k : Nat) (name : String) (port : Nat)
  deriving DecidableEq

def Node.id : Node → Id
  | .input _ => .bus
  | .slice k .. => .slice k
  | .cast k .. => .cast k
  | .gateway k _ => .gateway k
  | .sink k _ => .sink k
  | .output k .. => .out k

def Node.name : Node → String
  | .input _ => "bus_in"
  | .slice k .. => s!"slice{k}"
  | .cast k .. => s!"reinterpret{k}"
  | .gateway k _ => s!"gatewayOut{k}"
  | .sink k _ => s!"toWorkspace{k}"
  | .output _ n _ => n

structure Wire where
  src : Id
  sourcePort : Nat
  dst : Id
  destPort : Nat
  deriving DecidableEq

structure Graph where
  nodes : List Node
  wires : List Wire
  deriving DecidableEq

def portName (n k : Nat) : String :=
  let base := if k = 1 then "lsb_out" ++ toString k else "out" ++ toString k
  if k = n then "msb_" ++ base else base

def laneNodes (n : Nat) (s : Switches) (x : Slot) : List Node :=
  let k := x.block
  let b := decide (x.lane.kind = .boolean)
  [.slice k (nbits x.lane.width) (bit1 x.offset) b] ++
    (if b then [] else [.cast k true (decide (x.lane.kind = .signed)) true x.lane.bp]) ++
    (if s.log then [.gateway k false, .sink k ⟨s.stem ++ "_" ++ toString k,
      "inf", 1, -1, "Structure With Time", true⟩] else []) ++
    (if s.model then [.output k (portName n k) x.rank] else [])

def laneWires (s : Switches) (x : Slot) : List Wire :=
  let k := x.block
  let b := decide (x.lane.kind = .boolean)
  let src := if b then Id.slice k else Id.cast k
  [⟨.bus,1,.slice k,1⟩] ++
    (if b then [] else [⟨.slice k,1,.cast k,1⟩]) ++
    (if s.log then [⟨src,1,.gateway k,1⟩, ⟨.gateway k,1,.sink k,1⟩] else []) ++
    (if s.model then [⟨src,1,.out k,1⟩] else [])

def generatedWires (c : Config) := (layout c.lanes).flatMap (laneWires c.switches)

def generatedNodes (c : Config) : List Node :=
  let body := (layout c.lanes).flatMap (laneNodes c.lanes.length c.switches)
  if (generatedWires c).isEmpty then [] else .input 1 :: body

def draw (c : Config) : Graph := ⟨generatedNodes c, generatedWires c⟩

/- Independent specification. Each required primitive carries its unique incoming
edge. All names, settings, branches and both port indices are part of equality. -/
abbrev Step := Node × Wire

def destinations (n : Nat) (s : Switches) (k rank : Nat) (fromId : Id) : List Step :=
  let name := (if k = n then "msb_" else "") ++ (if k = 1 then "lsb_" else "") ++
              "out" ++ toString k
  let log : List Step :=
    [(.gateway k false, ⟨fromId,1,.gateway k,1⟩),
     (.sink k ⟨s!"{s.stem}_{k}","inf",1,-1,"Structure With Time",true⟩, ⟨.gateway k,1,.sink k,1⟩)]
  let port : Step := (.output k name rank, ⟨fromId,1,.out k,1⟩)
  if s.log then if s.alsoModel then log ++ [port] else log else [port]

def requiredPath (n : Nat) (s : Switches) (x : Slot) : List Step :=
  let k := x.block
  let first : Step := (.slice k x.lane.width (-(x.offset : Int)) (decide (x.lane.kind = .boolean)),
    ⟨.bus,1,.slice k,1⟩)
  if x.lane.kind = .boolean then first :: destinations n s k x.rank (.slice k)
  else first :: (.cast k true (decide (x.lane.kind = .signed)) true x.lane.bp,
       ⟨.slice k,1,.cast k,1⟩) :: destinations n s k x.rank (.cast k)

def required (c : Config) := (layout c.lanes).flatMap (requiredPath c.lanes.length c.switches)

theorem port_name (n k : Nat) : portName n k =
    (if k = n then "msb_" else "") ++ (if k = 1 then "lsb_" else "") ++ "out" ++ toString k := by
  unfold portName
  dsimp only
  split <;> split <;> simp [← String.append_assoc] <;> rfl

theorem path_correspondence (n : Nat) (s : Switches) (x : Slot)
    (hw : nbits x.lane.width = x.lane.width) (ho : bit1 x.offset = -(x.offset : Int)) :
    laneNodes n s x = (requiredPath n s x).map Prod.fst ∧
    laneWires s x = (requiredPath n s x).map Prod.snd := by
  by_cases b : x.lane.kind = .boolean <;> cases l : s.log <;> cases m : s.alsoModel <;>
    simp [laneNodes, laneWires, requiredPath, destinations, hw, ho, b, Switches.model, l, m,
      port_name] <;> rfl

theorem body_exact (c : Config) (h : Legal c.lanes) :
    (layout c.lanes).flatMap (laneNodes c.lanes.length c.switches) = (required c).map Prod.fst ∧
    generatedWires c = (required c).map Prod.snd := by
  have localPath (x : Slot) (hx : x ∈ layout c.lanes) :=
    path_correspondence c.lanes.length c.switches x (slice_arguments _ h _ hx).1
      (slice_arguments _ h _ hx).2.1
  simp only [required, generatedWires, List.map_flatMap]
  constructor
  · refine congrArg List.flatten (List.map_congr_left ?_)
    exact fun x hx => (localPath x hx).1
  · refine congrArg List.flatten (List.map_congr_left ?_)
    exact fun x hx => (localPath x hx).2

theorem body_empty (c : Config) :
    (generatedWires c).isEmpty = (layout c.lanes).isEmpty := by
  unfold generatedWires
  cases layout c.lanes <;> simp [laneWires]

/-- Whole-list equality rules out extra, missing and redirected nodes or edges.
The source has preflight checks and no hardware Assert primitive. -/
theorem graph_exact (c : Config) (h : Legal c.lanes) :
    draw c = ⟨(if (layout c.lanes).isEmpty then [] else [.input 1]) ++
        (required c).map Prod.fst, (required c).map Prod.snd⟩ := by
  obtain ⟨hn,hw⟩ := body_exact c h
  rw [draw, generatedNodes, body_empty, hn, hw]
  unfold required
  cases layout c.lanes <;> rfl

theorem clean_empty (c : Config) (h : retained c.lanes = 0) : draw c = ⟨[],[]⟩ := by
  have e := List.eq_nil_of_length_eq_zero ((layout_size _).trans h)
  simp [draw, generatedNodes, generatedWires, e]

theorem indexed_slice (pre post : List Lane) (l : Lane) (s : Switches) (h : l.kept = true)
    (hv : Legal (pre ++ l::post)) :
    let g := draw ⟨pre ++ l::post,s⟩
    Node.slice (post.length+1) l.width (-(total pre : Int)) (decide (l.kind = .boolean)) ∈ g.nodes ∧
    (⟨.bus,1,.slice (post.length+1),1⟩ : Wire) ∈ g.wires := by
  have hx := List.mem_of_getElem? (original_position pre post l h)
  dsimp only
  rw [graph_exact _ hv]
  have hm : (Node.slice (post.length+1) l.width (-(total pre : Int)) (decide (l.kind = .boolean)),
      (⟨.bus,1,.slice (post.length+1),1⟩ : Wire)) ∈ required ⟨pre ++ l::post,s⟩ := by
    apply List.mem_flatMap.mpr
    refine ⟨_,hx,?_⟩
    simp [requiredPath]
    split <;> simp
  exact ⟨List.mem_append_right _ (List.mem_map_of_mem hm), List.mem_map_of_mem hm⟩

/-- Check the actual lookup strings separately from the symbolic wiring IDs. -/
theorem child_names (n : Nat) (s : Switches) (x : Slot) :
    let k := x.block
    let suffix := toString k
    let port := (if k = n then "msb_" else "") ++ (if k = 1 then "lsb_" else "") ++
                "out" ++ suffix
    (Node.input 1).name = "bus_in" ∧
    (laneNodes n s x).map Node.name =
      ["slice" ++ suffix] ++
      (if x.lane.kind = .boolean then [] else ["reinterpret" ++ suffix]) ++
      (if s.log then ["gatewayOut" ++ suffix, "toWorkspace" ++ suffix] else []) ++
      (if s.model then [port] else []) := by
  dsimp only
  by_cases b : x.lane.kind = .boolean <;> cases l : s.log <;> cases m : s.model <;>
    simp [laneNodes, b, l, m, Node.name, port_name] <;> decide

/-- Recover a block number and distinct role from a concrete name. Only
generated strings are used. Each prefix length includes any endpoint tags. -/
def childKey (name : String) : Nat × Char :=
  let cs := name.toList
  let tag := cs.headD ' '
  let len := match tag with
    | 's' => 5
    | 'r' => 11
    | 'g' => 10
    | 't' => 11
    | 'l' => 7
    | 'm' => if (cs.drop 4).head? = some 'l' then 11 else 7
    | _ => 3
  if tag == 'b' then (0, tag) else
  ((String.ofList (cs.drop len)).toNat?.getD 0, if tag == 'm' || tag == 'l' then 'o' else tag)

theorem child_keys (n k : Nat) :
    childKey ("slice" ++ toString k) = (k,'s') ∧
    childKey ("reinterpret" ++ toString k) = (k,'r') ∧
    childKey ("gatewayOut" ++ toString k) = (k,'g') ∧
    childKey ("toWorkspace" ++ toString k) = (k,'t') ∧
    childKey (portName n k) = (k,'o') := by
  have parse : (String.ofList (toString k).toList).toNat?.getD 0 = k := by
    rw [String.ofList_toList, Nat.toString_eq_repr, Nat.toNat?_repr]
    rfl
  unfold portName
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    try split <;> split
  all_goals
    simp only [childKey, String.toList_append]
    exact Prod.ext parse rfl

theorem lane_unique (n : Nat) (s : Switches) (x : Slot) :
    let keys := ((laneNodes n s x).map Node.name).map childKey
    keys.Nodup ∧ ∀ y ∈ keys, y.1 = x.block := by
  obtain ⟨hs,hr,hg,ht,ho⟩ := child_keys n x.block
  dsimp only
  rw [(child_names n s x).2, ← port_name]
  by_cases b : x.lane.kind = .boolean <;> cases l : s.log <;> cases m : s.model <;>
    simp +decide [-Nat.toString_eq_repr, b, hs, hr, hg, ht, ho]

theorem body_unique (n : Nat) (s : Switches) (ls : List Lane) (a p : Nat) :
    let nodes := (layoutFrom a p ls).flatMap (laneNodes n s)
    let keys := (nodes.map Node.name).map childKey
    keys.Nodup ∧ ∀ y ∈ keys, 1 ≤ y.1 ∧ y.1 ≤ ls.length := by
  induction ls generalizing a p with
  | nil => simp [layoutFrom]
  | cons l ls ih =>
    dsimp only at ih ⊢
    rw [layoutFrom, List.length_cons]
    split
    · rw [List.flatMap_cons, List.map_append, List.map_append, List.nodup_append]
      obtain ⟨hu,he⟩ := lane_unique n s ⟨l,ls.length+1,p,a⟩
      obtain ⟨ht,hb⟩ := ih (a+l.width) (p+1)
      refine ⟨⟨hu, ht, ?_⟩, ?_⟩
      · rintro y hy z hz rfl
        have hy' : y.1 = ls.length+1 := he y hy
        have := hb y hz
        omega
      · intro y hy
        rcases List.mem_append.mp hy with hm|hm
        · have : y.1 = ls.length+1 := he y hm
          omega
        · have := hb y hm
          omega
    · obtain ⟨ht,hb⟩ := ih (a+l.width) p
      exact ⟨ht,fun y hy => ⟨(hb y hy).1, Nat.le_succ_of_le (hb y hy).2⟩⟩

/-- Every lookup during a redraw targets a distinct concrete child name. -/
theorem unique_children (c : Config) : ((draw c).nodes.map Node.name).Nodup := by
  apply List.Pairwise.of_map (S := (· ≠ ·)) childKey (fun _ _ h e => h (congrArg _ e))
  unfold draw generatedNodes
  dsimp only
  split
  · simp
  · obtain ⟨hu,hb⟩ := body_unique c.lanes.length c.switches c.lanes 0 1
    rw [List.map_cons, List.map_cons]
    apply List.nodup_cons.mpr
    refine ⟨fun h => ?_, hu⟩
    have he := (hb _ h).1
    rw [show (childKey (Node.input 1).name).1 = 0 by decide] at he
    omega

end Casper.Fixed.BusExpand
