import CasperLean.Fixed.BusRelational.Delegation

namespace Casper.Fixed.BusRelational
open Casper.HW Casper.Blocks
open BusDelay (controlArgs controls createArgs)

inductive Id where
  | a | b | en | misci | da | db | control | rel (port : Nat) | dmisc | join | out | misco
  deriving DecidableEq

def name (r : BusRelation) : Id → String
  | .a => "a" | .b => "b" | .en => "en" | .misci => "misci"
  | .da => "a_debus" | .db => "b_debus" | .control => "en_debus"
  | .rel i => "relational" ++ toString i | .dmisc => "dmisc"
  | .join => "bussify" | .out => r.mode | .misco => "misco"

inductive Block where
  | input (port : Nat)
  | output (port : Nat)
  | expand (args : BusExpand.Args)
  | compare (op : BusRelation) (latency : Nat) (enable : Bool)
  | delay (latency : Nat) (retime : Bool)
  | create (args : BusCreate.Args)
  deriving DecidableEq

def reference : Block → String
  | .input _ => "built-in/inport"
  | .output _ => "built-in/outport"
  | .expand _ => "casper_library_flow_control/bus_expand"
  | .compare .. => "xbsIndex_r4/Relational"
  | .delay .. => "xbsIndex_r4/Delay"
  | .create _ => "casper_library_flow_control/bus_create"

abbrev Node := Id × Block
abbrev Counts := BusExpand.Value × BusExpand.Value

structure Edge where
  src : Id
  sp : Nat
  dst : Id
  dp : Nat
  deriving DecidableEq

structure Graph where
  nodes : List Node
  wires : List Edge
  deriving DecidableEq

def generatedNodes (c : Config) (v : Counts) : List Node :=
  [(.a,.input 1),(.b,.input 2)] ++ (if c.enable then [(.en,.input 3)] else []) ++
  (if c.misc then [(.misci,.input (3 + c.enable.toNat))] else []) ++
  [(.da,.expand (dataArgs (encode c.a) v.1)),(.db,.expand (dataArgs (encode c.b) v.2))] ++
  (if c.enable then [(.control,.expand (controlArgs c.n))] else []) ++
  (List.range c.n).map (fun i => (.rel (i+1),.compare c.op c.delay c.enable)) ++
  (if c.misc then [(.dmisc,.delay c.delay true)] else []) ++
  [(.join,.create (createArgs c.n)),(.out,.output 1)] ++
  (if c.misc then [(.misco,.output 2)] else [])

def generatedWires (c : Config) : List Edge :=
  [⟨.a,1,.da,1⟩,⟨.b,1,.db,1⟩] ++ (if c.enable then [⟨.en,1,.control,1⟩] else []) ++
  (List.range c.n).flatMap (fun i =>
    [⟨.da,i%c.a.length+1,.rel (i+1),1⟩,⟨.db,i%c.b.length+1,.rel (i+1),2⟩] ++
    (if c.enable then [⟨.control,i+1,.rel (i+1),3⟩] else [])) ++
  (if c.misc then [⟨.misci,1,.dmisc,1⟩] else []) ++
  (List.range c.n).map (fun i => ⟨.rel (i+1),1,.join,i+1⟩) ++
  [⟨.join,1,.out,1⟩] ++ (if c.misc then [⟨.dmisc,1,.misco,1⟩] else [])

def draw (c : Config) (v : Counts) : Graph := ⟨generatedNodes c v,generatedWires c⟩

/-- Physical one-based ports. Exactly one side may fan out when counts differ. -/
def required (c : Config) (v : Counts) : Graph :=
  let ports := List.range' 1 c.n
  let head : List Node := if c.enable then [(.a,.input 1),(.b,.input 2),(.en,.input 3)]
    else [(.a,.input 1),(.b,.input 2)]
  let ins := head ++ (if c.misc then [(.misci,.input (if c.enable then 4 else 3))] else [])
  let args : List Node := [(.da,.expand (dataArgs (encode c.a) v.1)),
    (.db,.expand (dataArgs (encode c.b) v.2))]
  let feed : List Edge := if c.enable then [⟨.a,1,.da,1⟩,⟨.b,1,.db,1⟩,⟨.en,1,.control,1⟩]
    else [⟨.a,1,.da,1⟩,⟨.b,1,.db,1⟩]
  ⟨ins ++ args ++ (if c.enable then [(.control,.expand (controlArgs c.n))] else []) ++
    ports.map (fun p => (.rel p,.compare c.op c.delay c.enable)) ++
    (if c.misc then [(.dmisc,.delay c.delay true)] else []) ++
    [(.join,.create [("inputNum",.integral .double c.n)])] ++
    (if c.misc then [(.out,.output 1),(.misco,.output 2)] else [(.out,.output 1)]),
    feed ++ ports.flatMap (fun p =>
      [⟨.da,if c.a.length = 1 then 1 else p,.rel p,1⟩,
       ⟨.db,if c.b.length = 1 then 1 else p,.rel p,2⟩] ++
       if c.enable then [⟨.control,p,.rel p,3⟩] else []) ++
    (if c.misc then [⟨.misci,1,.dmisc,1⟩] else []) ++
    ports.map (fun p => ⟨.rel p,1,.join,p⟩) ++
    (if c.misc then [⟨.join,1,.out,1⟩,⟨.dmisc,1,.misco,1⟩] else [⟨.join,1,.out,1⟩])⟩

theorem source_port (n k i : Nat) (h : BusScale.fits n k) (hi : i < n) :
    i%k+1 = (if k = 1 then 1 else i+1) := by
  rcases h with rfl|rfl
  · simp [Nat.mod_one]
  · rw [Nat.mod_eq_of_lt hi]
    split <;> omega

theorem graph_exact (c : Config) (v : Counts) (h : Legal c) : draw c v = required c v := by
  have hp : List.range' 1 c.n = (List.range c.n).map (· + 1) := by
    apply List.ext_getElem <;> simp [Nat.add_comm]
  have hw : (List.range c.n).flatMap (fun i => (
      [⟨.da,i%c.a.length+1,.rel (i+1),1⟩,⟨.db,i%c.b.length+1,.rel (i+1),2⟩] ++
      (if c.enable then [⟨.control,i+1,.rel (i+1),3⟩] else []) : List Edge)) =
      (List.range c.n).flatMap (fun i => (
      [⟨.da,if c.a.length = 1 then 1 else i+1,.rel (i+1),1⟩,
       ⟨.db,if c.b.length = 1 then 1 else i+1,.rel (i+1),2⟩] ++
      (if c.enable then [⟨.control,i+1,.rel (i+1),3⟩] else []) : List Edge)) := by
    rw [List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro i hi
    rw [source_port _ _ _ h.2.2.1 (List.mem_range.mp hi),
      source_port _ _ _ h.2.2.2.1 (List.mem_range.mp hi)]
  unfold draw generatedWires
  rw [hw]
  cases he : c.enable <;> cases hm : c.misc <;>
    simp [required,generatedNodes,he,hm,hp,createArgs,List.flatMap_map,Function.comp_def]

theorem identities (i : Nat) (r : BusRelation) (e : Bool) (a : BusExpand.Args) (b : BusCreate.Args) :
    [name r .a,name r .b,name r .en,name r .misci,name r .da,name r .db,name r .control,
      name r (.rel i),name r .dmisc,name r .join,name r .out,name r .misco] =
      ["a","b","en","misci","a_debus","b_debus","en_debus",s!"relational{i}","dmisc",
        "bussify",r.mode,"misco"] ∧
    reference (.input i) = "built-in/inport" ∧ reference (.output i) = "built-in/outport" ∧
    reference (.expand a) = "casper_library_flow_control/bus_expand" ∧
    reference (.compare r i e) = "xbsIndex_r4/Relational" ∧
    reference (.create b) = "casper_library_flow_control/bus_create" ∧
    reference (.delay i e) = "xbsIndex_r4/Delay" := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem unique_ids (c : Config) (v : Counts) : ((draw c v).nodes.map Prod.fst).Nodup := by
  have hu : ((List.range c.n).map fun i => Id.rel (i+1)).Nodup :=
    List.Nodup.map (by intro i j he; simpa using he) List.nodup_range
  cases he : c.enable <;> cases hm : c.misc <;>
    simp [draw,generatedNodes,he,hm,Function.comp_def,List.nodup_append,hu]

theorem lane_route (c : Config) (v : Counts) (i : Nat) (hi : i < c.n) :
    let g := draw c v
    ((.rel (i+1),.compare c.op c.delay c.enable) : Node) ∈ g.nodes ∧
    (⟨.da,i%c.a.length+1,.rel (i+1),1⟩ : Edge) ∈ g.wires ∧
    (⟨.db,i%c.b.length+1,.rel (i+1),2⟩ : Edge) ∈ g.wires ∧
    (⟨.rel (i+1),1,.join,i+1⟩ : Edge) ∈ g.wires ∧
    ((⟨.control,i+1,.rel (i+1),3⟩ : Edge) ∈ g.wires ↔ c.enable = true) ∧
    (BusCreate.drawing c.n).prim (.reint (i+1)) = some (.reinterpret .unsigned 0) ∧
    (BusCreate.drawing c.n).driver (.reint (i+1)) 1 = some (.inp (i+1),1) ∧
    (BusCreate.drawing c.n).driver
      (if c.n > 1 then .concat else .busOut) (i+1) = some (.reint (i+1),1) := by
  refine ⟨?_,?_,?_,?_,?_,(BusCreate.lane_route _ i hi).2⟩
  all_goals cases he : c.enable <;> cases hm : c.misc <;>
    simp [draw,generatedNodes,generatedWires,hi,he,hm]

structure Installed where
  parent : Graph
  a : BusExpand.Graph
  b : BusExpand.Graph
  control : Option BusExpand.Graph
  join : Netlist BC

def install (c : Config) (v : Counts) : Installed :=
  ⟨draw c v,BusExpand.draw (split c.a),BusExpand.draw (split c.b),
   if c.enable then some (BusExpand.draw (controls c.n)) else none,BusCreate.drawing c.n⟩

theorem children_exact (c : Config) (v : Counts) (h : Legal c) :
    let g := install c v
    BusExpand.Contract (split c.a) g.a (BusExpand.display (split c.a)) ∧
    BusExpand.Contract (split c.b) g.b (BusExpand.display (split c.b)) ∧
    (if c.enable then ∃ b, g.control = some b ∧ BusExpand.Contract (controls c.n)
      b (BusExpand.display (controls c.n)) else g.control = none) ∧
    g.join = bcBase c.n := by
  refine ⟨BusExpand.complete _ h.1.1,BusExpand.complete _ h.2.1.1,?_,
    BusCreate.drawing_exact _ (bounds c h).1⟩
  dsimp only [install]
  split
  · exact ⟨_,rfl,BusExpand.complete _ (control_legal _ h)⟩
  · rfl

end Casper.Fixed.BusRelational
