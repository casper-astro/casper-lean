import CasperLean.Fixed.BusDelay.Delegation

namespace Casper.Fixed.BusDelay
open Casper.HW Casper.Blocks

inductive Id where
  | din | en | misci | data | control | del (port : Nat) | dmisc | join | dout | misco
  deriving DecidableEq

def name : Id → String
  | .din => "din" | .en => "en" | .misci => "misci" | .data => "din_expand"
  | .control => "en_expand" | .del i => "del" ++ toString i | .dmisc => "dmisc"
  | .join => "dout_compress" | .dout => "dout" | .misco => "misco"

inductive Block where
  | input (port : Nat)
  | output (port : Nat)
  | expand (args : BusExpand.Args)
  | delay (latency : Nat) (enable retime : Bool)
  | create (args : BusCreate.Args)
  deriving DecidableEq

def reference : Block → String
  | .input _ => "built-in/inport"
  | .output _ => "built-in/outport"
  | .expand _ => "casper_library_flow_control/bus_expand"
  | .delay .. => "xbsIndex_r4/Delay"
  | .create _ => "casper_library_flow_control/bus_create"

abbrev Node := Id × Block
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

def generatedNodes (c : Config) (v : BusExpand.Value) : List Node :=
  [(.din,.input 1)] ++ (if c.enable then [(.en,.input 2)] else []) ++
  (if c.misc then [(.misci,.input (2 + c.enable.toNat))] else []) ++
  [(.data,.expand (dataArgs c.ws v))] ++
  (if c.enable then [(.control,.expand (controlArgs c.ws.length))] else []) ++
  (List.range c.ws.length).map (fun i => (.del (i+1),.delay c.delay c.enable c.retime)) ++
  (if c.misc then [(.dmisc,.delay c.delay false true)] else []) ++
  [(.join,.create (createArgs c.ws.length)),(.dout,.output 1)] ++
  (if c.misc then [(.misco,.output 2)] else [])

def generatedWires (c : Config) : List Edge :=
  [⟨.din,1,.data,1⟩] ++ (if c.enable then [⟨.en,1,.control,1⟩] else []) ++
  (List.range c.ws.length).flatMap (fun i =>
    [⟨.data,i+1,.del (i+1),1⟩] ++ (if c.enable then [⟨.control,i+1,.del (i+1),2⟩] else [])) ++
  (if c.misc then [⟨.misci,1,.dmisc,1⟩] else []) ++
  (List.range c.ws.length).map (fun i => ⟨.del (i+1),1,.join,i+1⟩) ++
  [⟨.join,1,.dout,1⟩] ++ (if c.misc then [⟨.dmisc,1,.misco,1⟩] else [])

def draw (c : Config) (v : BusExpand.Value) : Graph :=
  ⟨generatedNodes c v,generatedWires c⟩

/-- Independent path inventory in physical port order. -/
def required (c : Config) (v : BusExpand.Value) : Graph :=
  let ports := List.range' 1 c.ws.length
  let head : List Node := if c.enable then [(.din,.input 1),(.en,.input 2)] else [(.din,.input 1)]
  let data : Node := (.data,.expand (dataArgs c.ws v))
  let ins := head ++ (if c.misc then [(.misci,.input (if c.enable then 3 else 2))] else [])
  let feed : List Edge := if c.enable then [⟨.din,1,.data,1⟩,⟨.en,1,.control,1⟩]
    else [⟨.din,1,.data,1⟩]
  ⟨ins ++ (if c.enable then [data,(.control,.expand (controlArgs c.ws.length))] else [data]) ++
    ports.map (fun p => (.del p,.delay c.delay c.enable c.retime)) ++
    (if c.misc then [(.dmisc,.delay c.delay false true)] else []) ++
    [(.join,.create [("inputNum",.integral .double c.ws.length)])] ++
    (if c.misc then [(.dout,.output 1),(.misco,.output 2)] else [(.dout,.output 1)]),
    feed ++ ports.flatMap (fun p => if c.enable then [⟨.data,p,.del p,1⟩,⟨.control,p,.del p,2⟩]
      else [⟨.data,p,.del p,1⟩]) ++ (if c.misc then [⟨.misci,1,.dmisc,1⟩] else []) ++
    ports.map (fun p => ⟨.del p,1,.join,p⟩) ++
    (if c.misc then [⟨.join,1,.dout,1⟩,⟨.dmisc,1,.misco,1⟩] else [⟨.join,1,.dout,1⟩])⟩

theorem graph_exact (c : Config) (v : BusExpand.Value) : draw c v = required c v := by
  have hp : List.range' 1 c.ws.length = (List.range c.ws.length).map (· + 1) := by
    apply List.ext_getElem <;> simp [Nat.add_comm]
  cases he : c.enable <;> cases hm : c.misc <;>
    simp [draw,required,generatedNodes,generatedWires,he,hm,hp,createArgs,List.flatMap_map,
      Function.comp_def]

theorem identities (i : Nat) (e r : Bool) (a : BusExpand.Args) (b : BusCreate.Args) :
    [name .din,name .en,name .misci,name .data,name .control,name (.del i),name .dmisc,
      name .join,name .dout,name .misco] =
      ["din","en","misci","din_expand","en_expand",s!"del{i}","dmisc","dout_compress","dout","misco"] ∧
    reference (.input i) = "built-in/inport" ∧ reference (.output i) = "built-in/outport" ∧
    reference (.expand a) = "casper_library_flow_control/bus_expand" ∧
    reference (.create b) = "casper_library_flow_control/bus_create" ∧
    reference (.delay i e r) = "xbsIndex_r4/Delay" := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem unique_ids (c : Config) (v : BusExpand.Value) :
    ((draw c v).nodes.map Prod.fst).Nodup := by
  have hu : ((List.range c.ws.length).map fun i => Id.del (i+1)).Nodup :=
    List.Nodup.map (by intro i j he; simpa using he) List.nodup_range
  cases he : c.enable <;> cases hm : c.misc <;>
    simp [draw,generatedNodes,he,hm,Function.comp_def,List.nodup_append,hu]

theorem lane_route (c : Config) (v : BusExpand.Value) (i : Nat) (hi : i < c.ws.length) :
    let g := draw c v
    ((.del (i+1),.delay c.delay c.enable c.retime) : Node) ∈ g.nodes ∧
    (⟨.data,i+1,.del (i+1),1⟩ : Edge) ∈ g.wires ∧
    (⟨.del (i+1),1,.join,i+1⟩ : Edge) ∈ g.wires ∧
    ((⟨.control,i+1,.del (i+1),2⟩ : Edge) ∈ g.wires ↔ c.enable = true) ∧
    (BusCreate.drawing c.ws.length).prim (.reint (i+1)) = some (.reinterpret .unsigned 0) ∧
    (BusCreate.drawing c.ws.length).driver (.reint (i+1)) 1 = some (.inp (i+1),1) ∧
    (BusCreate.drawing c.ws.length).driver
      (if c.ws.length > 1 then .concat else .busOut) (i+1) = some (.reint (i+1),1) := by
  refine ⟨?_,?_,?_,?_,(BusCreate.lane_route _ i hi).2⟩
  all_goals cases he : c.enable <;> cases hm : c.misc <;>
    simp [draw,generatedNodes,generatedWires,hi,he,hm]

structure Installed where
  parent : Graph
  data : BusExpand.Graph
  control : Option BusExpand.Graph
  join : Netlist BC

def install (c : Config) (v : BusExpand.Value) : Installed :=
  ⟨draw c v, BusExpand.draw (split c.ws),
   if c.enable then some (BusExpand.draw (controls c.ws.length)) else none,
   BusCreate.drawing c.ws.length⟩

theorem children_exact (c : Config) (v : BusExpand.Value) (h : Legal c) :
    let g := install c v
    BusExpand.Contract (split c.ws) g.data (BusExpand.display (split c.ws)) ∧
    (if c.enable then ∃ b, g.control = some b ∧ BusExpand.Contract (controls c.ws.length)
      b (BusExpand.display (controls c.ws.length)) else g.control = none) ∧
    g.join = bcBase c.ws.length := by
  refine ⟨BusExpand.complete _ (split_legal _ h).1,?_,(create_resolves c h).2.1⟩
  dsimp only [install]
  split
  · exact ⟨_,rfl,BusExpand.complete _ (split_legal _ h).2⟩
  · rfl

end Casper.Fixed.BusDelay
