import CasperLean.Fixed.BusScale.Delegation
import CasperLean.Fixed.BusScale.Primitives

namespace Casper.Fixed.BusScale
open Casper.HW Casper.Blocks

inductive Id where
  | din | misci | debus | scale (port : Nat) | bussify | dout | misco
  deriving DecidableEq

def name : Id → String
  | .din => "din" | .misci => "misci" | .debus => "debus"
  | .scale i => s!"scale{i}" | .bussify => "bussify" | .dout => "dout" | .misco => "misco"

inductive Block where
  | input (port : Nat)
  | output (port : Nat)
  | expand (args : BusExpand.Args)
  | scale (cls : BusExpand.Class) (factor : Int)
  | create (args : BusCreate.Args)
  deriving DecidableEq

def reference : Block → String
  | .input _ => "built-in/inport"
  | .output _ => "built-in/outport"
  | .expand _ => "casper_library_flow_control/bus_expand"
  | .scale .. => "xbsIndex_r4/Scale"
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

def createArgs (n : Nat) : BusCreate.Args := [("inputNum",.integral .double n)]

def generatedNodes (c : Config) (v : BusExpand.Value) : List Node :=
  [(.din,.input 1)] ++ (if c.misc then [(.misci,.input 2)] else []) ++
  [(.debus,.expand (expandArgs (describe c) v))] ++
  (List.range c.lanes.length).map (fun i =>
    (.scale (i+1), .scale c.cls (c.factors.getD i 0))) ++
  [(.bussify,.create (createArgs c.lanes.length)),(.dout,.output 1)] ++
  (if c.misc then [(.misco,.output 2)] else [])

def generatedWires (c : Config) : List Edge :=
  [⟨.din,1,.debus,1⟩] ++
  (List.range c.lanes.length).map (fun i => ⟨.debus,i+1,.scale (i+1),1⟩) ++
  (List.range c.lanes.length).map (fun i => ⟨.scale (i+1),1,.bussify,i+1⟩) ++
  [⟨.bussify,1,.dout,1⟩] ++ (if c.misc then [⟨.misci,1,.misco,1⟩] else [])

def draw (c : Config) (v : BusExpand.Value) : Graph :=
  ⟨generatedNodes c v,generatedWires c⟩

/-- Each factor contributes a physical child and its two numbered edges. -/
def paths (c : Config) : List (Node × Edge × Edge) :=
  c.factors.mapIdx fun i f =>
    ((.scale (i+1),.scale c.cls f),⟨.debus,i+1,.scale (i+1),1⟩,
      ⟨.scale (i+1),1,.bussify,i+1⟩)

def required (c : Config) (v : BusExpand.Value) : Graph :=
  ⟨(if c.misc then [(.din,.input 1),(.misci,.input 2)] else [(.din,.input 1)]) ++
    [(.debus,.expand (expandArgs (describe c) v))] ++ (paths c).map Prod.fst ++
    [(.bussify,.create [("inputNum",.integral .double c.factors.length)]),(.dout,.output 1)] ++
    (if c.misc then [(.misco,.output 2)] else []),
    ⟨.din,1,.debus,1⟩ :: ((paths c).map (·.2.1) ++ (paths c).map (·.2.2) ++
    (if c.misc then [⟨.bussify,1,.dout,1⟩,⟨.misci,1,.misco,1⟩] else [⟨.bussify,1,.dout,1⟩]))⟩

theorem graph_exact (c : Config) (v : BusExpand.Value) (h : Legal c) :
    draw c v = required c v := by
  have hp : paths c = (List.range c.lanes.length).map (fun i =>
      ((Id.scale (i+1),Block.scale c.cls (c.factors.getD i 0)),
        Edge.mk .debus (i+1) (.scale (i+1)) 1,Edge.mk (.scale (i+1)) 1 .bussify (i+1))) := by
    apply List.ext_getElem
    · simp [paths,h.2.2.2.2]
    · intro i hi _
      have he : i < c.factors.length := by simpa [paths] using hi
      simp [paths, List.getElem?_eq_getElem he]
  cases hm : c.misc <;>
    simp [draw,required,generatedNodes,generatedWires,hm,hp,List.map_map,Function.comp_def,
      createArgs,h.2.2.2.2]

theorem identities (i : Nat) (c : BusExpand.Class) (f : Int) (a : BusExpand.Args)
    (n : Nat) :
    (name .din,name .misci,name .debus,name (.scale i),name .bussify,name .dout,name .misco) =
      ("din","misci","debus","scale" ++ toString i,"bussify","dout","misco") ∧
    reference (.input i) = "built-in/inport" ∧ reference (.output i) = "built-in/outport" ∧
    reference (.expand a) = "casper_library_flow_control/bus_expand" ∧
    reference (.create (createArgs n)) = "casper_library_flow_control/bus_create" ∧
    reference (.scale c f) = "xbsIndex_r4/Scale" ∧
    (Prim.scale f).params = [("scale_factor",toString f)] ∧
    BusCreate.resolve (createArgs n) = .integral .double n := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem unique_ids (c : Config) (v : BusExpand.Value) :
    ((draw c v).nodes.map Prod.fst).Nodup := by
  have hu : ((List.range c.lanes.length).map fun i => Id.scale (i+1)).Nodup :=
    List.Nodup.map (by intro i j he; simpa using he) List.nodup_range
  cases hm : c.misc <;>
    simp [draw,generatedNodes,hm,List.map_map,Function.comp_def,List.nodup_append,hu]

theorem lane_route (c : Config) (v : BusExpand.Value) (h : Legal c)
    (i : Nat) (hi : i < c.lanes.length) :
    let g := draw c v
    ((.scale (i+1),.scale c.cls (c.factors[i]'(by rw [h.2.2.2.2]; exact hi))) : Node) ∈ g.nodes ∧
    (⟨.debus,i+1,.scale (i+1),1⟩ : Edge) ∈ g.wires ∧
    (⟨.scale (i+1),1,.bussify,i+1⟩ : Edge) ∈ g.wires ∧
    (BusCreate.drawing c.lanes.length).prim (.reint (i+1)) = some (.reinterpret .unsigned 0) ∧
    (BusCreate.drawing c.lanes.length).driver (.reint (i+1)) 1 = some (.inp (i+1),1) ∧
    (BusCreate.drawing c.lanes.length).driver
      (if c.lanes.length > 1 then .concat else .busOut) (i+1) = some (.reint (i+1),1) := by
  have hf : i < c.factors.length := by rw [h.2.2.2.2]; exact hi
  refine ⟨?_,?_,?_,(BusCreate.lane_route _ i hi).2⟩
  all_goals simp [draw,generatedNodes,generatedWires,List.mem_map,hi,List.getElem?_eq_getElem hf]

theorem children_exact (c : Config) (h : Legal c) :
    let e := splitConfig c
    BusExpand.draw e =
      ⟨[.input 1] ++ (BusExpand.required e).map Prod.fst,(BusExpand.required e).map Prod.snd⟩ ∧
    BusCreate.drawing c.lanes.length = bcBase c.lanes.length ∧
    (BusCreate.drawing c.lanes.length).driver .busOut 1 =
      some (if c.lanes.length > 1 then .concat else .reint 1,1) := by
  refine ⟨?_,BusCreate.drawing_exact _ h.1,(BusCreate.output_route _ h.1).1⟩
  have he : (BusExpand.layout c.lanes).isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_length_pos (by rw [(no_missing_ports c h).1];exact h.1))
  rw [BusExpand.graph_exact _ h.2.2.1]
  simp [splitConfig,he]

end Casper.Fixed.BusScale
