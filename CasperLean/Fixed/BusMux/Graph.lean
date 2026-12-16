import CasperLean.Fixed.BusMux.Delegation

namespace Casper.Fixed.BusMux
open Casper.HW Casper.Blocks
open BusDelay (dataArgs createArgs split)

inductive Id where
  | sel | din (i : Nat) | misci | term | select | expand (i : Nat)
  | delay | mux (q : Nat) | dmisc | join | out | misco
  deriving DecidableEq

def name : Id → String
  | .sel => "sel" | .din i => "d" ++ toString i | .misci => "misci"
  | .term => "sel_term" | .select => "sel_expand" | .expand i => "expand" ++ toString i
  | .delay => "data_delay" | .mux q => "mux" ++ toString q | .dmisc => "dmisc"
  | .join => "d_bussify" | .out => "out" | .misco => "misco"

inductive Block where
  | input (port : Nat)
  | output (port : Nat)
  | terminator
  | expand (args : BusExpand.Args)
  | delay (latency : Nat) (retime : Bool)
  | mux (count latency : Nat)
  | create (args : BusCreate.Args)
  deriving DecidableEq

def reference : Block → String
  | .input _ => "built-in/inport"
  | .output _ => "built-in/outport"
  | .terminator => "built-in/Terminator"
  | .expand _ => "casper_library_flow_control/bus_expand"
  | .delay .. => "xbsIndex_r4/Delay"
  | .mux .. => "xbsIndex_r4/Mux"
  | .create _ => "casper_library_flow_control/bus_create"

theorem identities (i n : Nat) (r : Bool) (a : BusExpand.Args) (b : BusCreate.Args) :
    [name .sel,name (.din i),name .misci,name .term,name .select,name (.expand i),
      name .delay,name (.mux i),name .dmisc,name .join,name .out,name .misco] =
      ["sel",s!"d{i}","misci","sel_term","sel_expand",s!"expand{i}","data_delay",
        s!"mux{i}","dmisc","d_bussify","out","misco"] ∧
    reference (.input i) = "built-in/inport" ∧ reference (.output i) = "built-in/outport" ∧
    reference .terminator = "built-in/Terminator" ∧
    reference (.expand a) = "casper_library_flow_control/bus_expand" ∧
    reference (.create b) = "casper_library_flow_control/bus_create" ∧
    reference (.delay i r) = "xbsIndex_r4/Delay" ∧ reference (.mux i n) = "xbsIndex_r4/Mux" :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

abbrev Node := Id × Block
abbrev Values := Nat → BusExpand.Value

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

def generatedNodes (c : Config) (v : Values) : List Node :=
  List.flatten [[(.sel,.input 1)],
  (List.range c.n).map (fun i => (.din i,.input (i+2))),
  (if c.misc then [(.misci,.input (c.n+2))] else []),
  (if bypass c then [(.term,.terminator)] else [(.select,.expand (selArgs c))]),
  (List.range c.n).map (fun i => (.expand i,.expand (dataArgs c.ws (v i)))),
  (if bypass c then (if c.delay ≠ 0 then [(.delay,.delay c.delay true)] else [])
   else (List.range (lanes c)).map (fun q => (.mux q,.mux (fan c) c.delay))),
  (if c.misc then [(.dmisc,.delay c.delay true)] else []),
  [(.join,.create (createArgs (lanes c))),(.out,.output 1)],
  (if c.misc then [(.misco,.output 2)] else [])]

def connections (c : Config) (q : Nat) : List Edge :=
  [⟨.select,q+1,.mux q,1⟩] ++
  if c.n = 1 then (List.range' 1 c.ws.length).map (fun p => ⟨.expand 0,p,.mux 0,p+1⟩)
  else (List.range c.n).map (fun i => ⟨.expand i,q+1,.mux q,i+2⟩)

def generatedWires (c : Config) : List Edge :=
  List.flatten [(if bypass c then [⟨.sel,1,.term,1⟩] else [⟨.sel,1,.select,1⟩]),
  (List.range c.n).map (fun i => ⟨.din i,1,.expand i,1⟩),
  (if bypass c then (if c.delay ≠ 0 then [⟨.expand 0,1,.delay,1⟩] else [])
   else (List.range (lanes c)).flatMap (fun q => connections c q)),
  (if c.misc then [⟨.misci,1,.dmisc,1⟩] else []),
  (if bypass c then [⟨if c.delay = 0 then .expand 0 else .delay,1,.join,1⟩]
   else (List.range (lanes c)).map (fun q => ⟨.mux q,1,.join,q+1⟩)),
  [⟨.join,1,.out,1⟩], (if c.misc then [⟨.dmisc,1,.misco,1⟩] else [])]

def draw (c : Config) (v : Values) : Graph := ⟨generatedNodes c v,generatedWires c⟩

/-- Independent inventory by physical data port and physical join port. -/
def required (c : Config) (v : Values) : Graph :=
  let buses := List.range' 1 c.n
  let ports := List.range' 1 (lanes c)
  let direct := fan c = 1
  let wires : List Edge := if direct then
      (if c.delay = 0 then [] else [⟨.expand 0,1,.delay,1⟩])
    else ports.flatMap fun p =>
      (⟨.select,p,.mux (p-1),1⟩ : Edge) ::
      (if c.n = 1 then (List.range c.ws.length).map (fun k => ⟨.expand 0,k+1,.mux 0,k+2⟩)
       else buses.map (fun j => ⟨.expand (j-1),p,.mux (p-1),j+1⟩))
  ⟨List.flatten [[(.sel,.input 1)], buses.map (fun j => (.din (j-1),.input (j+1))),
    (if c.misc then [(.misci,.input (c.n+2))] else []),
    (if direct then [(.term,.terminator)] else [(.select,.expand (selArgs c))]),
    buses.map (fun j => (.expand (j-1),.expand (dataArgs c.ws (v (j-1))))),
    (if direct then (if c.delay = 0 then [] else [(.delay,.delay c.delay true)])
     else ports.map (fun p => (.mux (p-1),.mux (fan c) c.delay))),
    (if c.misc then [(.dmisc,.delay c.delay true)] else []),
    [(.join,.create [("inputNum",.integral .double (lanes c))])],
    (if c.misc then [(.out,.output 1),(.misco,.output 2)] else [(.out,.output 1)])],
    List.flatten [[⟨.sel,1,if direct then .term else .select,1⟩],
    buses.map (fun j => ⟨.din (j-1),1,.expand (j-1),1⟩), wires,
    (if c.misc then [⟨.misci,1,.dmisc,1⟩] else []),
    (if direct then (if c.delay = 0 then [⟨.expand 0,1,.join,1⟩] else [⟨.delay,1,.join,1⟩])
      else ports.map (fun p => ⟨.mux (p-1),1,.join,p⟩)),
    (if c.misc then [⟨.join,1,.out,1⟩,⟨.dmisc,1,.misco,1⟩] else [⟨.join,1,.out,1⟩])]⟩

theorem ports (n : Nat) : List.range' 1 n = (List.range n).map (· + 1) := by
  apply List.ext_getElem <;> simp [Nat.add_comm]

theorem graph_exact (c : Config) (v : Values) : draw c v = required c v := by
  by_cases hb : fan c = 1 <;> cases hm : c.misc <;>
    simp [draw,required,generatedNodes,generatedWires,connections,bypass,hb,hm,ports,
      Function.comp_def,createArgs,List.flatMap_map,ite_not] <;> try (split <;> rfl)

structure Installed where
  parent : Graph
  data : Nat → Option BusExpand.Graph
  control : Option BusExpand.Graph
  join : Netlist BC

def install (c : Config) (v : Values) : Installed :=
  ⟨draw c v,fun i => if i < c.n then some (BusExpand.draw (split c.ws)) else none,
    if bypass c then none else some (BusExpand.draw (split (selWidths c))),
    BusCreate.drawing (lanes c)⟩

end Casper.Fixed.BusMux
