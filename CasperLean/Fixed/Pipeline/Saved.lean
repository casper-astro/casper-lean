import CasperLean.Fixed.Pipeline.Init

namespace Casper.Fixed.Pipeline

structure LibraryMask where
  sid : Nat
  kind : String
  ports : List Nat
  name : String
  style : String
  prompt : String
  value : String
  evaluate : Bool
  enabled : Bool
  tunable : Bool
  init : String
  display : String
  attributes : String
  userData : String
  deriving DecidableEq

def savedMask : LibraryMask :=
  ⟨231,"pipeline",[1,1],"csp_latency","edit","Latency","3",true,true,false,
   "pipeline_init(gcb,'latency',csp_latency);",
   "port_label('input', 1, 'd');\nport_label('output', 1, 'q');\ndisp(['Z^-', num2str(csp_latency)]);",
   "Latency = %<latency>", "bdmxdata:UserData_231"⟩

/-- Saved parameters predate the v3 snapshot. -/
def savedData : Cache :=
  ⟨none,some 2971715,none,
   some [("defaults",.cell []),("latency",.scalar (.number .double 3))],true⟩

/-- Project SIDs 232–236 into creation order, retaining source line order.
    InstanceData details additional to the requested parameters are below. -/
def savedGraph : Graph :=
  ⟨[⟨.d,"built-in/inport",[15,48,45,62],[("Port","1")]⟩,
    ⟨.q,"built-in/outport",[415,48,445,62],[("Port","1")]⟩,
    ⟨.reg 0,"xbsIndex_r4/Register",[115,27,175,83],[("en","off")]⟩,
    ⟨.reg 1,"xbsIndex_r4/Register",[215,27,275,83],[("en","off")]⟩,
    ⟨.reg 2,"xbsIndex_r4/Register",[315,27,375,83],[("en","off")]⟩],
   [⟨.reg 0,1,.reg 1,1⟩,⟨.reg 1,1,.reg 2,1⟩,⟨.d,1,.reg 0,1⟩,⟨.reg 2,1,.q,1⟩]⟩

def savedRegisters : List (Nat × String × String × String × String) :=
  [233,234,235].map fun sid => (sid,"0","off","off","11.4")

def savedArgs := callback (.number .double 3)

theorem mask_disclosure : savedMask =
    ⟨231,"pipeline",[1,1],"csp_latency","edit","Latency","3",true,true,false,
     "pipeline_init(gcb,'latency',csp_latency);",
     "port_label('input', 1, 'd');\nport_label('output', 1, 'q');\ndisp(['Z^-', num2str(csp_latency)]);",
     "Latency = %<latency>", "bdmxdata:UserData_231"⟩ ∧
    savedArgs = [("latency",.number .double 3)] := by decide

theorem saved_layout : savedGraph = generate 3 ∧
    savedRegisters = [(233,"0","off","off","11.4"), (234,"0","off","off","11.4"),
      (235,"0","off","off","11.4")] := ⟨rfl,rfl⟩

theorem legacy_cache (hash : Hash) (k : Key) :
    savedData = ⟨none,some 2971715,none,
      some [("defaults",.cell []),("latency",.scalar (.number .double 3))],true⟩ ∧
    sameState hash savedData k = false := ⟨rfl,rfl⟩

theorem saved_redraw (hash : Hash) (lib : Bool) :
    initializeDrawing hash lib ⟨savedGraph,savedData⟩ savedMask.kind savedArgs =
      ⟨.redrawn,⟨savedGraph,saveState hash lib
        [("defaults",.cell [("block_version",.number .double 2)]),
         ("latency",.scalar (.number .double 3))]⟩,
       [.clearUserData,.munge,.deleteLines,.install 3,.clean,.save]⟩ := by
  rw [mask_disclosure.2]
  rfl

theorem saved_timing {α : Type} [Zero α] (x : Nat → α) (t : Nat) :
    output savedGraph x t = some (if t < 3 then 0 else x (t-3)) :=
  (complete_contract 3 x t).1

end Casper.Fixed.Pipeline
