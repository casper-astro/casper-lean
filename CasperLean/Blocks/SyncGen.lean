/-
  The sync_gen drawing (SID 284) with delivered software-register words.

  The edge detectors are expanded into Delay, Inverter and NOR primitives.
  The three register inputs are delivered software words. Simulation-only
  driving Constants are omitted.

  Relational compares Counter3 >= Mux, then CompReg supplies the original
  one clock of latency. During reset, suppress only a strict overshoot.
  An exact match still propagates, preserving coincident manual resets.
-/
import CasperLean.Blocks.SyncGenSpec
import CasperLean.Core.Netlist

namespace Casper.Blocks.SyncGen

open Casper.HW

/-- Integer resolved for the unsigned 32-bit Constant before primitive fitting. -/
structure CoreConfig where
  rawConstant : Int
  deriving DecidableEq, Repr

def wordTy : Ty := { w := 32 }
def boolTy : Ty := { w := 1, bool := true }
def constantTy : Ty := { w := 32, arith := .unsigned }
def muxTy : Ty := { w := 32, arith := .unsigned }

def wordTV (w : Word) : TV := ⟨wordTy, w.val⟩
def countTV (n : Nat) : TV := ⟨wordTy, n⟩
def bit (b : Bool) : TV := ⟨boolTy, if b then 1 else 0⟩

inductive Node
  | sync | selector | variable | constant | selectorSlice | mux
  | counter | comparison | overshoot | inhibit | compReg | manualDelay | manualInvert | manualNor
  | manualSlice | resetOr | outputOr | outputDelay | outputInvert
  | outputNor | out
  deriving DecidableEq, Repr

def nodes : List Node :=
  [.sync, .selector, .variable, .constant, .selectorSlice, .mux,
   .counter, .comparison, .overshoot, .inhibit, .compReg, .manualDelay, .manualInvert, .manualNor,
   .manualSlice, .resetOr, .outputOr, .outputDelay, .outputInvert,
   .outputNor, .out]

def nodeName : Node → String
  | .sync => "sync"
  | .selector => "sync_period_sel"
  | .variable => "sync_period_var"
  | .constant => "sync_period_const"
  | .selectorSlice => "Slice1"
  | .mux => "Mux"
  | .counter => "Counter3"
  | .comparison => "Relational"
  | .overshoot => "Overshoot"
  | .inhibit => "Inhibit"
  | .compReg => "CompReg"
  | .manualDelay => "posedge3/Delay"
  | .manualInvert => "posedge3/Inverter"
  | .manualNor => "posedge3/edge_op"
  | .manualSlice => "Slice2"
  | .resetOr => "Logical1"
  | .outputOr => "Logical"
  | .outputDelay => "posedge1/Delay"
  | .outputInvert => "posedge1/Inverter"
  | .outputNor => "posedge1/edge_op"
  | .out => "sync_out"

def softwareRegisterParams : List (String × String) :=
  [("io_dir", "From Processor"), ("io_delay", "0"),
   ("init_val", "0"), ("sample_period", "1"), ("names", "reg"),
   ("bitwidths", "32"), ("bin_pts", "0"), ("arith_types", "0"),
   ("sim_port", "on"), ("show_format", "on")]

def counterConfig : CounterCfg :=
  { w := 32, up := true, step := 1, start := 0,
    load := false, rst := true, en := false }

def primitive (c : CoreConfig) : Node → Prim
  | .sync => .ext 1 wordTy "xps_library/Memory/software_register" softwareRegisterParams
  | .selector => .ext 2 wordTy "xps_library/Memory/software_register" softwareRegisterParams
  | .variable => .ext 3 wordTy "xps_library/Memory/software_register" softwareRegisterParams
  | .constant => .constant constantTy c.rawConstant (toString c.rawConstant)
      (some "Unsigned")
  | .selectorSlice | .manualSlice => .sliceL 1 0 true false
  | .mux => .mux 2 0
  | .counter => .counter counterConfig
  | .comparison => .relational "a>=b" 0
  | .overshoot => .relational "a>b" 0
  | .inhibit => .logical .and 2 0
  | .compReg => .regRE true false 0
  | .manualDelay | .outputDelay => .delay 1 false
  | .manualInvert | .outputInvert => .inverter 0
  | .manualNor | .outputNor => .logical .nor 2 0
  | .resetOr | .outputOr => .logical .or 2 0
  | .out => .outport 1

def wire (src dst : Node) (dp : Nat) : Wire Node :=
  { src := src, sp := 1, dst := dst, dp := dp }

def wires : List (Wire Node) :=
  [wire .sync .manualDelay 1,
   wire .sync .manualInvert 1,
   wire .manualInvert .manualNor 1,
   wire .manualDelay .manualNor 2,
   wire .manualNor .manualSlice 1,
   wire .manualSlice .resetOr 2,
   wire .manualSlice .outputOr 2,
   wire .comparison .compReg 1,
   wire .counter .overshoot 1,
   wire .mux .overshoot 2,
   wire .resetOr .inhibit 1,
   wire .overshoot .inhibit 2,
   wire .inhibit .compReg 2,
   wire .compReg .resetOr 1,
   wire .compReg .outputOr 1,
   wire .resetOr .counter 1,
   wire .counter .comparison 1,
   wire .selector .selectorSlice 1,
   wire .selectorSlice .mux 1,
   wire .constant .mux 2,
   wire .variable .mux 3,
   wire .mux .comparison 2,
   wire .outputOr .outputDelay 1,
   wire .outputOr .outputInvert 1,
   wire .outputInvert .outputNor 1,
   wire .outputDelay .outputNor 2,
   wire .outputNor .out 1]

def drawing (c : CoreConfig) : Netlist Node :=
  { blocks := nodes.map (fun n => (n, primitive c n)),
    wires := wires, name := nodeName }

/-- Exactly the four storage sites in the flattened drawing. -/
inductive Cell | counter | comparison | manualDelay | outputDelay
  deriving DecidableEq, Repr

def cellNode : Cell → Node
  | .counter => .counter
  | .comparison => .compReg
  | .manualDelay => .manualDelay
  | .outputDelay => .outputDelay

def cellAt : Node → Option Cell
  | .counter => some .counter
  | .compReg => some .comparison
  | .manualDelay => some .manualDelay
  | .outputDelay => some .outputDelay
  | _ => none

abbrev Cells := Cell → Option TV

/-- These are formal startup choices; vendor startup is a separate bridge. -/
def initialCells : Cells
  | .counter | .manualDelay => some (countTV 0)
  | .comparison | .outputDelay => some (bit false)

def delivered (x : Inputs) : Nat → Option TV
  | 1 => some (wordTV x.sync)
  | 2 => some (wordTV x.syncPeriodSel)
  | 3 => some (wordTV x.syncPeriodVar)
  | _ => none

/-- Evaluate the actual drawing's combinational cone using old storage cells. -/
def comb (c : CoreConfig) (x : Inputs) (st : Cells) : Nat → Node → Option TV
  | 0, _ => none
  | fuel + 1, node =>
    match cellAt node with
    | some cell => st cell
    | none => do
      let p ← (drawing c).prim node
      match p with
      | .ext port .. | .inport port => delivered x port
      | _ => do
        let ins ← (List.range p.arity).mapM fun j => do
          let (src, sp) ← (drawing c).driver node (j + 1)
          if sp = 1 then comb c x st fuel src else none
        match p with
        | .outport _ => ins.head?
        | _ => p.evalComb ins

def evaluationFuel : Nat := 10

def incoming (c : CoreConfig) (x : Inputs) (st : Cells) (node : Node)
    (port : Nat) : Option TV := do
  let (src, sp) ← (drawing c).driver node port
  if sp = 1 then comb c x st evaluationFuel src else none

/-- Simultaneous next-state update through the represented primitive semantics. -/
def advance (c : CoreConfig) (x : Inputs) (st : Cells) : Cells := fun cell => do
  let node := cellNode cell
  let p ← (drawing c).prim node
  let ins := (List.range p.arity).map fun j => incoming c x st node (j + 1)
  if p.stateful then p.stepState (st cell) ins
  else match p with
    | .delay 1 _ => (ins.head?).getD none
    | _ => p.evalComb (← ins.mapM id)

def cells (c : CoreConfig) (xs : Nat → Inputs) : Nat → Cells
  | 0 => initialCells
  | t + 1 => advance c (xs t) (cells c xs t)

def execute (c : CoreConfig) (xs : Nat → Inputs) (t : Nat) : Option TV :=
  comb c (xs t) (cells c xs t) evaluationFuel .out

/-- One public output stream, including clocks zero through the horizon. -/
def run (c : CoreConfig) (xs : Nat → Inputs) (T : Nat) : Array (Array (Option TV)) :=
  #[(List.range (T + 1)).toArray.map (execute c xs)]

theorem drawing_node_count (c : CoreConfig) : (drawing c).blocks.length = 21 := rfl
theorem drawing_wire_count (c : CoreConfig) : (drawing c).wires.length = 27 := rfl

/-- Expanded, initialized inventory. The literal list also binds parameters
that do not affect combinational evaluation, including the register tags. -/
theorem drawing_blocks_exact (c : CoreConfig) :
    (drawing c).blocks = [
      (.sync, .ext 1 { w := 32 } "xps_library/Memory/software_register" softwareRegisterParams),
      (.selector, .ext 2 { w := 32 } "xps_library/Memory/software_register" softwareRegisterParams),
      (.variable, .ext 3 { w := 32 } "xps_library/Memory/software_register" softwareRegisterParams),
      (.constant, .constant { w := 32 } c.rawConstant (toString c.rawConstant) (some "Unsigned")),
      (.selectorSlice, .sliceL 1 0 true false), (.mux, .mux 2 0),
      (.counter, .counter { w := 32, rst := true }), (.comparison, .relational "a>=b" 0),
      (.overshoot, .relational "a>b" 0), (.inhibit, .logical .and 2 0),
      (.compReg, .regRE true false 0),
      (.manualDelay, .delay 1 false), (.manualInvert, .inverter 0),
      (.manualNor, .logical .nor 2 0), (.manualSlice, .sliceL 1 0 true false),
      (.resetOr, .logical .or 2 0), (.outputOr, .logical .or 2 0),
      (.outputDelay, .delay 1 false), (.outputInvert, .inverter 0),
      (.outputNor, .logical .nor 2 0), (.out, .outport 1)] := rfl

theorem register_settings :
    softwareRegisterParams =
      [("io_dir", "From Processor"), ("io_delay", "0"), ("init_val", "0"),
       ("sample_period", "1"), ("names", "reg"), ("bitwidths", "32"),
       ("bin_pts", "0"), ("arith_types", "0"), ("sim_port", "on"),
       ("show_format", "on")] := rfl

theorem drawing_names_exact (c : CoreConfig) :
    (drawing c).blocks.map (fun b => (drawing c).name b.1) =
      ["sync", "sync_period_sel", "sync_period_var", "sync_period_const",
       "Slice1", "Mux", "Counter3", "Relational", "Overshoot", "Inhibit", "CompReg", "posedge3/Delay",
       "posedge3/Inverter", "posedge3/edge_op", "Slice2", "Logical1", "Logical",
       "posedge1/Delay", "posedge1/Inverter", "posedge1/edge_op", "sync_out"] := rfl

/-- Bind every port, even when interchanging two wires preserves Boolean values. -/
theorem drawing_wires_exact (c : CoreConfig) :
    (drawing c).wires = [
      ⟨.sync, 1, .manualDelay, 1⟩, ⟨.sync, 1, .manualInvert, 1⟩,
      ⟨.manualInvert, 1, .manualNor, 1⟩, ⟨.manualDelay, 1, .manualNor, 2⟩,
      ⟨.manualNor, 1, .manualSlice, 1⟩, ⟨.manualSlice, 1, .resetOr, 2⟩,
      ⟨.manualSlice, 1, .outputOr, 2⟩, ⟨.comparison, 1, .compReg, 1⟩,
      ⟨.counter, 1, .overshoot, 1⟩, ⟨.mux, 1, .overshoot, 2⟩,
      ⟨.resetOr, 1, .inhibit, 1⟩, ⟨.overshoot, 1, .inhibit, 2⟩,
      ⟨.inhibit, 1, .compReg, 2⟩, ⟨.compReg, 1, .resetOr, 1⟩,
      ⟨.compReg, 1, .outputOr, 1⟩, ⟨.resetOr, 1, .counter, 1⟩,
      ⟨.counter, 1, .comparison, 1⟩, ⟨.selector, 1, .selectorSlice, 1⟩,
      ⟨.selectorSlice, 1, .mux, 1⟩, ⟨.constant, 1, .mux, 2⟩, ⟨.variable, 1, .mux, 3⟩,
      ⟨.mux, 1, .comparison, 2⟩, ⟨.outputOr, 1, .outputDelay, 1⟩,
      ⟨.outputOr, 1, .outputInvert, 1⟩, ⟨.outputInvert, 1, .outputNor, 1⟩,
      ⟨.outputDelay, 1, .outputNor, 2⟩, ⟨.outputNor, 1, .out, 1⟩] := rfl

end Casper.Blocks.SyncGen
