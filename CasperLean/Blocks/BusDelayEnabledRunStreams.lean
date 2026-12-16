/- Full optional streams through the actual enabled bus_delay children. -/
import CasperLean.Blocks.BusDelayEnabledRunStructure

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

abbrev BdeStream := Array (Option TV)
abbrev BdeOutputs := Array BdeStream

def bdeRunNone (T : ℕ) : BdeStream := Array.replicate (T+1) none
def bdeRunInput (ins : Array BdeStream) (T port : ℕ) : BdeStream :=
  (List.range (T+1)).toArray.map fun t => (ins[port-1]?.bind (·[t]?)).getD none
def bdeRunPort (T : ℕ) (outs : BdeOutputs) (port : ℕ) : BdeStream :=
  outs[port-1]?.getD (bdeRunNone T)

def bdeRunSplit (ws : List ℕ) (L : ℕ) (r : Bool) (ins : Array BdeStream) (T : ℕ) : BdeOutputs :=
  runBlockStreams ins T (bdeRunPrim ws L r .dinExpand) [bdeRunInput ins T 1]
def bdeRunEnSplit (ws : List ℕ) (L : ℕ) (r : Bool) (ins : Array BdeStream) (T : ℕ) : BdeOutputs :=
  runBlockStreams ins T (bdeRunPrim ws L r .enExpand) [bdeRunInput ins T 2]
def bdeRunLane (ws : List ℕ) (L : ℕ) (r : Bool) (ins : Array BdeStream) (T port : ℕ) : BdeOutputs :=
  runBlockStreams ins T (bdeRunPrim ws L r (.del port))
    [bdeRunPort T (bdeRunSplit ws L r ins T) port,bdeRunPort T (bdeRunEnSplit ws L r ins T) port]
def bdeRunMisc (ws : List ℕ) (L : ℕ) (r : Bool) (ins : Array BdeStream) (T : ℕ) : BdeOutputs :=
  runBlockStreams ins T (bdeRunPrim ws L r .dmisc) [bdeRunInput ins T 3]
def bdeRunJoin (ws : List ℕ) (L : ℕ) (r : Bool) (ins : Array BdeStream) (T : ℕ) : BdeOutputs :=
  runBlockStreams ins T (bdeRunPrim ws L r .doutCompress)
    ((List.range ws.length).map fun i => bdeRunPort T (bdeRunLane ws L r ins T (i+1)) 1)

def bdeRunStreams (ws : List ℕ) (L : ℕ) (r : Bool)
    (ins : Array BdeStream) (T : ℕ) : BusDelayV → BdeOutputs
  | .din => #[bdeRunInput ins T 1] | .en => #[bdeRunInput ins T 2] | .misci => #[bdeRunInput ins T 3]
  | .dinExpand => bdeRunSplit ws L r ins T | .enExpand => bdeRunEnSplit ws L r ins T
  | .del port => bdeRunLane ws L r ins T port | .dmisc => bdeRunMisc ws L r ins T
  | .doutCompress => bdeRunJoin ws L r ins T
  | .dout => #[bdeRunPort T (bdeRunJoin ws L r ins T) 1]
  | .misco => #[bdeRunPort T (bdeRunMisc ws L r ins T) 1]

def bdeRunTable (ws : List ℕ) (L : ℕ) (m r : Bool) (ins : Array BdeStream) (T : ℕ) : Array BdeOutputs :=
  (busDelayEnabledDrawing ws L m r).blocks.toArray.map fun b => bdeRunStreams ws L r ins T b.1
def bdeRunOutputs (ws : List ℕ) (L : ℕ) (m r : Bool) (ins : Array BdeStream) (T : ℕ) : BdeOutputs :=
  #[bdeRunPort T (bdeRunJoin ws L r ins T) 1] ++
    if m then #[bdeRunPort T (bdeRunMisc ws L r ins T) 1] else #[]

theorem bdeRunStreams_equation (ws : List ℕ) (L : ℕ) (r : Bool)
    (ins : Array BdeStream) (T : ℕ) (k : BusDelayV) :
    bdeRunStreams ws L r ins T k =
      runBlockStreams ins T (bdeRunPrim ws L r k)
        ((bdeRunDeps ws k).map fun d => bdeRunPort T (bdeRunStreams ws L r ins T d.1) d.2) := by
  cases k <;> first
    | rfl
    | simp only [bdeRunStreams,bdeRunJoin,bdeRunDeps,List.map_map,Function.comp_def]

end Casper.Blocks
