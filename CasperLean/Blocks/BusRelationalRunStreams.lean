/- Exact optional primitive/library streams for bus_relational. -/
import CasperLean.Blocks.BusRelationalRunStructure

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def busRelationalRunAt (outs : Array (Array (Option TV))) (T q : ℕ) : Array (Option TV) :=
  outs[q]?.getD (Array.replicate (T+1) none)

def busRelationalRunInput (ins : Array (Array (Option TV))) (T k : ℕ) : Array (Option TV) :=
  (List.range (T+1)).toArray.map fun t => (ins[k]?.bind (·[t]?)).getD none

def busRelationalRunSplitStreams (ls : List BusExpandLane)
    (ins : Array (Array (Option TV))) (T k : ℕ) : Array (Array (Option TV)) :=
  runBlockStreams ins T (busRelationalRunSplit ls) [busRelationalRunInput ins T k]

def busRelationalRunLane (as bs : List BusExpandLane) (r : BusRelation) (L : ℕ)
    (aPort bPort : ℕ → ℕ) (ins : Array (Array (Option TV))) (T i : ℕ) : Array (Array (Option TV)) :=
  runBlockStreams ins T (.relational r.mode L)
    [busRelationalRunAt (busRelationalRunSplitStreams as ins T 0) T (aPort i),
     busRelationalRunAt (busRelationalRunSplitStreams bs ins T 1) T (bPort i)]

def busRelationalRunPack (as bs : List BusExpandLane) (r : BusRelation) (L N : ℕ)
    (aPort bPort : ℕ → ℕ) (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) :=
  runBlockStreams ins T (bussifyPrim N) ((List.range N).map fun i =>
    busRelationalRunAt (busRelationalRunLane as bs r L aPort bPort ins T i) T 0)

def busRelationalRunStreams (as bs : List BusExpandLane) (r : BusRelation) (L N : ℕ)
    (aPort bPort : ℕ → ℕ) (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) :=
  #[busRelationalRunAt (busRelationalRunPack as bs r L N aPort bPort ins T) T 0]

end Casper.Blocks
