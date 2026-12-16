/- Exact nested optional streams of the real matched-vector bus_mult. -/
import CasperLean.Blocks.BusMultGenerator
import CasperLean.Core.AcyclicRunLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

abbrev BusMultStream := Array (Option TV)
abbrev BusMultOutputs := Array BusMultStream
def busMultRunNone (T : ℕ) : BusMultStream := Array.replicate (T+1) none

def busMultRunInput (ins : Array BusMultStream) (T k : ℕ) : BusMultStream :=
  (List.range (T+1)).toArray.map fun t => (ins[k]?.bind (·[t]?)).getD none

def busMultRunRep (ins : Array BusMultStream) (T k : ℕ) : BusMultOutputs :=
  runBlockStreams ins T busMultRep [busMultRunInput ins T k]

def busMultRunSplitA (lanes : List BusMultLane) (ins : Array BusMultStream) (T : ℕ) : BusMultOutputs :=
  runBlockStreams ins T (busMultSplit (busMultInputsA lanes)) [(busMultRunRep ins T 0)[0]?.getD (busMultRunNone T)]
def busMultRunSplitB (lanes : List BusMultLane) (ins : Array BusMultStream) (T : ℕ) : BusMultOutputs :=
  runBlockStreams ins T (busMultSplit (busMultInputsB lanes)) [(busMultRunRep ins T 1)[0]?.getD (busMultRunNone T)]

def busMultRunLane (lanes : List BusMultLane) (L : ℕ) (I : BusMultImpl)
    (ins : Array BusMultStream) (T i : ℕ) : BusMultOutputs :=
  runBlockStreams ins T ((busMultAt lanes i).primitive L I)
    [(busMultRunSplitA lanes ins T)[i]?.getD (busMultRunNone T),
     (busMultRunSplitB lanes ins T)[i]?.getD (busMultRunNone T)]

def busMultRunJoin (lanes : List BusMultLane) (L : ℕ) (I : BusMultImpl)
    (ins : Array BusMultStream) (T : ℕ) : BusMultOutputs :=
  runBlockStreams ins T (bussifyPrim lanes.length)
    ((List.range lanes.length).map fun i => (busMultRunLane lanes L I ins T i)[0]?.getD (busMultRunNone T))

def busMultRunMisc (L : ℕ) (ins : Array BusMultStream) (T : ℕ) : BusMultOutputs :=
  runBlockStreams ins T (.delay L true) [busMultRunInput ins T 2]

/-- Exact physical output streams of the actual nested children, including missing samples. -/
def busMultRunStreams (lanes : List BusMultLane) (L : ℕ)
    (m : Bool) (I : BusMultImpl) (ins : Array BusMultStream) (T : ℕ) : Array BusMultStream :=
  if m then #[(busMultRunJoin lanes L I ins T)[0]?.getD (busMultRunNone T),
    (busMultRunMisc L ins T)[0]?.getD (busMultRunNone T)]
  else #[(busMultRunJoin lanes L I ins T)[0]?.getD (busMultRunNone T)]

end Casper.Blocks
