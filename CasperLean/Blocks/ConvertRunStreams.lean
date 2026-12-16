/- Exact optional node streams of the source's fixed convert circuit. -/
import CasperLean.Blocks.ConvertProofs
import CasperLean.Core.AcyclicRunLemmas

namespace Casper.Convert
open Casper.HW Casper.HW.Netlist

/-- The actual first output of a source primitive, with the runner's fallback. -/
def cvRunPort (T : ℕ) (a : Array (Array (Option TV))) : Array (Option TV) :=
  a[0]?.getD (Array.replicate (T+1) none)

def cvRunInput (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  cvRunPort T (runBlockStreams ins T (.inport 1) [])

def cvRunReint (_p : ConvertP) (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  cvRunPort T (runBlockStreams ins T (.reinterpret .unsigned 0) [cvRunInput ins T])

def cvRunOne (_p : ConvertP) (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  cvRunPort T (runBlockStreams ins T (.constant {w:=1} 1 "1") [])

def cvRunAlmostHalf (p : ConvertP) (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  let ah := almostHalf (cvQuant p) (cvChop p)
  cvRunPort T (runBlockStreams ins T (.constant {w:=(p.binPtIn+1).toNat} ah (toString ah)) [])

def cvRunBit (p : ConvertP) (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  cvRunPort T (runBlockStreams ins T
    (.sliceL 1 (cvOffset (cvQuant p) (p.binPtIn-p.binPtOut)) false (cvMsb (cvQuant p)))
    [cvRunInput ins T])

def cvRunTweak (p : ConvertP) (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  cvRunPort T (runBlockStreams ins T (.logical (cvFn (cvQuant p)) 2 0)
    [cvRunBit p ins T,cvRunOne p ins T])

def cvRunConcat (p : ConvertP) (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  cvRunPort T (runBlockStreams ins T (.concat 2) [cvRunReint p ins T,cvRunTweak p ins T])

def cvRunForce1 (p : ConvertP) (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  cvRunPort T (runBlockStreams ins T (.reinterpret .signed (p.binPtIn+1)) [cvRunConcat p ins T])

def cvRunForce2 (p : ConvertP) (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  cvRunPort T (runBlockStreams ins T (.reinterpretBp (p.binPtIn+1)) [cvRunAlmostHalf p ins T])

/-- Actual registered adder output, including current-input gating, primitive
slice failures, constant clipping and arbitrary changes in input type. -/
def cvRunAdder (p : ConvertP) (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  cvRunPort T (runBlockStreams ins T
    (.addUser .signed p.nBitsOut p.binPtOut .truncate p.o p.latency)
    [cvRunForce1 p ins T,cvRunForce2 p ins T])

end Casper.Convert
