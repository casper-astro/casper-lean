/- Exact primitive-stream stages of both convert_of drawing branches. -/
import CasperLean.Blocks.ConvertOfProofs
import CasperLean.Core.AcyclicRunLemmas

namespace Casper.Convert
open Casper.HW Casper.HW.Netlist

/-- The runner's physical stream fallback. -/
def convertOfRunAt (outs : Array (Array (Option TV))) (T q : ℕ) : Array (Option TV) :=
  outs[q]?.getD (Array.replicate (T+1) none)

def convertOfRunInput (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (List.range (T+1)).toArray.map fun t => (ins[0]?.bind (·[t]?)).getD none

def convertOfRunData (p : ConvertOfP) (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) :=
  runBlockStreams ins T (.xconvert .signed p.bitWidthO.toNat p.binaryPointO p.q p.o p.latency)
    [convertOfRunInput ins T]

def convertOfRunSlice (ins : Array (Array (Option TV))) (T j : ℕ) : Array (Array (Option TV)) :=
  runBlockStreams ins T (.sliceU 1 (-(j : ℤ)) true) [convertOfRunInput ins T]

def convertOfRunInvert (ins : Array (Array (Option TV))) (T j : ℕ) : Array (Array (Option TV)) :=
  runBlockStreams ins T (.inverter 0) [convertOfRunAt (convertOfRunSlice ins T j) T 0]

/-- `inverted=true` is the all-zero circuit, fed by the inverted slices. -/
def convertOfRunNand (p : ConvertOfP) (ins : Array (Array (Option TV))) (T : ℕ)
    (inverted : Bool) : Array (Array (Option TV)) :=
  runBlockStreams ins T (.logical .nand (convertOfCount p) (p.latency-convertOfAndLatency p))
    ((List.range (convertOfCount p)).map fun j => convertOfRunAt
      (if inverted then convertOfRunInvert ins T j else convertOfRunSlice ins T j) T 0)

def convertOfRunFlag (p : ConvertOfP) (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) :=
  if convertOfLost p = 0 then
    runBlockStreams ins T (.constant {w:=1,bool:=true} 0 "0") []
  else runBlockStreams ins T (.logical .and 2 (convertOfAndLatency p))
    [convertOfRunAt (convertOfRunNand p ins T true) T 0,
     convertOfRunAt (convertOfRunNand p ins T false) T 0]

/-- Both physical outputs, retaining the actual primitive latency and missing-input rules. -/
def convertOfRunStreams (p : ConvertOfP) (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) :=
  #[convertOfRunAt (convertOfRunData p ins T) T 0,convertOfRunAt (convertOfRunFlag p ins T) T 0]

end Casper.Convert
