/- Optional streams of the actual complex-unscrambler source graph.
Each value below is produced by the real primitive or generated library child;
no ideal reordering or coefficient semantics is substituted. -/
import CasperLean.Blocks.BiplexCplxUnscramblerProofs
import CasperLean.Core.RunScheduleLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

abbrev BcuStream := Array (Option TV)
abbrev BcuOutputs := Array BcuStream

def bcurAt (outs : BcuOutputs) (T q : ℕ) : BcuStream :=
  outs[q]?.getD (Array.replicate (T+1) none)

def bcurInput (ins : Array BcuStream) (T k : ℕ) : BcuOutputs :=
  runBlockStreams ins T (.inport (k+1)) []

def bcurConstant (p : BiplexCplxUnscramblerP) (ins : Array BcuStream) (T : ℕ) : BcuOutputs :=
  runBlockStreams ins T (bcuThreshold p) []

def bcurEnableConst (p : BiplexCplxUnscramblerP) (ins : Array BcuStream) (T : ℕ) : BcuOutputs :=
  runBlockStreams ins T (bcuEnableConstant p) []

def bcurCounter0 (p : BiplexCplxUnscramblerP) (ins : Array BcuStream) (T : ℕ) : BcuOutputs :=
  runBlockStreams ins T (bcuCounter p)
    ([bcurAt (bcurInput ins T 2) T 0] ++
      if p.async then [bcurAt (bcurInput ins T 3) T 0] else [])

def bcurRel (ins : Array BcuStream) (T : ℕ) (a b : BcuOutputs) : BcuOutputs :=
  runBlockStreams ins T (.relational "a<=b" 0) [bcurAt a T 0,bcurAt b T 0]

def bcurConv (ins : Array BcuStream) (T : ℕ) (a : BcuOutputs) : BcuOutputs :=
  runBlockStreams ins T bcuConvert [bcurAt a T 0]

def bcurBarrel0 (p : BiplexCplxUnscramblerP) (ins : Array BcuStream) (T : ℕ) : BcuOutputs :=
  runBlockStreams ins T (bcuBarrelPrim p)
    ([bcurAt (bcurConv ins T (bcurRel ins T (bcurConstant p ins T) (bcurCounter0 p ins T))) T 0,
      bcurAt (bcurInput ins T 2) T 0,bcurAt (bcurInput ins T 0) T 0,bcurAt (bcurInput ins T 1) T 0] ++
      if p.async then [bcurAt (bcurInput ins T 3) T 0] else [])

def bcurReorder (p : BiplexCplxUnscramblerP) (ins : Array BcuStream) (T : ℕ) (second : Bool) : BcuOutputs :=
  let b := bcurBarrel0 p ins T
  let en := if p.async then bcurAt b T 3 else bcurAt (bcurEnableConst p ins T) T 0
  runBlockStreams ins T (bcuReorderPrim p second)
    [bcurAt b T 0,en,bcurAt b T (if second then 2 else 1)]

def bcurCounter1 (p : BiplexCplxUnscramblerP) (ins : Array BcuStream) (T : ℕ) : BcuOutputs :=
  let r := bcurReorder p ins T false
  runBlockStreams ins T (bcuCounter p)
    ([bcurAt r T 0] ++ if p.async then [bcurAt r T 1] else [])

def bcurBarrel1 (p : BiplexCplxUnscramblerP) (ins : Array BcuStream) (T : ℕ) : BcuOutputs :=
  let a := bcurReorder p ins T false
  let b := bcurReorder p ins T true
  runBlockStreams ins T (bcuBarrelPrim p)
    ([bcurAt (bcurConv ins T (bcurRel ins T (bcurConstant p ins T) (bcurCounter1 p ins T))) T 0,
      bcurAt a T 0,bcurAt a T 2,bcurAt b T 2] ++
      if p.async then [bcurAt b T 1] else [])

def bcurPort (ins : Array BcuStream) (T port : ℕ) (src : BcuOutputs) (q : ℕ) : BcuOutputs :=
  runBlockStreams ins T (.outport port) [bcurAt src T q]

def bcurTerm (ins : Array BcuStream) (T : ℕ) (src : BcuOutputs) (q : ℕ) : BcuOutputs :=
  runBlockStreams ins T (.sink "Terminator" []) [bcurAt src T q]

def bcurValue (p : BiplexCplxUnscramblerP) (ins : Array BcuStream) (T : ℕ) :
    BiplexCplxUnscramblerV → BcuOutputs
  | .even => bcurInput ins T 0 | .odd => bcurInput ins T 1 | .sync => bcurInput ins T 2
  | .en => bcurInput ins T 3
  | .counter => bcurCounter0 p ins T
  | .constant1 | .constant2 => bcurConstant p ins T
  | .relational => bcurRel ins T (bcurConstant p ins T) (bcurCounter0 p ins T)
  | .convert => bcurConv ins T (bcurRel ins T (bcurConstant p ins T) (bcurCounter0 p ins T))
  | .barrel => bcurBarrel0 p ins T
  | .reorder => bcurReorder p ins T false | .reorder1 => bcurReorder p ins T true
  | .term0 => bcurTerm ins T (bcurReorder p ins T true) 0
  | .counter1 => bcurCounter1 p ins T
  | .relational1 => bcurRel ins T (bcurConstant p ins T) (bcurCounter1 p ins T)
  | .convert1 => bcurConv ins T (bcurRel ins T (bcurConstant p ins T) (bcurCounter1 p ins T))
  | .barrel1 => bcurBarrel1 p ins T
  | .pol1 => bcurPort ins T 1 (bcurBarrel1 p ins T) 1
  | .pol2 => bcurPort ins T 2 (bcurBarrel1 p ins T) 2
  | .syncOut => bcurPort ins T 3 (bcurBarrel1 p ins T) 0
  | .valid => bcurPort ins T 4 (bcurBarrel1 p ins T) 3
  | .term1 => bcurTerm ins T (bcurReorder p ins T true) 1
  | .term2 => bcurTerm ins T (bcurReorder p ins T false) 1
  | .enableConst => bcurEnableConst p ins T

/-- Complete candidate values, indexed in the actual source creation order. -/
def bcurValues (p : BiplexCplxUnscramblerP) (ins : Array BcuStream) (T : ℕ) : Array BcuOutputs :=
  (biplexCplxUnscramblerRaw p).blocks.toArray.map fun v => bcurValue p ins T v.1

def bcurTable (p : BiplexCplxUnscramblerP) (ins : Array BcuStream) (T : ℕ) : RunState :=
  (bcurValues p ins T).map some

def bcurInitial (p : BiplexCplxUnscramblerP) : RunState :=
  Array.replicate (biplexCplxUnscramblerRaw p).blocks.length none

/-- First synchronous scan: the enable Constant occurs after both reorders.
The asynchronous source order is already topological. -/
def bcurScanOne (p : BiplexCplxUnscramblerP) (ins : Array BcuStream) (T : ℕ) : RunState :=
  if p.async then bcurTable p ins T else
    #[some (bcurInput ins T 0),some (bcurInput ins T 1),some (bcurInput ins T 2),
      some (bcurCounter0 p ins T),some (bcurConstant p ins T),
      some (bcurRel ins T (bcurConstant p ins T) (bcurCounter0 p ins T)),
      some (bcurConv ins T (bcurRel ins T (bcurConstant p ins T) (bcurCounter0 p ins T))),
      some (bcurBarrel0 p ins T),none,none,none,some (bcurConstant p ins T),
      none,none,none,none,none,none,none,none,none,some (bcurEnableConst p ins T)]

def bcurOutputs (p : BiplexCplxUnscramblerP) (ins : Array BcuStream) (T : ℕ) : BcuOutputs :=
  let b := bcurBarrel1 p ins T
  #[bcurAt (bcurPort ins T 1 b 1) T 0,bcurAt (bcurPort ins T 2 b 2) T 0,
    bcurAt (bcurPort ins T 3 b 0) T 0] ++
  if p.async then #[bcurAt (bcurPort ins T 4 b 3) T 0] else #[]

end Casper.Blocks
