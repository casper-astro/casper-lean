/- Optional streams of the actual table-mode coeff_gen drawing. -/
import CasperLean.Blocks.CoeffGenTableStructure
import CasperLean.Core.RunScheduleLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

abbrev CGTableStream := Array (Option TV)
abbrev CGTableOutputs := Array CGTableStream

structure CGTableContext where
  p : CoeffGenP
  plan : CoeffGenTablePlan
  override : Option (Array CGTableStream → ℕ → Array CGTableStream)

def CGTableContext.graph (c : CGTableContext) : Netlist CG :=
  coeffGenTableDrawing c.p c.plan c.override

def cgtNone (T : ℕ) : CGTableStream := Array.replicate (T+1) none

def cgtInput (ins : Array CGTableStream) (T k : ℕ) : CGTableStream :=
  (List.range (T+1)).toArray.map fun t => (ins[k]?.bind (·[t]?)).getD none

def cgtAt (outs : CGTableOutputs) (T q : ℕ) : CGTableStream := outs[q]?.getD (cgtNone T)

def cgtCounter (c : CGTableContext) (ins : Array CGTableStream) (T : ℕ) : CGTableOutputs :=
  runBlockStreams ins T (.counter {w := c.plan.tableBits + c.p.stepPeriod, rst := true, en := c.p.async})
    ([cgtInput ins T 0] ++ if c.p.async then [cgtInput ins T 1] else [])

def cgtSlice (c : CGTableContext) (ins : Array CGTableStream) (T : ℕ) : CGTableOutputs :=
  runBlockStreams ins T (.sliceU c.plan.tableBits 0 false) [cgtAt (cgtCounter c ins T) T 0]

def cgtReverse (c : CGTableContext) (ins : Array CGTableStream) (T : ℕ) : CGTableOutputs :=
  runBlockStreams ins T (coeffGenTableReverse c.plan) [cgtAt (cgtSlice c ins T) T 0]

def cgtAddress (c : CGTableContext) (ins : Array CGTableStream) (T : ℕ) : CGTableStream :=
  if c.plan.inorder then cgtAt (cgtReverse c ins T) T 0 else cgtAt (cgtSlice c ins T) T 0

def cgtConcat (_c : CGTableContext) (ins : Array CGTableStream) (T : ℕ) : CGTableOutputs :=
  runBlockStreams ins T (.concat 2) [cgtInput ins T 1,cgtInput ins T 2]

def cgtCosin (c : CGTableContext) (ins : Array CGTableStream) (T : ℕ) : CGTableOutputs :=
  runBlockStreams ins T (coeffGenTableLookup c.p c.plan c.override)
    ([cgtAddress c ins T] ++
      if c.p.async ∧ c.p.misc then [cgtAt (cgtConcat c ins T) T 0]
      else if c.p.async ∨ c.p.misc then [cgtInput ins T 1] else [])

def cgtPack (c : CGTableContext) (ins : Array CGTableStream) (T : ℕ) : CGTableOutputs :=
  runBlockStreams ins T coeffGenTablePack [cgtAt (cgtCosin c ins T) T 0,cgtAt (cgtCosin c ins T) T 1]

def cgtSlice1 (c : CGTableContext) (ins : Array CGTableStream) (T : ℕ) : CGTableOutputs :=
  runBlockStreams ins T (.sliceU 1 0 false) [cgtAt (cgtCosin c ins T) T 2]

def cgtSlice2 (c : CGTableContext) (ins : Array CGTableStream) (T : ℕ) : CGTableOutputs :=
  runBlockStreams ins T (.sliceT (-1) 0) [cgtAt (cgtCosin c ins T) T 2]

def cgtValid (c : CGTableContext) (ins : Array CGTableStream) (T : ℕ) : CGTableStream :=
  if c.p.misc then cgtAt (cgtSlice1 c ins T) T 0 else cgtAt (cgtCosin c ins T) T 2

def cgtMisc (c : CGTableContext) (ins : Array CGTableStream) (T : ℕ) : CGTableStream :=
  if c.p.async then cgtAt (cgtSlice2 c ins T) T 0 else cgtAt (cgtCosin c ins T) T 2

/-- The physical output streams; every intermediate library node uses its original semantics. -/
def coeffGenTableRunStreams (c : CGTableContext) (ins : Array CGTableStream) (T : ℕ) : Array CGTableStream :=
  #[cgtAt (cgtPack c ins T) T 0] ++
    (if c.p.async then #[cgtValid c ins T] else #[]) ++
    (if c.p.misc then #[cgtMisc c ins T] else #[])

end Casper.Blocks
