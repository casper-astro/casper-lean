/- Full optional streams for the generated order-one reorder graph. -/
import CasperLean.Blocks.ReorderSourceOrder1
import CasperLean.Core.AcyclicRunLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def reorderO1First (T : ℕ) (outs : Array (Array (Option TV))) : Array (Option TV) :=
  outs[0]?.getD (Array.replicate (T+1) none)

/-- Every actual block's stream in the original source order. -/
def reorderO1Table (map : List ℤ) (ml bl fl : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Array (Option TV))) := Id.run do
  let nl := reorderSyncO1Raw map ml bl fl
  let one := reorderO1First T
  let v (i : ℕ) (xs : List (Array (Option TV))) := runBlockStreams ins T (runPrim nl i) xs
  let s0 := v 0 []
  let s1 := v 1 [one s0]
  let s2 := v 2 [one s0]
  let s3 := v 3 [one s0]
  let s4 := v 4 [one s2]
  let s5 := v 5 [one s4]
  let s6 := v 6 [one s3]
  let s7 := v 7 [one s6]
  let s8 := v 8 []
  let s9 := v 9 [one s8]
  let s10 := v 10 [one s9,one s1]
  let s11 := v 11 [one s9,one s10]
  let s12 := v 12 [one s11]
  let s13 := v 13 [one s12]
  let s14 := v 14 []
  let s15 := v 15 [one s14]
  let s17 := v 17 [one s15,one s7]
  let s16 := v 16 [one s17]
  return #[s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17]

def reorderO1Outputs (map : List ℤ) (ml bl fl : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) :=
  let tab := reorderO1Table map ml bl fl ins T
  #[reorderO1First T tab[13]!, reorderO1First T tab[5]!, reorderO1First T tab[16]!]

end Casper.Blocks
