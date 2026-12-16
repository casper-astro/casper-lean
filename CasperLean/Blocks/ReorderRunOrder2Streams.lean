/- Optional stream equations for the original single-lane order-two reorder graph. -/
import CasperLean.Blocks.ReorderSourceOrder2
import CasperLean.Core.AcyclicRunLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- The stream on the first physical output of a computed block, with the
original runner's absent-stream fallback. -/
def reorderO2First (T : ℕ) (outs : Array (Array (Option TV))) : Array (Option TV) :=
  outs[0]?.getD (Array.replicate (T+1) none)

/-- Every block's full optional output stream, in the source block order.
Each equation calls the original `runBlockStreams` on the original primitive;
`buf` therefore uses the actual read-before-write initialized RAM library
function, and `syncDelayEn` uses its actual nested library runner. -/
def reorderO2Table (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Array (Option TV))) := Id.run do
  let nl := reorderSyncO2Raw map ml bl fl bramMap
  let one := reorderO2First T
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
  let s17 := v 17 [one s8,one s0]
  let s18 := v 18 [one s17]
  let s20 := v 20 [one s18]
  let s24 := v 24 [one s17]
  let s19 := v 19 [one s24]
  let s26 := v 26 [one s18]
  let s27 := v 27 [one s26]
  let s25 := v 25 [one s19,one s20,one s27]
  let s21 := v 21 [one s25]
  let s22 := v 22 [one s21]
  let s23 := v 23 [one s22,one s15,one s7]
  let s16 := v 16 [one s23]
  return #[s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,
    s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27]

/-- Physical output order of the original initializer: sync, valid, data. -/
def reorderO2Outputs (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) :=
  let table := reorderO2Table map ml bl fl bramMap ins T
  #[reorderO2First T table[13]!, reorderO2First T table[5]!, reorderO2First T table[16]!]

end Casper.Blocks
