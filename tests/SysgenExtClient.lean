import CasperLean.Core.SysgenExt

namespace Casper.Simulink.SysgenExt.Test

/-- First twelve pre-edge samples from the VMC 2025.1 eight-bit LFSR probes.
Edge 4 loads a new word or serial zero. Edges 5 and 6 stall, including a load
on edge 6. Edge 10 resets with enable low and load high. -/
def trace (galois xnor parallelIn parallelOut : Bool) : List Nat :=
  let c : LfsrCfg := { w := 8, polynomial := 0x1d, seed := 0xa7, galois, xnor,
                       parallelIn, parallelOut, reloadable := true, rst := true, en := true }
  let input : Stream (Lfsr.inputs c) := fun t =>
    let din := if parallelIn then (13 + 37 * t) % 256 else t % 2
    let row := [din, (t == 4 || t == 6 || t == 10).toNat, (t == 10).toNat,
                (t != 5 && t != 6 && t != 10).toNat]
    ⟨fun i => BitVec.ofNat _ (row.getD i.val 0), false⟩
  (List.range 12).map fun t => (((Lfsr.block c).run input t).data ()).toNat

-- Each parallel trace has a serial counterpart on the same inputs.
def matchesProbe (galois xnor parallelIn : Bool) (words serial : List Nat) : Bool :=
  trace galois xnor parallelIn true == words && trace galois xnor parallelIn false == serial

#guard matchesProbe false false false [167,78,157,59,119,238,238,238,221,187,118,167]
  [1,0,1,0,0,1,1,1,1,1,0,1]
#guard matchesProbe false false true [167,78,157,59,119,161,161,161,66,132,9,167]
  [1,0,1,0,0,1,1,1,0,1,0,1]
#guard matchesProbe false true false [167,79,158,60,120,240,240,240,224,193,130,167]
  [1,0,1,0,0,1,1,1,1,1,1,1]
#guard matchesProbe false true true [167,79,158,60,120,161,161,161,67,135,14,167]
  [1,0,1,0,0,1,1,1,0,1,0,1]
#guard matchesProbe true false false [167,83,166,81,162,68,68,68,136,13,26,167]
  [1,0,1,0,1,0,0,0,1,0,0,1]
#guard matchesProbe true false true [167,83,166,81,162,161,161,161,95,190,97,167]
  [1,0,1,0,1,1,1,1,0,1,0,1]
#guard matchesProbe true true false [167,79,130,5,22,44,44,44,68,148,41,167]
  [1,0,1,0,0,0,0,0,0,1,0,1]
#guard matchesProbe true true true [167,79,130,5,22,161,161,161,67,154,53,167]
  [1,0,1,0,0,1,1,1,0,1,0,1]

end Casper.Simulink.SysgenExt.Test
