/- Exact source streams along the order-two reorder address datapath. -/
import CasperLean.Blocks.ReorderRunOrder2SliceHW

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

def rdoTableAt (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T i : ℕ) : Array (Option TV) :=
  reorderO2First T ((reorderO2Table map ml bl fl bramMap ins T)[i]!)

def rdoDelaySel (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :=
  rdoTableAt map ml bl fl bramMap ins T 19
def rdoDelayD0 (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :=
  rdoTableAt map ml bl fl bramMap ins T 20
def rdoMap1 (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :=
  rdoTableAt map ml bl fl bramMap ins T 26
def rdoDelayMap1 (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :=
  rdoTableAt map ml bl fl bramMap ins T 27
def rdoMux (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :=
  rdoTableAt map ml bl fl bramMap ins T 25
def rdoAddrRep (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :=
  rdoTableAt map ml bl fl bramMap ins T 21
def rdoAddrExpand (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :=
  rdoTableAt map ml bl fl bramMap ins T 22

theorem rdoDelaySel_stream (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    rdoDelaySel map ml bl fl bramMap ins T =
      reorderO2First T (runBlockStreams ins T (.delay ml true)
        [rdoSlice1 map ml bl fl bramMap ins T]) := by
  simp [rdoDelaySel,rdoTableAt,rdoSlice1,reorderO2Table,reorderO2First,
    runPrim,reorderSyncO2Raw]

theorem rdoDelayD0_stream (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    rdoDelayD0 map ml bl fl bramMap ins T =
      reorderO2First T (runBlockStreams ins T (.delay ml true)
        [rdoSlice2 map ml bl fl bramMap ins T]) := by
  simp [rdoDelayD0,rdoTableAt,rdoSlice2,reorderO2Table,reorderO2First,
    runPrim,reorderSyncO2Raw]

theorem rdoMap1_stream (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    rdoMap1 map ml bl fl bramMap ins T =
      reorderO2First T (runBlockStreams ins T
        (.romLoop (map.map Int.toNat) {w:=Nat.log2 (map.length-1)+1} ml
          [("depth",toString map.length),("initVector",mat2str map),
            ("latency",toString ml),("arith_type","Unsigned"),
            ("n_bits",toString (Nat.log2 (map.length-1)+1)),("bin_pt","0"),
            ("distributed_mem",if bramMap then "Block RAM" else "Distributed memory")])
        [rdoSlice2 map ml bl fl bramMap ins T]) := by
  simp [rdoMap1,rdoTableAt,rdoSlice2,reorderO2Table,reorderO2First,
    runPrim,reorderSyncO2Raw]

theorem rdoDelayMap1_stream (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    rdoDelayMap1 map ml bl fl bramMap ins T =
      reorderO2First T (runBlockStreams ins T (.delay 0 true)
        [rdoMap1 map ml bl fl bramMap ins T]) := by
  simp [rdoDelayMap1,rdoMap1,rdoTableAt,reorderO2Table,reorderO2First,
    runPrim,reorderSyncO2Raw]

theorem rdoMux_stream (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    rdoMux map ml bl fl bramMap ins T =
      reorderO2First T (runBlockStreams ins T (.mux 2 1)
        [rdoDelaySel map ml bl fl bramMap ins T,
          rdoDelayD0 map ml bl fl bramMap ins T,
          rdoDelayMap1 map ml bl fl bramMap ins T]) := by
  simp [rdoMux,rdoDelaySel,rdoDelayD0,rdoDelayMap1,rdoTableAt,
    reorderO2Table,reorderO2First,runPrim,reorderSyncO2Raw]

end Casper.Blocks
