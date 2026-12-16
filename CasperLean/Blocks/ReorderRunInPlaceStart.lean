/- First source-order scans and residual pruning for the real in-place reorder. -/
import CasperLean.Blocks.ReorderRunInPlaceStructure
import CasperLean.Blocks.SyncDelayRunReplay

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- A physical output stream of an already scheduled source primitive. -/
def reorderInPlacePort (T : ℕ) (outs : Array (Array (Option TV))) (q : ℕ) : Array (Option TV) :=
  outs[q-1]?.getD (Array.replicate (T+1) none)

/-- Exact state after the first original forward scan. Every live entry is the
real primitive's full stream result; unresolved entries lie downstream of the
current-map feedback loop. -/
def reorderInPlaceStart (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) : RunState := Id.run do
  let prims := reorderInPlacePrims map ml bl fl bramMap
  let call (i : ℕ) (xs : List (Array (Option TV))) :=
    runBlockStreams ins T (prims[i]?.getD (.inport 0)) xs
  let port (o : Array (Array (Option TV))) := reorderInPlacePort T o 1
  let en := call 0 []
  let we0 := call 1 [port en]
  let we1 := call 2 [port en]
  let we2 := call 3 [port en]
  let vd := call 4 [port we1]
  let valid := call 5 [port vd]
  let rep := call 6 [port we2]
  let exp := call 7 [port rep]
  let sy := call 8 []
  let pred := call 9 [port sy]
  let orb := call 10 [port pred,port we0]
  let syncDelay := call 11 [port pred,port orb]
  let post := call 12 [port syncDelay]
  let syncOut := call 13 [port post]
  let din := call 14 []
  let ddin := call 15 [port din]
  let cnt := call 20 [port sy,port en]
  let dsync := call 21 [port sy]
  let msb := call 22 [port cnt]
  let edge := call 23 [port msb]
  let mapSrc := call 24 [port edge,port dsync,port edge]
  let dmap := call 25 [port mapSrc]
  let daddr := call 27 [port cnt]
  let extra := if bramMap then #[some (call 30 []),some (call 31 [])] else #[]
  let e := reorderInPlaceExtra bramMap
  let den := call (30+e) [port en]
  let daddr1 := call (31+e) [port daddr]
  return #[some en,some we0,some we1,some we2,some vd,some valid,some rep,some exp,
    some sy,some pred,some orb,some syncDelay,some post,some syncOut,some din,some ddin,
    none,none,none,none,some cnt,some dsync,some msb,some edge,some mapSrc,some dmap,
    none,some daddr,none,none] ++ extra ++ #[some den,some daddr1,none,none]

/-- The nodes retained for the original residual feedback replay. -/
def reorderInPlaceActive (bramMap : Bool) : Array Bool :=
  #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,
    true,true,true,true,false,false,false,false,false,false,true,false,true,true] ++
  (if bramMap then #[false,false] else #[]) ++ #[false,false,true,true]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
/-- The first source-order scan computes precisely the live state above. -/
theorem reorderInPlace_scan0 (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    runScan (reorderSyncInPlaceRaw map ml bl fl bramMap) ins T
      (Array.replicate (34+reorderInPlaceExtra bramMap) none) =
        (reorderInPlaceStart map ml bl fl bramMap ins T,true) := by
  rw [runScan_eq_foldl,reorderSyncInPlaceRaw_length]
  cases bramMap <;>
    simp [runStep,runInputs,reorderSyncInPlaceRaw_prim,reorderSyncInPlaceRaw_drivers,
      reorderInPlacePrims,reorderInPlaceDrivers,reorderInPlaceExtra,Prim.arity,
      reorderInPlaceStart,reorderInPlacePort,List.range_succ,
      Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
      show (Array.replicate 34 none : RunState) =
        #[none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,
          none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none] from rfl,
      show (Array.replicate 36 none : RunState) =
        #[none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,
          none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none] from rfl]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
/-- No further whole-stream node can execute before residual replay. -/
theorem reorderInPlace_scan1 (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    runScan (reorderSyncInPlaceRaw map ml bl fl bramMap) ins T
      (reorderInPlaceStart map ml bl fl bramMap ins T) =
        (reorderInPlaceStart map ml bl fl bramMap ins T,false) := by
  rw [runScan_eq_foldl,reorderSyncInPlaceRaw_length]
  cases bramMap <;>
    simp [runStep,runInputs,reorderSyncInPlaceRaw_prim,reorderSyncInPlaceRaw_drivers,
      reorderInPlacePrims,reorderInPlaceDrivers,reorderInPlaceExtra,Prim.arity,
      reorderInPlaceStart,reorderInPlacePort,List.range_succ,
      Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]

end Casper.Blocks
