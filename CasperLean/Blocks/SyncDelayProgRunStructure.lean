/- Exact compiled graph structure of the source's programmable sync delay. -/
import CasperLean.Blocks.SyncDelayProgProofs
import CasperLean.Blocks.SyncDelayRunEngine

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

/-- The original nine-node source order, retaining both programmed input
ports and the counter/logical feedback cycle. -/
def sdpPrims (w : ℕ) : Array Prim :=
  #[.inport 1,.inport 2,.constant {w:=w} 1 "1",.constant {w:=w} 0 "0",
    .counter {w:=w,up:=false,load:=true,en:=true},.logical .or 2 0,
    .relational "a=b" 0,.relational "a!=b" 0,.outport 1]

theorem sdp_length (w : ℕ) : (syncDelayProgDrawing w).blocks.length=9 := rfl

/-- Compiled primitive lookup in the actual drawing, including out-of-range
fallback. The width is the source `MaxDelay` mask value, not a computed log. -/
theorem sdp_prim (w i : ℕ) :
    runPrim (syncDelayProgDrawing w) i = (sdpPrims w)[i]?.getD (.inport 0) := by
  simp [runPrim,syncDelayProgDrawing,sdpPrims]

/-- All original wires after source compilation. The counter depends on
node 5, whose path through node 7 returns to the counter; no acyclic graph
or fixed stream-delay semantics is substituted. -/
theorem sdp_drivers (w : ℕ) :
    runDrivers (syncDelayProgDrawing w) =
      #[#[],#[],#[],#[],#[some (0,1),some (1,1),some (5,1)],
        #[some (0,1),some (7,1)],#[some (2,1),some (4,1)],
        #[some (4,1),some (3,1)],#[some (6,1)]] := by
  simp [runDrivers,syncDelayProgDrawing,Netlist.driver,Prim.arity,
    List.findIdx?_cons,List.find?_cons,List.range_succ]

/-- An arbitrary optional input prefix at either physical source input. -/
def sdpInput (ins : Array SDRStream) (T k : ℕ) : SDRStream :=
  (List.range (T+1)).toArray.map fun t => (ins[k]?.bind (·[t]?)).getD none

/-- The first source-order pass computes just the two input streams and two
constants. Counter, logical, relational and output nodes remain cyclically
dependent in the original graph. -/
def sdpStart (w : ℕ) (ins : Array SDRStream) (T : ℕ) : RunState :=
  let p := sdpPrims w
  #[some #[sdpInput ins T 0],some #[sdpInput ins T 1],
    some (runBlockStreams ins T ((p[2]?).getD (.inport 0)) []),
    some (runBlockStreams ins T ((p[3]?).getD (.inport 0)) []),
    none,none,none,none,none]

theorem sdp_scan0 (w : ℕ) (ins : Array SDRStream) (T : ℕ) :
    runScan (syncDelayProgDrawing w) ins T (Array.replicate 9 none) =
      (sdpStart w ins T,true) := by
  have hin0 : runBlockStreams ins T (.inport 1) [] = #[sdpInput ins T 0] := rfl
  have hin1 : runBlockStreams ins T (.inport 2) [] = #[sdpInput ins T 1] := rfl
  rw [runScan_eq_foldl,sdp_length]
  simp [runStep,runInputs,sdp_prim,sdp_drivers,sdpPrims,Prim.arity,
    sdpStart,hin0,hin1,List.range_succ,Array.getElem!_eq_getD,
    Array.getD_eq_getD_getElem?,
    show (Array.replicate 9 none : RunState)=
      #[none,none,none,none,none,none,none,none,none] from rfl]

/-- A further ordinary forward scan cannot break the source counter cycle. -/
theorem sdp_scan1 (w : ℕ) (ins : Array SDRStream) (T : ℕ) :
    runScan (syncDelayProgDrawing w) ins T (sdpStart w ins T) =
      (sdpStart w ins T,false) := by
  rw [runScan_eq_foldl,sdp_length]
  simp [runStep,runInputs,sdp_prim,sdp_drivers,sdpPrims,Prim.arity,sdpStart,
    List.range_succ,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]

end Casper.Blocks
