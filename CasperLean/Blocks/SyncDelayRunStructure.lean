/- The real sync_delay runner's fixed graph and its first forward scan. -/
import CasperLean.Blocks.SyncDelayProofs
import CasperLean.Core.RunScheduleLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

abbrev SDRStream := Array (Option TV)
abbrev SDROutputs := Array SDRStream

def sdrPrims (D : ℕ) : Array Prim :=
  let w := syncBitWidth D
  let uc : ℕ := if D=0 then 0 else 1
  #[.inport 1,.constant {w:=w} 1 "1",.constant {w:=w} 0 "0",.constant {w:=w} D (toString D),
    .constant {w:=1} uc (toString uc),.counter {w:=w,up:=false,load:=true,en:=true},
    .logical .or 2 0,.mux 2 0,.relational "a=b" 0,.relational "a!=b" 0,.outport 1,
    .inert "xbsReplacements_r4/Warning",.inert "xbsReplacements_r4/Warning"]

theorem sdr_length (D : ℕ) : (syncDelayDrawing D).blocks.length=13 := rfl

theorem sdr_prim (D i : ℕ) :
    runPrim (syncDelayDrawing D) i = (sdrPrims D)[i]?.getD (.inport 0) := by
  simp [runPrim,syncDelayDrawing,sdrPrims]

theorem sdr_drivers (D : ℕ) :
    runDrivers (syncDelayDrawing D) =
      #[#[],#[],#[],#[],#[],#[some (0,1),some (3,1),some (6,1)],
        #[some (0,1),some (9,1)],#[some (4,1),some (0,1),some (8,1)],
        #[some (1,1),some (5,1)],#[some (5,1),some (2,1)],#[some (7,1)],#[],#[]] := by
  simp [runDrivers,syncDelayDrawing,Netlist.driver,Prim.arity,List.findIdx?_cons,List.find?_cons,List.range_succ]

def sdrInput (ins : Array SDRStream) (T : ℕ) : SDRStream :=
  (List.range (T+1)).toArray.map fun t => (ins[0]?.bind (·[t]?)).getD none

def sdrStart (D : ℕ) (ins : Array SDRStream) (T : ℕ) : RunState :=
  let prim := sdrPrims D
  #[some #[sdrInput ins T],
    some (runBlockStreams ins T ((prim[1]?).getD (.inport 0)) []),some (runBlockStreams ins T ((prim[2]?).getD (.inport 0)) []),
    some (runBlockStreams ins T ((prim[3]?).getD (.inport 0)) []),some (runBlockStreams ins T ((prim[4]?).getD (.inport 0)) []),
    none,none,none,none,none,none,
    some (runBlockStreams ins T ((prim[11]?).getD (.inport 0)) []),some (runBlockStreams ins T ((prim[12]?).getD (.inport 0)) [])]

/-- Forward scan computes only the input and constants; the actual counter loop remains. -/
theorem sdr_scan0 (D : ℕ) (ins : Array SDRStream) (T : ℕ) :
    runScan (syncDelayDrawing D) ins T (Array.replicate 13 none) = (sdrStart D ins T,true) := by
  have hin : runBlockStreams ins T (.inport 1) [] = #[sdrInput ins T] := rfl
  rw [runScan_eq_foldl,sdr_length]
  simp [runStep,runInputs,sdr_prim,sdr_drivers,sdrPrims,Prim.arity,sdrStart,hin,
    List.range_succ,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    show (Array.replicate 13 none : RunState)=#[none,none,none,none,none,none,none,none,none,none,none,none,none] from rfl]

/-- No further forward step can break the original feedback cycle. -/
theorem sdr_scan1 (D : ℕ) (ins : Array SDRStream) (T : ℕ) :
    runScan (syncDelayDrawing D) ins T (sdrStart D ins T) = (sdrStart D ins T,false) := by
  rw [runScan_eq_foldl,sdr_length]
  simp [runStep,runInputs,sdr_prim,sdr_drivers,sdrPrims,Prim.arity,sdrStart,
    List.range_succ,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]

end Casper.Blocks
