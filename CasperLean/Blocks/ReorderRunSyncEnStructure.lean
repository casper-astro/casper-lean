/- The original enabled sync-delay drawing, compiled driver table, and first scan. -/
import CasperLean.Blocks.SyncDelayEnProofs
import CasperLean.Blocks.SyncDelayRunEngine

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Blocks.SyncEn

def rsePrims (D : ℕ) : Array Prim :=
  let w := syncBitWidth D
  let uc : ℕ := if D=0 then 0 else 1
  #[.inport 1,.inport 2,.constant {w:=w} 1 "1",.constant {w:=w} 0 "0",
    .constant {w:=w} D (toString D),.constant {w:=1} uc (toString uc),
    .counter {w:=w,up:=false,load:=true,en:=true},
    .logical .or 2 0,.logical .and 2 0,.logical .or 2 0,
    .mux 2 0,.relational "a=b" 0,.relational "a!=b" 0,.outport 1,
    .inert "xbsReplacements_r4/Warning",.inert "xbsReplacements_r4/Warning",
    .inert "xbsReplacements_r4/Warning"]

theorem rse_length (D : ℕ) : (syncDelayEnDrawing D).blocks.length=17 := rfl

theorem rse_prim (D i : ℕ) :
    runPrim (syncDelayEnDrawing D) i=(rsePrims D)[i]?.getD (.inport 0) := by
  simp [runPrim,syncDelayEnDrawing,rsePrims]

theorem rse_drivers (D : ℕ) :
    runDrivers (syncDelayEnDrawing D)=
      #[#[],#[],#[],#[],#[],#[],#[some (0,1),some (4,1),some (9,1)],
        #[some (0,1),some (12,1)],#[some (7,1),some (1,1)],
        #[some (0,1),some (8,1)],#[some (5,1),some (0,1),some (11,1)],
        #[some (2,1),some (6,1)],#[some (6,1),some (3,1)],
        #[some (10,1)],#[],#[],#[]] := by
  simp [runDrivers,syncDelayEnDrawing,Netlist.driver,Prim.arity,
    List.findIdx?_cons,List.find?_cons,List.range_succ]

def rseInput (ins : Array SDRStream) (T k : ℕ) : SDRStream :=
  (List.range (T+1)).toArray.map fun t => (ins[k]?.bind (·[t]?)).getD none

def rseStart (D : ℕ) (ins : Array SDRStream) (T : ℕ) : RunState :=
  let prim := rsePrims D
  #[some #[rseInput ins T 0],some #[rseInput ins T 1],
    some (runBlockStreams ins T ((prim[2]?).getD (.inport 0)) []),
    some (runBlockStreams ins T ((prim[3]?).getD (.inport 0)) []),
    some (runBlockStreams ins T ((prim[4]?).getD (.inport 0)) []),
    some (runBlockStreams ins T ((prim[5]?).getD (.inport 0)) []),
    none,none,none,none,none,none,none,none,
    some (runBlockStreams ins T ((prim[14]?).getD (.inport 0)) []),
    some (runBlockStreams ins T ((prim[15]?).getD (.inport 0)) []),
    some (runBlockStreams ins T ((prim[16]?).getD (.inport 0)) [])]

theorem rse_scan0 (D : ℕ) (ins : Array SDRStream) (T : ℕ) :
    runScan (syncDelayEnDrawing D) ins T (Array.replicate 17 none)=(rseStart D ins T,true) := by
  have hin0 : runBlockStreams ins T (.inport 1) []=#[rseInput ins T 0] := rfl
  have hin1 : runBlockStreams ins T (.inport 2) []=#[rseInput ins T 1] := rfl
  rw [runScan_eq_foldl,rse_length]
  simp [runStep,runInputs,rse_prim,rse_drivers,rsePrims,Prim.arity,rseStart,hin0,hin1,
    List.range_succ,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    show (Array.replicate 17 none : RunState)=
      #[none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none]
      from rfl]

theorem rse_scan1 (D : ℕ) (ins : Array SDRStream) (T : ℕ) :
    runScan (syncDelayEnDrawing D) ins T (rseStart D ins T)=(rseStart D ins T,false) := by
  rw [runScan_eq_foldl,rse_length]
  simp [runStep,runInputs,rse_prim,rse_drivers,rsePrims,Prim.arity,rseStart,
    List.range_succ,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]

end Casper.Blocks
