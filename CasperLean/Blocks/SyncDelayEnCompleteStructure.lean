import CasperLean.Blocks.SyncDelayEnProofs
import CasperLean.Blocks.SyncDelayRunReplay
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def sdePrims (D : ℕ) : Array Prim :=
  let w := syncBitWidth D
  let uc : ℕ := if D=0 then 0 else 1
  #[.inport 1,.inport 2,.constant {w:=w} 1 "1",.constant {w:=w} 0 "0",
    .constant {w:=w} D (toString D),.constant {w:=1} uc (toString uc),
    .counter {w:=w,up:=false,load:=true,en:=true},.logical .or 2 0,
    .logical .and 2 0,.logical .or 2 0,.mux 2 0,.relational "a=b" 0,
    .relational "a!=b" 0,.outport 1,.inert "xbsReplacements_r4/Warning",
    .inert "xbsReplacements_r4/Warning",.inert "xbsReplacements_r4/Warning"]
theorem sde_length (D : ℕ) : (SyncEn.syncDelayEnDrawing D).blocks.length=17 := rfl
theorem sde_prim (D i : ℕ) :
    runPrim (SyncEn.syncDelayEnDrawing D) i = (sdePrims D)[i]?.getD (.inport 0) := by
  simp [runPrim,SyncEn.syncDelayEnDrawing,sdePrims]
theorem sde_drivers (D : ℕ) :
    runDrivers (SyncEn.syncDelayEnDrawing D) =
      #[#[],#[],#[],#[],#[],#[],#[some (0,1),some (4,1),some (9,1)],
        #[some (0,1),some (12,1)],#[some (7,1),some (1,1)],
        #[some (0,1),some (8,1)],#[some (5,1),some (0,1),some (11,1)],
        #[some (2,1),some (6,1)],#[some (6,1),some (3,1)],#[some (10,1)],#[],#[],#[]] := by
  simp [runDrivers,SyncEn.syncDelayEnDrawing,Netlist.driver,Prim.arity,List.findIdx?_cons,List.find?_cons,List.range_succ]
def sdeInput (ins : Array SDRStream) (T k : ℕ) : SDRStream :=
  (List.range (T+1)).toArray.map fun t => (ins[k]?.bind (·[t]?)).getD none
def sdeStart (D : ℕ) (ins : Array SDRStream) (T : ℕ) : RunState :=
  let p := sdePrims D
  #[some #[sdeInput ins T 0],some #[sdeInput ins T 1],
    some (runBlockStreams ins T ((p[2]?).getD (.inport 0)) []),
    some (runBlockStreams ins T ((p[3]?).getD (.inport 0)) []),
    some (runBlockStreams ins T ((p[4]?).getD (.inport 0)) []),
    some (runBlockStreams ins T ((p[5]?).getD (.inport 0)) []),
    none,none,none,none,none,none,none,none,
    some (runBlockStreams ins T ((p[14]?).getD (.inport 0)) []),
    some (runBlockStreams ins T ((p[15]?).getD (.inport 0)) []),
    some (runBlockStreams ins T ((p[16]?).getD (.inport 0)) [])]
theorem sde_scan0 (D : ℕ) (ins : Array SDRStream) (T : ℕ) :
    runScan (SyncEn.syncDelayEnDrawing D) ins T (Array.replicate 17 none) = (sdeStart D ins T,true) := by
  have hi : runBlockStreams ins T (.inport 1) [] = #[sdeInput ins T 0] := rfl
  have he : runBlockStreams ins T (.inport 2) [] = #[sdeInput ins T 1] := rfl
  rw [runScan_eq_foldl,sde_length]
  simp [runStep,runInputs,sde_prim,sde_drivers,sdePrims,Prim.arity,sdeStart,hi,he,
    List.range_succ,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    show (Array.replicate 17 none : RunState)=#[none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none,none] from rfl]
theorem sde_scan1 (D : ℕ) (ins : Array SDRStream) (T : ℕ) :
    runScan (SyncEn.syncDelayEnDrawing D) ins T (sdeStart D ins T) = (sdeStart D ins T,false) := by
  rw [runScan_eq_foldl,sde_length]
  simp [runStep,runInputs,sde_prim,sde_drivers,sdePrims,Prim.arity,sdeStart,
    List.range_succ,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]
end Casper.Blocks
