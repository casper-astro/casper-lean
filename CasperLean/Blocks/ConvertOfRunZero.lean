/- The actual two-scan scheduler of convert_of's constant-flag branch. -/
import CasperLean.Blocks.ConvertOfRunStreams
import CasperLean.Core.RunScheduleLemmas

namespace Casper.Convert
open Casper.HW Casper.HW.Netlist

private def cozState1 (p : ConvertOfP) (ins : Array (Array (Option TV))) (T : ℕ) : RunState :=
  #[some #[convertOfRunInput ins T],none,none,
    some (convertOfRunData p ins T),some (convertOfRunFlag p ins T)]

private def cozState2 (p : ConvertOfP) (ins : Array (Array (Option TV))) (T : ℕ) : RunState :=
  #[some #[convertOfRunInput ins T],
    some #[convertOfRunAt (convertOfRunData p ins T) T 0],
    some #[convertOfRunAt (convertOfRunFlag p ins T) T 0],
    some (convertOfRunData p ins T),some (convertOfRunFlag p ins T)]

private theorem coz_length (p : ConvertOfP) (hz : convertOfLost p = 0) :
    (convertOfDrawing p).blocks.length = 5 := by simp [convertOfDrawing,hz]

private theorem coz_prim (p : ConvertOfP) (hz : convertOfLost p = 0) (i : ℕ) :
    runPrim (convertOfDrawing p) i =
      #[.inport 1,.outport 1,.outport 2,
        .xconvert .signed p.bitWidthO.toNat p.binaryPointO p.q p.o p.latency,
        .constant {w:=1,bool:=true} 0 "0"][i]?.getD (.inport 0) := by
  simp [runPrim,convertOfDrawing,hz]

private theorem coz_drivers (p : ConvertOfP) (hz : convertOfLost p = 0) :
    runDrivers (convertOfDrawing p) = #[#[],#[some (3,1)],#[some (4,1)],#[some (0,1)],#[]] := by
  simp [runDrivers,convertOfDrawing,hz,Netlist.driver,Prim.arity,List.range_succ,List.findIdx?_cons]

private theorem coz_scan0 (p : ConvertOfP) (hz : convertOfLost p = 0)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    runScan (convertOfDrawing p) ins T (Array.replicate 5 none) = (cozState1 p ins T,true) := by
  have hi : runBlockStreams ins T (.inport 1) [] = #[convertOfRunInput ins T] := rfl
  have hc : runBlockStreams ins T (.constant {w:=1,bool:=true} 0 "0") [] =
      convertOfRunFlag p ins T := by simp [convertOfRunFlag,hz]
  rw [runScan_eq_foldl,coz_length p hz]
  simp [show List.range 5 = [0,1,2,3,4] from rfl,runStep,runInputs,
    coz_prim p hz,coz_drivers p hz,Prim.arity,hi,hc,cozState1,
    convertOfRunData,List.range_succ,
    show (Array.replicate 5 none : RunState) = #[none,none,none,none,none] from rfl]

private theorem coz_scan1 (p : ConvertOfP) (hz : convertOfLost p = 0)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    runScan (convertOfDrawing p) ins T (cozState1 p ins T) = (cozState2 p ins T,true) := by
  have ho (n : ℕ) (v : Array (Option TV)) : runBlockStreams ins T (.outport n) [v] = #[v] := rfl
  rw [runScan_eq_foldl,coz_length p hz]
  simp [show List.range 5 = [0,1,2,3,4] from rfl,runStep,runInputs,
    coz_prim p hz,coz_drivers p hz,Prim.arity,ho,cozState1,cozState2,
    convertOfRunAt,List.range_succ]

private theorem coz_schedule (p : ConvertOfP) (hz : convertOfLost p = 0)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    runSchedule (convertOfDrawing p) ins T = cozState2 p ins T := by
  let states : ℕ → RunState := fun k => if k = 0 then Array.replicate 5 none
    else if k = 1 then cozState1 p ins T else cozState2 p ins T
  have h := runSchedule_of_scans (convertOfDrawing p) ins T 2 states (by omega)
    (by simp [states,coz_length p hz])
    (by
      intro i hi
      interval_cases i
      · simpa [states] using coz_scan0 p hz ins T
      · simpa [states] using coz_scan1 p hz ins T)
    (by simp [states,cozState2,coz_length p hz])
    (by
      intro i hi
      have hi5 : i < 5 := by simpa [coz_length p hz] using hi
      interval_cases i <;> simp [states,cozState2])
  simpa [states] using h

/-- Exact optional streams of the generated constant-flag drawing, in its original block order. -/
theorem convertOfDrawing_run_zeroLost (p : ConvertOfP) (hz : convertOfLost p = 0)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (convertOfDrawing p).run ins T = convertOfRunStreams p ins T := by
  rw [run_eq_schedule,coz_schedule p hz]
  simp [runCollect,convertOfDrawing,hz,cozState2,convertOfRunStreams,
    List.range_succ,convertOfRunAt,List.findIdx?_cons]

end Casper.Convert
