/- Original scheduler for the static enabled BRAM delay with ungated RAM latency. -/
import CasperLean.Blocks.DelayBramEnPlus
import CasperLean.Core.RunScheduleLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

abbrev BpeStream := Array (Option TV)
abbrev BpeOutputs := Array BpeStream

def bpeAt (out : BpeOutputs) (T q : ℕ) : BpeStream :=
  out[q]?.getD (Array.replicate (T+1) none)

def bpeInput (ins : Array BpeStream) (T k : ℕ) : BpeOutputs :=
  runBlockStreams ins T (.inport (k+1)) []

def bpeCount (D : ℕ) (ins : Array BpeStream) (T : ℕ) : BpeOutputs :=
  runBlockStreams ins T (delayBramEnPlusCounter D) [bpeAt (bpeInput ins T 1) T 0]

def bpeValid (L : ℕ) (ins : Array BpeStream) (T : ℕ) : BpeOutputs :=
  runBlockStreams ins T (.delay L false) [bpeAt (bpeInput ins T 1) T 0]

def bpeRam (D L : ℕ) (ins : Array BpeStream) (T : ℕ) : BpeOutputs :=
  runBlockStreams ins T (delayBramEnPlusRam D L)
    [bpeAt (bpeCount D ins T) T 0,bpeAt (bpeInput ins T 0) T 0,bpeAt (bpeInput ins T 1) T 0]

def bpeTable (D L : ℕ) (ins : Array BpeStream) (T : ℕ) : Array BpeOutputs :=
  #[bpeInput ins T 0,bpeInput ins T 1,bpeCount D ins T,bpeValid L ins T,bpeRam D L ins T,
    #[bpeAt (bpeRam D L ins T) T 0],#[bpeAt (bpeValid L ins T) T 0]]

def bpeOutputs (D L : ℕ) (ins : Array BpeStream) (T : ℕ) : BpeOutputs :=
  #[bpeAt (bpeRam D L ins T) T 0,bpeAt (bpeValid L ins T) T 0]

private theorem bpePrim (D L i : ℕ) :
    runPrim (delayBramEnPlusDrawing D L) i=
      #[.inport 1,.inport 2,delayBramEnPlusCounter D,.delay L false,
        delayBramEnPlusRam D L,.outport 1,.outport 2][i]?.getD (.inport 0) := by
  simp [runPrim,delayBramEnPlusDrawing]

private theorem bpeDrivers (D L : ℕ) :
    runDrivers (delayBramEnPlusDrawing D L)=
      #[#[],#[],#[some (1,1)],#[some (1,1)],#[some (2,1),some (0,1),some (1,1)],
        #[some (4,1)],#[some (3,1)]] := by
  simp [runDrivers,delayBramEnPlusDrawing,delayBramEnPlusCounter,delayBramEnPlusRam,
    Netlist.driver,Prim.arity,List.range_succ,List.findIdx?_cons]

private theorem bpeScan (D L : ℕ) (ins : Array BpeStream) (T : ℕ) :
    runScan (delayBramEnPlusDrawing D L) ins T (Array.replicate 7 none)=
      ((bpeTable D L ins T).map some,true) := by
  rw [runScan_eq_foldl]
  change (List.range 7).foldl (runStep (delayBramEnPlusDrawing D L) ins T)
    (Array.replicate 7 none,false)=_
  have hout (n : ℕ) (s : BpeStream) : runBlockStreams ins T (.outport n) [s]=#[s] := rfl
  simp [runStep,runInputs,bpePrim,bpeDrivers,Prim.arity,
    delayBramEnPlusCounter,delayBramEnPlusRam,List.range_succ,
    bpeTable,bpeInput,bpeCount,bpeValid,bpeRam,bpeAt,hout,
    Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.replicate_succ]

private theorem bpeSchedule (D L : ℕ) (ins : Array BpeStream) (T : ℕ) :
    runSchedule (delayBramEnPlusDrawing D L) ins T=(bpeTable D L ins T).map some := by
  let states : ℕ → RunState := fun k => if k=0 then Array.replicate 7 none
    else (bpeTable D L ins T).map some
  have h := runSchedule_of_scans (delayBramEnPlusDrawing D L) ins T 1 states
    (by simp [delayBramEnPlusDrawing]) (by simp [states,delayBramEnPlusDrawing])
    (by
      intro i hi
      have hi0 : i=0 := by omega
      subst i
      simpa [states] using bpeScan D L ins T)
    (by simp [states,bpeTable,delayBramEnPlusDrawing])
    (by
      intro i hi
      have hi7 : i<7 := by simpa [delayBramEnPlusDrawing] using hi
      interval_cases i <;> simp [states,bpeTable])
  simpa [states] using h

/-- The seven-node static source graph is executed in one original forward scan. -/
theorem delayBramEnPlusDrawing_run (D L : ℕ) (ins : Array BpeStream) (T : ℕ) :
    (delayBramEnPlusDrawing D L).run ins T=bpeOutputs D L ins T := by
  rw [run_eq_schedule,bpeSchedule]
  simp [runCollect,delayBramEnPlusDrawing,delayBramEnPlusCounter,delayBramEnPlusRam,
    bpeTable,bpeOutputs,bpeAt,List.range_succ,List.findIdx?_cons]

theorem delayBramEnPlusDrawing_sem (D L fuel : ℕ) (ins : Array BpeStream) (T : ℕ) :
    Netlist.sem fuel (.ok (delayBramEnPlusDrawing D L)) ins T=bpeOutputs D L ins T :=
  delayBramEnPlusDrawing_run D L ins T

end Casper.Blocks
