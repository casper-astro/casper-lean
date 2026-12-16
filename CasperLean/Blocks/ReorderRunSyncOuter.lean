import CasperLean.Blocks.ReorderRunSyncHWCore
import CasperLean.Blocks.ReorderRunControlValues
namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist
def rsoInput (ins : Array (Array (Option TV))) (T k : ℕ) : Array (Option TV) :=
  reorderO1First T (runBlockStreams ins T (.inport (k+1)) [])
def rsoDelay (ins : Array (Array (Option TV))) (T L : ℕ)
    (s : Array (Option TV)) : Array (Option TV) :=
  reorderO1First T (runBlockStreams ins T (.delay L true) [s])
def rsoOr (ins : Array (Array (Option TV))) (T : ℕ)
    (x e : Array (Option TV)) : Array (Option TV) :=
  reorderO1First T (runBlockStreams ins T (.logical .or 2 0) [x,e])
def rsoChild (T N : ℕ)
    (x e : Array (Option TV)) : Array (Option TV) :=
  reorderO1First T (Netlist.sem 64 (syncDelay "sync_delay_en" N) #[x,e] T)
theorem reorderO1_sync_chain (map : List ℤ) (ml bl fl : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    (reorderO1Outputs map ml bl fl ins T)[0]! =
      rsoDelay ins T (bl+fl) (rsoChild T map.length
        (rsoDelay ins T (ml+2) (rsoInput ins T 0))
        (rsoOr ins T (rsoDelay ins T (ml+2) (rsoInput ins T 0))
          (rsoDelay ins T (ml+2) (rsoInput ins T 1)))) := by
  simp [reorderO1Outputs,reorderO1Table,reorderO1First,runPrim,reorderSyncO1Raw,
    rsoDelay,rsoInput,rsoOr,rsoChild,runBlockStreams]
theorem reorderO2_sync_chain (map : List ℤ) (ml bl fl : ℕ) (bramMap : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (reorderO2Outputs map ml bl fl bramMap ins T)[0]! =
      rsoDelay ins T (bl+fl) (rsoChild T map.length
        (rsoDelay ins T (ml+1) (rsoInput ins T 0))
        (rsoOr ins T (rsoDelay ins T (ml+1) (rsoInput ins T 0))
          (rsoDelay ins T (ml+1) (rsoInput ins T 1)))) := by
  simp [reorderO2Outputs,reorderO2Table,reorderO2First,reorderO1First,runPrim,reorderSyncO2Raw,
    rsoDelay,rsoInput,rsoOr,rsoChild,runBlockStreams]
end Casper.Blocks
