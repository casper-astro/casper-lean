/- Actual multiple-input bus_mux runner, library semantics and physical outputs. -/
import CasperLean.Blocks.BusMuxMultiRunCore

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

private theorem bmm_schedule (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    runSchedule (busMuxDrawing n ws L m) ins T = (bmmTable n ws L m ins T).map some := by
  let nl := busMuxDrawing n ws L m
  let table := bmmTable n ws L m ins T
  let states := fun k => if k=0 then Array.replicate nl.blocks.length none else table.map some
  have h := runSchedule_of_scans nl ins T 1 states (by omega) (by simp [states])
    (by
      intro i hi
      have : i=0 := by omega
      subst i
      simpa [states] using runScan_of_topological nl ins T table (by simp [table,nl])
        (bmm_topological n ws L m) (bmm_equations n ws L m ins T)
        (by simp [nl]))
    (by simp [states,table,nl])
    (by
      intro i hi
      have hit : i<table.size := by simpa [table,nl] using hi
      change ((table.map some)[i]!).isSome=true
      rw [getElem!_pos _ i (by simpa using hit)]
      simp)
  simpa [states,table] using h

/-- Full original scheduler, including invalid selectors, absent samples and changing types. -/
theorem busMuxDrawing_run (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (busMuxDrawing n ws L m).run ins T = busMuxMultiRunStreams n ws L m ins T := by
  rw [run_eq_schedule,bmm_schedule,bmm_collect]
  have ho0 : (busMuxDrawing n ws L false).blocks[2*n+3+ws.length]? = some (.out,.outport 1) := by
    simpa [bmmExtra] using bmm_get_out n ws L false
  have ho1 : (busMuxDrawing n ws L true).blocks[2*n+5+ws.length]? = some (.out,.outport 1) := by
    simpa [bmmExtra,Nat.add_assoc] using bmm_get_out n ws L true
  cases m <;> simp [bmmTable,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    ho0,ho1,bmm_get_misco,bmmValue,busMuxMultiRunStreams,busMuxMultiRunAt]

/-- Actual source-generated real bus mux, with no presence or format assumptions. -/
theorem busMux_multi_sem (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool) (hn : 2≤n)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (busMux (busMuxParams n ws L m)) ins T = busMuxMultiRunStreams n ws L m ins T := by
  rw [busMux_multi_eq n ws L m hn]
  exact busMuxDrawing_run n ws L m ins T

/-- Complex mode uses the source's doubled field widths in the same actual runner. -/
theorem busMux_complex_sem (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool) (hn : 2≤n)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (busMux (busMuxComplexParams n ws L m)) ins T =
      busMuxMultiRunStreams n (busMuxComplexWidths ws) L m ins T := by
  rw [busMux_complex_eq_real]
  exact busMux_multi_sem n _ L m hn fuel T ins

/-- Materialized physical selector, data and optional misc input ports. -/
def busMuxMultiOutInputs (n : ℕ) (m : Bool) (inp : ℕ → ℕ → Option TV) (T : ℕ) :
    Array (Array (Option TV)) :=
  (List.range (n+1+bmmExtra m)).toArray.map fun k =>
    (List.range (T+1)).toArray.map fun s => inp (k+1) s

private theorem bmm_input_ports (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool) :
    ((busMuxDrawing n ws L m).blocks.filterMap (fun x => match x.2 with
      | .inport k => some k | _ => none)).foldl max 0 = n+1+bmmExtra m := by
  have hf (n : ℕ) : ((List.range n).map (fun k => k+2)).foldl max 1 = n+1 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.range_succ,List.foldl_append,ih]
  cases m <;> simp [bmm_blocks,busMuxMultiRunSelectorPrim,busMuxMultiRunSplitPrim,debusPrim,
    bussifyPrim,List.filterMap_append,List.filterMap_map,List.foldl_append,hf,bmmExtra]

/-- Exact physical output wrapper of the original drawing and scheduler. -/
theorem busMuxDrawing_out (n : ℕ) (ws : List ℕ) (L : ℕ) (m : Bool)
    (inp : ℕ → ℕ → Option TV) (fuel p t : ℕ) :
    (busMuxDrawing n ws L m).out inp fuel p t =
      ((busMuxMultiRunStreams n ws L m (busMuxMultiOutInputs n m inp t) t)[p-1]?.bind (·[t]?)).getD none := by
  have h : (busMuxDrawing n ws L m).out inp fuel p t =
      (((busMuxDrawing n ws L m).run (busMuxMultiOutInputs n m inp t) t)[p-1]?.bind (·[t]?)).getD none := by
    unfold Netlist.out
    apply congrArg (fun source => (((busMuxDrawing n ws L m).run source t)[p-1]?.bind (·[t]?)).getD none)
    change (List.range (((busMuxDrawing n ws L m).blocks.filterMap (fun x => match x.2 with
      | .inport k => some k | _ => none)).foldl max 0)).toArray.map
        (fun k => (List.range (t+1)).toArray.map (fun s => inp (k+1) s)) = _
    rw [bmm_input_ports]
    rfl
  rw [h,busMuxDrawing_run]

end Casper.Blocks
