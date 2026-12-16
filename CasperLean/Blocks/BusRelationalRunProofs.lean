/- Actual enclosing scheduler for matched and broadcast relational wiring. -/
import CasperLean.Blocks.BusRelationalRunStreams
import CasperLean.Core.RunScheduleLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

variable (as bs : List BusExpandLane) (r : BusRelation) (L N : ℕ) (aPort bPort : ℕ → ℕ)

private def brrValue (ins : Array (Array (Option TV))) (T i : ℕ) : Array (Array (Option TV)) :=
  if i < 4 then #[#[busRelationalRunInput ins T 0],#[busRelationalRunInput ins T 1],
    busRelationalRunSplitStreams as ins T 0,busRelationalRunSplitStreams bs ins T 1][i]!
  else if i < 4+N then busRelationalRunLane as bs r L aPort bPort ins T (i-4)
  else if i=4+N then busRelationalRunPack as bs r L N aPort bPort ins T
  else busRelationalRunStreams as bs r L N aPort bPort ins T

private def brrTable (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Array (Option TV))) :=
  (List.range (6+N)).toArray.map (brrValue as bs r L N aPort bPort ins T)

@[simp] private theorem brrTable_size (ins : Array (Array (Option TV))) (T : ℕ) :
    (brrTable as bs r L N aPort bPort ins T).size = 6+N := by simp [brrTable]

@[simp] private theorem brrValue_rel (ins : Array (Array (Option TV))) (T i : ℕ) (hi : i < N) :
    brrValue as bs r L N aPort bPort ins T (4+i) = busRelationalRunLane as bs r L aPort bPort ins T i := by
  simp [brrValue,show ¬4+i<4 by omega,show 4+i<4+N by omega]

@[simp] private theorem brrValue_pack (ins : Array (Array (Option TV))) (T : ℕ) :
    brrValue as bs r L N aPort bPort ins T (4+N) = busRelationalRunPack as bs r L N aPort bPort ins T := by
  simp [brrValue,show ¬4+N<4 by omega]

@[simp] private theorem brrValue_out (ins : Array (Array (Option TV))) (T : ℕ) :
    brrValue as bs r L N aPort bPort ins T (5+N) = busRelationalRunStreams as bs r L N aPort bPort ins T := by
  simp [brrValue,show ¬5+N<4 by omega,show ¬5+N<4+N by omega]

private theorem brrState_get (ins : Array (Array (Option TV))) (T i : ℕ) (hi : i < 6+N) :
    ((brrTable as bs r L N aPort bPort ins T).map some)[i]! =
      some (brrValue as bs r L N aPort bPort ins T i) := by
  simp [brrTable,hi]

private theorem brr_equations (ins : Array (Array (Option TV))) (T : ℕ) :
    RunEquations (busRelationalRunDrawing as bs r L N aPort bPort) ins T
      (brrTable as bs r L N aPort bPort ins T) := by
  intro i hi
  have hi' : i < 6+N := by simpa using hi
  have hval : (brrTable as bs r L N aPort bPort ins T)[i] =
      brrValue as bs r L N aPort bPort ins T i := by simp [brrTable]
  have hhead (k : ℕ) (hk : k < 4) := brr_get_head as bs r L N aPort bPort k hk
  have hs (k : ℕ) (hk : k < 6+N) := brrState_get as bs r L N aPort bPort ins T k hk
  rcases brr_index_cases N i hi' with hh | ⟨q,hq,rfl⟩ | rfl | rfl
  · interval_cases i
    · refine ⟨[],?_,?_⟩
      · simp [runInputs,brr_runPrim as bs r L N aPort bPort _ _ _ (hhead 0 (by omega)),Prim.arity]
      · rw [hval,brr_runPrim as bs r L N aPort bPort _ _ _ (hhead 0 (by omega))]
        rfl
    · refine ⟨[],?_,?_⟩
      · simp [runInputs,brr_runPrim as bs r L N aPort bPort _ _ _ (hhead 1 (by omega)),Prim.arity]
      · rw [hval,brr_runPrim as bs r L N aPort bPort _ _ _ (hhead 1 (by omega))]
        rfl
    · refine ⟨[busRelationalRunInput ins T 0],?_,?_⟩
      · simp [runInputs,brr_runPrim as bs r L N aPort bPort _ _ _ (hhead 2 (by omega)),
          busRelationalRunSplit,debusPrim,Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
          brr_drivers_head as bs r L N aPort bPort 2 (by omega),brrTable,brrValue,
          show 0 < 6+N by omega]
      · rw [hval,brr_runPrim as bs r L N aPort bPort _ _ _ (hhead 2 (by omega))]
        rfl
    · refine ⟨[busRelationalRunInput ins T 1],?_,?_⟩
      · simp [runInputs,brr_runPrim as bs r L N aPort bPort _ _ _ (hhead 3 (by omega)),
          busRelationalRunSplit,debusPrim,Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
          brr_drivers_head as bs r L N aPort bPort 3 (by omega),brrTable,brrValue,
          show 1 < 6+N by omega]
      · rw [hval,brr_runPrim as bs r L N aPort bPort _ _ _ (hhead 3 (by omega))]
        rfl
  · refine ⟨[busRelationalRunAt (busRelationalRunSplitStreams as ins T 0) T (aPort q),
      busRelationalRunAt (busRelationalRunSplitStreams bs ins T 1) T (bPort q)],?_,?_⟩
    · simp [runInputs,brr_runPrim as bs r L N aPort bPort _ _ _ (brr_get_rel as bs r L N aPort bPort q hq),
        Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
        brr_drivers_rel as bs r L N aPort bPort q hq,brrTable,brrValue,
        show 2 < 6+N by omega,show 3 < 6+N by omega,busRelationalRunAt,show List.range 2=[0,1] from rfl]
    · rw [hval,brrValue_rel as bs r L N aPort bPort ins T q hq,
        brr_runPrim as bs r L N aPort bPort _ _ _ (brr_get_rel as bs r L N aPort bPort q hq)]
      rfl
  · refine ⟨(List.range N).map (fun q => busRelationalRunAt
      (busRelationalRunLane as bs r L aPort bPort ins T q) T 0),?_,?_⟩
    · unfold runInputs
      rw [brr_runPrim as bs r L N aPort bPort _ _ _ (brr_get_pack as bs r L N aPort bPort)]
      simp only [bussifyPrim,Prim.arity]
      apply bc_mapM_some
      intro q hq
      have hq' : q < N := List.mem_range.mp hq
      simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,brr_drivers_pack as bs r L N aPort bPort,
        Option.getD_some]
      simp [hq',brrTable,brrValue_rel as bs r L N aPort bPort ins T q hq',
        show 4+q < 6+N by omega,busRelationalRunAt]
    · rw [hval,brrValue_pack,brr_runPrim as bs r L N aPort bPort _ _ _ (brr_get_pack as bs r L N aPort bPort)]
      rfl
  · refine ⟨[busRelationalRunAt (busRelationalRunPack as bs r L N aPort bPort ins T) T 0],?_,?_⟩
    · simp [runInputs,brr_runPrim as bs r L N aPort bPort _ _ _ (brr_get_out as bs r L N aPort bPort),
        Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,brr_drivers_out as bs r L N aPort bPort,
        brrTable,brrValue_pack as bs r L N aPort bPort ins T,
        show 4+N < 6+N by omega,busRelationalRunAt]
    · rw [hval,brrValue_out,brr_runPrim as bs r L N aPort bPort _ _ _ (brr_get_out as bs r L N aPort bPort)]
      rfl

private theorem brr_topological : RunTopological (busRelationalRunDrawing as bs r L N aPort bPort) := by
  intro i hi j hj src port hd
  have hi' : i < 6+N := by simpa using hi
  rcases brr_index_cases N i hi' with hh | ⟨q,hq,rfl⟩ | rfl | rfl
  · interval_cases i
    all_goals rw [brr_runPrim as bs r L N aPort bPort _ _ _ (brr_get_head as bs r L N aPort bPort _ (by omega))] at hj
    all_goals simp only [busRelationalRunSplit,debusPrim,Prim.arity] at hj
    all_goals first
      | omega
      | have hz : j = 0 := by omega
        subst j
        simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
          brr_drivers_head as bs r L N aPort bPort _ (by omega)] at hd
        omega
  · rw [brr_runPrim as bs r L N aPort bPort _ _ _ (brr_get_rel as bs r L N aPort bPort q hq)] at hj
    have hj' : j < 2 := hj
    interval_cases j <;> simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
      brr_drivers_rel as bs r L N aPort bPort q hq] at hd <;> omega
  · rw [brr_runPrim as bs r L N aPort bPort _ _ _ (brr_get_pack as bs r L N aPort bPort)] at hj
    have hj' : j < N := hj
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
      brr_drivers_pack as bs r L N aPort bPort,hj'] at hd
    omega
  · rw [brr_runPrim as bs r L N aPort bPort _ _ _ (brr_get_out as bs r L N aPort bPort)] at hj
    have hz : j = 0 := by simpa [Prim.arity] using hj
    subst j
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
      brr_drivers_out as bs r L N aPort bPort] at hd
    omega

private theorem brr_schedule (ins : Array (Array (Option TV))) (T : ℕ) :
    runSchedule (busRelationalRunDrawing as bs r L N aPort bPort) ins T =
      (brrTable as bs r L N aPort bPort ins T).map some := by
  let nl := busRelationalRunDrawing as bs r L N aPort bPort
  let table := brrTable as bs r L N aPort bPort ins T
  let states := fun k => if k=0 then Array.replicate nl.blocks.length none else table.map some
  have h := runSchedule_of_scans nl ins T 1 states (by omega) (by simp [states])
    (by
      intro i hi
      have : i=0 := by omega
      subst i
      simpa [states] using runScan_of_topological nl ins T table (by simp [table,nl])
        (brr_topological as bs r L N aPort bPort) (brr_equations as bs r L N aPort bPort ins T)
        (by simp [nl]))
    (by simp [states,table,nl])
    (by
      intro i hi
      have hit : i < table.size := by simpa [table,nl] using hi
      change ((table.map some)[i]!).isSome=true
      rw [getElem!_pos _ i (by simpa using hit)]
      simp)
  simpa [states,table] using h

/-- One actual forward scan computes the original nested split/compare/pack
circuit, including missing samples, changing types, and invalid child formats. -/
theorem busRelationalRunDrawing_run (ins : Array (Array (Option TV))) (T : ℕ) :
    (busRelationalRunDrawing as bs r L N aPort bPort).run ins T =
      busRelationalRunStreams as bs r L N aPort bPort ins T := by
  rw [run_eq_schedule,brr_schedule as bs r L N aPort bPort ins T,brr_collect]
  simp [brrTable,brrValue_out as bs r L N aPort bPort ins T,
    show 5+N < 6+N by omega,busRelationalRunStreams]

/-- Actual optional-stream runner for the existing matched-vector drawing. -/
theorem busRelationalDrawing_run (ins : Array (Array (Option TV))) (T : ℕ) :
    (busRelationalDrawing as bs r L).run ins T =
      busRelationalRunStreams as bs r L as.length id id ins T := by
  rw [busRelationalDrawing_runDrawing]
  exact busRelationalRunDrawing_run as bs r L as.length id id ins T

/-- Actual generated semantics after parameter normalization and cleanup. -/
theorem busRelational_sem (hn : 0 < as.length) (hlen : bs.length=as.length)
    (ha : ∀ a ∈ as, a.Valid) (hb : ∀ b ∈ bs, b.Valid)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (busRelational (busRelationalParams as bs r L)) ins T =
      busRelationalRunStreams as bs r L as.length id id ins T := by
  rw [busRelational_generate as bs r L hn hlen ha hb]
  exact busRelationalDrawing_run as bs r L ins T

end Casper.Blocks
