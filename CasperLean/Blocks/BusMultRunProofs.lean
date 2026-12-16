/- Actual original enclosing scheduler of the real matched-vector bus_mult. -/
import CasperLean.Blocks.BusMultRunStreams
import CasperLean.Blocks.BusMultRunStructure
import CasperLean.Core.RunScheduleLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist

private def bmrNode (lanes : List BusMultLane) (L : ℕ) (I : BusMultImpl)
    (ins : Array BusMultStream) (T : ℕ) : BMu → BusMultOutputs
  | .a => #[busMultRunInput ins T 0]
  | .b => #[busMultRunInput ins T 1]
  | .misci => #[busMultRunInput ins T 2]
  | .repa => busMultRunRep ins T 0
  | .repb => busMultRunRep ins T 1
  | .aDebus => busMultRunSplitA lanes ins T
  | .bDebus => busMultRunSplitB lanes ins T
  | .mult k => busMultRunLane lanes L I ins T (k-1)
  | .dmisc => busMultRunMisc L ins T
  | .bussify => busMultRunJoin lanes L I ins T
  | .out => #[(busMultRunJoin lanes L I ins T)[0]?.getD (busMultRunNone T)]
  | .misco => #[(busMultRunMisc L ins T)[0]?.getD (busMultRunNone T)]

private def bmrTable (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl)
    (ins : Array BusMultStream) (T : ℕ) : Array BusMultOutputs :=
  (busMultDrawing lanes L m I).blocks.toArray.map fun v => bmrNode lanes L I ins T v.1

@[simp] private theorem bmrTable_size (lanes : List BusMultLane) (L : ℕ)
    (m : Bool) (I : BusMultImpl) (ins : Array BusMultStream) (T : ℕ) :
    (bmrTable lanes L m I ins T).size = (busMultDrawing lanes L m I).blocks.length := by
  simp [bmrTable]

private theorem bmrTable_a (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl)
    (ins : Array BusMultStream) (T : ℕ) : (bmrTable lanes L m I ins T)[0]? = some (#[busMultRunInput ins T 0]) := by
  cases m <;> simp [bmrTable,bmrNode,busMultDrawing]
private theorem bmrTable_b (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl)
    (ins : Array BusMultStream) (T : ℕ) : (bmrTable lanes L m I ins T)[1]? = some (#[busMultRunInput ins T 1]) := by
  simp [bmrTable,bmrNode,bmr_get_b lanes L m I]
private theorem bmrTable_repa (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl)
    (ins : Array BusMultStream) (T : ℕ) : (bmrTable lanes L m I ins T)[bmrRepA m]? = some (busMultRunRep ins T 0) := by
  simp [bmrTable,bmrNode,bmr_get_repa lanes L m I]
private theorem bmrTable_repb (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl)
    (ins : Array BusMultStream) (T : ℕ) : (bmrTable lanes L m I ins T)[bmrRepB m]? = some (busMultRunRep ins T 1) := by
  simp [bmrTable,bmrNode,bmr_get_repb lanes L m I]
private theorem bmrTable_splita (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl)
    (ins : Array BusMultStream) (T : ℕ) : (bmrTable lanes L m I ins T)[bmrSplitA m]? = some (busMultRunSplitA lanes ins T) := by
  simp [bmrTable,bmrNode,bmr_get_splita lanes L m I]
private theorem bmrTable_splitb (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl)
    (ins : Array BusMultStream) (T : ℕ) : (bmrTable lanes L m I ins T)[bmrSplitB m]? = some (busMultRunSplitB lanes ins T) := by
  simp [bmrTable,bmrNode,bmr_get_splitb lanes L m I]
private theorem bmrTable_join (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl)
    (ins : Array BusMultStream) (T : ℕ) : (bmrTable lanes L m I ins T)[bmrJoin lanes m]? = some (busMultRunJoin lanes L I ins T) := by
  simp [bmrTable,bmrNode,bmr_get_join lanes L m I]
private theorem bmrTable_out (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl)
    (ins : Array BusMultStream) (T : ℕ) : (bmrTable lanes L m I ins T)[bmrOut lanes m]? = some (#[((busMultRunJoin lanes L I ins T)[0]?).getD (busMultRunNone T)]) := by
  simp [bmrTable,bmrNode,bmr_get_out lanes L m I]
private theorem bmrTable_misci (lanes : List BusMultLane) (L : ℕ) (I : BusMultImpl)
    (ins : Array BusMultStream) (T : ℕ) : (bmrTable lanes L true I ins T)[2]? = some #[busMultRunInput ins T 2] := by
  simp [bmrTable,bmrNode,bmr_get_misci lanes L I]
private theorem bmrTable_dmisc (lanes : List BusMultLane) (L : ℕ) (I : BusMultImpl)
    (ins : Array BusMultStream) (T : ℕ) : (bmrTable lanes L true I ins T)[bmrDmisc lanes true]? =
      some (busMultRunMisc L ins T) := by
  simp [bmrTable,bmrNode,bmr_get_dmisc lanes L I]
private theorem bmrTable_misco (lanes : List BusMultLane) (L : ℕ) (I : BusMultImpl)
    (ins : Array BusMultStream) (T : ℕ) : (bmrTable lanes L true I ins T)[bmrMisco lanes true]? =
      some #[(busMultRunMisc L ins T)[0]?.getD (busMultRunNone T)] := by
  simp [bmrTable,bmrNode,bmr_get_misco lanes L I]
private theorem bmrTable_lane (lanes : List BusMultLane) (L : ℕ) (m : Bool)
    (I : BusMultImpl) (ins : Array BusMultStream) (T i : ℕ) (hi : i < lanes.length) :
    (bmrTable lanes L m I ins T)[bmrLane m i]? = some (busMultRunLane lanes L I ins T i) := by
  simp [bmrTable,bmrNode,bmr_get_lane lanes L m I i hi]

private theorem bmrInputs_a (lanes : List BusMultLane) (L : ℕ) (m : Bool)
    (I : BusMultImpl) (T : ℕ) (st : RunState) :
    runInputs (busMultDrawing lanes L m I) T st 0 = some [] := by
  simp [runInputs,bmr_prim_a,Prim.arity]
private theorem bmrInputs_b (lanes : List BusMultLane) (L : ℕ) (m : Bool)
    (I : BusMultImpl) (T : ℕ) (st : RunState) :
    runInputs (busMultDrawing lanes L m I) T st 1 = some [] := by
  simp [runInputs,bmr_prim_b,Prim.arity]
private theorem bmrInputs_misci (lanes : List BusMultLane) (L : ℕ) (I : BusMultImpl)
    (T : ℕ) (st : RunState) : runInputs (busMultDrawing lanes L true I) T st 2 = some [] := by
  simp [runInputs,bmr_prim_misci,Prim.arity]
private theorem bmrInputs_repa (lanes : List BusMultLane) (L : ℕ) (m : Bool)
    (I : BusMultImpl) (T : ℕ) (st : RunState) :
    runInputs (busMultDrawing lanes L m I) T st (bmrRepA m) = (do
      let x ← st[0]!
      pure [x[0]?.getD (busMultRunNone T)]) := by
  simp [runInputs,bmr_prim_repa,busMultRep,Prim.arity,bmr_drivers_repa,busMultRunNone]
  cases st[0]! <;> rfl
private theorem bmrInputs_repb (lanes : List BusMultLane) (L : ℕ) (m : Bool)
    (I : BusMultImpl) (T : ℕ) (st : RunState) :
    runInputs (busMultDrawing lanes L m I) T st (bmrRepB m) = (do
      let x ← st[1]!
      pure [x[0]?.getD (busMultRunNone T)]) := by
  simp [runInputs,bmr_prim_repb,busMultRep,Prim.arity,bmr_drivers_repb,busMultRunNone]
  cases st[1]! <;> rfl
private theorem bmrInputs_splita (lanes : List BusMultLane) (L : ℕ) (m : Bool)
    (I : BusMultImpl) (T : ℕ) (st : RunState) :
    runInputs (busMultDrawing lanes L m I) T st (bmrSplitA m) = (do
      let x ← st[bmrRepA m]!
      pure [x[0]?.getD (busMultRunNone T)]) := by
  simp [runInputs,bmr_prim_splita,busMultSplit,debusPrim,Prim.arity,bmr_drivers_splita,busMultRunNone]
  cases st[bmrRepA m]! <;> rfl
private theorem bmrInputs_splitb (lanes : List BusMultLane) (L : ℕ) (m : Bool)
    (I : BusMultImpl) (T : ℕ) (st : RunState) :
    runInputs (busMultDrawing lanes L m I) T st (bmrSplitB m) = (do
      let x ← st[bmrRepB m]!
      pure [x[0]?.getD (busMultRunNone T)]) := by
  simp [runInputs,bmr_prim_splitb,busMultSplit,debusPrim,Prim.arity,bmr_drivers_splitb,busMultRunNone]
  cases st[bmrRepB m]! <;> rfl
private theorem bmrInputs_out (lanes : List BusMultLane) (L : ℕ) (m : Bool)
    (I : BusMultImpl) (T : ℕ) (st : RunState) :
    runInputs (busMultDrawing lanes L m I) T st (bmrOut lanes m) = (do
      let x ← st[bmrJoin lanes m]!
      pure [x[0]?.getD (busMultRunNone T)]) := by
  simp [runInputs,bmr_prim_out,Prim.arity,bmr_drivers_out,busMultRunNone]
  cases st[bmrJoin lanes m]! <;> rfl
private theorem bmrInputs_lane (lanes : List BusMultLane) (L : ℕ) (m : Bool)
    (I : BusMultImpl) (T i : ℕ) (hi : i < lanes.length) (st : RunState) :
    runInputs (busMultDrawing lanes L m I) T st (bmrLane m i) = (do
      let a ← st[bmrSplitA m]!
      let b ← st[bmrSplitB m]!
      pure [a[i]?.getD (busMultRunNone T),b[i]?.getD (busMultRunNone T)]) := by
  simp [runInputs,bmr_prim_lane lanes L m I i hi,BusMultLane.primitive,Prim.arity,
    bmr_drivers_lane lanes L m I i hi,busMultRunNone]
  cases ha : st[bmrSplitA m]! <;> cases hb : st[bmrSplitB m]! <;>
    simp [List.range_succ,ha,hb]
private theorem bmrInputs_dmisc (lanes : List BusMultLane) (L : ℕ) (I : BusMultImpl)
    (T : ℕ) (st : RunState) : runInputs (busMultDrawing lanes L true I) T st (bmrDmisc lanes true) = (do
      let x ← st[2]!
      pure [x[0]?.getD (busMultRunNone T)]) := by
  simp [runInputs,bmr_prim_dmisc,Prim.arity,bmr_drivers_dmisc,busMultRunNone]
  cases st[2]! <;> rfl
private theorem bmrMapM_congr {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ a ∈ xs, f a = g a) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.mapM_cons,List.mapM_cons,h a (by simp),
      ih (fun x hx => h x (by simp [hx]))]
private theorem bmrInputs_join (lanes : List BusMultLane) (L : ℕ) (m : Bool)
    (I : BusMultImpl) (T : ℕ) (st : RunState) :
    runInputs (busMultDrawing lanes L m I) T st (bmrJoin lanes m) =
      (List.range lanes.length).mapM fun i =>
        st[bmrLane m i]!.map fun x => x[0]?.getD (busMultRunNone T) := by
  unfold runInputs
  rw [bmr_prim_join]
  simp only [bussifyPrim,Prim.arity]
  apply bmrMapM_congr
  intro i hi
  rw [bmr_drivers_join lanes L m I i (List.mem_range.mp hi)]
  simp [busMultRunNone]
private theorem bmrInputs_misco (lanes : List BusMultLane) (L : ℕ) (I : BusMultImpl)
    (T : ℕ) (st : RunState) : runInputs (busMultDrawing lanes L true I) T st (bmrMisco lanes true) = (do
      let x ← st[bmrDmisc lanes true]!
      pure [x[0]?.getD (busMultRunNone T)]) := by
  simp [runInputs,bmr_prim_misco,Prim.arity,bmr_drivers_misco,busMultRunNone]
  cases st[bmrDmisc lanes true]! <;> rfl

private theorem bmrEquations (lanes : List BusMultLane) (L : ℕ)
    (m : Bool) (I : BusMultImpl) (ins : Array BusMultStream) (T : ℕ) :
    RunEquations (busMultDrawing lanes L m I) ins T (bmrTable lanes L m I ins T) := by
  intro i hi
  have hi' : i < (busMultDrawing lanes L m I).blocks.length := by simpa using hi
  rcases bmr_cases lanes L m I i hi' with h | h | ⟨hm,h⟩ | h | h | h | h | ⟨q,hq,h⟩ |
    ⟨hm,h⟩ | h | h | ⟨hm,h⟩
  · subst i
    refine ⟨[],bmrInputs_a lanes L m I T _,?_⟩
    rw [bmr_prim_a]
    have hv := (Array.getElem?_eq_some_iff.mp (bmrTable_a lanes L m I ins T)).choose_spec
    simpa [runBlockStreams,busMultRunInput] using hv
  · subst i
    refine ⟨[],bmrInputs_b lanes L m I T _,?_⟩
    rw [bmr_prim_b]
    have hv := (Array.getElem?_eq_some_iff.mp (bmrTable_b lanes L m I ins T)).choose_spec
    simpa [runBlockStreams,busMultRunInput] using hv
  · subst m; subst i
    refine ⟨[],bmrInputs_misci lanes L I T _,?_⟩
    rw [bmr_prim_misci]
    have hv := (Array.getElem?_eq_some_iff.mp (bmrTable_misci lanes L I ins T)).choose_spec
    simpa [runBlockStreams,busMultRunInput] using hv
  · subst i
    refine ⟨[busMultRunInput ins T 0],?_,?_⟩
    · rw [bmrInputs_repa]
      have hv := (Array.getElem?_eq_some_iff.mp (bmrTable_a lanes L m I ins T)).choose_spec
      simp [hv]
    · rw [bmr_prim_repa]
      exact (Array.getElem?_eq_some_iff.mp (bmrTable_repa lanes L m I ins T)).choose_spec
  · subst i
    refine ⟨[busMultRunInput ins T 1],?_,?_⟩
    · rw [bmrInputs_repb]
      have hv := (Array.getElem?_eq_some_iff.mp (bmrTable_b lanes L m I ins T)).choose_spec
      rw [getElem!_pos _ 1 (by simp [bmrExtra]; omega)]
      simp [hv]
    · rw [bmr_prim_repb]
      exact (Array.getElem?_eq_some_iff.mp (bmrTable_repb lanes L m I ins T)).choose_spec
  · subst i
    refine ⟨[(busMultRunRep ins T 0)[0]?.getD (busMultRunNone T)],?_,?_⟩
    · rw [bmrInputs_splita]
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bmrTable_repa]
    · rw [bmr_prim_splita]
      exact (Array.getElem?_eq_some_iff.mp (bmrTable_splita lanes L m I ins T)).choose_spec
  · subst i
    refine ⟨[(busMultRunRep ins T 1)[0]?.getD (busMultRunNone T)],?_,?_⟩
    · rw [bmrInputs_splitb]
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bmrTable_repb]
    · rw [bmr_prim_splitb]
      exact (Array.getElem?_eq_some_iff.mp (bmrTable_splitb lanes L m I ins T)).choose_spec
  · subst i
    refine ⟨[(busMultRunSplitA lanes ins T)[q]?.getD (busMultRunNone T),
      (busMultRunSplitB lanes ins T)[q]?.getD (busMultRunNone T)],?_,?_⟩
    · rw [bmrInputs_lane lanes L m I T q hq]
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bmrTable_splita,bmrTable_splitb]
    · rw [bmr_prim_lane lanes L m I q hq]
      have hv := (Array.getElem?_eq_some_iff.mp (bmrTable_lane lanes L m I ins T q hq)).choose_spec
      simpa [busMultRunLane,busMultAt,List.getElem?_eq_getElem hq] using hv
  · subst m; subst i
    refine ⟨[busMultRunInput ins T 2],?_,?_⟩
    · rw [bmrInputs_dmisc]
      have hv := (Array.getElem?_eq_some_iff.mp (bmrTable_misci lanes L I ins T)).choose_spec
      rw [getElem!_pos _ 2 (by simp [bmrExtra]; omega)]
      simp [hv]
    · rw [bmr_prim_dmisc]
      exact (Array.getElem?_eq_some_iff.mp (bmrTable_dmisc lanes L I ins T)).choose_spec
  · subst i
    refine ⟨(List.range lanes.length).map (fun q => (busMultRunLane lanes L I ins T q)[0]?.getD
      (busMultRunNone T)),?_,?_⟩
    · rw [bmrInputs_join]
      apply bc_mapM_some
      intro q hq
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
        bmrTable_lane lanes L m I ins T q (List.mem_range.mp hq)]
    · rw [bmr_prim_join]
      exact (Array.getElem?_eq_some_iff.mp (bmrTable_join lanes L m I ins T)).choose_spec
  · subst i
    refine ⟨[(busMultRunJoin lanes L I ins T)[0]?.getD (busMultRunNone T)],?_,?_⟩
    · rw [bmrInputs_out]
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bmrTable_join]
    · rw [bmr_prim_out]
      exact (Array.getElem?_eq_some_iff.mp (bmrTable_out lanes L m I ins T)).choose_spec
  · subst m; subst i
    refine ⟨[(busMultRunMisc L ins T)[0]?.getD (busMultRunNone T)],?_,?_⟩
    · rw [bmrInputs_misco]
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bmrTable_dmisc]
    · rw [bmr_prim_misco]
      exact (Array.getElem?_eq_some_iff.mp (bmrTable_misco lanes L I ins T)).choose_spec

private theorem bmrSchedule (lanes : List BusMultLane) (L : ℕ)
    (m : Bool) (I : BusMultImpl) (ins : Array BusMultStream) (T : ℕ) :
    runSchedule (busMultDrawing lanes L m I) ins T = (bmrTable lanes L m I ins T).map some := by
  let table := bmrTable lanes L m I ins T
  let states : ℕ → RunState := fun i => if i = 0 then
    Array.replicate (busMultDrawing lanes L m I).blocks.length none else table.map some
  have hs := runSchedule_of_scans (busMultDrawing lanes L m I) ins T 1 states
    (by omega) (by simp [states])
    (by
      intro i hi
      have hz : i = 0 := by omega
      subst i
      simpa [states,table] using runScan_of_topological (busMultDrawing lanes L m I) ins T table
        (by simp [table]) (bmr_topological lanes L m I) (bmrEquations lanes L m I ins T)
        (by rw [bmr_length]; cases m <;> simp [bmrExtra]))
    (by simp [states,table])
    (by
      intro i hi
      change ((table.map some)[i]!).isSome = true
      rw [getElem!_pos _ i (by simpa [table] using hi)]
      simp)
  simpa [states,table] using hs

private theorem bmrFoldZeros (n z : ℕ) : (List.replicate n (0:ℕ)).foldl max z = z := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ] using ih

private theorem bmrCollect (lanes : List BusMultLane) (L : ℕ)
    (m : Bool) (I : BusMultImpl) (T : ℕ) (st : RunState) :
    runCollect (busMultDrawing lanes L m I) T st =
      (if m then #[((st[bmrOut lanes m]!).bind (·[0]?)).getD (busMultRunNone T),
        ((st[bmrMisco lanes m]!).bind (·[0]?)).getD (busMultRunNone T)]
       else #[((st[bmrOut lanes m]!).bind (·[0]?)).getD (busMultRunNone T)]) := by
  have hn : (List.range lanes.length).findIdx? (fun _ => false) = none := by
    apply List.findIdx?_eq_none_iff.mpr
    simp
  cases m <;> simp [runCollect,busMultDrawing,bmrOut,bmrMisco,bmrExtra,busMultRunNone,
    busMultRep,busMultSplit,debusPrim,bussifyPrim,BusMultLane.primitive,
    List.map_map,Function.comp_def,List.findIdx?_cons,bmrFoldZeros,hn,Nat.add_comm,List.range_succ]
  all_goals
    have h1 : 1+(1+(1+(1+(1+(1+(lanes.length+1)))))) = lanes.length+7 := by omega
    have h2 : 1+(1+(1+(1+(1+(1+(1+(lanes.length+2))))))) = lanes.length+9 := by omega
    have h3 : 1+(1+(1+(1+(1+(1+(1+(lanes.length+3))))))) = lanes.length+10 := by omega
    simp [h1,h2,h3]

/-- The actual enclosing scheduler runs the explicit nested children for arbitrary
optional input streams and per-cycle type changes. -/
theorem busMultDrawing_run (lanes : List BusMultLane) (L : ℕ)
    (m : Bool) (I : BusMultImpl) (ins : Array (Array (Option TV))) (T : ℕ) :
    (busMultDrawing lanes L m I).run ins T = busMultRunStreams lanes L m I ins T := by
  rw [run_eq_schedule,bmrSchedule lanes L m I ins T,bmrCollect]
  cases m <;> simp [busMultRunStreams,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    bmrTable_out,bmrTable_misco]

/-- Full optional-stream library semantics of the actual generated real bus_mult. -/
theorem busMult_sem (lanes : List BusMultLane) (L : ℕ)
    (m : Bool) (I : BusMultImpl) (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (fuel : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.sem fuel (busMult (busMultParams lanes L m I)) ins T =
      busMultRunStreams lanes L m I ins T := by
  rw [busMult_generate lanes L m I hn hv]
  exact busMultDrawing_run lanes L m I ins T

/-- The actual output interface materializes the two or three physical inputs. -/
def busMultOutInputs (m : Bool) (inp : ℕ → ℕ → Option TV) (T : ℕ) :
    Array (Array (Option TV)) :=
  if m then #[(List.range (T+1)).toArray.map (inp 1), (List.range (T+1)).toArray.map (inp 2),
    (List.range (T+1)).toArray.map (inp 3)]
  else #[(List.range (T+1)).toArray.map (inp 1), (List.range (T+1)).toArray.map (inp 2)]

/-- Every physical output port is read from the enclosing drawing's actual run. -/
theorem busMultDrawing_out (lanes : List BusMultLane) (L : ℕ)
    (m : Bool) (I : BusMultImpl) (inp : ℕ → ℕ → Option TV) (fuel n t : ℕ) :
    (busMultDrawing lanes L m I).out inp fuel n t =
      ((busMultRunStreams lanes L m I (busMultOutInputs m inp t) t)[n-1]?.bind
        (·[t]?)).getD none := by
  have h : (busMultDrawing lanes L m I).out inp fuel n t =
      (((busMultDrawing lanes L m I).run (busMultOutInputs m inp t) t)[n-1]?.bind
        (·[t]?)).getD none := by
    cases m <;> simp [Netlist.out,busMultDrawing,busMultRep,busMultSplit,debusPrim,
      bussifyPrim,BusMultLane.primitive,busMultOutInputs,show List.range 2 = [0,1] from rfl,
      show List.range 3 = [0,1,2] from rfl]
  rw [h,busMultDrawing_run]

end Casper.Blocks
