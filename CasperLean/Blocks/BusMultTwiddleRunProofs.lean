/- Actual optional-stream runner of the twiddle scalar-coefficient multiplier graph. -/
import CasperLean.Blocks.BusMultTwiddleStructure
import CasperLean.Core.AcyclicRunLemmas
import CasperLean.Core.RunScheduleLemmas
import CasperLean.Core.RunRegisteredCombLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

private def bmtrExtra (m : Bool) : ℕ := if m then 1 else 0
private def bmtrRepA (m : Bool) : ℕ := 2+bmtrExtra m
private def bmtrRepB (m : Bool) : ℕ := 3+bmtrExtra m
private def bmtrSplitA (m : Bool) : ℕ := 4+bmtrExtra m
private def bmtrSplitB (m : Bool) : ℕ := 5+bmtrExtra m
private def bmtrLane (m : Bool) (i : ℕ) : ℕ := 6+bmtrExtra m+i
private def bmtrDmisc (c : BusMultTwiddleCfg) (m : Bool) : ℕ := 6+bmtrExtra m+c.n
private def bmtrJoin (c : BusMultTwiddleCfg) (m : Bool) : ℕ := 6+2*bmtrExtra m+c.n
private def bmtrOut (c : BusMultTwiddleCfg) (m : Bool) : ℕ := 7+2*bmtrExtra m+c.n
private def bmtrMisco (c : BusMultTwiddleCfg) (m : Bool) : ℕ := 8+2*bmtrExtra m+c.n

@[simp] private theorem bmtr_length (c : BusMultTwiddleCfg) (L : BusMultComplexLatency)
    (m : Bool) (I : BusMultImpl) :
    (busMultTwiddleDrawing c L m I).blocks.length = 8+3*bmtrExtra m+c.n := by
  cases m <;> simp [busMultTwiddleDrawing,bmtrExtra] <;> omega

private theorem bmtr_get_a (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultTwiddleDrawing c L m I).blocks[0]? = some (.a,.inport 1) := by
  cases m <;> simp [busMultTwiddleDrawing]
private theorem bmtr_get_b (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultTwiddleDrawing c L m I).blocks[1]? = some (.b,.inport 2) := by
  cases m <;> simp [busMultTwiddleDrawing]
private theorem bmtr_get_misci (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (I : BusMultImpl) :
    (busMultTwiddleDrawing c L true I).blocks[2]? = some (.misci,.inport 3) := by
  simp [busMultTwiddleDrawing]
private theorem bmtr_get_repa (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultTwiddleDrawing c L m I).blocks[bmtrRepA m]? = some (.repa,c.repA) := by
  cases m <;> simp [busMultTwiddleDrawing,bmtrRepA,bmtrExtra]
private theorem bmtr_get_repb (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultTwiddleDrawing c L m I).blocks[bmtrRepB m]? = some (.repb,busMultRep) := by
  cases m <;> simp [busMultTwiddleDrawing,bmtrRepB,bmtrExtra]
private theorem bmtr_get_splita (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultTwiddleDrawing c L m I).blocks[bmtrSplitA m]? = some
      (.aDebus,busMultSplit (c.aInputs)) := by
  cases m <;> simp [busMultTwiddleDrawing,bmtrSplitA,bmtrExtra]
private theorem bmtr_get_splitb (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultTwiddleDrawing c L m I).blocks[bmtrSplitB m]? = some
      (.bDebus,busMultSplit (c.bInputs)) := by
  cases m <;> simp [busMultTwiddleDrawing,bmtrSplitB,bmtrExtra]
private theorem bmtr_get_lane (c : BusMultTwiddleCfg) (L : BusMultComplexLatency)
    (m : Bool) (I : BusMultImpl) (i : ℕ) (hi : i < c.n) :
    (busMultTwiddleDrawing c L m I).blocks[bmtrLane m i]? = some
      (.mult (i+1),c.lane.primitive L I) := by
  cases m <;> simp [busMultTwiddleDrawing,bmtrLane,bmtrExtra,Nat.add_comm]
  all_goals rw [List.getElem?_append_left (by simpa using hi)]
  all_goals simp [hi]
private theorem bmtr_get_dmisc (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (I : BusMultImpl) :
    (busMultTwiddleDrawing c L true I).blocks[bmtrDmisc c true]? = some (.dmisc,.delay L.total true) := by
  simp [busMultTwiddleDrawing,bmtrDmisc,bmtrExtra,Nat.add_comm]
private theorem bmtr_get_join (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultTwiddleDrawing c L m I).blocks[bmtrJoin c m]? = some (.bussify,bussifyPrim c.n) := by
  cases m <;> simp [busMultTwiddleDrawing,bmtrJoin,bmtrExtra,Nat.add_comm]
private theorem bmtr_get_out (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultTwiddleDrawing c L m I).blocks[bmtrOut c m]? = some (.out,.outport 1) := by
  cases m <;> simp [busMultTwiddleDrawing,bmtrOut,bmtrExtra,Nat.add_comm]
private theorem bmtr_get_misco (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (I : BusMultImpl) :
    (busMultTwiddleDrawing c L true I).blocks[bmtrMisco c true]? = some (.misco,.outport 2) := by
  simp [busMultTwiddleDrawing,bmtrMisco,bmtrExtra,Nat.add_comm]

private theorem bmtr_nodup (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    ((busMultTwiddleDrawing c L m I).blocks.map Prod.fst).Nodup := by
  have hinj : Function.Injective (fun i : ℕ => BMu.mult (i+1)) := by
    intro i j h
    have h' := BMu.mult.inj h
    omega
  have hn : ((List.range c.n).map (fun i => BMu.mult (i+1))).Nodup :=
    List.Nodup.map hinj List.nodup_range
  cases m <;> simp [busMultTwiddleDrawing,List.map_append,List.map_map,Function.comp_def,
    List.nodup_append,hn]

private theorem bmtr_find (c : BusMultTwiddleCfg) (L : BusMultComplexLatency)
    (m : Bool) (I : BusMultImpl) (i : ℕ) (v : BMu × Prim)
    (hget : (busMultTwiddleDrawing c L m I).blocks[i]? = some v) :
    (busMultTwiddleDrawing c L m I).blocks.toArray.findIdx? (fun b => b.1 = v.1) = some i := by
  obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp hget
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simpa using hi, ?_, ?_⟩
  · simp [List.getElem_toArray,he]
  · intro j hj hjmatch
    have hj' : j < (busMultTwiddleDrawing c L m I).blocks.length := by omega
    have hjEq : ((busMultTwiddleDrawing c L m I).blocks[j]'hj').1 = v.1 := by
      simpa [List.getElem_toArray] using hjmatch
    have hids : (((busMultTwiddleDrawing c L m I).blocks.map Prod.fst)[j]'(by simpa using hj')) =
        (((busMultTwiddleDrawing c L m I).blocks.map Prod.fst)[i]'(by simpa using hi)) := by
      simpa [List.getElem_map,he] using hjEq
    have : j = i := (bmtr_nodup c L m I).getElem_inj_iff.mp hids
    omega

private theorem bmtr_find_a (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultTwiddleDrawing c L m I).blocks.toArray.findIdx? (fun v => v.1 = .a) = some (0) := by
  exact bmtr_find c L m I _ _ (bmtr_get_a c L m I)
private theorem bmtr_find_b (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultTwiddleDrawing c L m I).blocks.toArray.findIdx? (fun v => v.1 = .b) = some (1) := by
  exact bmtr_find c L m I _ _ (bmtr_get_b c L m I)
private theorem bmtr_find_repa (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultTwiddleDrawing c L m I).blocks.toArray.findIdx? (fun v => v.1 = .repa) = some (bmtrRepA m) := by
  exact bmtr_find c L m I _ _ (bmtr_get_repa c L m I)
private theorem bmtr_find_repb (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultTwiddleDrawing c L m I).blocks.toArray.findIdx? (fun v => v.1 = .repb) = some (bmtrRepB m) := by
  exact bmtr_find c L m I _ _ (bmtr_get_repb c L m I)
private theorem bmtr_find_splita (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultTwiddleDrawing c L m I).blocks.toArray.findIdx? (fun v => v.1 = .aDebus) = some (bmtrSplitA m) := by
  exact bmtr_find c L m I _ _ (bmtr_get_splita c L m I)
private theorem bmtr_find_splitb (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultTwiddleDrawing c L m I).blocks.toArray.findIdx? (fun v => v.1 = .bDebus) = some (bmtrSplitB m) := by
  exact bmtr_find c L m I _ _ (bmtr_get_splitb c L m I)
private theorem bmtr_find_join (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultTwiddleDrawing c L m I).blocks.toArray.findIdx? (fun v => v.1 = .bussify) = some (bmtrJoin c m) := by
  exact bmtr_find c L m I _ _ (bmtr_get_join c L m I)
private theorem bmtr_find_misci (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (I : BusMultImpl) :
    (busMultTwiddleDrawing c L true I).blocks.toArray.findIdx? (fun v => v.1 = .misci) = some 2 := by
  exact bmtr_find c L true I _ _ (bmtr_get_misci c L I)
private theorem bmtr_find_dmisc (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (I : BusMultImpl) :
    (busMultTwiddleDrawing c L true I).blocks.toArray.findIdx? (fun v => v.1 = .dmisc) = some (bmtrDmisc c true) := by
  exact bmtr_find c L true I _ _ (bmtr_get_dmisc c L I)
private theorem bmtr_find_lane (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool)
    (I : BusMultImpl) (i : ℕ) (hi : i < c.n) :
    (busMultTwiddleDrawing c L m I).blocks.toArray.findIdx? (fun v => v.1 = .mult (i+1)) = some (bmtrLane m i) := by
  exact bmtr_find c L m I _ _ (bmtr_get_lane c L m I i hi)

private theorem bmtr_prim_a (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    runPrim (busMultTwiddleDrawing c L m I) (0) = .inport 1 := by
  cases m <;> simp [runPrim,busMultTwiddleDrawing]
private theorem bmtr_prim_b (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    runPrim (busMultTwiddleDrawing c L m I) (1) = .inport 2 := by
  simp [runPrim,bmtr_get_b c L m I]
private theorem bmtr_prim_repa (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    runPrim (busMultTwiddleDrawing c L m I) (bmtrRepA m) = c.repA := by
  simp [runPrim,bmtr_get_repa c L m I]
private theorem bmtr_prim_repb (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    runPrim (busMultTwiddleDrawing c L m I) (bmtrRepB m) = busMultRep := by
  simp [runPrim,bmtr_get_repb c L m I]
private theorem bmtr_prim_splita (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    runPrim (busMultTwiddleDrawing c L m I) (bmtrSplitA m) = busMultSplit (c.aInputs) := by
  simp [runPrim,bmtr_get_splita c L m I]
private theorem bmtr_prim_splitb (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    runPrim (busMultTwiddleDrawing c L m I) (bmtrSplitB m) = busMultSplit (c.bInputs) := by
  simp [runPrim,bmtr_get_splitb c L m I]
private theorem bmtr_prim_join (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    runPrim (busMultTwiddleDrawing c L m I) (bmtrJoin c m) = bussifyPrim c.n := by
  simp [runPrim,bmtr_get_join c L m I]
private theorem bmtr_prim_out (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    runPrim (busMultTwiddleDrawing c L m I) (bmtrOut c m) = .outport 1 := by
  simp [runPrim,bmtr_get_out c L m I]
private theorem bmtr_prim_misci (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (I : BusMultImpl) :
    runPrim (busMultTwiddleDrawing c L true I) 2 = .inport 3 := by
  simp [runPrim,bmtr_get_misci c L I]
private theorem bmtr_prim_dmisc (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (I : BusMultImpl) :
    runPrim (busMultTwiddleDrawing c L true I) (bmtrDmisc c true) = .delay L.total true := by
  simp [runPrim,bmtr_get_dmisc c L I]
private theorem bmtr_prim_misco (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (I : BusMultImpl) :
    runPrim (busMultTwiddleDrawing c L true I) (bmtrMisco c true) = .outport 2 := by
  simp [runPrim,bmtr_get_misco c L I]
private theorem bmtr_prim_lane (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool)
    (I : BusMultImpl) (i : ℕ) (hi : i < c.n) :
    runPrim (busMultTwiddleDrawing c L m I) (bmtrLane m i) = c.lane.primitive L I := by
  simp [runPrim,bmtr_get_lane c L m I i hi]

private theorem bmtr_drivers_a (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    ((runDrivers (busMultTwiddleDrawing c L m I))[0]!) = #[] := by
  cases m <;> simp [runDrivers,busMultTwiddleDrawing,Prim.arity]
private theorem bmtr_drivers_b (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    ((runDrivers (busMultTwiddleDrawing c L m I))[1]!) = #[] := by
  cases m <;> simp [runDrivers,busMultTwiddleDrawing,Prim.arity]
private theorem bmtr_drivers_misci (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (I : BusMultImpl) :
    ((runDrivers (busMultTwiddleDrawing c L true I))[2]!) = #[] := by
  simp [runDrivers,busMultTwiddleDrawing,Prim.arity]

private theorem bmtr_drivers_repa (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    ((runDrivers (busMultTwiddleDrawing c L m I))[bmtrRepA m]!) = #[some (0,1)] := by
  have hf : (busMultTwiddleDrawing c L m I).blocks.findIdx? (fun v => v.1 = .a) = some (0) := by
    simpa using bmtr_find_a c L m I
  simp [runDrivers,bmtr_get_repa c L m I,busMultTwiddle_driver_repa c L m I,hf,
    BusMultTwiddleCfg.repA,Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bmtr_drivers_repb (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    ((runDrivers (busMultTwiddleDrawing c L m I))[bmtrRepB m]!) = #[some (1,1)] := by
  have hf : (busMultTwiddleDrawing c L m I).blocks.findIdx? (fun v => v.1 = .b) = some (1) := by
    simpa using bmtr_find_b c L m I
  simp [runDrivers,bmtr_get_repb c L m I,busMultTwiddle_driver_repb c L m I,hf,
    busMultRep,Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bmtr_drivers_splita (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    ((runDrivers (busMultTwiddleDrawing c L m I))[bmtrSplitA m]!) = #[some (bmtrRepA m,1)] := by
  have hf : (busMultTwiddleDrawing c L m I).blocks.findIdx? (fun v => v.1 = .repa) = some (bmtrRepA m) := by
    simpa using bmtr_find_repa c L m I
  simp [runDrivers,bmtr_get_splita c L m I,busMultTwiddle_driver_aDebus c L m I,hf,
    busMultSplit,debusPrim,Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bmtr_drivers_splitb (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    ((runDrivers (busMultTwiddleDrawing c L m I))[bmtrSplitB m]!) = #[some (bmtrRepB m,1)] := by
  have hf : (busMultTwiddleDrawing c L m I).blocks.findIdx? (fun v => v.1 = .repb) = some (bmtrRepB m) := by
    simpa using bmtr_find_repb c L m I
  simp [runDrivers,bmtr_get_splitb c L m I,busMultTwiddle_driver_bDebus c L m I,hf,
    busMultSplit,debusPrim,Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bmtr_drivers_out (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    ((runDrivers (busMultTwiddleDrawing c L m I))[bmtrOut c m]!) = #[some (bmtrJoin c m,1)] := by
  have hf : (busMultTwiddleDrawing c L m I).blocks.findIdx? (fun v => v.1 = .bussify) = some (bmtrJoin c m) := by
    simpa using bmtr_find_join c L m I
  simp [runDrivers,bmtr_get_out c L m I,busMultTwiddle_driver_dout c L m I,hf,
    Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bmtr_drivers_lane (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool)
    (I : BusMultImpl) (i : ℕ) (hi : i < c.n) :
    ((runDrivers (busMultTwiddleDrawing c L m I))[bmtrLane m i]!) =
      #[some (bmtrSplitA m,c.aPort i),some (bmtrSplitB m,i+1)] := by
  have ha : (busMultTwiddleDrawing c L m I).blocks.findIdx? (fun v => v.1 = .aDebus) = some (bmtrSplitA m) := by
    simpa using bmtr_find_splita c L m I
  have hb : (busMultTwiddleDrawing c L m I).blocks.findIdx? (fun v => v.1 = .bDebus) = some (bmtrSplitB m) := by
    simpa using bmtr_find_splitb c L m I
  simp [runDrivers,bmtr_get_lane c L m I i hi,busMultTwiddle_driver_lane_a c L m I i hi,
    busMultTwiddle_driver_lane_b c L m I i hi,ha,hb,BusMultComplexLane.primitive,
    Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bmtr_drivers_dmisc (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (I : BusMultImpl) :
    ((runDrivers (busMultTwiddleDrawing c L true I))[bmtrDmisc c true]!) = #[some (2,1)] := by
  have hf : (busMultTwiddleDrawing c L true I).blocks.findIdx? (fun v => v.1 = .misci) = some 2 := by
    simpa using bmtr_find_misci c L I
  simp [runDrivers,bmtr_get_dmisc c L I,busMultTwiddle_driver_dmisc c L I,hf,
    Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bmtr_drivers_join (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool)
    (I : BusMultImpl) (i : ℕ) (hi : i < c.n) :
    (((runDrivers (busMultTwiddleDrawing c L m I))[bmtrJoin c m]!)[i]?).getD none =
      some (bmtrLane m i,1) := by
  have hf : (busMultTwiddleDrawing c L m I).blocks.findIdx? (fun v => v.1 = .mult (i+1)) = some (bmtrLane m i) := by
    simpa using bmtr_find_lane c L m I i hi
  simp [runDrivers,bmtr_get_join c L m I,busMultTwiddle_driver_bussify c L m I i hi,hf,
    bussifyPrim,Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,hi]
private theorem bmtr_drivers_misco (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (I : BusMultImpl) :
    ((runDrivers (busMultTwiddleDrawing c L true I))[bmtrMisco c true]!) = #[some (bmtrDmisc c true,1)] := by
  have hf : (busMultTwiddleDrawing c L true I).blocks.findIdx? (fun v => v.1 = .dmisc) = some (bmtrDmisc c true) := by
    simpa using bmtr_find_dmisc c L I
  simp [runDrivers,bmtr_get_misco c L I,busMultTwiddle_driver_misco c L I,hf,
    Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]

private theorem bmtr_cases (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool)
    (I : BusMultImpl) (i : ℕ) (hi : i < (busMultTwiddleDrawing c L m I).blocks.length) :
    i = 0 ∨ i = 1 ∨ (m = true ∧ i = 2) ∨ i = bmtrRepA m ∨ i = bmtrRepB m ∨
      i = bmtrSplitA m ∨ i = bmtrSplitB m ∨ (∃ q, q < c.n ∧ i = bmtrLane m q) ∨
      (m = true ∧ i = bmtrDmisc c m) ∨ i = bmtrJoin c m ∨
      i = bmtrOut c m ∨ (m = true ∧ i = bmtrMisco c m) := by
  rw [bmtr_length] at hi
  cases m with
  | false =>
    simp only [bmtrExtra,Bool.false_eq_true,ite_false,false_and,false_or,
      Nat.mul_zero,add_zero,or_false,bmtrRepA,bmtrRepB,bmtrSplitA,bmtrSplitB,
      bmtrLane,bmtrDmisc,bmtrJoin,bmtrOut,bmtrMisco] at hi ⊢
    by_cases hq : i < 6+c.n
    · by_cases hs : 6 ≤ i
      · have hex : ∃ q, q < c.n ∧ i = 6+q := ⟨i-6,by omega,by omega⟩
        simp [hex]
      · omega
    · omega
  | true =>
    simp only [bmtrExtra,ite_true,true_and,Nat.mul_one,bmtrRepA,bmtrRepB,bmtrSplitA,bmtrSplitB,
      bmtrLane,bmtrDmisc,bmtrJoin,bmtrOut,bmtrMisco] at hi ⊢
    by_cases hq : i < 7+c.n
    · by_cases hs : 7 ≤ i
      · have hex : ∃ q, q < c.n ∧ i = 7+q := ⟨i-7,by omega,by omega⟩
        simp [hex]
      · omega
    · omega

private theorem bmtr_topological (c : BusMultTwiddleCfg) (L : BusMultComplexLatency)
    (m : Bool) (I : BusMultImpl) : RunTopological (busMultTwiddleDrawing c L m I) := by
  intro i hi j hj src port hd
  rcases bmtr_cases c L m I i hi with h | h | ⟨hm,h⟩ | h | h | h | h | ⟨q,hq,h⟩ |
    ⟨hm,h⟩ | h | h | ⟨hm,h⟩
  · subst i; simp [bmtr_prim_a,Prim.arity] at hj
  · subst i; simp [bmtr_prim_b,Prim.arity] at hj
  · subst m; subst i; simp [bmtr_prim_misci,Prim.arity] at hj
  · subst i
    rw [bmtr_drivers_repa c L m I] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; cases m <;> simp [bmtrRepA,bmtrExtra]
    | succ j => simp at hd
  · subst i
    rw [bmtr_drivers_repb c L m I] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; cases m <;> simp [bmtrRepB,bmtrExtra]
    | succ j => simp at hd
  · subst i
    rw [bmtr_drivers_splita c L m I] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; cases m <;> simp [bmtrRepA,bmtrSplitA,bmtrExtra]
    | succ j => simp at hd
  · subst i
    rw [bmtr_drivers_splitb c L m I] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; cases m <;> simp [bmtrRepB,bmtrSplitB,bmtrExtra]
    | succ j => simp at hd
  · subst i
    rw [bmtr_drivers_lane c L m I q hq] at hd
    cases j with
    | zero =>
      simp at hd; obtain ⟨rfl,rfl⟩ := hd
      cases m <;> simp [bmtrSplitA,bmtrLane,bmtrExtra] <;> omega
    | succ j =>
      cases j with
      | zero =>
        simp at hd; obtain ⟨rfl,rfl⟩ := hd
        cases m <;> simp [bmtrSplitB,bmtrLane,bmtrExtra] <;> omega
      | succ j => simp at hd
  · subst m; subst i
    rw [bmtr_drivers_dmisc c L I] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; simp [bmtrDmisc,bmtrExtra]; omega
    | succ j => simp at hd
  · subst i
    have hj' : j < c.n := by simpa [bmtr_prim_join,bussifyPrim,Prim.arity] using hj
    rw [bmtr_drivers_join c L m I j hj'] at hd
    obtain ⟨rfl,rfl⟩ := Option.some.inj hd
    cases m <;> simp [bmtrLane,bmtrJoin,bmtrExtra] <;> omega
  · subst i
    rw [bmtr_drivers_out c L m I] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; cases m <;> simp [bmtrJoin,bmtrOut,bmtrExtra]
    | succ j => simp at hd
  · subst m; subst i
    rw [bmtr_drivers_misco c L I] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; simp [bmtrDmisc,bmtrMisco,bmtrExtra]
    | succ j => simp at hd

abbrev BusMultTwiddleStream := Array (Option TV)
abbrev BusMultTwiddleOutputs := Array BusMultTwiddleStream
def busMultTwiddleRunNone (T : ℕ) : BusMultTwiddleStream := Array.replicate (T+1) none

def busMultTwiddleRunInput (ins : Array BusMultTwiddleStream) (T k : ℕ) : BusMultTwiddleStream :=
  (List.range (T+1)).toArray.map fun t => (ins[k]?.bind (·[t]?)).getD none

def busMultTwiddleRunRep (c : BusMultTwiddleCfg) (ins : Array BusMultTwiddleStream) (T k : ℕ) : BusMultTwiddleOutputs :=
  runBlockStreams ins T (if k = 0 then c.repA else busMultRep) [busMultTwiddleRunInput ins T k]

def busMultTwiddleRunSplitA (c : BusMultTwiddleCfg) (ins : Array BusMultTwiddleStream) (T : ℕ) : BusMultTwiddleOutputs :=
  runBlockStreams ins T (busMultSplit (c.aInputs)) [(busMultTwiddleRunRep c ins T 0)[0]?.getD (busMultTwiddleRunNone T)]
def busMultTwiddleRunSplitB (c : BusMultTwiddleCfg) (ins : Array BusMultTwiddleStream) (T : ℕ) : BusMultTwiddleOutputs :=
  runBlockStreams ins T (busMultSplit (c.bInputs)) [(busMultTwiddleRunRep c ins T 1)[0]?.getD (busMultTwiddleRunNone T)]

def busMultTwiddleRunLane (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (I : BusMultImpl)
    (ins : Array BusMultTwiddleStream) (T i : ℕ) : BusMultTwiddleOutputs :=
  runBlockStreams ins T ((c.lane).primitive L I)
    [(busMultTwiddleRunSplitA c ins T)[c.aPort i-1]?.getD (busMultTwiddleRunNone T),
     (busMultTwiddleRunSplitB c ins T)[i]?.getD (busMultTwiddleRunNone T)]

def busMultTwiddleRunJoin (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (I : BusMultImpl)
    (ins : Array BusMultTwiddleStream) (T : ℕ) : BusMultTwiddleOutputs :=
  runBlockStreams ins T (bussifyPrim c.n)
    ((List.range c.n).map fun i => (busMultTwiddleRunLane c L I ins T i)[0]?.getD (busMultTwiddleRunNone T))

def busMultTwiddleRunMisc (L : BusMultComplexLatency) (ins : Array BusMultTwiddleStream) (T : ℕ) : BusMultTwiddleOutputs :=
  runBlockStreams ins T (.delay L.total true) [busMultTwiddleRunInput ins T 2]

/-- Exact physical output streams of the actual nested children, including missing samples. -/
def busMultTwiddleRunStreams (c : BusMultTwiddleCfg) (L : BusMultComplexLatency)
    (m : Bool) (I : BusMultImpl) (ins : Array BusMultTwiddleStream) (T : ℕ) : Array BusMultTwiddleStream :=
  if m then #[(busMultTwiddleRunJoin c L I ins T)[0]?.getD (busMultTwiddleRunNone T),
    (busMultTwiddleRunMisc L ins T)[0]?.getD (busMultTwiddleRunNone T)]
  else #[(busMultTwiddleRunJoin c L I ins T)[0]?.getD (busMultTwiddleRunNone T)]

private def bmtrNode (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (I : BusMultImpl)
    (ins : Array BusMultTwiddleStream) (T : ℕ) : BMu → BusMultTwiddleOutputs
  | .a => #[busMultTwiddleRunInput ins T 0]
  | .b => #[busMultTwiddleRunInput ins T 1]
  | .misci => #[busMultTwiddleRunInput ins T 2]
  | .repa => busMultTwiddleRunRep c ins T 0
  | .repb => busMultTwiddleRunRep c ins T 1
  | .aDebus => busMultTwiddleRunSplitA c ins T
  | .bDebus => busMultTwiddleRunSplitB c ins T
  | .mult k => busMultTwiddleRunLane c L I ins T (k-1)
  | .dmisc => busMultTwiddleRunMisc L ins T
  | .bussify => busMultTwiddleRunJoin c L I ins T
  | .out => #[(busMultTwiddleRunJoin c L I ins T)[0]?.getD (busMultTwiddleRunNone T)]
  | .misco => #[(busMultTwiddleRunMisc L ins T)[0]?.getD (busMultTwiddleRunNone T)]

private def bmtrTable (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl)
    (ins : Array BusMultTwiddleStream) (T : ℕ) : Array BusMultTwiddleOutputs :=
  (busMultTwiddleDrawing c L m I).blocks.toArray.map fun v => bmtrNode c L I ins T v.1

@[simp] private theorem bmtrTable_size (c : BusMultTwiddleCfg) (L : BusMultComplexLatency)
    (m : Bool) (I : BusMultImpl) (ins : Array BusMultTwiddleStream) (T : ℕ) :
    (bmtrTable c L m I ins T).size = (busMultTwiddleDrawing c L m I).blocks.length := by
  simp [bmtrTable]

private theorem bmtrTable_a (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl)
    (ins : Array BusMultTwiddleStream) (T : ℕ) : (bmtrTable c L m I ins T)[0]? = some (#[busMultTwiddleRunInput ins T 0]) := by
  cases m <;> simp [bmtrTable,bmtrNode,busMultTwiddleDrawing]
private theorem bmtrTable_b (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl)
    (ins : Array BusMultTwiddleStream) (T : ℕ) : (bmtrTable c L m I ins T)[1]? = some (#[busMultTwiddleRunInput ins T 1]) := by
  simp [bmtrTable,bmtrNode,bmtr_get_b c L m I]
private theorem bmtrTable_repa (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl)
    (ins : Array BusMultTwiddleStream) (T : ℕ) : (bmtrTable c L m I ins T)[bmtrRepA m]? = some (busMultTwiddleRunRep c ins T 0) := by
  simp [bmtrTable,bmtrNode,bmtr_get_repa c L m I]
private theorem bmtrTable_repb (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl)
    (ins : Array BusMultTwiddleStream) (T : ℕ) : (bmtrTable c L m I ins T)[bmtrRepB m]? = some (busMultTwiddleRunRep c ins T 1) := by
  simp [bmtrTable,bmtrNode,bmtr_get_repb c L m I]
private theorem bmtrTable_splita (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl)
    (ins : Array BusMultTwiddleStream) (T : ℕ) : (bmtrTable c L m I ins T)[bmtrSplitA m]? = some (busMultTwiddleRunSplitA c ins T) := by
  simp [bmtrTable,bmtrNode,bmtr_get_splita c L m I]
private theorem bmtrTable_splitb (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl)
    (ins : Array BusMultTwiddleStream) (T : ℕ) : (bmtrTable c L m I ins T)[bmtrSplitB m]? = some (busMultTwiddleRunSplitB c ins T) := by
  simp [bmtrTable,bmtrNode,bmtr_get_splitb c L m I]
private theorem bmtrTable_join (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl)
    (ins : Array BusMultTwiddleStream) (T : ℕ) : (bmtrTable c L m I ins T)[bmtrJoin c m]? = some (busMultTwiddleRunJoin c L I ins T) := by
  simp [bmtrTable,bmtrNode,bmtr_get_join c L m I]
private theorem bmtrTable_out (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl)
    (ins : Array BusMultTwiddleStream) (T : ℕ) : (bmtrTable c L m I ins T)[bmtrOut c m]? = some (#[((busMultTwiddleRunJoin c L I ins T)[0]?).getD (busMultTwiddleRunNone T)]) := by
  simp [bmtrTable,bmtrNode,bmtr_get_out c L m I]
private theorem bmtrTable_misci (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (I : BusMultImpl)
    (ins : Array BusMultTwiddleStream) (T : ℕ) : (bmtrTable c L true I ins T)[2]? = some #[busMultTwiddleRunInput ins T 2] := by
  simp [bmtrTable,bmtrNode,bmtr_get_misci c L I]
private theorem bmtrTable_dmisc (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (I : BusMultImpl)
    (ins : Array BusMultTwiddleStream) (T : ℕ) : (bmtrTable c L true I ins T)[bmtrDmisc c true]? =
      some (busMultTwiddleRunMisc L ins T) := by
  simp [bmtrTable,bmtrNode,bmtr_get_dmisc c L I]
private theorem bmtrTable_misco (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (I : BusMultImpl)
    (ins : Array BusMultTwiddleStream) (T : ℕ) : (bmtrTable c L true I ins T)[bmtrMisco c true]? =
      some #[(busMultTwiddleRunMisc L ins T)[0]?.getD (busMultTwiddleRunNone T)] := by
  simp [bmtrTable,bmtrNode,bmtr_get_misco c L I]
private theorem bmtrTable_lane (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool)
    (I : BusMultImpl) (ins : Array BusMultTwiddleStream) (T i : ℕ) (hi : i < c.n) :
    (bmtrTable c L m I ins T)[bmtrLane m i]? = some (busMultTwiddleRunLane c L I ins T i) := by
  simp [bmtrTable,bmtrNode,bmtr_get_lane c L m I i hi]

private theorem bmtrInputs_a (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool)
    (I : BusMultImpl) (T : ℕ) (st : RunState) :
    runInputs (busMultTwiddleDrawing c L m I) T st 0 = some [] := by
  simp [runInputs,bmtr_prim_a,Prim.arity]
private theorem bmtrInputs_b (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool)
    (I : BusMultImpl) (T : ℕ) (st : RunState) :
    runInputs (busMultTwiddleDrawing c L m I) T st 1 = some [] := by
  simp [runInputs,bmtr_prim_b,Prim.arity]
private theorem bmtrInputs_misci (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (I : BusMultImpl)
    (T : ℕ) (st : RunState) : runInputs (busMultTwiddleDrawing c L true I) T st 2 = some [] := by
  simp [runInputs,bmtr_prim_misci,Prim.arity]
private theorem bmtrInputs_repa (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool)
    (I : BusMultImpl) (T : ℕ) (st : RunState) :
    runInputs (busMultTwiddleDrawing c L m I) T st (bmtrRepA m) = (do
      let x ← st[0]!
      pure [x[0]?.getD (busMultTwiddleRunNone T)]) := by
  simp [runInputs,bmtr_prim_repa,BusMultTwiddleCfg.repA,Prim.arity,bmtr_drivers_repa,busMultTwiddleRunNone]
  cases st[0]! <;> rfl
private theorem bmtrInputs_repb (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool)
    (I : BusMultImpl) (T : ℕ) (st : RunState) :
    runInputs (busMultTwiddleDrawing c L m I) T st (bmtrRepB m) = (do
      let x ← st[1]!
      pure [x[0]?.getD (busMultTwiddleRunNone T)]) := by
  simp [runInputs,bmtr_prim_repb,busMultRep,Prim.arity,bmtr_drivers_repb,busMultTwiddleRunNone]
  cases st[1]! <;> rfl
private theorem bmtrInputs_splita (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool)
    (I : BusMultImpl) (T : ℕ) (st : RunState) :
    runInputs (busMultTwiddleDrawing c L m I) T st (bmtrSplitA m) = (do
      let x ← st[bmtrRepA m]!
      pure [x[0]?.getD (busMultTwiddleRunNone T)]) := by
  simp [runInputs,bmtr_prim_splita,busMultSplit,debusPrim,Prim.arity,bmtr_drivers_splita,busMultTwiddleRunNone]
  cases st[bmtrRepA m]! <;> rfl
private theorem bmtrInputs_splitb (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool)
    (I : BusMultImpl) (T : ℕ) (st : RunState) :
    runInputs (busMultTwiddleDrawing c L m I) T st (bmtrSplitB m) = (do
      let x ← st[bmtrRepB m]!
      pure [x[0]?.getD (busMultTwiddleRunNone T)]) := by
  simp [runInputs,bmtr_prim_splitb,busMultSplit,debusPrim,Prim.arity,bmtr_drivers_splitb,busMultTwiddleRunNone]
  cases st[bmtrRepB m]! <;> rfl
private theorem bmtrInputs_out (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool)
    (I : BusMultImpl) (T : ℕ) (st : RunState) :
    runInputs (busMultTwiddleDrawing c L m I) T st (bmtrOut c m) = (do
      let x ← st[bmtrJoin c m]!
      pure [x[0]?.getD (busMultTwiddleRunNone T)]) := by
  simp [runInputs,bmtr_prim_out,Prim.arity,bmtr_drivers_out,busMultTwiddleRunNone]
  cases st[bmtrJoin c m]! <;> rfl
private theorem bmtrInputs_lane (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool)
    (I : BusMultImpl) (T i : ℕ) (hi : i < c.n) (st : RunState) :
    runInputs (busMultTwiddleDrawing c L m I) T st (bmtrLane m i) = (do
      let a ← st[bmtrSplitA m]!
      let b ← st[bmtrSplitB m]!
      pure [a[c.aPort i-1]?.getD (busMultTwiddleRunNone T),b[i]?.getD (busMultTwiddleRunNone T)]) := by
  simp [runInputs,bmtr_prim_lane c L m I i hi,BusMultComplexLane.primitive,Prim.arity,
    bmtr_drivers_lane c L m I i hi,busMultTwiddleRunNone]
  cases ha : st[bmtrSplitA m]! <;> cases hb : st[bmtrSplitB m]! <;>
    simp [List.range_succ,ha,hb]
private theorem bmtrInputs_dmisc (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (I : BusMultImpl)
    (T : ℕ) (st : RunState) : runInputs (busMultTwiddleDrawing c L true I) T st (bmtrDmisc c true) = (do
      let x ← st[2]!
      pure [x[0]?.getD (busMultTwiddleRunNone T)]) := by
  simp [runInputs,bmtr_prim_dmisc,Prim.arity,bmtr_drivers_dmisc,busMultTwiddleRunNone]
  cases st[2]! <;> rfl
private theorem bmtrMapM_congr {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ a ∈ xs, f a = g a) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.mapM_cons,List.mapM_cons,h a (by simp),
      ih (fun x hx => h x (by simp [hx]))]
private theorem bmtrInputs_join (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (m : Bool)
    (I : BusMultImpl) (T : ℕ) (st : RunState) :
    runInputs (busMultTwiddleDrawing c L m I) T st (bmtrJoin c m) =
      (List.range c.n).mapM fun i =>
        st[bmtrLane m i]!.map fun x => x[0]?.getD (busMultTwiddleRunNone T) := by
  unfold runInputs
  rw [bmtr_prim_join]
  simp only [bussifyPrim,Prim.arity]
  apply bmtrMapM_congr
  intro i hi
  rw [bmtr_drivers_join c L m I i (List.mem_range.mp hi)]
  simp [busMultTwiddleRunNone]
private theorem bmtrInputs_misco (c : BusMultTwiddleCfg) (L : BusMultComplexLatency) (I : BusMultImpl)
    (T : ℕ) (st : RunState) : runInputs (busMultTwiddleDrawing c L true I) T st (bmtrMisco c true) = (do
      let x ← st[bmtrDmisc c true]!
      pure [x[0]?.getD (busMultTwiddleRunNone T)]) := by
  simp [runInputs,bmtr_prim_misco,Prim.arity,bmtr_drivers_misco,busMultTwiddleRunNone]
  cases st[bmtrDmisc c true]! <;> rfl

private theorem bmtrEquations (c : BusMultTwiddleCfg) (L : BusMultComplexLatency)
    (m : Bool) (I : BusMultImpl) (ins : Array BusMultTwiddleStream) (T : ℕ) :
    RunEquations (busMultTwiddleDrawing c L m I) ins T (bmtrTable c L m I ins T) := by
  intro i hi
  have hi' : i < (busMultTwiddleDrawing c L m I).blocks.length := by simpa using hi
  rcases bmtr_cases c L m I i hi' with h | h | ⟨hm,h⟩ | h | h | h | h | ⟨q,hq,h⟩ |
    ⟨hm,h⟩ | h | h | ⟨hm,h⟩
  · subst i
    refine ⟨[],bmtrInputs_a c L m I T _,?_⟩
    rw [bmtr_prim_a]
    have hv := (Array.getElem?_eq_some_iff.mp (bmtrTable_a c L m I ins T)).choose_spec
    simpa [runBlockStreams,busMultTwiddleRunInput] using hv
  · subst i
    refine ⟨[],bmtrInputs_b c L m I T _,?_⟩
    rw [bmtr_prim_b]
    have hv := (Array.getElem?_eq_some_iff.mp (bmtrTable_b c L m I ins T)).choose_spec
    simpa [runBlockStreams,busMultTwiddleRunInput] using hv
  · subst m; subst i
    refine ⟨[],bmtrInputs_misci c L I T _,?_⟩
    rw [bmtr_prim_misci]
    have hv := (Array.getElem?_eq_some_iff.mp (bmtrTable_misci c L I ins T)).choose_spec
    simpa [runBlockStreams,busMultTwiddleRunInput] using hv
  · subst i
    refine ⟨[busMultTwiddleRunInput ins T 0],?_,?_⟩
    · rw [bmtrInputs_repa]
      have hv := (Array.getElem?_eq_some_iff.mp (bmtrTable_a c L m I ins T)).choose_spec
      simp [hv]
    · rw [bmtr_prim_repa]
      exact (Array.getElem?_eq_some_iff.mp (bmtrTable_repa c L m I ins T)).choose_spec
  · subst i
    refine ⟨[busMultTwiddleRunInput ins T 1],?_,?_⟩
    · rw [bmtrInputs_repb]
      have hv := (Array.getElem?_eq_some_iff.mp (bmtrTable_b c L m I ins T)).choose_spec
      rw [getElem!_pos _ 1 (by simp [bmtrExtra]; omega)]
      simp [hv]
    · rw [bmtr_prim_repb]
      exact (Array.getElem?_eq_some_iff.mp (bmtrTable_repb c L m I ins T)).choose_spec
  · subst i
    refine ⟨[(busMultTwiddleRunRep c ins T 0)[0]?.getD (busMultTwiddleRunNone T)],?_,?_⟩
    · rw [bmtrInputs_splita]
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bmtrTable_repa]
    · rw [bmtr_prim_splita]
      exact (Array.getElem?_eq_some_iff.mp (bmtrTable_splita c L m I ins T)).choose_spec
  · subst i
    refine ⟨[(busMultTwiddleRunRep c ins T 1)[0]?.getD (busMultTwiddleRunNone T)],?_,?_⟩
    · rw [bmtrInputs_splitb]
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bmtrTable_repb]
    · rw [bmtr_prim_splitb]
      exact (Array.getElem?_eq_some_iff.mp (bmtrTable_splitb c L m I ins T)).choose_spec
  · subst i
    refine ⟨[(busMultTwiddleRunSplitA c ins T)[c.aPort q-1]?.getD (busMultTwiddleRunNone T),
      (busMultTwiddleRunSplitB c ins T)[q]?.getD (busMultTwiddleRunNone T)],?_,?_⟩
    · rw [bmtrInputs_lane c L m I T q hq]
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bmtrTable_splita,bmtrTable_splitb]
    · rw [bmtr_prim_lane c L m I q hq]
      have hv := (Array.getElem?_eq_some_iff.mp (bmtrTable_lane c L m I ins T q hq)).choose_spec
      simpa [busMultTwiddleRunLane] using hv
  · subst m; subst i
    refine ⟨[busMultTwiddleRunInput ins T 2],?_,?_⟩
    · rw [bmtrInputs_dmisc]
      have hv := (Array.getElem?_eq_some_iff.mp (bmtrTable_misci c L I ins T)).choose_spec
      rw [getElem!_pos _ 2 (by simp [bmtrExtra]; omega)]
      simp [hv]
    · rw [bmtr_prim_dmisc]
      exact (Array.getElem?_eq_some_iff.mp (bmtrTable_dmisc c L I ins T)).choose_spec
  · subst i
    refine ⟨(List.range c.n).map (fun q => (busMultTwiddleRunLane c L I ins T q)[0]?.getD
      (busMultTwiddleRunNone T)),?_,?_⟩
    · rw [bmtrInputs_join]
      apply bc_mapM_some
      intro q hq
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
        bmtrTable_lane c L m I ins T q (List.mem_range.mp hq)]
    · rw [bmtr_prim_join]
      exact (Array.getElem?_eq_some_iff.mp (bmtrTable_join c L m I ins T)).choose_spec
  · subst i
    refine ⟨[(busMultTwiddleRunJoin c L I ins T)[0]?.getD (busMultTwiddleRunNone T)],?_,?_⟩
    · rw [bmtrInputs_out]
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bmtrTable_join]
    · rw [bmtr_prim_out]
      exact (Array.getElem?_eq_some_iff.mp (bmtrTable_out c L m I ins T)).choose_spec
  · subst m; subst i
    refine ⟨[(busMultTwiddleRunMisc L ins T)[0]?.getD (busMultTwiddleRunNone T)],?_,?_⟩
    · rw [bmtrInputs_misco]
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bmtrTable_dmisc]
    · rw [bmtr_prim_misco]
      exact (Array.getElem?_eq_some_iff.mp (bmtrTable_misco c L I ins T)).choose_spec

private theorem bmtrSchedule (c : BusMultTwiddleCfg) (L : BusMultComplexLatency)
    (m : Bool) (I : BusMultImpl) (ins : Array BusMultTwiddleStream) (T : ℕ) :
    runSchedule (busMultTwiddleDrawing c L m I) ins T = (bmtrTable c L m I ins T).map some := by
  let table := bmtrTable c L m I ins T
  let states : ℕ → RunState := fun i => if i = 0 then
    Array.replicate (busMultTwiddleDrawing c L m I).blocks.length none else table.map some
  have hs := runSchedule_of_scans (busMultTwiddleDrawing c L m I) ins T 1 states
    (by omega) (by simp [states])
    (by
      intro i hi
      have hz : i = 0 := by omega
      subst i
      simpa [states,table] using runScan_of_topological (busMultTwiddleDrawing c L m I) ins T table
        (by simp [table]) (bmtr_topological c L m I) (bmtrEquations c L m I ins T)
        (by rw [bmtr_length]; cases m <;> simp [bmtrExtra]))
    (by simp [states,table])
    (by
      intro i hi
      change ((table.map some)[i]!).isSome = true
      rw [getElem!_pos _ i (by simpa [table] using hi)]
      simp)
  simpa [states,table] using hs

private theorem bmtrFoldZeros (n z : ℕ) : (List.replicate n (0:ℕ)).foldl max z = z := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ] using ih

private theorem bmtrCollect (c : BusMultTwiddleCfg) (L : BusMultComplexLatency)
    (m : Bool) (I : BusMultImpl) (T : ℕ) (st : RunState) :
    runCollect (busMultTwiddleDrawing c L m I) T st =
      (if m then #[((st[bmtrOut c m]!).bind (·[0]?)).getD (busMultTwiddleRunNone T),
        ((st[bmtrMisco c m]!).bind (·[0]?)).getD (busMultTwiddleRunNone T)]
       else #[((st[bmtrOut c m]!).bind (·[0]?)).getD (busMultTwiddleRunNone T)]) := by
  cases m <;> simp [runCollect,busMultTwiddleDrawing,bmtrOut,bmtrMisco,bmtrExtra,busMultTwiddleRunNone,
    busMultRep,BusMultTwiddleCfg.repA,busMultSplit,debusPrim,bussifyPrim,BusMultComplexLane.primitive,
    List.map_map,Function.comp_def,List.findIdx?_cons,bmtrFoldZeros,Nat.add_comm,List.range_succ]
  all_goals
    have h1 : 1+(1+(1+(1+(1+(1+(c.n+1)))))) = c.n+7 := by omega
    have h2 : 1+(1+(1+(1+(1+(1+(1+(c.n+2))))))) = c.n+9 := by omega
    have h3 : 1+(1+(1+(1+(1+(1+(1+(c.n+3))))))) = c.n+10 := by omega
    simp [h1,h2,h3]

/-- The actual enclosing scheduler runs the explicit nested children for arbitrary
optional input streams and per-cycle type changes. -/
theorem busMultTwiddleDrawing_run (c : BusMultTwiddleCfg) (L : BusMultComplexLatency)
    (m : Bool) (I : BusMultImpl) (ins : Array (Array (Option TV))) (T : ℕ) :
    (busMultTwiddleDrawing c L m I).run ins T = busMultTwiddleRunStreams c L m I ins T := by
  rw [run_eq_schedule,bmtrSchedule c L m I ins T,bmtrCollect]
  cases m <;> simp [busMultTwiddleRunStreams,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    bmtrTable_out,bmtrTable_misco]


end Casper.Blocks
