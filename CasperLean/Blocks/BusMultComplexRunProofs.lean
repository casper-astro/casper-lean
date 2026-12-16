/- Actual enclosing runner for arbitrary matched complex bus_mult lanes. -/
import CasperLean.Blocks.BusMultComplexAnyEval
import CasperLean.Core.AcyclicRunLemmas
import CasperLean.Core.RunScheduleLemmas
import CasperLean.Core.RunRegisteredCombLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

private def bmcrExtra (m : Bool) : ℕ := if m then 1 else 0
private def bmcrRepA (m : Bool) : ℕ := 2+bmcrExtra m
private def bmcrRepB (m : Bool) : ℕ := 3+bmcrExtra m
private def bmcrSplitA (m : Bool) : ℕ := 4+bmcrExtra m
private def bmcrSplitB (m : Bool) : ℕ := 5+bmcrExtra m
private def bmcrLane (m : Bool) (i : ℕ) : ℕ := 6+bmcrExtra m+i
private def bmcrDmisc (lanes : List BusMultComplexLane) (m : Bool) : ℕ := 6+bmcrExtra m+lanes.length
private def bmcrJoin (lanes : List BusMultComplexLane) (m : Bool) : ℕ := 6+2*bmcrExtra m+lanes.length
private def bmcrOut (lanes : List BusMultComplexLane) (m : Bool) : ℕ := 7+2*bmcrExtra m+lanes.length
private def bmcrMisco (lanes : List BusMultComplexLane) (m : Bool) : ℕ := 8+2*bmcrExtra m+lanes.length

@[simp] private theorem bmcr_length (lanes : List BusMultComplexLane) (L : BusMultComplexLatency)
    (m : Bool) (I : BusMultImpl) :
    (busMultComplexDrawing lanes L m I).blocks.length = 8+3*bmcrExtra m+lanes.length := by
  cases m <;> simp [busMultComplexDrawing,bmcrExtra] <;> omega

private theorem bmcr_get_a (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultComplexDrawing lanes L m I).blocks[0]? = some (.a,.inport 1) := by
  cases m <;> simp [busMultComplexDrawing]
private theorem bmcr_get_b (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultComplexDrawing lanes L m I).blocks[1]? = some (.b,.inport 2) := by
  cases m <;> simp [busMultComplexDrawing]
private theorem bmcr_get_misci (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (I : BusMultImpl) :
    (busMultComplexDrawing lanes L true I).blocks[2]? = some (.misci,.inport 3) := by
  simp [busMultComplexDrawing]
private theorem bmcr_get_repa (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultComplexDrawing lanes L m I).blocks[bmcrRepA m]? = some (.repa,busMultRep) := by
  cases m <;> simp [busMultComplexDrawing,bmcrRepA,bmcrExtra]
private theorem bmcr_get_repb (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultComplexDrawing lanes L m I).blocks[bmcrRepB m]? = some (.repb,busMultRep) := by
  cases m <;> simp [busMultComplexDrawing,bmcrRepB,bmcrExtra]
private theorem bmcr_get_splita (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultComplexDrawing lanes L m I).blocks[bmcrSplitA m]? = some
      (.aDebus,busMultSplit (busMultComplexInputsA lanes)) := by
  cases m <;> simp [busMultComplexDrawing,bmcrSplitA,bmcrExtra]
private theorem bmcr_get_splitb (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultComplexDrawing lanes L m I).blocks[bmcrSplitB m]? = some
      (.bDebus,busMultSplit (busMultComplexInputsB lanes)) := by
  cases m <;> simp [busMultComplexDrawing,bmcrSplitB,bmcrExtra]
private theorem bmcr_get_lane (lanes : List BusMultComplexLane) (L : BusMultComplexLatency)
    (m : Bool) (I : BusMultImpl) (i : ℕ) (hi : i < lanes.length) :
    (busMultComplexDrawing lanes L m I).blocks[bmcrLane m i]? = some
      (.mult (i+1),(lanes[i]'hi).primitive L I) := by
  cases m <;> simp [busMultComplexDrawing,bmcrLane,bmcrExtra,Nat.add_comm]
  all_goals rw [List.getElem?_append_left (by simpa using hi)]
  all_goals simp [hi,busMultComplexAt]
private theorem bmcr_get_dmisc (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (I : BusMultImpl) :
    (busMultComplexDrawing lanes L true I).blocks[bmcrDmisc lanes true]? = some (.dmisc,.delay L.total true) := by
  simp [busMultComplexDrawing,bmcrDmisc,bmcrExtra,Nat.add_comm]
private theorem bmcr_get_join (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultComplexDrawing lanes L m I).blocks[bmcrJoin lanes m]? = some (.bussify,bussifyPrim lanes.length) := by
  cases m <;> simp [busMultComplexDrawing,bmcrJoin,bmcrExtra,Nat.add_comm]
private theorem bmcr_get_out (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultComplexDrawing lanes L m I).blocks[bmcrOut lanes m]? = some (.out,.outport 1) := by
  cases m <;> simp [busMultComplexDrawing,bmcrOut,bmcrExtra,Nat.add_comm]
private theorem bmcr_get_misco (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (I : BusMultImpl) :
    (busMultComplexDrawing lanes L true I).blocks[bmcrMisco lanes true]? = some (.misco,.outport 2) := by
  simp [busMultComplexDrawing,bmcrMisco,bmcrExtra,Nat.add_comm]

private theorem bmcr_nodup (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    ((busMultComplexDrawing lanes L m I).blocks.map Prod.fst).Nodup := by
  have hinj : Function.Injective (fun i : ℕ => BMu.mult (i+1)) := by
    intro i j h
    have h' := BMu.mult.inj h
    omega
  have hn : ((List.range lanes.length).map (fun i => BMu.mult (i+1))).Nodup :=
    List.Nodup.map hinj List.nodup_range
  cases m <;> simp [busMultComplexDrawing,List.map_append,List.map_map,Function.comp_def,
    List.nodup_append,hn]

private theorem bmcr_find (lanes : List BusMultComplexLane) (L : BusMultComplexLatency)
    (m : Bool) (I : BusMultImpl) (i : ℕ) (v : BMu × Prim)
    (hget : (busMultComplexDrawing lanes L m I).blocks[i]? = some v) :
    (busMultComplexDrawing lanes L m I).blocks.toArray.findIdx? (fun b => b.1 = v.1) = some i := by
  obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp hget
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simpa using hi, ?_, ?_⟩
  · simp [List.getElem_toArray,he]
  · intro j hj hjmatch
    have hj' : j < (busMultComplexDrawing lanes L m I).blocks.length := by omega
    have hjEq : ((busMultComplexDrawing lanes L m I).blocks[j]'hj').1 = v.1 := by
      simpa [List.getElem_toArray] using hjmatch
    have hids : (((busMultComplexDrawing lanes L m I).blocks.map Prod.fst)[j]'(by simpa using hj')) =
        (((busMultComplexDrawing lanes L m I).blocks.map Prod.fst)[i]'(by simpa using hi)) := by
      simpa [List.getElem_map,he] using hjEq
    have : j = i := (bmcr_nodup lanes L m I).getElem_inj_iff.mp hids
    omega

private theorem bmcr_find_a (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultComplexDrawing lanes L m I).blocks.toArray.findIdx? (fun v => v.1 = .a) = some (0) := by
  exact bmcr_find lanes L m I _ _ (bmcr_get_a lanes L m I)
private theorem bmcr_find_b (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultComplexDrawing lanes L m I).blocks.toArray.findIdx? (fun v => v.1 = .b) = some (1) := by
  exact bmcr_find lanes L m I _ _ (bmcr_get_b lanes L m I)
private theorem bmcr_find_repa (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultComplexDrawing lanes L m I).blocks.toArray.findIdx? (fun v => v.1 = .repa) = some (bmcrRepA m) := by
  exact bmcr_find lanes L m I _ _ (bmcr_get_repa lanes L m I)
private theorem bmcr_find_repb (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultComplexDrawing lanes L m I).blocks.toArray.findIdx? (fun v => v.1 = .repb) = some (bmcrRepB m) := by
  exact bmcr_find lanes L m I _ _ (bmcr_get_repb lanes L m I)
private theorem bmcr_find_splita (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultComplexDrawing lanes L m I).blocks.toArray.findIdx? (fun v => v.1 = .aDebus) = some (bmcrSplitA m) := by
  exact bmcr_find lanes L m I _ _ (bmcr_get_splita lanes L m I)
private theorem bmcr_find_splitb (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultComplexDrawing lanes L m I).blocks.toArray.findIdx? (fun v => v.1 = .bDebus) = some (bmcrSplitB m) := by
  exact bmcr_find lanes L m I _ _ (bmcr_get_splitb lanes L m I)
private theorem bmcr_find_join (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    (busMultComplexDrawing lanes L m I).blocks.toArray.findIdx? (fun v => v.1 = .bussify) = some (bmcrJoin lanes m) := by
  exact bmcr_find lanes L m I _ _ (bmcr_get_join lanes L m I)
private theorem bmcr_find_misci (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (I : BusMultImpl) :
    (busMultComplexDrawing lanes L true I).blocks.toArray.findIdx? (fun v => v.1 = .misci) = some 2 := by
  exact bmcr_find lanes L true I _ _ (bmcr_get_misci lanes L I)
private theorem bmcr_find_dmisc (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (I : BusMultImpl) :
    (busMultComplexDrawing lanes L true I).blocks.toArray.findIdx? (fun v => v.1 = .dmisc) = some (bmcrDmisc lanes true) := by
  exact bmcr_find lanes L true I _ _ (bmcr_get_dmisc lanes L I)
private theorem bmcr_find_lane (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool)
    (I : BusMultImpl) (i : ℕ) (hi : i < lanes.length) :
    (busMultComplexDrawing lanes L m I).blocks.toArray.findIdx? (fun v => v.1 = .mult (i+1)) = some (bmcrLane m i) := by
  exact bmcr_find lanes L m I _ _ (bmcr_get_lane lanes L m I i hi)

private theorem bmcr_prim_a (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    runPrim (busMultComplexDrawing lanes L m I) (0) = .inport 1 := by
  cases m <;> simp [runPrim,busMultComplexDrawing]
private theorem bmcr_prim_b (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    runPrim (busMultComplexDrawing lanes L m I) (1) = .inport 2 := by
  simp [runPrim,bmcr_get_b lanes L m I]
private theorem bmcr_prim_repa (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    runPrim (busMultComplexDrawing lanes L m I) (bmcrRepA m) = busMultRep := by
  simp [runPrim,bmcr_get_repa lanes L m I]
private theorem bmcr_prim_repb (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    runPrim (busMultComplexDrawing lanes L m I) (bmcrRepB m) = busMultRep := by
  simp [runPrim,bmcr_get_repb lanes L m I]
private theorem bmcr_prim_splita (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    runPrim (busMultComplexDrawing lanes L m I) (bmcrSplitA m) = busMultSplit (busMultComplexInputsA lanes) := by
  simp [runPrim,bmcr_get_splita lanes L m I]
private theorem bmcr_prim_splitb (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    runPrim (busMultComplexDrawing lanes L m I) (bmcrSplitB m) = busMultSplit (busMultComplexInputsB lanes) := by
  simp [runPrim,bmcr_get_splitb lanes L m I]
private theorem bmcr_prim_join (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    runPrim (busMultComplexDrawing lanes L m I) (bmcrJoin lanes m) = bussifyPrim lanes.length := by
  simp [runPrim,bmcr_get_join lanes L m I]
private theorem bmcr_prim_out (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    runPrim (busMultComplexDrawing lanes L m I) (bmcrOut lanes m) = .outport 1 := by
  simp [runPrim,bmcr_get_out lanes L m I]
private theorem bmcr_prim_misci (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (I : BusMultImpl) :
    runPrim (busMultComplexDrawing lanes L true I) 2 = .inport 3 := by
  simp [runPrim,bmcr_get_misci lanes L I]
private theorem bmcr_prim_dmisc (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (I : BusMultImpl) :
    runPrim (busMultComplexDrawing lanes L true I) (bmcrDmisc lanes true) = .delay L.total true := by
  simp [runPrim,bmcr_get_dmisc lanes L I]
private theorem bmcr_prim_misco (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (I : BusMultImpl) :
    runPrim (busMultComplexDrawing lanes L true I) (bmcrMisco lanes true) = .outport 2 := by
  simp [runPrim,bmcr_get_misco lanes L I]
private theorem bmcr_prim_lane (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool)
    (I : BusMultImpl) (i : ℕ) (hi : i < lanes.length) :
    runPrim (busMultComplexDrawing lanes L m I) (bmcrLane m i) = (lanes[i]'hi).primitive L I := by
  simp [runPrim,bmcr_get_lane lanes L m I i hi]

private theorem bmcr_drivers_a (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    ((runDrivers (busMultComplexDrawing lanes L m I))[0]!) = #[] := by
  cases m <;> simp [runDrivers,busMultComplexDrawing,Prim.arity]
private theorem bmcr_drivers_b (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    ((runDrivers (busMultComplexDrawing lanes L m I))[1]!) = #[] := by
  cases m <;> simp [runDrivers,busMultComplexDrawing,Prim.arity]
private theorem bmcr_drivers_misci (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (I : BusMultImpl) :
    ((runDrivers (busMultComplexDrawing lanes L true I))[2]!) = #[] := by
  simp [runDrivers,busMultComplexDrawing,Prim.arity]

private theorem bmcr_drivers_repa (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    ((runDrivers (busMultComplexDrawing lanes L m I))[bmcrRepA m]!) = #[some (0,1)] := by
  have hf : (busMultComplexDrawing lanes L m I).blocks.findIdx? (fun v => v.1 = .a) = some (0) := by
    simpa using bmcr_find_a lanes L m I
  simp [runDrivers,bmcr_get_repa lanes L m I,busMultComplex_driver_repa lanes L m I,hf,
    busMultRep,Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bmcr_drivers_repb (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    ((runDrivers (busMultComplexDrawing lanes L m I))[bmcrRepB m]!) = #[some (1,1)] := by
  have hf : (busMultComplexDrawing lanes L m I).blocks.findIdx? (fun v => v.1 = .b) = some (1) := by
    simpa using bmcr_find_b lanes L m I
  simp [runDrivers,bmcr_get_repb lanes L m I,busMultComplex_driver_repb lanes L m I,hf,
    busMultRep,Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bmcr_drivers_splita (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    ((runDrivers (busMultComplexDrawing lanes L m I))[bmcrSplitA m]!) = #[some (bmcrRepA m,1)] := by
  have hf : (busMultComplexDrawing lanes L m I).blocks.findIdx? (fun v => v.1 = .repa) = some (bmcrRepA m) := by
    simpa using bmcr_find_repa lanes L m I
  simp [runDrivers,bmcr_get_splita lanes L m I,busMultComplex_driver_aDebus lanes L m I,hf,
    busMultSplit,debusPrim,Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bmcr_drivers_splitb (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    ((runDrivers (busMultComplexDrawing lanes L m I))[bmcrSplitB m]!) = #[some (bmcrRepB m,1)] := by
  have hf : (busMultComplexDrawing lanes L m I).blocks.findIdx? (fun v => v.1 = .repb) = some (bmcrRepB m) := by
    simpa using bmcr_find_repb lanes L m I
  simp [runDrivers,bmcr_get_splitb lanes L m I,busMultComplex_driver_bDebus lanes L m I,hf,
    busMultSplit,debusPrim,Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bmcr_drivers_out (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl) :
    ((runDrivers (busMultComplexDrawing lanes L m I))[bmcrOut lanes m]!) = #[some (bmcrJoin lanes m,1)] := by
  have hf : (busMultComplexDrawing lanes L m I).blocks.findIdx? (fun v => v.1 = .bussify) = some (bmcrJoin lanes m) := by
    simpa using bmcr_find_join lanes L m I
  simp [runDrivers,bmcr_get_out lanes L m I,busMultComplex_driver_dout lanes L m I,hf,
    Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bmcr_drivers_lane (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool)
    (I : BusMultImpl) (i : ℕ) (hi : i < lanes.length) :
    ((runDrivers (busMultComplexDrawing lanes L m I))[bmcrLane m i]!) =
      #[some (bmcrSplitA m,i+1),some (bmcrSplitB m,i+1)] := by
  have ha : (busMultComplexDrawing lanes L m I).blocks.findIdx? (fun v => v.1 = .aDebus) = some (bmcrSplitA m) := by
    simpa using bmcr_find_splita lanes L m I
  have hb : (busMultComplexDrawing lanes L m I).blocks.findIdx? (fun v => v.1 = .bDebus) = some (bmcrSplitB m) := by
    simpa using bmcr_find_splitb lanes L m I
  simp [runDrivers,bmcr_get_lane lanes L m I i hi,busMultComplex_driver_lane_a lanes L m I i hi,
    busMultComplex_driver_lane_b lanes L m I i hi,ha,hb,BusMultComplexLane.primitive,
    Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bmcr_drivers_dmisc (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (I : BusMultImpl) :
    ((runDrivers (busMultComplexDrawing lanes L true I))[bmcrDmisc lanes true]!) = #[some (2,1)] := by
  have hf : (busMultComplexDrawing lanes L true I).blocks.findIdx? (fun v => v.1 = .misci) = some 2 := by
    simpa using bmcr_find_misci lanes L I
  simp [runDrivers,bmcr_get_dmisc lanes L I,busMultComplex_driver_dmisc lanes L I,hf,
    Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bmcr_drivers_join (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool)
    (I : BusMultImpl) (i : ℕ) (hi : i < lanes.length) :
    (((runDrivers (busMultComplexDrawing lanes L m I))[bmcrJoin lanes m]!)[i]?).getD none =
      some (bmcrLane m i,1) := by
  have hf : (busMultComplexDrawing lanes L m I).blocks.findIdx? (fun v => v.1 = .mult (i+1)) = some (bmcrLane m i) := by
    simpa using bmcr_find_lane lanes L m I i hi
  simp [runDrivers,bmcr_get_join lanes L m I,busMultComplex_driver_bussify lanes L m I i hi,hf,
    bussifyPrim,Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,hi]
private theorem bmcr_drivers_misco (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (I : BusMultImpl) :
    ((runDrivers (busMultComplexDrawing lanes L true I))[bmcrMisco lanes true]!) = #[some (bmcrDmisc lanes true,1)] := by
  have hf : (busMultComplexDrawing lanes L true I).blocks.findIdx? (fun v => v.1 = .dmisc) = some (bmcrDmisc lanes true) := by
    simpa using bmcr_find_dmisc lanes L I
  simp [runDrivers,bmcr_get_misco lanes L I,busMultComplex_driver_misco lanes L I,hf,
    Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]

private theorem bmcr_cases (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool)
    (I : BusMultImpl) (i : ℕ) (hi : i < (busMultComplexDrawing lanes L m I).blocks.length) :
    i = 0 ∨ i = 1 ∨ (m = true ∧ i = 2) ∨ i = bmcrRepA m ∨ i = bmcrRepB m ∨
      i = bmcrSplitA m ∨ i = bmcrSplitB m ∨ (∃ q, q < lanes.length ∧ i = bmcrLane m q) ∨
      (m = true ∧ i = bmcrDmisc lanes m) ∨ i = bmcrJoin lanes m ∨
      i = bmcrOut lanes m ∨ (m = true ∧ i = bmcrMisco lanes m) := by
  rw [bmcr_length] at hi
  cases m with
  | false =>
    simp only [bmcrExtra,Bool.false_eq_true,ite_false,false_and,false_or,
      Nat.mul_zero,add_zero,or_false,bmcrRepA,bmcrRepB,bmcrSplitA,bmcrSplitB,
      bmcrLane,bmcrDmisc,bmcrJoin,bmcrOut,bmcrMisco] at hi ⊢
    by_cases hq : i < 6+lanes.length
    · by_cases hs : 6 ≤ i
      · have hex : ∃ q, q < lanes.length ∧ i = 6+q := ⟨i-6,by omega,by omega⟩
        simp [hex]
      · omega
    · omega
  | true =>
    simp only [bmcrExtra,ite_true,true_and,Nat.mul_one,bmcrRepA,bmcrRepB,bmcrSplitA,bmcrSplitB,
      bmcrLane,bmcrDmisc,bmcrJoin,bmcrOut,bmcrMisco] at hi ⊢
    by_cases hq : i < 7+lanes.length
    · by_cases hs : 7 ≤ i
      · have hex : ∃ q, q < lanes.length ∧ i = 7+q := ⟨i-7,by omega,by omega⟩
        simp [hex]
      · omega
    · omega

private theorem bmcr_topological (lanes : List BusMultComplexLane) (L : BusMultComplexLatency)
    (m : Bool) (I : BusMultImpl) : RunTopological (busMultComplexDrawing lanes L m I) := by
  intro i hi j hj src port hd
  rcases bmcr_cases lanes L m I i hi with h | h | ⟨hm,h⟩ | h | h | h | h | ⟨q,hq,h⟩ |
    ⟨hm,h⟩ | h | h | ⟨hm,h⟩
  · subst i; simp [bmcr_prim_a,Prim.arity] at hj
  · subst i; simp [bmcr_prim_b,Prim.arity] at hj
  · subst m; subst i; simp [bmcr_prim_misci,Prim.arity] at hj
  · subst i
    rw [bmcr_drivers_repa lanes L m I] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; cases m <;> simp [bmcrRepA,bmcrExtra]
    | succ j => simp at hd
  · subst i
    rw [bmcr_drivers_repb lanes L m I] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; cases m <;> simp [bmcrRepB,bmcrExtra]
    | succ j => simp at hd
  · subst i
    rw [bmcr_drivers_splita lanes L m I] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; cases m <;> simp [bmcrRepA,bmcrSplitA,bmcrExtra]
    | succ j => simp at hd
  · subst i
    rw [bmcr_drivers_splitb lanes L m I] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; cases m <;> simp [bmcrRepB,bmcrSplitB,bmcrExtra]
    | succ j => simp at hd
  · subst i
    rw [bmcr_drivers_lane lanes L m I q hq] at hd
    cases j with
    | zero =>
      simp at hd; obtain ⟨rfl,rfl⟩ := hd
      cases m <;> simp [bmcrSplitA,bmcrLane,bmcrExtra] <;> omega
    | succ j =>
      cases j with
      | zero =>
        simp at hd; obtain ⟨rfl,rfl⟩ := hd
        cases m <;> simp [bmcrSplitB,bmcrLane,bmcrExtra] <;> omega
      | succ j => simp at hd
  · subst m; subst i
    rw [bmcr_drivers_dmisc lanes L I] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; simp [bmcrDmisc,bmcrExtra]; omega
    | succ j => simp at hd
  · subst i
    have hj' : j < lanes.length := by simpa [bmcr_prim_join,bussifyPrim,Prim.arity] using hj
    rw [bmcr_drivers_join lanes L m I j hj'] at hd
    obtain ⟨rfl,rfl⟩ := Option.some.inj hd
    cases m <;> simp [bmcrLane,bmcrJoin,bmcrExtra] <;> omega
  · subst i
    rw [bmcr_drivers_out lanes L m I] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; cases m <;> simp [bmcrJoin,bmcrOut,bmcrExtra]
    | succ j => simp at hd
  · subst m; subst i
    rw [bmcr_drivers_misco lanes L I] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; simp [bmcrDmisc,bmcrMisco,bmcrExtra]
    | succ j => simp at hd

abbrev BusMultComplexStream := Array (Option TV)
abbrev BusMultComplexOutputs := Array BusMultComplexStream
def busMultComplexRunNone (T : ℕ) : BusMultComplexStream := Array.replicate (T+1) none

def busMultComplexRunInput (ins : Array BusMultComplexStream) (T k : ℕ) : BusMultComplexStream :=
  (List.range (T+1)).toArray.map fun t => (ins[k]?.bind (·[t]?)).getD none

def busMultComplexRunRep (ins : Array BusMultComplexStream) (T k : ℕ) : BusMultComplexOutputs :=
  runBlockStreams ins T busMultRep [busMultComplexRunInput ins T k]

def busMultComplexRunSplitA (lanes : List BusMultComplexLane) (ins : Array BusMultComplexStream) (T : ℕ) : BusMultComplexOutputs :=
  runBlockStreams ins T (busMultSplit (busMultComplexInputsA lanes)) [(busMultComplexRunRep ins T 0)[0]?.getD (busMultComplexRunNone T)]
def busMultComplexRunSplitB (lanes : List BusMultComplexLane) (ins : Array BusMultComplexStream) (T : ℕ) : BusMultComplexOutputs :=
  runBlockStreams ins T (busMultSplit (busMultComplexInputsB lanes)) [(busMultComplexRunRep ins T 1)[0]?.getD (busMultComplexRunNone T)]

def busMultComplexRunLane (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (I : BusMultImpl)
    (ins : Array BusMultComplexStream) (T i : ℕ) : BusMultComplexOutputs :=
  runBlockStreams ins T ((busMultComplexAt lanes i).primitive L I)
    [(busMultComplexRunSplitA lanes ins T)[i]?.getD (busMultComplexRunNone T),
     (busMultComplexRunSplitB lanes ins T)[i]?.getD (busMultComplexRunNone T)]

def busMultComplexRunJoin (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (I : BusMultImpl)
    (ins : Array BusMultComplexStream) (T : ℕ) : BusMultComplexOutputs :=
  runBlockStreams ins T (bussifyPrim lanes.length)
    ((List.range lanes.length).map fun i => (busMultComplexRunLane lanes L I ins T i)[0]?.getD (busMultComplexRunNone T))

def busMultComplexRunMisc (L : BusMultComplexLatency) (ins : Array BusMultComplexStream) (T : ℕ) : BusMultComplexOutputs :=
  runBlockStreams ins T (.delay L.total true) [busMultComplexRunInput ins T 2]

/-- Exact physical output streams of the actual nested children, including missing samples. -/
def busMultComplexRunStreams (lanes : List BusMultComplexLane) (L : BusMultComplexLatency)
    (m : Bool) (I : BusMultImpl) (ins : Array BusMultComplexStream) (T : ℕ) : Array BusMultComplexStream :=
  if m then #[(busMultComplexRunJoin lanes L I ins T)[0]?.getD (busMultComplexRunNone T),
    (busMultComplexRunMisc L ins T)[0]?.getD (busMultComplexRunNone T)]
  else #[(busMultComplexRunJoin lanes L I ins T)[0]?.getD (busMultComplexRunNone T)]

private def bmcrNode (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (I : BusMultImpl)
    (ins : Array BusMultComplexStream) (T : ℕ) : BMu → BusMultComplexOutputs
  | .a => #[busMultComplexRunInput ins T 0]
  | .b => #[busMultComplexRunInput ins T 1]
  | .misci => #[busMultComplexRunInput ins T 2]
  | .repa => busMultComplexRunRep ins T 0
  | .repb => busMultComplexRunRep ins T 1
  | .aDebus => busMultComplexRunSplitA lanes ins T
  | .bDebus => busMultComplexRunSplitB lanes ins T
  | .mult k => busMultComplexRunLane lanes L I ins T (k-1)
  | .dmisc => busMultComplexRunMisc L ins T
  | .bussify => busMultComplexRunJoin lanes L I ins T
  | .out => #[(busMultComplexRunJoin lanes L I ins T)[0]?.getD (busMultComplexRunNone T)]
  | .misco => #[(busMultComplexRunMisc L ins T)[0]?.getD (busMultComplexRunNone T)]

private def bmcrTable (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl)
    (ins : Array BusMultComplexStream) (T : ℕ) : Array BusMultComplexOutputs :=
  (busMultComplexDrawing lanes L m I).blocks.toArray.map fun v => bmcrNode lanes L I ins T v.1

@[simp] private theorem bmcrTable_size (lanes : List BusMultComplexLane) (L : BusMultComplexLatency)
    (m : Bool) (I : BusMultImpl) (ins : Array BusMultComplexStream) (T : ℕ) :
    (bmcrTable lanes L m I ins T).size = (busMultComplexDrawing lanes L m I).blocks.length := by
  simp [bmcrTable]

private theorem bmcrTable_a (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl)
    (ins : Array BusMultComplexStream) (T : ℕ) : (bmcrTable lanes L m I ins T)[0]? = some (#[busMultComplexRunInput ins T 0]) := by
  cases m <;> simp [bmcrTable,bmcrNode,busMultComplexDrawing]
private theorem bmcrTable_b (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl)
    (ins : Array BusMultComplexStream) (T : ℕ) : (bmcrTable lanes L m I ins T)[1]? = some (#[busMultComplexRunInput ins T 1]) := by
  simp [bmcrTable,bmcrNode,bmcr_get_b lanes L m I]
private theorem bmcrTable_repa (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl)
    (ins : Array BusMultComplexStream) (T : ℕ) : (bmcrTable lanes L m I ins T)[bmcrRepA m]? = some (busMultComplexRunRep ins T 0) := by
  simp [bmcrTable,bmcrNode,bmcr_get_repa lanes L m I]
private theorem bmcrTable_repb (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl)
    (ins : Array BusMultComplexStream) (T : ℕ) : (bmcrTable lanes L m I ins T)[bmcrRepB m]? = some (busMultComplexRunRep ins T 1) := by
  simp [bmcrTable,bmcrNode,bmcr_get_repb lanes L m I]
private theorem bmcrTable_splita (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl)
    (ins : Array BusMultComplexStream) (T : ℕ) : (bmcrTable lanes L m I ins T)[bmcrSplitA m]? = some (busMultComplexRunSplitA lanes ins T) := by
  simp [bmcrTable,bmcrNode,bmcr_get_splita lanes L m I]
private theorem bmcrTable_splitb (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl)
    (ins : Array BusMultComplexStream) (T : ℕ) : (bmcrTable lanes L m I ins T)[bmcrSplitB m]? = some (busMultComplexRunSplitB lanes ins T) := by
  simp [bmcrTable,bmcrNode,bmcr_get_splitb lanes L m I]
private theorem bmcrTable_join (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl)
    (ins : Array BusMultComplexStream) (T : ℕ) : (bmcrTable lanes L m I ins T)[bmcrJoin lanes m]? = some (busMultComplexRunJoin lanes L I ins T) := by
  simp [bmcrTable,bmcrNode,bmcr_get_join lanes L m I]
private theorem bmcrTable_out (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool) (I : BusMultImpl)
    (ins : Array BusMultComplexStream) (T : ℕ) : (bmcrTable lanes L m I ins T)[bmcrOut lanes m]? = some (#[((busMultComplexRunJoin lanes L I ins T)[0]?).getD (busMultComplexRunNone T)]) := by
  simp [bmcrTable,bmcrNode,bmcr_get_out lanes L m I]
private theorem bmcrTable_misci (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (I : BusMultImpl)
    (ins : Array BusMultComplexStream) (T : ℕ) : (bmcrTable lanes L true I ins T)[2]? = some #[busMultComplexRunInput ins T 2] := by
  simp [bmcrTable,bmcrNode,bmcr_get_misci lanes L I]
private theorem bmcrTable_dmisc (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (I : BusMultImpl)
    (ins : Array BusMultComplexStream) (T : ℕ) : (bmcrTable lanes L true I ins T)[bmcrDmisc lanes true]? =
      some (busMultComplexRunMisc L ins T) := by
  simp [bmcrTable,bmcrNode,bmcr_get_dmisc lanes L I]
private theorem bmcrTable_misco (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (I : BusMultImpl)
    (ins : Array BusMultComplexStream) (T : ℕ) : (bmcrTable lanes L true I ins T)[bmcrMisco lanes true]? =
      some #[(busMultComplexRunMisc L ins T)[0]?.getD (busMultComplexRunNone T)] := by
  simp [bmcrTable,bmcrNode,bmcr_get_misco lanes L I]
private theorem bmcrTable_lane (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool)
    (I : BusMultImpl) (ins : Array BusMultComplexStream) (T i : ℕ) (hi : i < lanes.length) :
    (bmcrTable lanes L m I ins T)[bmcrLane m i]? = some (busMultComplexRunLane lanes L I ins T i) := by
  simp [bmcrTable,bmcrNode,bmcr_get_lane lanes L m I i hi]

private theorem bmcrInputs_a (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool)
    (I : BusMultImpl) (T : ℕ) (st : RunState) :
    runInputs (busMultComplexDrawing lanes L m I) T st 0 = some [] := by
  simp [runInputs,bmcr_prim_a,Prim.arity]
private theorem bmcrInputs_b (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool)
    (I : BusMultImpl) (T : ℕ) (st : RunState) :
    runInputs (busMultComplexDrawing lanes L m I) T st 1 = some [] := by
  simp [runInputs,bmcr_prim_b,Prim.arity]
private theorem bmcrInputs_misci (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (I : BusMultImpl)
    (T : ℕ) (st : RunState) : runInputs (busMultComplexDrawing lanes L true I) T st 2 = some [] := by
  simp [runInputs,bmcr_prim_misci,Prim.arity]
private theorem bmcrInputs_repa (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool)
    (I : BusMultImpl) (T : ℕ) (st : RunState) :
    runInputs (busMultComplexDrawing lanes L m I) T st (bmcrRepA m) = (do
      let x ← st[0]!
      pure [x[0]?.getD (busMultComplexRunNone T)]) := by
  simp [runInputs,bmcr_prim_repa,busMultRep,Prim.arity,bmcr_drivers_repa,busMultComplexRunNone]
  cases st[0]! <;> rfl
private theorem bmcrInputs_repb (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool)
    (I : BusMultImpl) (T : ℕ) (st : RunState) :
    runInputs (busMultComplexDrawing lanes L m I) T st (bmcrRepB m) = (do
      let x ← st[1]!
      pure [x[0]?.getD (busMultComplexRunNone T)]) := by
  simp [runInputs,bmcr_prim_repb,busMultRep,Prim.arity,bmcr_drivers_repb,busMultComplexRunNone]
  cases st[1]! <;> rfl
private theorem bmcrInputs_splita (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool)
    (I : BusMultImpl) (T : ℕ) (st : RunState) :
    runInputs (busMultComplexDrawing lanes L m I) T st (bmcrSplitA m) = (do
      let x ← st[bmcrRepA m]!
      pure [x[0]?.getD (busMultComplexRunNone T)]) := by
  simp [runInputs,bmcr_prim_splita,busMultSplit,debusPrim,Prim.arity,bmcr_drivers_splita,busMultComplexRunNone]
  cases st[bmcrRepA m]! <;> rfl
private theorem bmcrInputs_splitb (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool)
    (I : BusMultImpl) (T : ℕ) (st : RunState) :
    runInputs (busMultComplexDrawing lanes L m I) T st (bmcrSplitB m) = (do
      let x ← st[bmcrRepB m]!
      pure [x[0]?.getD (busMultComplexRunNone T)]) := by
  simp [runInputs,bmcr_prim_splitb,busMultSplit,debusPrim,Prim.arity,bmcr_drivers_splitb,busMultComplexRunNone]
  cases st[bmcrRepB m]! <;> rfl
private theorem bmcrInputs_out (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool)
    (I : BusMultImpl) (T : ℕ) (st : RunState) :
    runInputs (busMultComplexDrawing lanes L m I) T st (bmcrOut lanes m) = (do
      let x ← st[bmcrJoin lanes m]!
      pure [x[0]?.getD (busMultComplexRunNone T)]) := by
  simp [runInputs,bmcr_prim_out,Prim.arity,bmcr_drivers_out,busMultComplexRunNone]
  cases st[bmcrJoin lanes m]! <;> rfl
private theorem bmcrInputs_lane (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool)
    (I : BusMultImpl) (T i : ℕ) (hi : i < lanes.length) (st : RunState) :
    runInputs (busMultComplexDrawing lanes L m I) T st (bmcrLane m i) = (do
      let a ← st[bmcrSplitA m]!
      let b ← st[bmcrSplitB m]!
      pure [a[i]?.getD (busMultComplexRunNone T),b[i]?.getD (busMultComplexRunNone T)]) := by
  simp [runInputs,bmcr_prim_lane lanes L m I i hi,BusMultComplexLane.primitive,Prim.arity,
    bmcr_drivers_lane lanes L m I i hi,busMultComplexRunNone]
  cases ha : st[bmcrSplitA m]! <;> cases hb : st[bmcrSplitB m]! <;>
    simp [List.range_succ,ha,hb]
private theorem bmcrInputs_dmisc (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (I : BusMultImpl)
    (T : ℕ) (st : RunState) : runInputs (busMultComplexDrawing lanes L true I) T st (bmcrDmisc lanes true) = (do
      let x ← st[2]!
      pure [x[0]?.getD (busMultComplexRunNone T)]) := by
  simp [runInputs,bmcr_prim_dmisc,Prim.arity,bmcr_drivers_dmisc,busMultComplexRunNone]
  cases st[2]! <;> rfl
private theorem bmcrMapM_congr {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ a ∈ xs, f a = g a) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.mapM_cons,List.mapM_cons,h a (by simp),
      ih (fun x hx => h x (by simp [hx]))]
private theorem bmcrInputs_join (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (m : Bool)
    (I : BusMultImpl) (T : ℕ) (st : RunState) :
    runInputs (busMultComplexDrawing lanes L m I) T st (bmcrJoin lanes m) =
      (List.range lanes.length).mapM fun i =>
        st[bmcrLane m i]!.map fun x => x[0]?.getD (busMultComplexRunNone T) := by
  unfold runInputs
  rw [bmcr_prim_join]
  simp only [bussifyPrim,Prim.arity]
  apply bmcrMapM_congr
  intro i hi
  rw [bmcr_drivers_join lanes L m I i (List.mem_range.mp hi)]
  simp [busMultComplexRunNone]
private theorem bmcrInputs_misco (lanes : List BusMultComplexLane) (L : BusMultComplexLatency) (I : BusMultImpl)
    (T : ℕ) (st : RunState) : runInputs (busMultComplexDrawing lanes L true I) T st (bmcrMisco lanes true) = (do
      let x ← st[bmcrDmisc lanes true]!
      pure [x[0]?.getD (busMultComplexRunNone T)]) := by
  simp [runInputs,bmcr_prim_misco,Prim.arity,bmcr_drivers_misco,busMultComplexRunNone]
  cases st[bmcrDmisc lanes true]! <;> rfl

private theorem bmcrEquations (lanes : List BusMultComplexLane) (L : BusMultComplexLatency)
    (m : Bool) (I : BusMultImpl) (ins : Array BusMultComplexStream) (T : ℕ) :
    RunEquations (busMultComplexDrawing lanes L m I) ins T (bmcrTable lanes L m I ins T) := by
  intro i hi
  have hi' : i < (busMultComplexDrawing lanes L m I).blocks.length := by simpa using hi
  rcases bmcr_cases lanes L m I i hi' with h | h | ⟨hm,h⟩ | h | h | h | h | ⟨q,hq,h⟩ |
    ⟨hm,h⟩ | h | h | ⟨hm,h⟩
  · subst i
    refine ⟨[],bmcrInputs_a lanes L m I T _,?_⟩
    rw [bmcr_prim_a]
    have hv := (Array.getElem?_eq_some_iff.mp (bmcrTable_a lanes L m I ins T)).choose_spec
    simpa [runBlockStreams,busMultComplexRunInput] using hv
  · subst i
    refine ⟨[],bmcrInputs_b lanes L m I T _,?_⟩
    rw [bmcr_prim_b]
    have hv := (Array.getElem?_eq_some_iff.mp (bmcrTable_b lanes L m I ins T)).choose_spec
    simpa [runBlockStreams,busMultComplexRunInput] using hv
  · subst m; subst i
    refine ⟨[],bmcrInputs_misci lanes L I T _,?_⟩
    rw [bmcr_prim_misci]
    have hv := (Array.getElem?_eq_some_iff.mp (bmcrTable_misci lanes L I ins T)).choose_spec
    simpa [runBlockStreams,busMultComplexRunInput] using hv
  · subst i
    refine ⟨[busMultComplexRunInput ins T 0],?_,?_⟩
    · rw [bmcrInputs_repa]
      have hv := (Array.getElem?_eq_some_iff.mp (bmcrTable_a lanes L m I ins T)).choose_spec
      simp [hv]
    · rw [bmcr_prim_repa]
      exact (Array.getElem?_eq_some_iff.mp (bmcrTable_repa lanes L m I ins T)).choose_spec
  · subst i
    refine ⟨[busMultComplexRunInput ins T 1],?_,?_⟩
    · rw [bmcrInputs_repb]
      have hv := (Array.getElem?_eq_some_iff.mp (bmcrTable_b lanes L m I ins T)).choose_spec
      rw [getElem!_pos _ 1 (by simp [bmcrExtra]; omega)]
      simp [hv]
    · rw [bmcr_prim_repb]
      exact (Array.getElem?_eq_some_iff.mp (bmcrTable_repb lanes L m I ins T)).choose_spec
  · subst i
    refine ⟨[(busMultComplexRunRep ins T 0)[0]?.getD (busMultComplexRunNone T)],?_,?_⟩
    · rw [bmcrInputs_splita]
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bmcrTable_repa]
    · rw [bmcr_prim_splita]
      exact (Array.getElem?_eq_some_iff.mp (bmcrTable_splita lanes L m I ins T)).choose_spec
  · subst i
    refine ⟨[(busMultComplexRunRep ins T 1)[0]?.getD (busMultComplexRunNone T)],?_,?_⟩
    · rw [bmcrInputs_splitb]
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bmcrTable_repb]
    · rw [bmcr_prim_splitb]
      exact (Array.getElem?_eq_some_iff.mp (bmcrTable_splitb lanes L m I ins T)).choose_spec
  · subst i
    refine ⟨[(busMultComplexRunSplitA lanes ins T)[q]?.getD (busMultComplexRunNone T),
      (busMultComplexRunSplitB lanes ins T)[q]?.getD (busMultComplexRunNone T)],?_,?_⟩
    · rw [bmcrInputs_lane lanes L m I T q hq]
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bmcrTable_splita,bmcrTable_splitb]
    · rw [bmcr_prim_lane lanes L m I q hq]
      have hv := (Array.getElem?_eq_some_iff.mp (bmcrTable_lane lanes L m I ins T q hq)).choose_spec
      simpa [busMultComplexRunLane,busMultComplexAt,List.getElem?_eq_getElem hq] using hv
  · subst m; subst i
    refine ⟨[busMultComplexRunInput ins T 2],?_,?_⟩
    · rw [bmcrInputs_dmisc]
      have hv := (Array.getElem?_eq_some_iff.mp (bmcrTable_misci lanes L I ins T)).choose_spec
      rw [getElem!_pos _ 2 (by simp [bmcrExtra]; omega)]
      simp [hv]
    · rw [bmcr_prim_dmisc]
      exact (Array.getElem?_eq_some_iff.mp (bmcrTable_dmisc lanes L I ins T)).choose_spec
  · subst i
    refine ⟨(List.range lanes.length).map (fun q => (busMultComplexRunLane lanes L I ins T q)[0]?.getD
      (busMultComplexRunNone T)),?_,?_⟩
    · rw [bmcrInputs_join]
      apply bc_mapM_some
      intro q hq
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
        bmcrTable_lane lanes L m I ins T q (List.mem_range.mp hq)]
    · rw [bmcr_prim_join]
      exact (Array.getElem?_eq_some_iff.mp (bmcrTable_join lanes L m I ins T)).choose_spec
  · subst i
    refine ⟨[(busMultComplexRunJoin lanes L I ins T)[0]?.getD (busMultComplexRunNone T)],?_,?_⟩
    · rw [bmcrInputs_out]
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bmcrTable_join]
    · rw [bmcr_prim_out]
      exact (Array.getElem?_eq_some_iff.mp (bmcrTable_out lanes L m I ins T)).choose_spec
  · subst m; subst i
    refine ⟨[(busMultComplexRunMisc L ins T)[0]?.getD (busMultComplexRunNone T)],?_,?_⟩
    · rw [bmcrInputs_misco]
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bmcrTable_dmisc]
    · rw [bmcr_prim_misco]
      exact (Array.getElem?_eq_some_iff.mp (bmcrTable_misco lanes L I ins T)).choose_spec

private theorem bmcrSchedule (lanes : List BusMultComplexLane) (L : BusMultComplexLatency)
    (m : Bool) (I : BusMultImpl) (ins : Array BusMultComplexStream) (T : ℕ) :
    runSchedule (busMultComplexDrawing lanes L m I) ins T = (bmcrTable lanes L m I ins T).map some := by
  let table := bmcrTable lanes L m I ins T
  let states : ℕ → RunState := fun i => if i = 0 then
    Array.replicate (busMultComplexDrawing lanes L m I).blocks.length none else table.map some
  have hs := runSchedule_of_scans (busMultComplexDrawing lanes L m I) ins T 1 states
    (by omega) (by simp [states])
    (by
      intro i hi
      have hz : i = 0 := by omega
      subst i
      simpa [states,table] using runScan_of_topological (busMultComplexDrawing lanes L m I) ins T table
        (by simp [table]) (bmcr_topological lanes L m I) (bmcrEquations lanes L m I ins T)
        (by rw [bmcr_length]; cases m <;> simp [bmcrExtra]))
    (by simp [states,table])
    (by
      intro i hi
      change ((table.map some)[i]!).isSome = true
      rw [getElem!_pos _ i (by simpa [table] using hi)]
      simp)
  simpa [states,table] using hs

private theorem bmcrFoldZeros (n z : ℕ) : (List.replicate n (0:ℕ)).foldl max z = z := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ] using ih

private theorem bmcrCollect (lanes : List BusMultComplexLane) (L : BusMultComplexLatency)
    (m : Bool) (I : BusMultImpl) (T : ℕ) (st : RunState) :
    runCollect (busMultComplexDrawing lanes L m I) T st =
      (if m then #[((st[bmcrOut lanes m]!).bind (·[0]?)).getD (busMultComplexRunNone T),
        ((st[bmcrMisco lanes m]!).bind (·[0]?)).getD (busMultComplexRunNone T)]
       else #[((st[bmcrOut lanes m]!).bind (·[0]?)).getD (busMultComplexRunNone T)]) := by
  have hn : (List.range lanes.length).findIdx? (fun _ => false) = none := by
    apply List.findIdx?_eq_none_iff.mpr
    simp
  cases m <;> simp [runCollect,busMultComplexDrawing,bmcrOut,bmcrMisco,bmcrExtra,busMultComplexRunNone,
    busMultRep,busMultSplit,debusPrim,bussifyPrim,BusMultComplexLane.primitive,
    List.map_map,Function.comp_def,List.findIdx?_cons,bmcrFoldZeros,hn,Nat.add_comm,List.range_succ]
  all_goals
    have h1 : 1+(1+(1+(1+(1+(1+(lanes.length+1)))))) = lanes.length+7 := by omega
    have h2 : 1+(1+(1+(1+(1+(1+(1+(lanes.length+2))))))) = lanes.length+9 := by omega
    have h3 : 1+(1+(1+(1+(1+(1+(1+(lanes.length+3))))))) = lanes.length+10 := by omega
    simp [h1,h2,h3]

/-- The actual enclosing scheduler runs the explicit nested children for arbitrary
optional input streams and per-cycle type changes. -/
theorem busMultComplexDrawing_run (lanes : List BusMultComplexLane) (L : BusMultComplexLatency)
    (m : Bool) (I : BusMultImpl) (ins : Array (Array (Option TV))) (T : ℕ) :
    (busMultComplexDrawing lanes L m I).run ins T = busMultComplexRunStreams lanes L m I ins T := by
  rw [run_eq_schedule,bmcrSchedule lanes L m I ins T,bmcrCollect]
  cases m <;> simp [busMultComplexRunStreams,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    bmcrTable_out,bmcrTable_misco]

/-- Full optional-stream library semantics of the actual generated complex bus_mult. -/
theorem busMultComplex_sem (lanes : List BusMultComplexLane) (L : BusMultComplexLatency)
    (m : Bool) (I : BusMultImpl) (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (fuel : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.sem fuel (busMult (busMultComplexParams lanes L m I)) ins T =
      busMultComplexRunStreams lanes L m I ins T := by
  rw [busMultComplex_generate lanes L m I hn hv]
  exact busMultComplexDrawing_run lanes L m I ins T

/-- The actual output interface materializes the two or three physical inputs. -/
def busMultComplexOutInputs (m : Bool) (inp : ℕ → ℕ → Option TV) (T : ℕ) :
    Array (Array (Option TV)) :=
  if m then #[(List.range (T+1)).toArray.map (inp 1), (List.range (T+1)).toArray.map (inp 2),
    (List.range (T+1)).toArray.map (inp 3)]
  else #[(List.range (T+1)).toArray.map (inp 1), (List.range (T+1)).toArray.map (inp 2)]

/-- Every physical output port is read from the enclosing drawing's actual run. -/
theorem busMultComplexDrawing_out (lanes : List BusMultComplexLane) (L : BusMultComplexLatency)
    (m : Bool) (I : BusMultImpl) (inp : ℕ → ℕ → Option TV) (fuel n t : ℕ) :
    (busMultComplexDrawing lanes L m I).out inp fuel n t =
      ((busMultComplexRunStreams lanes L m I (busMultComplexOutInputs m inp t) t)[n-1]?.bind
        (·[t]?)).getD none := by
  have h : (busMultComplexDrawing lanes L m I).out inp fuel n t =
      (((busMultComplexDrawing lanes L m I).run (busMultComplexOutInputs m inp t) t)[n-1]?.bind
        (·[t]?)).getD none := by
    cases m <;> simp [Netlist.out,busMultComplexDrawing,busMultRep,busMultSplit,debusPrim,
      bussifyPrim,BusMultComplexLane.primitive,busMultComplexOutInputs,show List.range 2 = [0,1] from rfl,
      show List.range 3 = [0,1,2] from rfl]
  rw [h,busMultComplexDrawing_run]

end Casper.Blocks
