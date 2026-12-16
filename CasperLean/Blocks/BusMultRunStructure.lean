/- Indexed compiled structure of the exact source `bus_mult` drawing. -/
import CasperLean.Blocks.BusMultGenerator
import CasperLean.Core.AcyclicRunLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

def bmrExtra (m : Bool) : ℕ := if m then 1 else 0
def bmrRepA (m : Bool) : ℕ := 2+bmrExtra m
def bmrRepB (m : Bool) : ℕ := 3+bmrExtra m
def bmrSplitA (m : Bool) : ℕ := 4+bmrExtra m
def bmrSplitB (m : Bool) : ℕ := 5+bmrExtra m
def bmrLane (m : Bool) (i : ℕ) : ℕ := 6+bmrExtra m+i
def bmrDmisc (lanes : List BusMultLane) (m : Bool) : ℕ := 6+bmrExtra m+lanes.length
def bmrJoin (lanes : List BusMultLane) (m : Bool) : ℕ := 6+2*bmrExtra m+lanes.length
def bmrOut (lanes : List BusMultLane) (m : Bool) : ℕ := 7+2*bmrExtra m+lanes.length
def bmrMisco (lanes : List BusMultLane) (m : Bool) : ℕ := 8+2*bmrExtra m+lanes.length

@[simp] theorem bmr_length (lanes : List BusMultLane) (L : ℕ)
    (m : Bool) (I : BusMultImpl) :
    (busMultDrawing lanes L m I).blocks.length = 8+3*bmrExtra m+lanes.length := by
  cases m <;> simp [busMultDrawing,bmrExtra] <;> omega

theorem bmr_get_a (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    (busMultDrawing lanes L m I).blocks[0]? = some (.a,.inport 1) := by
  cases m <;> simp [busMultDrawing]
theorem bmr_get_b (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    (busMultDrawing lanes L m I).blocks[1]? = some (.b,.inport 2) := by
  cases m <;> simp [busMultDrawing]
theorem bmr_get_misci (lanes : List BusMultLane) (L : ℕ) (I : BusMultImpl) :
    (busMultDrawing lanes L true I).blocks[2]? = some (.misci,.inport 3) := by
  simp [busMultDrawing]
theorem bmr_get_repa (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    (busMultDrawing lanes L m I).blocks[bmrRepA m]? = some (.repa,busMultRep) := by
  cases m <;> simp [busMultDrawing,bmrRepA,bmrExtra]
theorem bmr_get_repb (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    (busMultDrawing lanes L m I).blocks[bmrRepB m]? = some (.repb,busMultRep) := by
  cases m <;> simp [busMultDrawing,bmrRepB,bmrExtra]
theorem bmr_get_splita (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    (busMultDrawing lanes L m I).blocks[bmrSplitA m]? = some
      (.aDebus,busMultSplit (busMultInputsA lanes)) := by
  cases m <;> simp [busMultDrawing,bmrSplitA,bmrExtra]
theorem bmr_get_splitb (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    (busMultDrawing lanes L m I).blocks[bmrSplitB m]? = some
      (.bDebus,busMultSplit (busMultInputsB lanes)) := by
  cases m <;> simp [busMultDrawing,bmrSplitB,bmrExtra]
theorem bmr_get_lane (lanes : List BusMultLane) (L : ℕ)
    (m : Bool) (I : BusMultImpl) (i : ℕ) (hi : i < lanes.length) :
    (busMultDrawing lanes L m I).blocks[bmrLane m i]? = some
      (.mult (i+1),(lanes[i]'hi).primitive L I) := by
  cases m <;> simp [busMultDrawing,bmrLane,bmrExtra,Nat.add_comm]
  all_goals rw [List.getElem?_append_left (by simpa using hi)]
  all_goals simp [hi,busMultAt]
theorem bmr_get_dmisc (lanes : List BusMultLane) (L : ℕ) (I : BusMultImpl) :
    (busMultDrawing lanes L true I).blocks[bmrDmisc lanes true]? = some (.dmisc,.delay L true) := by
  simp [busMultDrawing,bmrDmisc,bmrExtra,Nat.add_comm]
theorem bmr_get_join (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    (busMultDrawing lanes L m I).blocks[bmrJoin lanes m]? = some (.bussify,bussifyPrim lanes.length) := by
  cases m <;> simp [busMultDrawing,bmrJoin,bmrExtra,Nat.add_comm]
theorem bmr_get_out (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    (busMultDrawing lanes L m I).blocks[bmrOut lanes m]? = some (.out,.outport 1) := by
  cases m <;> simp [busMultDrawing,bmrOut,bmrExtra,Nat.add_comm]
theorem bmr_get_misco (lanes : List BusMultLane) (L : ℕ) (I : BusMultImpl) :
    (busMultDrawing lanes L true I).blocks[bmrMisco lanes true]? = some (.misco,.outport 2) := by
  simp [busMultDrawing,bmrMisco,bmrExtra,Nat.add_comm]

theorem bmr_nodup (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    ((busMultDrawing lanes L m I).blocks.map Prod.fst).Nodup := by
  have hinj : Function.Injective (fun i : ℕ => BMu.mult (i+1)) := by
    intro i j h
    have h' := BMu.mult.inj h
    omega
  have hn : ((List.range lanes.length).map (fun i => BMu.mult (i+1))).Nodup :=
    List.Nodup.map hinj List.nodup_range
  cases m <;> simp [busMultDrawing,List.map_append,List.map_map,Function.comp_def,
    List.nodup_append,hn]

theorem bmr_find (lanes : List BusMultLane) (L : ℕ)
    (m : Bool) (I : BusMultImpl) (i : ℕ) (v : BMu × Prim)
    (hget : (busMultDrawing lanes L m I).blocks[i]? = some v) :
    (busMultDrawing lanes L m I).blocks.toArray.findIdx? (fun b => b.1 = v.1) = some i := by
  obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp hget
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simpa using hi, ?_, ?_⟩
  · simp [List.getElem_toArray,he]
  · intro j hj hjmatch
    have hj' : j < (busMultDrawing lanes L m I).blocks.length := by omega
    have hjEq : ((busMultDrawing lanes L m I).blocks[j]'hj').1 = v.1 := by
      simpa [List.getElem_toArray] using hjmatch
    have hids : (((busMultDrawing lanes L m I).blocks.map Prod.fst)[j]'(by simpa using hj')) =
        (((busMultDrawing lanes L m I).blocks.map Prod.fst)[i]'(by simpa using hi)) := by
      simpa [List.getElem_map,he] using hjEq
    have : j = i := (bmr_nodup lanes L m I).getElem_inj_iff.mp hids
    omega

theorem bmr_find_a (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    (busMultDrawing lanes L m I).blocks.toArray.findIdx? (fun v => v.1 = .a) = some (0) := by
  exact bmr_find lanes L m I _ _ (bmr_get_a lanes L m I)
theorem bmr_find_b (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    (busMultDrawing lanes L m I).blocks.toArray.findIdx? (fun v => v.1 = .b) = some (1) := by
  exact bmr_find lanes L m I _ _ (bmr_get_b lanes L m I)
theorem bmr_find_repa (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    (busMultDrawing lanes L m I).blocks.toArray.findIdx? (fun v => v.1 = .repa) = some (bmrRepA m) := by
  exact bmr_find lanes L m I _ _ (bmr_get_repa lanes L m I)
theorem bmr_find_repb (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    (busMultDrawing lanes L m I).blocks.toArray.findIdx? (fun v => v.1 = .repb) = some (bmrRepB m) := by
  exact bmr_find lanes L m I _ _ (bmr_get_repb lanes L m I)
theorem bmr_find_splita (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    (busMultDrawing lanes L m I).blocks.toArray.findIdx? (fun v => v.1 = .aDebus) = some (bmrSplitA m) := by
  exact bmr_find lanes L m I _ _ (bmr_get_splita lanes L m I)
theorem bmr_find_splitb (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    (busMultDrawing lanes L m I).blocks.toArray.findIdx? (fun v => v.1 = .bDebus) = some (bmrSplitB m) := by
  exact bmr_find lanes L m I _ _ (bmr_get_splitb lanes L m I)
theorem bmr_find_join (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    (busMultDrawing lanes L m I).blocks.toArray.findIdx? (fun v => v.1 = .bussify) = some (bmrJoin lanes m) := by
  exact bmr_find lanes L m I _ _ (bmr_get_join lanes L m I)
theorem bmr_find_misci (lanes : List BusMultLane) (L : ℕ) (I : BusMultImpl) :
    (busMultDrawing lanes L true I).blocks.toArray.findIdx? (fun v => v.1 = .misci) = some 2 := by
  exact bmr_find lanes L true I _ _ (bmr_get_misci lanes L I)
theorem bmr_find_dmisc (lanes : List BusMultLane) (L : ℕ) (I : BusMultImpl) :
    (busMultDrawing lanes L true I).blocks.toArray.findIdx? (fun v => v.1 = .dmisc) = some (bmrDmisc lanes true) := by
  exact bmr_find lanes L true I _ _ (bmr_get_dmisc lanes L I)
theorem bmr_find_lane (lanes : List BusMultLane) (L : ℕ) (m : Bool)
    (I : BusMultImpl) (i : ℕ) (hi : i < lanes.length) :
    (busMultDrawing lanes L m I).blocks.toArray.findIdx? (fun v => v.1 = .mult (i+1)) = some (bmrLane m i) := by
  exact bmr_find lanes L m I _ _ (bmr_get_lane lanes L m I i hi)

theorem bmr_prim_a (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    runPrim (busMultDrawing lanes L m I) (0) = .inport 1 := by
  cases m <;> simp [runPrim,busMultDrawing]
theorem bmr_prim_b (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    runPrim (busMultDrawing lanes L m I) (1) = .inport 2 := by
  simp [runPrim,bmr_get_b lanes L m I]
theorem bmr_prim_repa (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    runPrim (busMultDrawing lanes L m I) (bmrRepA m) = busMultRep := by
  simp [runPrim,bmr_get_repa lanes L m I]
theorem bmr_prim_repb (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    runPrim (busMultDrawing lanes L m I) (bmrRepB m) = busMultRep := by
  simp [runPrim,bmr_get_repb lanes L m I]
theorem bmr_prim_splita (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    runPrim (busMultDrawing lanes L m I) (bmrSplitA m) = busMultSplit (busMultInputsA lanes) := by
  simp [runPrim,bmr_get_splita lanes L m I]
theorem bmr_prim_splitb (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    runPrim (busMultDrawing lanes L m I) (bmrSplitB m) = busMultSplit (busMultInputsB lanes) := by
  simp [runPrim,bmr_get_splitb lanes L m I]
theorem bmr_prim_join (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    runPrim (busMultDrawing lanes L m I) (bmrJoin lanes m) = bussifyPrim lanes.length := by
  simp [runPrim,bmr_get_join lanes L m I]
theorem bmr_prim_out (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    runPrim (busMultDrawing lanes L m I) (bmrOut lanes m) = .outport 1 := by
  simp [runPrim,bmr_get_out lanes L m I]
theorem bmr_prim_misci (lanes : List BusMultLane) (L : ℕ) (I : BusMultImpl) :
    runPrim (busMultDrawing lanes L true I) 2 = .inport 3 := by
  simp [runPrim,bmr_get_misci lanes L I]
theorem bmr_prim_dmisc (lanes : List BusMultLane) (L : ℕ) (I : BusMultImpl) :
    runPrim (busMultDrawing lanes L true I) (bmrDmisc lanes true) = .delay L true := by
  simp [runPrim,bmr_get_dmisc lanes L I]
theorem bmr_prim_misco (lanes : List BusMultLane) (L : ℕ) (I : BusMultImpl) :
    runPrim (busMultDrawing lanes L true I) (bmrMisco lanes true) = .outport 2 := by
  simp [runPrim,bmr_get_misco lanes L I]
theorem bmr_prim_lane (lanes : List BusMultLane) (L : ℕ) (m : Bool)
    (I : BusMultImpl) (i : ℕ) (hi : i < lanes.length) :
    runPrim (busMultDrawing lanes L m I) (bmrLane m i) = (lanes[i]'hi).primitive L I := by
  simp [runPrim,bmr_get_lane lanes L m I i hi]

theorem bmr_drivers_a (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    ((runDrivers (busMultDrawing lanes L m I))[0]!) = #[] := by
  cases m <;> simp [runDrivers,busMultDrawing,Prim.arity]
theorem bmr_drivers_b (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    ((runDrivers (busMultDrawing lanes L m I))[1]!) = #[] := by
  cases m <;> simp [runDrivers,busMultDrawing,Prim.arity]
theorem bmr_drivers_misci (lanes : List BusMultLane) (L : ℕ) (I : BusMultImpl) :
    ((runDrivers (busMultDrawing lanes L true I))[2]!) = #[] := by
  simp [runDrivers,busMultDrawing,Prim.arity]

theorem bmr_drivers_repa (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    ((runDrivers (busMultDrawing lanes L m I))[bmrRepA m]!) = #[some (0,1)] := by
  have hf : (busMultDrawing lanes L m I).blocks.findIdx? (fun v => v.1 = .a) = some (0) := by
    simpa using bmr_find_a lanes L m I
  simp [runDrivers,bmr_get_repa lanes L m I,busMult_driver_repa lanes L m I,hf,
    busMultRep,Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
theorem bmr_drivers_repb (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    ((runDrivers (busMultDrawing lanes L m I))[bmrRepB m]!) = #[some (1,1)] := by
  have hf : (busMultDrawing lanes L m I).blocks.findIdx? (fun v => v.1 = .b) = some (1) := by
    simpa using bmr_find_b lanes L m I
  simp [runDrivers,bmr_get_repb lanes L m I,busMult_driver_repb lanes L m I,hf,
    busMultRep,Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
theorem bmr_drivers_splita (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    ((runDrivers (busMultDrawing lanes L m I))[bmrSplitA m]!) = #[some (bmrRepA m,1)] := by
  have hf : (busMultDrawing lanes L m I).blocks.findIdx? (fun v => v.1 = .repa) = some (bmrRepA m) := by
    simpa using bmr_find_repa lanes L m I
  simp [runDrivers,bmr_get_splita lanes L m I,busMult_driver_aDebus lanes L m I,hf,
    busMultSplit,debusPrim,Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
theorem bmr_drivers_splitb (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    ((runDrivers (busMultDrawing lanes L m I))[bmrSplitB m]!) = #[some (bmrRepB m,1)] := by
  have hf : (busMultDrawing lanes L m I).blocks.findIdx? (fun v => v.1 = .repb) = some (bmrRepB m) := by
    simpa using bmr_find_repb lanes L m I
  simp [runDrivers,bmr_get_splitb lanes L m I,busMult_driver_bDebus lanes L m I,hf,
    busMultSplit,debusPrim,Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
theorem bmr_drivers_out (lanes : List BusMultLane) (L : ℕ) (m : Bool) (I : BusMultImpl) :
    ((runDrivers (busMultDrawing lanes L m I))[bmrOut lanes m]!) = #[some (bmrJoin lanes m,1)] := by
  have hf : (busMultDrawing lanes L m I).blocks.findIdx? (fun v => v.1 = .bussify) = some (bmrJoin lanes m) := by
    simpa using bmr_find_join lanes L m I
  simp [runDrivers,bmr_get_out lanes L m I,busMult_driver_dout lanes L m I,hf,
    Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
theorem bmr_drivers_lane (lanes : List BusMultLane) (L : ℕ) (m : Bool)
    (I : BusMultImpl) (i : ℕ) (hi : i < lanes.length) :
    ((runDrivers (busMultDrawing lanes L m I))[bmrLane m i]!) =
      #[some (bmrSplitA m,i+1),some (bmrSplitB m,i+1)] := by
  have ha : (busMultDrawing lanes L m I).blocks.findIdx? (fun v => v.1 = .aDebus) = some (bmrSplitA m) := by
    simpa using bmr_find_splita lanes L m I
  have hb : (busMultDrawing lanes L m I).blocks.findIdx? (fun v => v.1 = .bDebus) = some (bmrSplitB m) := by
    simpa using bmr_find_splitb lanes L m I
  simp [runDrivers,bmr_get_lane lanes L m I i hi,busMult_driver_lane_a lanes L m I i hi,
    busMult_driver_lane_b lanes L m I i hi,ha,hb,BusMultLane.primitive,
    Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
theorem bmr_drivers_dmisc (lanes : List BusMultLane) (L : ℕ) (I : BusMultImpl) :
    ((runDrivers (busMultDrawing lanes L true I))[bmrDmisc lanes true]!) = #[some (2,1)] := by
  have hf : (busMultDrawing lanes L true I).blocks.findIdx? (fun v => v.1 = .misci) = some 2 := by
    simpa using bmr_find_misci lanes L I
  simp [runDrivers,bmr_get_dmisc lanes L I,busMult_driver_dmisc lanes L I,hf,
    Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
theorem bmr_drivers_join (lanes : List BusMultLane) (L : ℕ) (m : Bool)
    (I : BusMultImpl) (i : ℕ) (hi : i < lanes.length) :
    (((runDrivers (busMultDrawing lanes L m I))[bmrJoin lanes m]!)[i]?).getD none =
      some (bmrLane m i,1) := by
  have hf : (busMultDrawing lanes L m I).blocks.findIdx? (fun v => v.1 = .mult (i+1)) = some (bmrLane m i) := by
    simpa using bmr_find_lane lanes L m I i hi
  simp [runDrivers,bmr_get_join lanes L m I,busMult_driver_bussify lanes L m I i hi,hf,
    bussifyPrim,Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,hi]
theorem bmr_drivers_misco (lanes : List BusMultLane) (L : ℕ) (I : BusMultImpl) :
    ((runDrivers (busMultDrawing lanes L true I))[bmrMisco lanes true]!) = #[some (bmrDmisc lanes true,1)] := by
  have hf : (busMultDrawing lanes L true I).blocks.findIdx? (fun v => v.1 = .dmisc) = some (bmrDmisc lanes true) := by
    simpa using bmr_find_dmisc lanes L I
  simp [runDrivers,bmr_get_misco lanes L I,busMult_driver_misco lanes L I,hf,
    Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]

theorem bmr_cases (lanes : List BusMultLane) (L : ℕ) (m : Bool)
    (I : BusMultImpl) (i : ℕ) (hi : i < (busMultDrawing lanes L m I).blocks.length) :
    i = 0 ∨ i = 1 ∨ (m = true ∧ i = 2) ∨ i = bmrRepA m ∨ i = bmrRepB m ∨
      i = bmrSplitA m ∨ i = bmrSplitB m ∨ (∃ q, q < lanes.length ∧ i = bmrLane m q) ∨
      (m = true ∧ i = bmrDmisc lanes m) ∨ i = bmrJoin lanes m ∨
      i = bmrOut lanes m ∨ (m = true ∧ i = bmrMisco lanes m) := by
  rw [bmr_length] at hi
  cases m with
  | false =>
    simp only [bmrExtra,Bool.false_eq_true,ite_false,false_and,false_or,
      Nat.mul_zero,add_zero,or_false,bmrRepA,bmrRepB,bmrSplitA,bmrSplitB,
      bmrLane,bmrDmisc,bmrJoin,bmrOut,bmrMisco] at hi ⊢
    by_cases hq : i < 6+lanes.length
    · by_cases hs : 6 ≤ i
      · have hex : ∃ q, q < lanes.length ∧ i = 6+q := ⟨i-6,by omega,by omega⟩
        simp [hex]
      · omega
    · omega
  | true =>
    simp only [bmrExtra,ite_true,true_and,Nat.mul_one,bmrRepA,bmrRepB,bmrSplitA,bmrSplitB,
      bmrLane,bmrDmisc,bmrJoin,bmrOut,bmrMisco] at hi ⊢
    by_cases hq : i < 7+lanes.length
    · by_cases hs : 7 ≤ i
      · have hex : ∃ q, q < lanes.length ∧ i = 7+q := ⟨i-7,by omega,by omega⟩
        simp [hex]
      · omega
    · omega

theorem bmr_topological (lanes : List BusMultLane) (L : ℕ)
    (m : Bool) (I : BusMultImpl) : RunTopological (busMultDrawing lanes L m I) := by
  intro i hi j hj src port hd
  rcases bmr_cases lanes L m I i hi with h | h | ⟨hm,h⟩ | h | h | h | h | ⟨q,hq,h⟩ |
    ⟨hm,h⟩ | h | h | ⟨hm,h⟩
  · subst i; simp [bmr_prim_a,Prim.arity] at hj
  · subst i; simp [bmr_prim_b,Prim.arity] at hj
  · subst m; subst i; simp [bmr_prim_misci,Prim.arity] at hj
  · subst i
    rw [bmr_drivers_repa lanes L m I] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; cases m <;> simp [bmrRepA,bmrExtra]
    | succ j => simp at hd
  · subst i
    rw [bmr_drivers_repb lanes L m I] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; cases m <;> simp [bmrRepB,bmrExtra]
    | succ j => simp at hd
  · subst i
    rw [bmr_drivers_splita lanes L m I] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; cases m <;> simp [bmrRepA,bmrSplitA,bmrExtra]
    | succ j => simp at hd
  · subst i
    rw [bmr_drivers_splitb lanes L m I] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; cases m <;> simp [bmrRepB,bmrSplitB,bmrExtra]
    | succ j => simp at hd
  · subst i
    rw [bmr_drivers_lane lanes L m I q hq] at hd
    cases j with
    | zero =>
      simp at hd; obtain ⟨rfl,rfl⟩ := hd
      cases m <;> simp [bmrSplitA,bmrLane,bmrExtra] <;> omega
    | succ j =>
      cases j with
      | zero =>
        simp at hd; obtain ⟨rfl,rfl⟩ := hd
        cases m <;> simp [bmrSplitB,bmrLane,bmrExtra] <;> omega
      | succ j => simp at hd
  · subst m; subst i
    rw [bmr_drivers_dmisc lanes L I] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; simp [bmrDmisc,bmrExtra]; omega
    | succ j => simp at hd
  · subst i
    have hj' : j < lanes.length := by simpa [bmr_prim_join,bussifyPrim,Prim.arity] using hj
    rw [bmr_drivers_join lanes L m I j hj'] at hd
    obtain ⟨rfl,rfl⟩ := Option.some.inj hd
    cases m <;> simp [bmrLane,bmrJoin,bmrExtra] <;> omega
  · subst i
    rw [bmr_drivers_out lanes L m I] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; cases m <;> simp [bmrJoin,bmrOut,bmrExtra]
    | succ j => simp at hd
  · subst m; subst i
    rw [bmr_drivers_misco lanes L I] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; simp [bmrDmisc,bmrMisco,bmrExtra]
    | succ j => simp at hd

/-- The actual source graph has two physical inputs, or three when the
independently delayed miscellaneous channel is enabled. -/
theorem bmr_input_max (lanes : List BusMultLane) (L : ℕ) (m : Bool)
    (I : BusMultImpl) :
    ((busMultDrawing lanes L m I).blocks.filterMap
      (fun x => match x.2 with | .inport k => some k | _ => none)).foldl max 0 =
      if m then 3 else 2 := by
  cases m <;> simp [busMultDrawing,BusMultLane.primitive,busMultRep,busMultSplit,
    debusPrim,bussifyPrim,List.filterMap_map]


end Casper.Blocks
