/- Actual optimized runner bridge for generated bus_addsub. -/
import CasperLean.Blocks.BusAddsubComplexProofs
import CasperLean.Core.AcyclicRunLemmas
import CasperLean.Core.RunScheduleLemmas
import CasperLean.Core.RunRegisteredCombLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

private def barExtra (m : Bool) : ℕ := if m then 1 else 0
private def barSplitA (m : Bool) : ℕ := 2+barExtra m
private def barSplitB (m : Bool) : ℕ := 3+barExtra m
private def barLane (m : Bool) (i : ℕ) : ℕ := 4+barExtra m+i
private def barDmisc (lanes : List BusAddsubLane) (m : Bool) : ℕ := 4+barExtra m+lanes.length
private def barJoin (lanes : List BusAddsubLane) (m : Bool) : ℕ := 4+2*barExtra m+lanes.length
private def barOut (lanes : List BusAddsubLane) (m : Bool) : ℕ := 5+2*barExtra m+lanes.length
private def barMisco (lanes : List BusAddsubLane) (m : Bool) : ℕ := 6+2*barExtra m+lanes.length

@[simp] private theorem bar_length (lanes : List BusAddsubLane) (L : ℕ)
    (m : Bool) :
    (busAddsubDrawing lanes L m).blocks.length = 6+3*barExtra m+lanes.length := by
  cases m <;> simp [busAddsubDrawing,barExtra] <;> omega

private theorem bar_get_a (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) :
    (busAddsubDrawing lanes L m).blocks[0]? = some (.a,.inport 1) := by
  cases m <;> simp [busAddsubDrawing]
private theorem bar_get_b (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) :
    (busAddsubDrawing lanes L m).blocks[1]? = some (.b,.inport 2) := by
  cases m <;> simp [busAddsubDrawing]
private theorem bar_get_misci (lanes : List BusAddsubLane) (L : ℕ) :
    (busAddsubDrawing lanes L true).blocks[2]? = some (.misci,.inport 3) := by
  simp [busAddsubDrawing]
private theorem bar_get_splita (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) :
    (busAddsubDrawing lanes L m).blocks[barSplitA m]? = some
      (.aDebus,busAddsubSplit (busAddsubInputsA lanes)) := by
  cases m <;> simp [busAddsubDrawing,barSplitA,barExtra]
private theorem bar_get_splitb (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) :
    (busAddsubDrawing lanes L m).blocks[barSplitB m]? = some
      (.bDebus,busAddsubSplit (busAddsubInputsB lanes)) := by
  cases m <;> simp [busAddsubDrawing,barSplitB,barExtra]
private theorem bar_get_lane (lanes : List BusAddsubLane) (L : ℕ)
    (m : Bool) (i : ℕ) (hi : i < lanes.length) :
    (busAddsubDrawing lanes L m).blocks[barLane m i]? = some
      (.addsub (i+1),(lanes[i]'hi).primitive L) := by
  cases m <;> simp [busAddsubDrawing,barLane,barExtra,Nat.add_comm]
  all_goals rw [List.getElem?_append_left (by simpa using hi)]
  all_goals simp [hi,busAddsubAt]
private theorem bar_get_dmisc (lanes : List BusAddsubLane) (L : ℕ) :
    (busAddsubDrawing lanes L true).blocks[barDmisc lanes true]? = some (.dmisc,.delay L false) := by
  simp [busAddsubDrawing,barDmisc,barExtra,Nat.add_comm]
private theorem bar_get_join (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) :
    (busAddsubDrawing lanes L m).blocks[barJoin lanes m]? = some (.bussify,bussifyPrim lanes.length) := by
  cases m <;> simp [busAddsubDrawing,barJoin,barExtra,Nat.add_comm]
private theorem bar_get_out (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) :
    (busAddsubDrawing lanes L m).blocks[barOut lanes m]? = some (.dout,.outport 1) := by
  cases m <;> simp [busAddsubDrawing,barOut,barExtra,Nat.add_comm]
private theorem bar_get_misco (lanes : List BusAddsubLane) (L : ℕ) :
    (busAddsubDrawing lanes L true).blocks[barMisco lanes true]? = some (.misco,.outport 2) := by
  simp [busAddsubDrawing,barMisco,barExtra,Nat.add_comm]

private theorem bar_nodup (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) :
    ((busAddsubDrawing lanes L m).blocks.map Prod.fst).Nodup := by
  have hinj : Function.Injective (fun i : ℕ => BA.addsub (i+1)) := by
    intro i j h
    have h' := BA.addsub.inj h
    omega
  have hn : ((List.range lanes.length).map (fun i => BA.addsub (i+1))).Nodup :=
    List.Nodup.map hinj List.nodup_range
  cases m <;> simp [busAddsubDrawing,List.map_append,List.map_map,Function.comp_def,
    List.nodup_append,hn]

private theorem bar_find (lanes : List BusAddsubLane) (L : ℕ)
    (m : Bool) (i : ℕ) (v : BA × Prim)
    (hget : (busAddsubDrawing lanes L m).blocks[i]? = some v) :
    (busAddsubDrawing lanes L m).blocks.toArray.findIdx? (fun b => b.1 = v.1) = some i := by
  obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp hget
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simpa using hi, ?_, ?_⟩
  · simp [List.getElem_toArray,he]
  · intro j hj hjmatch
    have hj' : j < (busAddsubDrawing lanes L m).blocks.length := by omega
    have hjEq : ((busAddsubDrawing lanes L m).blocks[j]'hj').1 = v.1 := by
      simpa [List.getElem_toArray] using hjmatch
    have hids : (((busAddsubDrawing lanes L m).blocks.map Prod.fst)[j]'(by simpa using hj')) =
        (((busAddsubDrawing lanes L m).blocks.map Prod.fst)[i]'(by simpa using hi)) := by
      simpa [List.getElem_map,he] using hjEq
    have : j = i := (bar_nodup lanes L m).getElem_inj_iff.mp hids
    omega

private theorem bar_find_a (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) :
    (busAddsubDrawing lanes L m).blocks.toArray.findIdx? (fun v => v.1 = .a) = some (0) := by
  exact bar_find lanes L m  _ _ (bar_get_a lanes L m)
private theorem bar_find_b (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) :
    (busAddsubDrawing lanes L m).blocks.toArray.findIdx? (fun v => v.1 = .b) = some (1) := by
  exact bar_find lanes L m  _ _ (bar_get_b lanes L m)
private theorem bar_find_splita (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) :
    (busAddsubDrawing lanes L m).blocks.toArray.findIdx? (fun v => v.1 = .aDebus) = some (barSplitA m) := by
  exact bar_find lanes L m  _ _ (bar_get_splita lanes L m)
private theorem bar_find_splitb (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) :
    (busAddsubDrawing lanes L m).blocks.toArray.findIdx? (fun v => v.1 = .bDebus) = some (barSplitB m) := by
  exact bar_find lanes L m  _ _ (bar_get_splitb lanes L m)
private theorem bar_find_join (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) :
    (busAddsubDrawing lanes L m).blocks.toArray.findIdx? (fun v => v.1 = .bussify) = some (barJoin lanes m) := by
  exact bar_find lanes L m  _ _ (bar_get_join lanes L m)
private theorem bar_find_misci (lanes : List BusAddsubLane) (L : ℕ) :
    (busAddsubDrawing lanes L true).blocks.toArray.findIdx? (fun v => v.1 = .misci) = some 2 := by
  exact bar_find lanes L true  _ _ (bar_get_misci lanes L)
private theorem bar_find_dmisc (lanes : List BusAddsubLane) (L : ℕ) :
    (busAddsubDrawing lanes L true).blocks.toArray.findIdx? (fun v => v.1 = .dmisc) = some (barDmisc lanes true) := by
  exact bar_find lanes L true  _ _ (bar_get_dmisc lanes L)
private theorem bar_find_lane (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (i : ℕ) (hi : i < lanes.length) :
    (busAddsubDrawing lanes L m).blocks.toArray.findIdx? (fun v => v.1 = .addsub (i+1)) = some (barLane m i) := by
  exact bar_find lanes L m  _ _ (bar_get_lane lanes L m  i hi)

private theorem bar_prim_a (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) :
    runPrim (busAddsubDrawing lanes L m) (0) = .inport 1 := by
  cases m <;> simp [runPrim,busAddsubDrawing]
private theorem bar_prim_b (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) :
    runPrim (busAddsubDrawing lanes L m) (1) = .inport 2 := by
  simp [runPrim,bar_get_b lanes L m]
private theorem bar_prim_splita (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) :
    runPrim (busAddsubDrawing lanes L m) (barSplitA m) = busAddsubSplit (busAddsubInputsA lanes) := by
  simp [runPrim,bar_get_splita lanes L m]
private theorem bar_prim_splitb (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) :
    runPrim (busAddsubDrawing lanes L m) (barSplitB m) = busAddsubSplit (busAddsubInputsB lanes) := by
  simp [runPrim,bar_get_splitb lanes L m]
private theorem bar_prim_join (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) :
    runPrim (busAddsubDrawing lanes L m) (barJoin lanes m) = bussifyPrim lanes.length := by
  simp [runPrim,bar_get_join lanes L m]
private theorem bar_prim_out (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) :
    runPrim (busAddsubDrawing lanes L m) (barOut lanes m) = .outport 1 := by
  simp [runPrim,bar_get_out lanes L m]
private theorem bar_prim_misci (lanes : List BusAddsubLane) (L : ℕ) :
    runPrim (busAddsubDrawing lanes L true) 2 = .inport 3 := by
  simp [runPrim,bar_get_misci lanes L]
private theorem bar_prim_dmisc (lanes : List BusAddsubLane) (L : ℕ) :
    runPrim (busAddsubDrawing lanes L true) (barDmisc lanes true) = .delay L false := by
  simp [runPrim,bar_get_dmisc lanes L]
private theorem bar_prim_misco (lanes : List BusAddsubLane) (L : ℕ) :
    runPrim (busAddsubDrawing lanes L true) (barMisco lanes true) = .outport 2 := by
  simp [runPrim,bar_get_misco lanes L]
private theorem bar_prim_lane (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (i : ℕ) (hi : i < lanes.length) :
    runPrim (busAddsubDrawing lanes L m) (barLane m i) = (lanes[i]'hi).primitive L := by
  simp [runPrim,bar_get_lane lanes L m  i hi]

private theorem bar_drivers_a (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) :
    ((runDrivers (busAddsubDrawing lanes L m))[0]!) = #[] := by
  cases m <;> simp [runDrivers,busAddsubDrawing,Prim.arity]
private theorem bar_drivers_b (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) :
    ((runDrivers (busAddsubDrawing lanes L m))[1]!) = #[] := by
  cases m <;> simp [runDrivers,busAddsubDrawing,Prim.arity]
private theorem bar_drivers_misci (lanes : List BusAddsubLane) (L : ℕ) :
    ((runDrivers (busAddsubDrawing lanes L true))[2]!) = #[] := by
  simp [runDrivers,busAddsubDrawing,Prim.arity]

private theorem bar_drivers_splita (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) :
    ((runDrivers (busAddsubDrawing lanes L m))[barSplitA m]!) = #[some (0,1)] := by
  have hf : (busAddsubDrawing lanes L m).blocks.findIdx? (fun v => v.1 = .a) = some (0) := by
    simpa using bar_find_a lanes L m
  simp [runDrivers,bar_get_splita lanes L m ,busAddsub_driver_aDebus lanes L m ,hf,
    busAddsubSplit,debusPrim,Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bar_drivers_splitb (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) :
    ((runDrivers (busAddsubDrawing lanes L m))[barSplitB m]!) = #[some (1,1)] := by
  have hf : (busAddsubDrawing lanes L m).blocks.findIdx? (fun v => v.1 = .b) = some (1) := by
    simpa using bar_find_b lanes L m
  simp [runDrivers,bar_get_splitb lanes L m ,busAddsub_driver_bDebus lanes L m ,hf,
    busAddsubSplit,debusPrim,Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bar_drivers_out (lanes : List BusAddsubLane) (L : ℕ) (m : Bool) :
    ((runDrivers (busAddsubDrawing lanes L m))[barOut lanes m]!) = #[some (barJoin lanes m,1)] := by
  have hf : (busAddsubDrawing lanes L m).blocks.findIdx? (fun v => v.1 = .bussify) = some (barJoin lanes m) := by
    simpa using bar_find_join lanes L m 
  simp [runDrivers,bar_get_out lanes L m ,busAddsub_driver_dout lanes L m ,hf,
    Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bar_drivers_lane (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (i : ℕ) (hi : i < lanes.length) :
    ((runDrivers (busAddsubDrawing lanes L m))[barLane m i]!) =
      #[some (barSplitA m,i+1),some (barSplitB m,i+1)] := by
  have ha : (busAddsubDrawing lanes L m).blocks.findIdx? (fun v => v.1 = .aDebus) = some (barSplitA m) := by
    simpa using bar_find_splita lanes L m 
  have hb : (busAddsubDrawing lanes L m).blocks.findIdx? (fun v => v.1 = .bDebus) = some (barSplitB m) := by
    simpa using bar_find_splitb lanes L m 
  simp [runDrivers,bar_get_lane lanes L m  i hi,busAddsub_driver_lane_a lanes L m  i hi,
    busAddsub_driver_lane_b lanes L m  i hi,ha,hb,BusAddsubLane.primitive,
    Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bar_drivers_dmisc (lanes : List BusAddsubLane) (L : ℕ) :
    ((runDrivers (busAddsubDrawing lanes L true))[barDmisc lanes true]!) = #[some (2,1)] := by
  have hf : (busAddsubDrawing lanes L true).blocks.findIdx? (fun v => v.1 = .misci) = some 2 := by
    simpa using bar_find_misci lanes L 
  simp [runDrivers,bar_get_dmisc lanes L ,busAddsub_driver_dmisc lanes L ,hf,
    Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bar_drivers_join (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (i : ℕ) (hi : i < lanes.length) :
    (((runDrivers (busAddsubDrawing lanes L m))[barJoin lanes m]!)[i]?).getD none =
      some (barLane m i,1) := by
  have hf : (busAddsubDrawing lanes L m).blocks.findIdx? (fun v => v.1 = .addsub (i+1)) = some (barLane m i) := by
    simpa using bar_find_lane lanes L m  i hi
  simp [runDrivers,bar_get_join lanes L m ,busAddsub_driver_bussify lanes L m  i hi,hf,
    bussifyPrim,Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,hi]
private theorem bar_drivers_misco (lanes : List BusAddsubLane) (L : ℕ) :
    ((runDrivers (busAddsubDrawing lanes L true))[barMisco lanes true]!) = #[some (barDmisc lanes true,1)] := by
  have hf : (busAddsubDrawing lanes L true).blocks.findIdx? (fun v => v.1 = .dmisc) = some (barDmisc lanes true) := by
    simpa using bar_find_dmisc lanes L 
  simp [runDrivers,bar_get_misco lanes L ,busAddsub_driver_misco lanes L ,hf,
    Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]

private theorem bar_cases (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (i : ℕ) (hi : i < (busAddsubDrawing lanes L m).blocks.length) :
    i = 0 ∨ i = 1 ∨ (m = true ∧ i = 2) ∨ i = barSplitA m ∨ i = barSplitB m ∨
      (∃ q, q < lanes.length ∧ i = barLane m q) ∨
      (m = true ∧ i = barDmisc lanes m) ∨ i = barJoin lanes m ∨
      i = barOut lanes m ∨ (m = true ∧ i = barMisco lanes m) := by
  rw [bar_length] at hi
  cases m with
  | false =>
    simp only [barExtra,Bool.false_eq_true,ite_false,false_and,false_or,
      Nat.mul_zero,add_zero,or_false,barSplitA,barSplitB,
      barLane,barDmisc,barJoin,barOut,barMisco] at hi ⊢
    by_cases hq : i < 4+lanes.length
    · by_cases hs : 4 ≤ i
      · have hex : ∃ q, q < lanes.length ∧ i = 4+q := ⟨i-4,by omega,by omega⟩
        simp [hex]
      · omega
    · omega
  | true =>
    simp only [barExtra,ite_true,true_and,Nat.mul_one,barSplitA,barSplitB,
      barLane,barDmisc,barJoin,barOut,barMisco] at hi ⊢
    by_cases hq : i < 5+lanes.length
    · by_cases hs : 5 ≤ i
      · have hex : ∃ q, q < lanes.length ∧ i = 5+q := ⟨i-5,by omega,by omega⟩
        simp [hex]
      · omega
    · omega

private theorem bar_topological (lanes : List BusAddsubLane) (L : ℕ)
    (m : Bool) : RunTopological (busAddsubDrawing lanes L m) := by
  intro i hi j hj src port hd
  rcases bar_cases lanes L m i hi with h | h | ⟨hm,h⟩ | h | h | ⟨q,hq,h⟩ |
    ⟨hm,h⟩ | h | h | ⟨hm,h⟩
  · subst i; simp [bar_prim_a,Prim.arity] at hj
  · subst i; simp [bar_prim_b,Prim.arity] at hj
  · subst m; subst i; simp [bar_prim_misci,Prim.arity] at hj
  · subst i
    rw [bar_drivers_splita lanes L m] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; cases m <;> simp [barSplitA,barExtra]
    | succ j => simp at hd
  · subst i
    rw [bar_drivers_splitb lanes L m] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; cases m <;> simp [barSplitB,barExtra]
    | succ j => simp at hd
  · subst i
    rw [bar_drivers_lane lanes L m q hq] at hd
    cases j with
    | zero =>
      simp at hd; obtain ⟨rfl,rfl⟩ := hd
      cases m <;> simp [barSplitA,barLane,barExtra] <;> omega
    | succ j =>
      cases j with
      | zero =>
        simp at hd; obtain ⟨rfl,rfl⟩ := hd
        cases m <;> simp [barSplitB,barLane,barExtra] <;> omega
      | succ j => simp at hd
  · subst m; subst i
    rw [bar_drivers_dmisc lanes L] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; simp [barDmisc,barExtra]; omega
    | succ j => simp at hd
  · subst i
    have hj' : j < lanes.length := by simpa [bar_prim_join,bussifyPrim,Prim.arity] using hj
    rw [bar_drivers_join lanes L m j hj'] at hd
    obtain ⟨rfl,rfl⟩ := Option.some.inj hd
    cases m <;> simp [barLane,barJoin,barExtra] <;> omega
  · subst i
    rw [bar_drivers_out lanes L m] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; cases m <;> simp [barJoin,barOut,barExtra]
    | succ j => simp at hd
  · subst m; subst i
    rw [bar_drivers_misco lanes L] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; simp [barDmisc,barMisco,barExtra]
    | succ j => simp at hd

def busAddsubRunNone (T : ℕ) : Array (Option TV) := Array.replicate (T+1) none

abbrev BusAddsubRunStream := Array (Option TV)
abbrev BusAddsubRunOutputs := Array BusAddsubRunStream

def busAddsubRunInput (ins : Array BusAddsubRunStream) (T k : ℕ) : BusAddsubRunStream :=
  (List.range (T+1)).toArray.map fun t => (ins[k]?.bind (·[t]?)).getD none

def busAddsubRunSplitA (lanes : List BusAddsubLane) (ins : Array BusAddsubRunStream) (T : ℕ) : BusAddsubRunOutputs :=
  runBlockStreams ins T (busAddsubSplit (busAddsubInputsA lanes)) [busAddsubRunInput ins T 0]
def busAddsubRunSplitB (lanes : List BusAddsubLane) (ins : Array BusAddsubRunStream) (T : ℕ) : BusAddsubRunOutputs :=
  runBlockStreams ins T (busAddsubSplit (busAddsubInputsB lanes)) [busAddsubRunInput ins T 1]

def busAddsubRunLane (lanes : List BusAddsubLane) (L : ℕ)
    (ins : Array BusAddsubRunStream) (T i : ℕ) : BusAddsubRunOutputs :=
  runBlockStreams ins T ((busAddsubAt lanes i).primitive L)
    [(busAddsubRunSplitA lanes ins T)[i]?.getD (busAddsubRunNone T),
     (busAddsubRunSplitB lanes ins T)[i]?.getD (busAddsubRunNone T)]

def busAddsubRunJoin (lanes : List BusAddsubLane) (L : ℕ)
    (ins : Array BusAddsubRunStream) (T : ℕ) : BusAddsubRunOutputs :=
  runBlockStreams ins T (bussifyPrim lanes.length)
    ((List.range lanes.length).map fun i => (busAddsubRunLane lanes L ins T i)[0]?.getD (busAddsubRunNone T))

def busAddsubRunMisc (L : ℕ) (ins : Array BusAddsubRunStream) (T : ℕ) : BusAddsubRunOutputs :=
  runBlockStreams ins T (.delay L false) [busAddsubRunInput ins T 2]

/-- Full optional output streams of the actual add/sub nested children. -/
def busAddsubRunStreams (lanes : List BusAddsubLane) (L : ℕ)
    (m : Bool) (ins : Array BusAddsubRunStream) (T : ℕ) : Array BusAddsubRunStream :=
  if m then #[(busAddsubRunJoin lanes L ins T)[0]?.getD (busAddsubRunNone T),
    (busAddsubRunMisc L ins T)[0]?.getD (busAddsubRunNone T)]
  else #[(busAddsubRunJoin lanes L ins T)[0]?.getD (busAddsubRunNone T)]

private def barNode (lanes : List BusAddsubLane) (L : ℕ)
    (ins : Array BusAddsubRunStream) (T : ℕ) : BA → BusAddsubRunOutputs
  | .a => #[busAddsubRunInput ins T 0]
  | .b => #[busAddsubRunInput ins T 1]
  | .misci => #[busAddsubRunInput ins T 2]
  | .aDebus => busAddsubRunSplitA lanes ins T
  | .bDebus => busAddsubRunSplitB lanes ins T
  | .addsub k => busAddsubRunLane lanes L ins T (k-1)
  | .dmisc => busAddsubRunMisc L ins T
  | .bussify => busAddsubRunJoin lanes L ins T
  | .dout => #[(busAddsubRunJoin lanes L ins T)[0]?.getD (busAddsubRunNone T)]
  | .misco => #[(busAddsubRunMisc L ins T)[0]?.getD (busAddsubRunNone T)]

private def barTable (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (ins : Array BusAddsubRunStream) (T : ℕ) : Array BusAddsubRunOutputs :=
  (busAddsubDrawing lanes L m).blocks.toArray.map fun v => barNode lanes L ins T v.1

@[simp] private theorem barTable_size (lanes : List BusAddsubLane) (L : ℕ)
    (m : Bool) (ins : Array BusAddsubRunStream) (T : ℕ) :
    (barTable lanes L m ins T).size = (busAddsubDrawing lanes L m).blocks.length := by
  simp [barTable]

private theorem barTable_a (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (ins : Array BusAddsubRunStream) (T : ℕ) :
    (barTable lanes L m ins T)[0]? = some #[busAddsubRunInput ins T 0] := by
  cases m <;> simp [barTable,barNode,busAddsubDrawing]
private theorem barTable_b (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (ins : Array BusAddsubRunStream) (T : ℕ) :
    (barTable lanes L m ins T)[1]? = some #[busAddsubRunInput ins T 1] := by
  simp [barTable,barNode,bar_get_b lanes L m]
private theorem barTable_misci (lanes : List BusAddsubLane) (L : ℕ)
    (ins : Array BusAddsubRunStream) (T : ℕ) :
    (barTable lanes L true ins T)[2]? = some #[busAddsubRunInput ins T 2] := by
  simp [barTable,barNode,bar_get_misci lanes L]
private theorem barTable_splita (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (ins : Array BusAddsubRunStream) (T : ℕ) :
    (barTable lanes L m ins T)[barSplitA m]? = some (busAddsubRunSplitA lanes ins T) := by
  simp [barTable,barNode,bar_get_splita lanes L m]
private theorem barTable_splitb (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (ins : Array BusAddsubRunStream) (T : ℕ) :
    (barTable lanes L m ins T)[barSplitB m]? = some (busAddsubRunSplitB lanes ins T) := by
  simp [barTable,barNode,bar_get_splitb lanes L m]
private theorem barTable_lane (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (ins : Array BusAddsubRunStream) (T i : ℕ) (hi : i < lanes.length) :
    (barTable lanes L m ins T)[barLane m i]? = some (busAddsubRunLane lanes L ins T i) := by
  simp [barTable,barNode,bar_get_lane lanes L m i hi]
private theorem barTable_dmisc (lanes : List BusAddsubLane) (L : ℕ)
    (ins : Array BusAddsubRunStream) (T : ℕ) :
    (barTable lanes L true ins T)[barDmisc lanes true]? = some (busAddsubRunMisc L ins T) := by
  simp [barTable,barNode,bar_get_dmisc lanes L]
private theorem barTable_join (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (ins : Array BusAddsubRunStream) (T : ℕ) :
    (barTable lanes L m ins T)[barJoin lanes m]? = some (busAddsubRunJoin lanes L ins T) := by
  simp [barTable,barNode,bar_get_join lanes L m]
private theorem barTable_out (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (ins : Array BusAddsubRunStream) (T : ℕ) :
    (barTable lanes L m ins T)[barOut lanes m]? =
      some #[(busAddsubRunJoin lanes L ins T)[0]?.getD (busAddsubRunNone T)] := by
  simp [barTable,barNode,bar_get_out lanes L m]
private theorem barTable_misco (lanes : List BusAddsubLane) (L : ℕ)
    (ins : Array BusAddsubRunStream) (T : ℕ) :
    (barTable lanes L true ins T)[barMisco lanes true]? =
      some #[(busAddsubRunMisc L ins T)[0]?.getD (busAddsubRunNone T)] := by
  simp [barTable,barNode,bar_get_misco lanes L]

private theorem barInputs_a (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (T : ℕ) (st : RunState) :
    runInputs (busAddsubDrawing lanes L m) T st 0 = some [] := by
  simp [runInputs,bar_prim_a,Prim.arity]
private theorem barInputs_b (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (T : ℕ) (st : RunState) :
    runInputs (busAddsubDrawing lanes L m) T st 1 = some [] := by
  simp [runInputs,bar_prim_b,Prim.arity]
private theorem barInputs_misci (lanes : List BusAddsubLane) (L : ℕ) (T : ℕ) (st : RunState) : runInputs (busAddsubDrawing lanes L true) T st 2 = some [] := by
  simp [runInputs,bar_prim_misci,Prim.arity]
private theorem barInputs_splita (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (T : ℕ) (st : RunState) :
    runInputs (busAddsubDrawing lanes L m) T st (barSplitA m) = (do
      let x ← st[0]!
      pure [x[0]?.getD (busAddsubRunNone T)]) := by
  simp [runInputs,bar_prim_splita,busAddsubSplit,debusPrim,Prim.arity,
    bar_drivers_splita,busAddsubRunNone]
  cases st[0]! <;> rfl
private theorem barInputs_splitb (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (T : ℕ) (st : RunState) :
    runInputs (busAddsubDrawing lanes L m) T st (barSplitB m) = (do
      let x ← st[1]!
      pure [x[0]?.getD (busAddsubRunNone T)]) := by
  simp [runInputs,bar_prim_splitb,busAddsubSplit,debusPrim,Prim.arity,
    bar_drivers_splitb,busAddsubRunNone]
  cases st[1]! <;> rfl
private theorem barInputs_out (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (T : ℕ) (st : RunState) :
    runInputs (busAddsubDrawing lanes L m) T st (barOut lanes m) = (do
      let x ← st[barJoin lanes m]!
      pure [x[0]?.getD (busAddsubRunNone T)]) := by
  simp [runInputs,bar_prim_out,Prim.arity,bar_drivers_out,busAddsubRunNone]
  cases st[barJoin lanes m]! <;> rfl
private theorem barInputs_lane (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (T i : ℕ) (hi : i < lanes.length) (st : RunState) :
    runInputs (busAddsubDrawing lanes L m) T st (barLane m i) = (do
      let a ← st[barSplitA m]!
      let b ← st[barSplitB m]!
      pure [a[i]?.getD (busAddsubRunNone T),b[i]?.getD (busAddsubRunNone T)]) := by
  simp [runInputs,bar_prim_lane lanes L m  i hi,BusAddsubLane.primitive,Prim.arity,
    bar_drivers_lane lanes L m  i hi,busAddsubRunNone]
  cases ha : st[barSplitA m]! <;> cases hb : st[barSplitB m]! <;>
    simp [List.range_succ,ha,hb]
private theorem barInputs_dmisc (lanes : List BusAddsubLane) (L : ℕ) (T : ℕ) (st : RunState) : runInputs (busAddsubDrawing lanes L true) T st (barDmisc lanes true) = (do
      let x ← st[2]!
      pure [x[0]?.getD (busAddsubRunNone T)]) := by
  simp [runInputs,bar_prim_dmisc,Prim.arity,bar_drivers_dmisc,busAddsubRunNone]
  cases st[2]! <;> rfl
private theorem barMapM_congr {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ a ∈ xs, f a = g a) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.mapM_cons,List.mapM_cons,h a (by simp),
      ih (fun x hx => h x (by simp [hx]))]
private theorem barInputs_join (lanes : List BusAddsubLane) (L : ℕ) (m : Bool)
    (T : ℕ) (st : RunState) :
    runInputs (busAddsubDrawing lanes L m) T st (barJoin lanes m) =
      (List.range lanes.length).mapM fun i =>
        st[barLane m i]!.map fun x => x[0]?.getD (busAddsubRunNone T) := by
  unfold runInputs
  rw [bar_prim_join]
  simp only [bussifyPrim,Prim.arity]
  apply barMapM_congr
  intro i hi
  rw [bar_drivers_join lanes L m  i (List.mem_range.mp hi)]
  simp [busAddsubRunNone]
private theorem barInputs_misco (lanes : List BusAddsubLane) (L : ℕ) (T : ℕ) (st : RunState) : runInputs (busAddsubDrawing lanes L true) T st (barMisco lanes true) = (do
      let x ← st[barDmisc lanes true]!
      pure [x[0]?.getD (busAddsubRunNone T)]) := by
  simp [runInputs,bar_prim_misco,Prim.arity,bar_drivers_misco,busAddsubRunNone]
  cases st[barDmisc lanes true]! <;> rfl

private theorem barEquations (lanes : List BusAddsubLane) (L : ℕ)
    (m : Bool) (ins : Array BusAddsubRunStream) (T : ℕ) :
    RunEquations (busAddsubDrawing lanes L m) ins T (barTable lanes L m ins T) := by
  intro i hi
  have hi' : i < (busAddsubDrawing lanes L m).blocks.length := by simpa using hi
  rcases bar_cases lanes L m i hi' with h | h | ⟨hm,h⟩ | h | h | ⟨q,hq,h⟩ |
    ⟨hm,h⟩ | h | h | ⟨hm,h⟩
  · subst i
    refine ⟨[],barInputs_a lanes L m T _,?_⟩
    rw [bar_prim_a]
    have hv := (Array.getElem?_eq_some_iff.mp (barTable_a lanes L m ins T)).choose_spec
    simpa [runBlockStreams,busAddsubRunInput] using hv
  · subst i
    refine ⟨[],barInputs_b lanes L m T _,?_⟩
    rw [bar_prim_b]
    have hv := (Array.getElem?_eq_some_iff.mp (barTable_b lanes L m ins T)).choose_spec
    simpa [runBlockStreams,busAddsubRunInput] using hv
  · subst m; subst i
    refine ⟨[],barInputs_misci lanes L T _,?_⟩
    rw [bar_prim_misci]
    have hv := (Array.getElem?_eq_some_iff.mp (barTable_misci lanes L ins T)).choose_spec
    simpa [runBlockStreams,busAddsubRunInput] using hv
  · subst i
    refine ⟨[busAddsubRunInput ins T 0],?_,?_⟩
    · rw [barInputs_splita]
      have hv := (Array.getElem?_eq_some_iff.mp (barTable_a lanes L m ins T)).choose_spec
      simp [hv]
    · rw [bar_prim_splita]
      exact (Array.getElem?_eq_some_iff.mp (barTable_splita lanes L m ins T)).choose_spec
  · subst i
    refine ⟨[busAddsubRunInput ins T 1],?_,?_⟩
    · rw [barInputs_splitb]
      have hv := (Array.getElem?_eq_some_iff.mp (barTable_b lanes L m ins T)).choose_spec
      rw [getElem!_pos _ 1 (by simp [barTable]; omega)]
      simp [hv]
    · rw [bar_prim_splitb]
      exact (Array.getElem?_eq_some_iff.mp (barTable_splitb lanes L m ins T)).choose_spec
  · subst i
    refine ⟨[(busAddsubRunSplitA lanes ins T)[q]?.getD (busAddsubRunNone T),
      (busAddsubRunSplitB lanes ins T)[q]?.getD (busAddsubRunNone T)],?_,?_⟩
    · rw [barInputs_lane lanes L m T q hq]
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,barTable_splita,barTable_splitb]
    · rw [bar_prim_lane lanes L m q hq]
      have hv := (Array.getElem?_eq_some_iff.mp (barTable_lane lanes L m ins T q hq)).choose_spec
      simpa [busAddsubRunLane,busAddsubAt,List.getElem?_eq_getElem hq] using hv
  · subst m; subst i
    refine ⟨[busAddsubRunInput ins T 2],?_,?_⟩
    · rw [barInputs_dmisc]
      have hv := (Array.getElem?_eq_some_iff.mp (barTable_misci lanes L ins T)).choose_spec
      rw [getElem!_pos _ 2 (by simp [barTable]; omega)]
      simp [hv]
    · rw [bar_prim_dmisc]
      exact (Array.getElem?_eq_some_iff.mp (barTable_dmisc lanes L ins T)).choose_spec
  · subst i
    refine ⟨(List.range lanes.length).map (fun q => (busAddsubRunLane lanes L ins T q)[0]?.getD
      (busAddsubRunNone T)),?_,?_⟩
    · rw [barInputs_join]
      apply bc_mapM_some
      intro q hq
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
        barTable_lane lanes L m ins T q (List.mem_range.mp hq)]
    · rw [bar_prim_join]
      exact (Array.getElem?_eq_some_iff.mp (barTable_join lanes L m ins T)).choose_spec
  · subst i
    refine ⟨[(busAddsubRunJoin lanes L ins T)[0]?.getD (busAddsubRunNone T)],?_,?_⟩
    · rw [barInputs_out]
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,barTable_join]
    · rw [bar_prim_out]
      exact (Array.getElem?_eq_some_iff.mp (barTable_out lanes L m ins T)).choose_spec
  · subst m; subst i
    refine ⟨[(busAddsubRunMisc L ins T)[0]?.getD (busAddsubRunNone T)],?_,?_⟩
    · rw [barInputs_misco]
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,barTable_dmisc]
    · rw [bar_prim_misco]
      exact (Array.getElem?_eq_some_iff.mp (barTable_misco lanes L ins T)).choose_spec

private theorem barSchedule (lanes : List BusAddsubLane) (L : ℕ)
    (m : Bool) (ins : Array BusAddsubRunStream) (T : ℕ) :
    runSchedule (busAddsubDrawing lanes L m) ins T = (barTable lanes L m ins T).map some := by
  let table := barTable lanes L m ins T
  let states : ℕ → RunState := fun i => if i = 0 then
    Array.replicate (busAddsubDrawing lanes L m).blocks.length none else table.map some
  have hs := runSchedule_of_scans (busAddsubDrawing lanes L m) ins T 1 states
    (by omega) (by simp [states])
    (by
      intro i hi
      have hz : i = 0 := by omega
      subst i
      simpa [states,table] using runScan_of_topological (busAddsubDrawing lanes L m) ins T table
        (by simp [table]) (bar_topological lanes L m) (barEquations lanes L m ins T)
        (by rw [bar_length]; cases m <;> simp [barExtra]))
    (by simp [states,table])
    (by
      intro i hi
      change ((table.map some)[i]!).isSome = true
      rw [getElem!_pos _ i (by simpa [table] using hi)]
      simp)
  simpa [states,table] using hs

private theorem barFoldZeros (n z : ℕ) : (List.replicate n (0:ℕ)).foldl max z = z := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ] using ih

private theorem barCollect (lanes : List BusAddsubLane) (L : ℕ)
    (m : Bool) (T : ℕ) (st : RunState) :
    runCollect (busAddsubDrawing lanes L m) T st =
      (if m then #[((st[barOut lanes m]!).bind (·[0]?)).getD (busAddsubRunNone T),
        ((st[barMisco lanes m]!).bind (·[0]?)).getD (busAddsubRunNone T)]
       else #[((st[barOut lanes m]!).bind (·[0]?)).getD (busAddsubRunNone T)]) := by
  have hn : (List.range lanes.length).findIdx? (fun _ => false) = none := by
    apply List.findIdx?_eq_none_iff.mpr
    simp
  cases m <;> simp [runCollect,busAddsubDrawing,barOut,barMisco,barExtra,busAddsubRunNone,
    busAddsubSplit,debusPrim,bussifyPrim,BusAddsubLane.primitive,
    List.map_map,Function.comp_def,List.findIdx?_cons,barFoldZeros,hn,Nat.add_comm,List.range_succ]
  all_goals
    have h1 : 1+(1+(1+(1+(lanes.length+1)))) = lanes.length+5 := by omega
    have h2 : 1+(1+(1+(1+(1+(lanes.length+2))))) = lanes.length+7 := by omega
    have h3 : 1+(1+(1+(1+(1+(lanes.length+3))))) = lanes.length+8 := by omega
    simp [h1,h2,h3]

/-- Actual generated drawing run on arbitrary optional streams and changing types. -/
theorem busAddsubDrawing_run (lanes : List BusAddsubLane) (L : ℕ)
    (m : Bool) (ins : Array (Array (Option TV))) (T : ℕ) :
    (busAddsubDrawing lanes L m).run ins T = busAddsubRunStreams lanes L m ins T := by
  rw [run_eq_schedule,barSchedule lanes L m ins T,barCollect]
  cases m <;> simp [busAddsubRunStreams,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    barTable_out,barTable_misco]

/-- Actual generated bus_addsub library semantics, without an eval/run premise. -/
theorem busAddsub_sem (lanes : List BusAddsubLane) (L : ℕ)
    (m : Bool) (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (fuel : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.sem fuel (busAddsub (busAddsubParams lanes L m)) ins T =
      busAddsubRunStreams lanes L m ins T := by
  rw [busAddsub_generate lanes L m hn hv]
  exact busAddsubDrawing_run lanes L m ins T

/-- Exact array supplied to the physical output interface. -/
def busAddsubOutInputs (m : Bool) (inp : ℕ → ℕ → Option TV) (T : ℕ) :
    Array (Array (Option TV)) :=
  if m then #[(List.range (T+1)).toArray.map (inp 1), (List.range (T+1)).toArray.map (inp 2),
    (List.range (T+1)).toArray.map (inp 3)]
  else #[(List.range (T+1)).toArray.map (inp 1), (List.range (T+1)).toArray.map (inp 2)]

/-- The actual drawing output is selected from its proved run streams. -/
theorem busAddsubDrawing_out (lanes : List BusAddsubLane) (L : ℕ)
    (m : Bool) (inp : ℕ → ℕ → Option TV) (fuel n t : ℕ) :
    (busAddsubDrawing lanes L m).out inp fuel n t =
      ((busAddsubRunStreams lanes L m (busAddsubOutInputs m inp t) t)[n-1]?.bind
        (·[t]?)).getD none := by
  have h : (busAddsubDrawing lanes L m).out inp fuel n t =
      (((busAddsubDrawing lanes L m).run (busAddsubOutInputs m inp t) t)[n-1]?.bind
        (·[t]?)).getD none := by
    cases m <;> simp [Netlist.out,busAddsubDrawing,busAddsubSplit,debusPrim,
      bussifyPrim,BusAddsubLane.primitive,busAddsubOutInputs,show List.range 2 = [0,1] from rfl,
      show List.range 3 = [0,1,2] from rfl]
  rw [h,busAddsubDrawing_run]


end Casper.Blocks
