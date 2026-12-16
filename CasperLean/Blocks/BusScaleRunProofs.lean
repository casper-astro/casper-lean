/- Actual optimized runner bridge for generated bus_scale. -/
import CasperLean.Blocks.BusScaleProofs
import CasperLean.Core.AcyclicRunLemmas
import CasperLean.Core.RunScheduleLemmas
import CasperLean.Core.RunRegisteredCombLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

private def bsrFactor (lanes : List BusScaleLane) (q : ℕ) : ℤ := (lanes.map (·.factor)).getD q 0
private def bsrSplit (lanes : List BusScaleLane) : Prim :=
  debusPrim (lanes.map (fun a => (a.input.width : ℤ))) (lanes.map (fun a => a.input.bp))
    (lanes.map (fun a => if a.input.signed then 1 else 0)) mat2str
private def bsrExtra (m : Bool) : ℕ := if m then 1 else 0
private def bsrDebus (m : Bool) : ℕ := 1+bsrExtra m
private def bsrScale (m : Bool) (i : ℕ) : ℕ := 2+bsrExtra m+i
private def bsrJoin (lanes : List BusScaleLane) (m : Bool) : ℕ := 2+bsrExtra m+lanes.length
private def bsrOut (lanes : List BusScaleLane) (m : Bool) : ℕ := 3+bsrExtra m+lanes.length
private def bsrMisco (lanes : List BusScaleLane) (m : Bool) : ℕ := 4+bsrExtra m+lanes.length

@[simp] private theorem bsr_length (lanes : List BusScaleLane) (m : Bool) :
    (busScaleDrawing lanes m).blocks.length = 4 + 2*bsrExtra m + lanes.length := by
  cases m <;> simp [busScaleDrawing,bsrExtra] <;> omega

private theorem bsr_get_din (lanes : List BusScaleLane) (m : Bool) :
    (busScaleDrawing lanes m).blocks[0]? = some (.din,.inport 1) := by
  cases m <;> simp [busScaleDrawing]
private theorem bsr_get_misci (lanes : List BusScaleLane) :
    (busScaleDrawing lanes true).blocks[1]? = some (.misci,.inport 2) := by
  simp [busScaleDrawing]
private theorem bsr_get_debus (lanes : List BusScaleLane) (m : Bool) :
    (busScaleDrawing lanes m).blocks[bsrDebus m]? = some (.debus,bsrSplit lanes) := by
  cases m <;> simp [busScaleDrawing,bsrDebus,bsrExtra] <;> rfl
private theorem bsr_get_scale (lanes : List BusScaleLane) (m : Bool) (i : ℕ)
    (hi : i < lanes.length) :
    (busScaleDrawing lanes m).blocks[bsrScale m i]? = some
      (.scale (i+1),.scale (bsrFactor lanes i)) := by
  cases m <;> simp [busScaleDrawing,bsrScale,bsrExtra,Nat.add_comm]
  all_goals rw [List.getElem?_append_left (by simpa using hi)]
  all_goals simp [hi]; rfl
private theorem bsr_get_join (lanes : List BusScaleLane) (m : Bool) :
    (busScaleDrawing lanes m).blocks[bsrJoin lanes m]? = some (.bussify,bussifyPrim lanes.length) := by
  cases m <;> simp [busScaleDrawing,bsrJoin,bsrExtra,Nat.add_comm]
private theorem bsr_get_out (lanes : List BusScaleLane) (m : Bool) :
    (busScaleDrawing lanes m).blocks[bsrOut lanes m]? = some (.dout,.outport 1) := by
  cases m <;> simp [busScaleDrawing,bsrOut,bsrExtra,Nat.add_comm]
private theorem bsr_get_misco (lanes : List BusScaleLane) :
    (busScaleDrawing lanes true).blocks[bsrMisco lanes true]? = some (.misco,.outport 2) := by
  simp [busScaleDrawing,bsrMisco,bsrExtra,Nat.add_comm]

private theorem bsr_nodup (lanes : List BusScaleLane) (m : Bool) :
    ((busScaleDrawing lanes m).blocks.map Prod.fst).Nodup := by
  have hinj : Function.Injective (fun i : ℕ => BS.scale (i+1)) := by
    intro i j h
    have h' := BS.scale.inj h
    omega
  have hn : ((List.range lanes.length).map (fun i => BS.scale (i+1))).Nodup :=
    List.Nodup.map hinj List.nodup_range
  cases m <;> simp [busScaleDrawing,List.map_append,List.map_map,Function.comp_def,
    List.nodup_append,hn]

private theorem bsr_find (lanes : List BusScaleLane) (m : Bool)
    (i : ℕ) (v : BS × Prim) (hget : (busScaleDrawing lanes m).blocks[i]? = some v) :
    (busScaleDrawing lanes m).blocks.toArray.findIdx? (fun b => b.1 = v.1) = some i := by
  obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp hget
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simpa using hi, ?_, ?_⟩
  · simp [List.getElem_toArray,he]
  · intro j hj hjmatch
    have hj' : j < (busScaleDrawing lanes m).blocks.length := by omega
    have hjEq : ((busScaleDrawing lanes m).blocks[j]'hj').1 = v.1 := by
      simpa [List.getElem_toArray] using hjmatch
    have hids : (((busScaleDrawing lanes m).blocks.map Prod.fst)[j]'(by simpa using hj')) =
        (((busScaleDrawing lanes m).blocks.map Prod.fst)[i]'(by simpa using hi)) := by
      simpa [List.getElem_map,he] using hjEq
    have : j = i := (bsr_nodup lanes m).getElem_inj_iff.mp hids
    omega

private theorem bsr_find_din (lanes : List BusScaleLane) (m : Bool) :
    (busScaleDrawing lanes m).blocks.toArray.findIdx? (fun b => b.1 = .din) = some 0 := by
  exact bsr_find lanes m 0 _ (bsr_get_din lanes m)
private theorem bsr_find_misci (lanes : List BusScaleLane) :
    (busScaleDrawing lanes true).blocks.toArray.findIdx? (fun b => b.1 = .misci) = some 1 := by
  exact bsr_find lanes true 1 _ (bsr_get_misci lanes)
private theorem bsr_find_debus (lanes : List BusScaleLane) (m : Bool) :
    (busScaleDrawing lanes m).blocks.toArray.findIdx? (fun b => b.1 = .debus) = some (bsrDebus m) := by
  exact bsr_find lanes m _ _ (bsr_get_debus lanes m)
private theorem bsr_find_scale (lanes : List BusScaleLane) (m : Bool) (i : ℕ) (hi : i < lanes.length) :
    (busScaleDrawing lanes m).blocks.toArray.findIdx? (fun b => b.1 = .scale (i+1)) = some (bsrScale m i) := by
  exact bsr_find lanes m _ _ (bsr_get_scale lanes m i hi)
private theorem bsr_find_join (lanes : List BusScaleLane) (m : Bool) :
    (busScaleDrawing lanes m).blocks.toArray.findIdx? (fun b => b.1 = .bussify) = some (bsrJoin lanes m) := by
  exact bsr_find lanes m _ _ (bsr_get_join lanes m)

private theorem bsr_prim_din (lanes : List BusScaleLane) (m : Bool) :
    runPrim (busScaleDrawing lanes m) 0 = .inport 1 := by
  cases m <;> simp [runPrim,busScaleDrawing]
private theorem bsr_prim_misci (lanes : List BusScaleLane) :
    runPrim (busScaleDrawing lanes true) 1 = .inport 2 := by
  simp [runPrim,busScaleDrawing]
private theorem bsr_prim_debus (lanes : List BusScaleLane) (m : Bool) :
    runPrim (busScaleDrawing lanes m) (bsrDebus m) = bsrSplit lanes := by
  cases m <;> simp [runPrim,busScaleDrawing,bsrDebus,bsrExtra] <;> rfl
private theorem bsr_prim_scale (lanes : List BusScaleLane) (m : Bool) (i : ℕ) (hi : i < lanes.length) :
    runPrim (busScaleDrawing lanes m) (bsrScale m i) =
      .scale (bsrFactor lanes i) := by
  simp [runPrim,bsr_get_scale lanes m i hi]
private theorem bsr_prim_join (lanes : List BusScaleLane) (m : Bool) :
    runPrim (busScaleDrawing lanes m) (bsrJoin lanes m) = bussifyPrim lanes.length := by
  simp [runPrim,bsr_get_join lanes m]
private theorem bsr_prim_out (lanes : List BusScaleLane) (m : Bool) :
    runPrim (busScaleDrawing lanes m) (bsrOut lanes m) = .outport 1 := by
  simp [runPrim,bsr_get_out lanes m]
private theorem bsr_prim_misco (lanes : List BusScaleLane) :
    runPrim (busScaleDrawing lanes true) (bsrMisco lanes true) = .outport 2 := by
  simp [runPrim,bsr_get_misco lanes]

private theorem bsr_mem_wires (lanes : List BusScaleLane) (m : Bool) (w : Wire BS) :
    w ∈ (busScaleDrawing lanes m).wires ↔
      w = ⟨.din,1,.debus,1⟩ ∨
      (∃ q < lanes.length, w = ⟨.debus,q+1,.scale (q+1),1⟩) ∨
      (∃ q < lanes.length, w = ⟨.scale (q+1),1,.bussify,q+1⟩) ∨
      w = ⟨.bussify,1,.dout,1⟩ ∨ (m = true ∧ w = ⟨.misci,1,.misco,1⟩) := by
  cases m <;> simp [busScaleDrawing,List.mem_map,List.mem_range] <;> aesop
private def bsrDriverSpec : BS → ℕ → Option (BS × ℕ)
  | .debus, _ => some (.din,1)
  | .scale k, _ => some (.debus,k)
  | .bussify, p => some (.scale p,1)
  | .dout, _ => some (.bussify,1)
  | .misco, _ => some (.misci,1)
  | _, _ => none
private theorem bsr_wire_spec (lanes : List BusScaleLane) (m : Bool) (w : Wire BS)
    (hw : w ∈ (busScaleDrawing lanes m).wires) :
    bsrDriverSpec w.dst w.dp = some (w.src,w.sp) := by
  rcases (bsr_mem_wires lanes m w).mp hw with rfl | ⟨q,_,rfl⟩ | ⟨q,_,rfl⟩ | rfl | ⟨_,rfl⟩ <;> rfl
private theorem bsr_driver_of_mem (lanes : List BusScaleLane) (m : Bool) (w : Wire BS)
    (hw : w ∈ (busScaleDrawing lanes m).wires) :
    (busScaleDrawing lanes m).driver w.dst w.dp = some (w.src,w.sp) := by
  apply Netlist.driver_of_unique _ _ _ _ _ hw
  intro v hv hd hp
  have h := bsr_wire_spec lanes m v hv
  rw [hd,hp] at h
  exact Option.some.inj (h.symm.trans (bsr_wire_spec lanes m w hw))
private theorem bsr_driver_split (lanes : List BusScaleLane) (m : Bool) :
    (busScaleDrawing lanes m).driver .debus 1 = some (.din,1) := by
  apply bsr_driver_of_mem lanes m ⟨.din,1,.debus,1⟩
  simp [busScaleDrawing]
private theorem bsr_driver_scale (lanes : List BusScaleLane) (m : Bool) (q : ℕ)
    (hq : q < lanes.length) :
    (busScaleDrawing lanes m).driver (.scale (q+1)) 1 = some (.debus,q+1) := by
  apply bsr_driver_of_mem lanes m ⟨.debus,q+1,.scale (q+1),1⟩
  simp [busScaleDrawing,List.mem_map,hq]
private theorem bsr_driver_join (lanes : List BusScaleLane) (m : Bool) (q : ℕ)
    (hq : q < lanes.length) :
    (busScaleDrawing lanes m).driver .bussify (q+1) = some (.scale (q+1),1) := by
  apply bsr_driver_of_mem lanes m ⟨.scale (q+1),1,.bussify,q+1⟩
  simp [busScaleDrawing,List.mem_map,hq]
private theorem bsr_driver_dout (lanes : List BusScaleLane) (m : Bool) :
    (busScaleDrawing lanes m).driver .dout 1 = some (.bussify,1) := by
  apply bsr_driver_of_mem lanes m ⟨.bussify,1,.dout,1⟩
  simp [busScaleDrawing]
private theorem bsr_driver_misco (lanes : List BusScaleLane) :
    (busScaleDrawing lanes true).driver .misco 1 = some (.misci,1) := by
  apply bsr_driver_of_mem lanes true ⟨.misci,1,.misco,1⟩
  simp [busScaleDrawing]

private theorem bsr_drivers_din (lanes : List BusScaleLane) (m : Bool) :
    ((runDrivers (busScaleDrawing lanes m))[0]!) = #[] := by
  cases m <;> simp [runDrivers,busScaleDrawing,Prim.arity]
private theorem bsr_drivers_misci (lanes : List BusScaleLane) :
    ((runDrivers (busScaleDrawing lanes true))[1]!) = #[] := by
  simp [runDrivers,busScaleDrawing,Prim.arity]
private theorem bsr_drivers_debus (lanes : List BusScaleLane) (m : Bool) :
    ((runDrivers (busScaleDrawing lanes m))[bsrDebus m]!) = #[some (0,1)] := by
  have hf : (busScaleDrawing lanes m).blocks.findIdx? (fun b => b.1 = .din) = some 0 := by
    simpa using bsr_find_din lanes m
  simp [runDrivers,bsr_get_debus lanes m,bsr_driver_split lanes m,hf,
    bsrSplit,debusPrim,Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bsr_drivers_scale (lanes : List BusScaleLane) (m : Bool) (i : ℕ) (hi : i < lanes.length) :
    ((runDrivers (busScaleDrawing lanes m))[bsrScale m i]!) = #[some (bsrDebus m,i+1)] := by
  have hf : (busScaleDrawing lanes m).blocks.findIdx? (fun b => b.1 = .debus) = some (bsrDebus m) := by
    simpa using bsr_find_debus lanes m
  simp [runDrivers,bsr_get_scale lanes m i hi,bsr_driver_scale lanes m i hi,hf,
    Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bsr_drivers_join (lanes : List BusScaleLane) (m : Bool) (i : ℕ) (hi : i < lanes.length) :
    (((runDrivers (busScaleDrawing lanes m))[bsrJoin lanes m]!)[i]?).getD none =
      some (bsrScale m i,1) := by
  have hf : (busScaleDrawing lanes m).blocks.findIdx? (fun b => b.1 = .scale (i+1)) = some (bsrScale m i) := by
    simpa using bsr_find_scale lanes m i hi
  simp [runDrivers,bsr_get_join lanes m,bsr_driver_join lanes m i hi,hf,
    bussifyPrim,Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,hi]
private theorem bsr_drivers_out (lanes : List BusScaleLane) (m : Bool) :
    ((runDrivers (busScaleDrawing lanes m))[bsrOut lanes m]!) = #[some (bsrJoin lanes m,1)] := by
  have hf : (busScaleDrawing lanes m).blocks.findIdx? (fun b => b.1 = .bussify) = some (bsrJoin lanes m) := by
    simpa using bsr_find_join lanes m
  simp [runDrivers,bsr_get_out lanes m,bsr_driver_dout lanes m,hf,
    Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bsr_drivers_misco (lanes : List BusScaleLane) :
    ((runDrivers (busScaleDrawing lanes true))[bsrMisco lanes true]!) = #[some (1,1)] := by
  have hf : (busScaleDrawing lanes true).blocks.findIdx? (fun b => b.1 = .misci) = some 1 := by
    simpa using bsr_find_misci lanes
  simp [runDrivers,bsr_get_misco lanes,bsr_driver_misco lanes,hf,
    Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]

private theorem bsr_cases (lanes : List BusScaleLane) (m : Bool) (i : ℕ)
    (hi : i < (busScaleDrawing lanes m).blocks.length) :
    i = 0 ∨ (m = true ∧ i = 1) ∨ i = bsrDebus m ∨
      (∃ q, q < lanes.length ∧ i = bsrScale m q) ∨
      i = bsrJoin lanes m ∨ i = bsrOut lanes m ∨
      (m = true ∧ i = bsrMisco lanes m) := by
  rw [bsr_length] at hi
  cases m with
  | false =>
    simp only [bsrExtra,Bool.false_eq_true,ite_false,Nat.mul_zero,add_zero,false_and,false_or,
      bsrDebus,bsrScale,bsrJoin,bsrOut,bsrMisco,or_false] at hi ⊢
    by_cases hq : i < 2+lanes.length
    · by_cases hs : 2 ≤ i
      · have hex : ∃ q, q < lanes.length ∧ i = 2+q := ⟨i-2,by omega,by omega⟩
        simp [hex]
      · omega
    · omega
  | true =>
    simp only [bsrExtra,ite_true,Nat.mul_one,true_and,
      bsrDebus,bsrScale,bsrJoin,bsrOut,bsrMisco] at hi ⊢
    by_cases hq : i < 3+lanes.length
    · by_cases hs : 3 ≤ i
      · have hex : ∃ q, q < lanes.length ∧ i = 3+q := ⟨i-3,by omega,by omega⟩
        simp [hex]
      · omega
    · omega

private theorem bsr_topological (lanes : List BusScaleLane) (m : Bool) :
    RunTopological (busScaleDrawing lanes m) := by
  intro i hi j hj src port hd
  rcases bsr_cases lanes m i hi with h | ⟨hm,h⟩ | h | ⟨q,hq,h⟩ | h | h | ⟨hm,h⟩
  · subst i; simp [bsr_prim_din,Prim.arity] at hj
  · subst m; subst i; simp [bsr_prim_misci,Prim.arity] at hj
  · subst i
    rw [bsr_drivers_debus lanes m] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; cases m <;> simp [bsrDebus,bsrExtra]
    | succ j => simp at hd
  · subst i
    rw [bsr_drivers_scale lanes m q hq] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; cases m <;> simp [bsrDebus,bsrScale,bsrExtra] <;> omega
    | succ j => simp at hd
  · subst i
    have hj' : j < lanes.length := by simpa [bsr_prim_join,bussifyPrim,Prim.arity] using hj
    rw [bsr_drivers_join lanes m j hj'] at hd
    obtain ⟨rfl,rfl⟩ := Option.some.inj hd
    cases m <;> simp [bsrScale,bsrJoin,bsrExtra] <;> omega
  · subst i
    rw [bsr_drivers_out lanes m] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; cases m <;> simp [bsrJoin,bsrOut,bsrExtra]
    | succ j => simp at hd
  · subst m; subst i
    rw [bsr_drivers_misco lanes] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; simp [bsrMisco,bsrExtra]; omega
    | succ j => simp at hd

abbrev BusScaleRunStream := Array (Option TV)
abbrev BusScaleRunOutputs := Array BusScaleRunStream

def busScaleRunNone (T : ℕ) : BusScaleRunStream := Array.replicate (T+1) none

def busScaleRunInput (ins : Array BusScaleRunStream) (T k : ℕ) : BusScaleRunStream :=
  (List.range (T+1)).toArray.map fun t => (ins[k]?.bind (·[t]?)).getD none

def busScaleRunSplit (lanes : List BusScaleLane) (ins : Array BusScaleRunStream)
    (T : ℕ) : BusScaleRunOutputs :=
  runBlockStreams ins T (bsrSplit lanes) [busScaleRunInput ins T 0]

def busScaleRunLane (lanes : List BusScaleLane) (ins : Array BusScaleRunStream)
    (T i : ℕ) : BusScaleRunOutputs :=
  runBlockStreams ins T (.scale (bsrFactor lanes i))
    [(busScaleRunSplit lanes ins T)[i]?.getD (busScaleRunNone T)]

def busScaleRunJoin (lanes : List BusScaleLane) (ins : Array BusScaleRunStream)
    (T : ℕ) : BusScaleRunOutputs :=
  runBlockStreams ins T (bussifyPrim lanes.length)
    ((List.range lanes.length).map fun i => (busScaleRunLane lanes ins T i)[0]?.getD (busScaleRunNone T))

/-- Exact optional output streams through the actual nested scale drawing. -/
def busScaleRunStreams (lanes : List BusScaleLane) (m : Bool)
    (ins : Array BusScaleRunStream) (T : ℕ) : Array BusScaleRunStream :=
  if m then #[(busScaleRunJoin lanes ins T)[0]?.getD (busScaleRunNone T),
    busScaleRunInput ins T 1]
  else #[(busScaleRunJoin lanes ins T)[0]?.getD (busScaleRunNone T)]

private def bsrNode (lanes : List BusScaleLane) (ins : Array BusScaleRunStream)
    (T : ℕ) : BS → BusScaleRunOutputs
  | .din => #[busScaleRunInput ins T 0]
  | .misci => #[busScaleRunInput ins T 1]
  | .debus => busScaleRunSplit lanes ins T
  | .scale k => busScaleRunLane lanes ins T (k-1)
  | .bussify => busScaleRunJoin lanes ins T
  | .dout => #[(busScaleRunJoin lanes ins T)[0]?.getD (busScaleRunNone T)]
  | .misco => #[busScaleRunInput ins T 1]

private def bsrTable (lanes : List BusScaleLane) (m : Bool)
    (ins : Array BusScaleRunStream) (T : ℕ) : Array BusScaleRunOutputs :=
  (busScaleDrawing lanes m).blocks.toArray.map fun v => bsrNode lanes ins T v.1

@[simp] private theorem bsrTable_size (lanes : List BusScaleLane) (m : Bool)
    (ins : Array BusScaleRunStream) (T : ℕ) :
    (bsrTable lanes m ins T).size = (busScaleDrawing lanes m).blocks.length := by
  simp [bsrTable]
private theorem bsrTable_din (lanes : List BusScaleLane) (m : Bool)
    (ins : Array BusScaleRunStream) (T : ℕ) :
    (bsrTable lanes m ins T)[0]? = some #[busScaleRunInput ins T 0] := by
  cases m <;> simp [bsrTable,bsrNode,busScaleDrawing]
private theorem bsrTable_misci (lanes : List BusScaleLane)
    (ins : Array BusScaleRunStream) (T : ℕ) :
    (bsrTable lanes true ins T)[1]? = some #[busScaleRunInput ins T 1] := by
  simp [bsrTable,bsrNode,busScaleDrawing]
private theorem bsrTable_debus (lanes : List BusScaleLane) (m : Bool)
    (ins : Array BusScaleRunStream) (T : ℕ) :
    (bsrTable lanes m ins T)[bsrDebus m]? = some (busScaleRunSplit lanes ins T) := by
  cases m <;> simp [bsrTable,bsrNode,busScaleDrawing,bsrDebus,bsrExtra]
private theorem bsrTable_scale (lanes : List BusScaleLane) (m : Bool)
    (ins : Array BusScaleRunStream) (T i : ℕ) (hi : i < lanes.length) :
    (bsrTable lanes m ins T)[bsrScale m i]? = some (busScaleRunLane lanes ins T i) := by
  simp [bsrTable,bsrNode,bsr_get_scale lanes m i hi]
private theorem bsrTable_join (lanes : List BusScaleLane) (m : Bool)
    (ins : Array BusScaleRunStream) (T : ℕ) :
    (bsrTable lanes m ins T)[bsrJoin lanes m]? = some (busScaleRunJoin lanes ins T) := by
  simp [bsrTable,bsrNode,bsr_get_join lanes m]
private theorem bsrTable_out (lanes : List BusScaleLane) (m : Bool)
    (ins : Array BusScaleRunStream) (T : ℕ) :
    (bsrTable lanes m ins T)[bsrOut lanes m]? =
      some #[(busScaleRunJoin lanes ins T)[0]?.getD (busScaleRunNone T)] := by
  simp [bsrTable,bsrNode,bsr_get_out lanes m]
private theorem bsrTable_misco (lanes : List BusScaleLane)
    (ins : Array BusScaleRunStream) (T : ℕ) :
    (bsrTable lanes true ins T)[bsrMisco lanes true]? = some #[busScaleRunInput ins T 1] := by
  simp [bsrTable,bsrNode,bsr_get_misco lanes]

private theorem bsrInputs_din (lanes : List BusScaleLane) (T : ℕ) (m : Bool) (st : RunState) :
    runInputs (busScaleDrawing lanes m) T st 0 = some [] := by
  simp [runInputs,bsr_prim_din,Prim.arity]
private theorem bsrInputs_misci (lanes : List BusScaleLane) (T : ℕ) (st : RunState) :
    runInputs (busScaleDrawing lanes true) T st 1 = some [] := by
  simp [runInputs,bsr_prim_misci,Prim.arity]
private theorem bsrInputs_debus (lanes : List BusScaleLane) (T : ℕ) (m : Bool) (st : RunState) :
    runInputs (busScaleDrawing lanes m) T st (bsrDebus m) = (do
      let x ← st[0]!
      pure [x[0]?.getD (busScaleRunNone T)]) := by
  simp [runInputs,bsr_prim_debus,bsrSplit,debusPrim,Prim.arity,bsr_drivers_debus,busScaleRunNone]
  cases st[0]! <;> rfl
private theorem bsrInputs_scale (lanes : List BusScaleLane) (T : ℕ) (m : Bool)
    (i : ℕ) (hi : i < lanes.length) (st : RunState) :
    runInputs (busScaleDrawing lanes m) T st (bsrScale m i) = (do
      let x ← st[bsrDebus m]!
      pure [x[i]?.getD (busScaleRunNone T)]) := by
  simp [runInputs,bsr_prim_scale lanes m i hi,Prim.arity,bsr_drivers_scale lanes m i hi,busScaleRunNone]
  cases st[bsrDebus m]! <;> rfl
private theorem bsrMapM_congr {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ a ∈ xs, f a = g a) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.mapM_cons,List.mapM_cons,h a (by simp),ih (fun x hx => h x (by simp [hx]))]
private theorem bsrInputs_join (lanes : List BusScaleLane) (T : ℕ) (m : Bool) (st : RunState) :
    runInputs (busScaleDrawing lanes m) T st (bsrJoin lanes m) =
      (List.range lanes.length).mapM fun i =>
        st[bsrScale m i]!.map fun x => x[0]?.getD (busScaleRunNone T) := by
  unfold runInputs
  rw [bsr_prim_join]
  simp only [bussifyPrim,Prim.arity]
  apply bsrMapM_congr
  intro i hi
  rw [bsr_drivers_join lanes m i (List.mem_range.mp hi)]
  simp [busScaleRunNone]
private theorem bsrInputs_out (lanes : List BusScaleLane) (T : ℕ) (m : Bool) (st : RunState) :
    runInputs (busScaleDrawing lanes m) T st (bsrOut lanes m) = (do
      let x ← st[bsrJoin lanes m]!
      pure [x[0]?.getD (busScaleRunNone T)]) := by
  simp [runInputs,bsr_prim_out,Prim.arity,bsr_drivers_out,busScaleRunNone]
  cases st[bsrJoin lanes m]! <;> rfl
private theorem bsrInputs_misco (lanes : List BusScaleLane) (T : ℕ) (st : RunState) :
    runInputs (busScaleDrawing lanes true) T st (bsrMisco lanes true) = (do
      let x ← st[1]!
      pure [x[0]?.getD (busScaleRunNone T)]) := by
  simp [runInputs,bsr_prim_misco,Prim.arity,bsr_drivers_misco,busScaleRunNone]
  cases st[1]! <;> rfl

private theorem bsrEquations (lanes : List BusScaleLane) (m : Bool)
    (ins : Array BusScaleRunStream) (T : ℕ) :
    RunEquations (busScaleDrawing lanes m) ins T (bsrTable lanes m ins T) := by
  intro i hi
  have hi' : i < (busScaleDrawing lanes m).blocks.length := by simpa using hi
  rcases bsr_cases lanes m i hi' with h | ⟨hm,h⟩ | h | ⟨q,hq,h⟩ | h | h | ⟨hm,h⟩
  · subst i
    refine ⟨[],bsrInputs_din lanes T m _,?_⟩
    rw [bsr_prim_din]
    have hv := (Array.getElem?_eq_some_iff.mp (bsrTable_din lanes m ins T)).choose_spec
    simpa [runBlockStreams,busScaleRunInput] using hv
  · subst m; subst i
    refine ⟨[],bsrInputs_misci lanes T _,?_⟩
    rw [bsr_prim_misci]
    have hv := (Array.getElem?_eq_some_iff.mp (bsrTable_misci lanes ins T)).choose_spec
    simpa [runBlockStreams,busScaleRunInput] using hv
  · subst i
    refine ⟨[busScaleRunInput ins T 0],?_,?_⟩
    · rw [bsrInputs_debus]
      have hv := (Array.getElem?_eq_some_iff.mp (bsrTable_din lanes m ins T)).choose_spec
      simp [hv]
    · rw [bsr_prim_debus]
      exact (Array.getElem?_eq_some_iff.mp (bsrTable_debus lanes m ins T)).choose_spec
  · subst i
    refine ⟨[(busScaleRunSplit lanes ins T)[q]?.getD (busScaleRunNone T)],?_,?_⟩
    · rw [bsrInputs_scale lanes T m q hq]
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bsrTable_debus]
    · rw [bsr_prim_scale lanes m q hq]
      have hv := (Array.getElem?_eq_some_iff.mp (bsrTable_scale lanes m ins T q hq)).choose_spec
      simpa [busScaleRunLane] using hv
  · subst i
    refine ⟨(List.range lanes.length).map (fun q => (busScaleRunLane lanes ins T q)[0]?.getD
      (busScaleRunNone T)),?_,?_⟩
    · rw [bsrInputs_join]
      apply bc_mapM_some
      intro q hq
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
        bsrTable_scale lanes m ins T q (List.mem_range.mp hq)]
    · rw [bsr_prim_join]
      exact (Array.getElem?_eq_some_iff.mp (bsrTable_join lanes m ins T)).choose_spec
  · subst i
    refine ⟨[(busScaleRunJoin lanes ins T)[0]?.getD (busScaleRunNone T)],?_,?_⟩
    · rw [bsrInputs_out]
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bsrTable_join]
    · rw [bsr_prim_out]
      exact (Array.getElem?_eq_some_iff.mp (bsrTable_out lanes m ins T)).choose_spec
  · subst m; subst i
    refine ⟨[busScaleRunInput ins T 1],?_,?_⟩
    · rw [bsrInputs_misco]
      have hv := (Array.getElem?_eq_some_iff.mp (bsrTable_misci lanes ins T)).choose_spec
      rw [getElem!_pos _ 1 (by simp [bsrTable]; omega)]
      simp [hv]
    · rw [bsr_prim_misco]
      exact (Array.getElem?_eq_some_iff.mp (bsrTable_misco lanes ins T)).choose_spec

private theorem bsrSchedule (lanes : List BusScaleLane) (m : Bool)
    (ins : Array BusScaleRunStream) (T : ℕ) :
    runSchedule (busScaleDrawing lanes m) ins T = (bsrTable lanes m ins T).map some := by
  let table := bsrTable lanes m ins T
  let states : ℕ → RunState := fun i => if i = 0 then
    Array.replicate (busScaleDrawing lanes m).blocks.length none else table.map some
  have hs := runSchedule_of_scans (busScaleDrawing lanes m) ins T 1 states
    (by omega) (by simp [states])
    (by
      intro i hi
      have hz : i = 0 := by omega
      subst i
      simpa [states,table] using runScan_of_topological (busScaleDrawing lanes m) ins T table
        (by simp [table]) (bsr_topological lanes m) (bsrEquations lanes m ins T)
        (by rw [bsr_length]; cases m <;> simp [bsrExtra]))
    (by simp [states,table])
    (by
      intro i hi
      change ((table.map some)[i]!).isSome = true
      rw [getElem!_pos _ i (by simpa [table] using hi)]
      simp)
  simpa [states,table] using hs

private theorem bsrFoldZeros (n z : ℕ) : (List.replicate n (0:ℕ)).foldl max z = z := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ] using ih

private def bsrDrawing (lanes : List BusScaleLane) (m : Bool) : Netlist BS where
  blocks := [(.din,.inport 1)] ++ (if m then [(.misci,.inport 2)] else []) ++
    [(.debus,bsrSplit lanes)] ++
    (List.range lanes.length).map (fun q => (.scale (q+1),.scale (bsrFactor lanes q))) ++
    [(.bussify,bussifyPrim lanes.length),(.dout,.outport 1)] ++
    (if m then [(.misco,.outport 2)] else [])
  wires := (busScaleDrawing lanes m).wires
  name := (busScaleDrawing lanes m).name

private theorem bsrDrawing_eq (lanes : List BusScaleLane) (m : Bool) :
    bsrDrawing lanes m = busScaleDrawing lanes m := by
  cases m <;> rfl

private theorem bsrCollect (lanes : List BusScaleLane) (T : ℕ) (m : Bool) (st : RunState) :
    runCollect (busScaleDrawing lanes m) T st =
      (if m then #[((st[bsrOut lanes m]!).bind (·[0]?)).getD (busScaleRunNone T),
        ((st[bsrMisco lanes m]!).bind (·[0]?)).getD (busScaleRunNone T)]
       else #[((st[bsrOut lanes m]!).bind (·[0]?)).getD (busScaleRunNone T)]) := by
  have hn : (List.range lanes.length).findIdx? (fun _ => false) = none := by
    apply List.findIdx?_eq_none_iff.mpr
    simp
  rw [← bsrDrawing_eq]
  cases m <;> simp [runCollect,bsrDrawing,bsrOut,bsrMisco,bsrExtra,
    busScaleRunNone,bsrSplit,debusPrim,bussifyPrim,
    List.map_map,Function.comp_def,List.findIdx?_cons,bsrFoldZeros,hn,Nat.add_comm]
  · have h1 : 1+(1+(lanes.length+1)) = lanes.length+3 := by omega
    rw [h1]
  · have h1 : 1+(1+(1+(lanes.length+1))) = lanes.length+4 := by omega
    have h2 : 1+(1+(1+(lanes.length+2))) = lanes.length+5 := by omega
    simp [show Array.range 2 = #[0,1] from rfl,h1,h2]

/-- The drawn graph's actual optimized runner equals the nested child streams. -/
theorem busScaleDrawing_run (lanes : List BusScaleLane) (m : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (busScaleDrawing lanes m).run ins T = busScaleRunStreams lanes m ins T := by
  rw [run_eq_schedule,bsrSchedule lanes m ins T,bsrCollect]
  cases m <;> simp [busScaleRunStreams,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    bsrTable_out,bsrTable_misco]

/-- Exact generated semantics for both real and complex expansion, both misc modes. -/
theorem busScale_sem (lanes : List BusScaleLane) (cmplx m : Bool)
    (hn : 0 < lanes.length) (fuel : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.sem fuel (busScale (busScaleParams lanes cmplx m)) ins T =
      busScaleRunStreams (busScaleExpanded lanes cmplx) m ins T := by
  rw [busScale_generate lanes cmplx m hn]
  exact busScaleDrawing_run _ m ins T

/-- The optional miscellaneous channel exactly copies the present or absent sample. -/
theorem busScale_sem_misc (lanes : List BusScaleLane) (cmplx : Bool)
    (hn : 0 < lanes.length) (fuel : ℕ) (ins : Array (Array (Option TV))) (T t : ℕ)
    (ht : t ≤ T) :
    ((Netlist.sem fuel (busScale (busScaleParams lanes cmplx true)) ins T)[1]?.bind (·[t]?)).getD none =
      (ins[1]?.bind (·[t]?)).getD none := by
  rw [busScale_sem lanes cmplx true hn fuel ins T]
  simp [busScaleRunStreams,busScaleRunInput,show t < T+1 by omega]

private theorem bsr_input_value (ins : Array BusScaleRunStream) (T k t : ℕ) (ht : t ≤ T) :
    (busScaleRunInput ins T k)[t]?.getD none = (ins[k]?.bind (·[t]?)).getD none := by
  simp [busScaleRunInput,show t < T+1 by omega]

private theorem bsr_inputs_valid (lanes : List BusScaleLane) (hv : ∀ l ∈ lanes, l.Valid) :
    ∀ a ∈ busScaleInputs lanes, a.Valid := by
  intro a ha
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha
  exact hv l hl

/-- One selected split field, including its declared type and masked raw bits. -/
private theorem bsr_split_value (lanes : List BusScaleLane) (hn : 0 < lanes.length)
    (hv : ∀ l ∈ lanes, l.Valid) (ins : Array BusScaleRunStream) (T t i : ℕ)
    (hi : i < lanes.length) (ht : t ≤ T) (v : TV)
    (hw : v.ty.w = (busScaleWidths lanes).sum)
    (hx : (ins[0]?.bind (·[t]?)).getD none = some v) :
    ((busScaleRunSplit lanes ins T)[i]?.bind (·[t]?)).getD none =
      some ⟨(lanes[i]'hi).input.ty,field (busScaleWidths lanes) v.bits i⟩ := by
  have hin : (#[busScaleRunInput ins T 0][0]?.bind (·[t]?)).getD none = some v := by
    simpa [bsr_input_value ins T 0 t ht] using hx
  simp only [busScaleRunSplit,bsrSplit,debusPrim,List.length_map]
  rw [run_lib_sample ins T _ _ 1 lanes.length _ _ i t hi]
  have h := busExpand_sem_value (busScaleInputs lanes) (by simpa [busScaleInputs] using hn)
    (bsr_inputs_valid lanes hv) i 64 T t (by simpa [busScaleInputs] using hi) ht
    _ v (by simpa [busScaleWidths,busExpandWidths,busScaleInputs,
      List.map_map,Function.comp_def] using hw) hin
  simpa [busExpandParams,busScaleInputs,busScaleWidths,busExpandWidths,BusExpandLane.ty,
    List.map_map,Function.comp_def,List.getElem?_eq_getElem hi] using h

/-- Exact type at an internal scale node; its bits remain the split input bits. -/
def busScaleRunLaneValue (lanes : List BusScaleLane) (x i : ℕ) : TV :=
  ⟨(lanes.getD i ⟨⟨0,0,false⟩,0⟩).scaledTy,field (busScaleWidths lanes) x i⟩

theorem busScaleRunLane_value (lanes : List BusScaleLane) (hn : 0 < lanes.length)
    (hv : ∀ l ∈ lanes, l.Valid) (ins : Array BusScaleRunStream) (T t i : ℕ)
    (hi : i < lanes.length) (ht : t ≤ T) (v : TV)
    (hw : v.ty.w = (busScaleWidths lanes).sum)
    (hx : (ins[0]?.bind (·[t]?)).getD none = some v) :
    ((busScaleRunLane lanes ins T i)[0]?.bind (·[t]?)).getD none =
      some (busScaleRunLaneValue lanes v.bits i) := by
  have hp : ((busScaleRunSplit lanes ins T)[i]?.getD (busScaleRunNone T))[t]?.getD none =
      some ⟨(lanes[i]'hi).input.ty,field (busScaleWidths lanes) v.bits i⟩ := by
    rw [busScaleRunNone,run_sample_default]
    exact bsr_split_value lanes hn hv ins T t i hi ht v hw hx
  simp [busScaleRunLane,runBlockStreams,Prim.stateful,Prim.latency,Prim.evalComb,
    show t < T+1 by omega,hp,busScaleRunLaneValue,BusScaleLane.scaledTy,BusExpandLane.ty,
    bsrFactor,List.getElem?_eq_getElem hi]

private theorem bsr_scaled_widths (lanes : List BusScaleLane) (x : ℕ) :
    (List.range lanes.length).map (fun i => (busScaleRunLaneValue lanes x i).ty.w) =
      busScaleWidths lanes := by
  apply List.ext_getElem
  · simp [busScaleWidths]
  · intro i hi hj
    have h : i < lanes.length := by simpa using hi
    simp [busScaleRunLaneValue,BusScaleLane.scaledTy,BusExpandLane.ty,busScaleWidths,
      List.getElem?_eq_getElem h]

private theorem bsr_scaled_fields (lanes : List BusScaleLane) (x : ℕ) :
    (List.range lanes.length).map (fun i =>
      ((busScaleRunLaneValue lanes x i).bits,(busScaleRunLaneValue lanes x i).ty.w)) =
      busFields (busScaleWidths lanes) x := by
  apply List.ext_getElem
  · simp [busFields,busScaleWidths]
  · intro i hi hj
    have h : i < lanes.length := by simpa using hi
    simp [busScaleRunLaneValue,BusScaleLane.scaledTy,BusExpandLane.ty,busFields,
      busScaleWidths,List.getElem?_eq_getElem h]

private theorem bsr_join_value (lanes : List BusScaleLane) (hn : 0 < lanes.length)
    (hv : ∀ l ∈ lanes, l.Valid) (ins : Array BusScaleRunStream) (T t : ℕ)
    (ht : t ≤ T) (v : TV) (hw : v.ty.w = (busScaleWidths lanes).sum)
    (hx : (ins[0]?.bind (·[t]?)).getD none = some v) :
    ((busScaleRunJoin lanes ins T)[0]?.bind (·[t]?)).getD none =
      some (busScaleOutput lanes v.bits) := by
  let xs := ((List.range lanes.length).map fun i =>
    (busScaleRunLane lanes ins T i)[0]?.getD (busScaleRunNone T)).toArray
  have hin : ∀ i < lanes.length, (xs[i]?.bind (·[t]?)).getD none =
      some (busScaleRunLaneValue lanes v.bits i) := by
    intro i hi
    simpa [xs,hi,busScaleRunNone,run_sample_default] using
      busScaleRunLane_value lanes hn hv ins T t i hi ht v hw hx
  simp only [busScaleRunJoin,bussifyPrim]
  rw [run_lib_sample ins T _ _ lanes.length 1 _ _ 0 t (by omega)]
  have h := busCreate_sem_value lanes.length hn 64 T t xs
    (busScaleRunLaneValue lanes v.bits) ht hin
  simpa [xs,bsr_scaled_widths,bsr_scaled_fields,concat_busFields,busScaleOutput,
    List.map_map,Function.comp_def] using h

/-- At every present current input, the actual parent runner returns packed low bits.
The claim also holds with earlier samples absent or changing type. -/
theorem busScale_sem_value (lanes : List BusScaleLane) (cmplx m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (fuel T t : ℕ) (ins : Array BusScaleRunStream) (v : TV)
    (ht : t ≤ T) (hw : v.ty.w = (busScaleWidths (busScaleExpanded lanes cmplx)).sum)
    (hx : (ins[0]?.bind (·[t]?)).getD none = some v) :
    ((Netlist.sem fuel (busScale (busScaleParams lanes cmplx m)) ins T)[0]?.bind (·[t]?)).getD none =
      some (busScaleOutput (busScaleExpanded lanes cmplx) v.bits) := by
  rw [busScale_sem lanes cmplx m hn fuel ins T]
  have hne : 0 < (busScaleExpanded lanes cmplx).length := by
    cases cmplx with
    | false => exact hn
    | true => simp [busScaleExpanded,List.length_flatMap]; omega
  have hval : ∀ l ∈ busScaleExpanded lanes cmplx, l.Valid := by
    cases cmplx with
    | false => exact hv
    | true =>
      intro l hl
      simp [busScaleExpanded] at hl
      exact hv l hl
  cases m <;> simpa [busScaleRunStreams,busScaleRunNone,run_sample_default] using
    bsr_join_value (busScaleExpanded lanes cmplx) hne hval ins T t ht v hw hx

/-- Every physical output field equals the corresponding current input field. -/
theorem busScale_sem_field (lanes : List BusScaleLane) (cmplx m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (fuel T t i : ℕ) (ins : Array BusScaleRunStream) (v : TV)
    (ht : t ≤ T) (hi : i < (busScaleExpanded lanes cmplx).length)
    (hw : v.ty.w = (busScaleWidths (busScaleExpanded lanes cmplx)).sum)
    (hx : (ins[0]?.bind (·[t]?)).getD none = some v) :
    (((Netlist.sem fuel (busScale (busScaleParams lanes cmplx m)) ins T)[0]?.bind (·[t]?)).getD none).map
      (fun z => field (busScaleWidths (busScaleExpanded lanes cmplx)) z.bits i) =
      some (field (busScaleWidths (busScaleExpanded lanes cmplx)) v.bits i) := by
  rw [busScale_sem_value lanes cmplx m hn hv fuel T t ins v ht hw hx]
  simp [busScaleOutput_field _ _ _ hi]


end Casper.Blocks
