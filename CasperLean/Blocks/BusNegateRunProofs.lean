/- Actual runner bridge for generated bus_negate. -/
import CasperLean.Blocks.BusNegateEvalProofs
import CasperLean.Core.AcyclicRunLemmas
import CasperLean.Core.RunScheduleLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

private def bnrExtra (m : Bool) : ℕ := if m then 1 else 0
private def bnrDebus (m : Bool) : ℕ := 1 + bnrExtra m
private def bnrNeg (m : Bool) (i : ℕ) : ℕ := 2 + bnrExtra m + i
private def bnrDmisc (lanes : List BusNegateLane) (m : Bool) : ℕ := 2 + bnrExtra m + lanes.length
private def bnrJoin (lanes : List BusNegateLane) (m : Bool) : ℕ := 2 + 2*bnrExtra m + lanes.length
private def bnrOut (lanes : List BusNegateLane) (m : Bool) : ℕ := 3 + 2*bnrExtra m + lanes.length
private def bnrMisco (lanes : List BusNegateLane) (m : Bool) : ℕ := 4 + 2*bnrExtra m + lanes.length

@[simp] private theorem bnr_length (lanes : List BusNegateLane) (L : ℕ) (m : Bool) :
    (busNegateDrawing lanes L m).blocks.length = 4 + 3*bnrExtra m + lanes.length := by
  cases m <;> simp [busNegateDrawing,bnrExtra] <;> omega

private theorem bnr_get_din (lanes : List BusNegateLane) (L : ℕ) (m : Bool) :
    (busNegateDrawing lanes L m).blocks[0]? = some (.din,.inport 1) := by
  cases m <;> simp [busNegateDrawing]
private theorem bnr_get_misci (lanes : List BusNegateLane) (L : ℕ) :
    (busNegateDrawing lanes L true).blocks[1]? = some (.misci,.inport 2) := by
  simp [busNegateDrawing]
private theorem bnr_get_debus (lanes : List BusNegateLane) (L : ℕ) (m : Bool) :
    (busNegateDrawing lanes L m).blocks[bnrDebus m]? = some (.debus,busNegateDebus lanes) := by
  cases m <;> simp [busNegateDrawing,bnrDebus,bnrExtra]
private theorem bnr_get_neg (lanes : List BusNegateLane) (L : ℕ) (m : Bool) (i : ℕ)
    (hi : i < lanes.length) :
    (busNegateDrawing lanes L m).blocks[bnrNeg m i]? = some
      (.neg (i+1),.negate (lanes[i]'hi).width (lanes[i]'hi).bp (lanes[i]'hi).overflow L) := by
  cases m <;> simp [busNegateDrawing,bnrNeg,bnrExtra,Nat.add_comm]
  all_goals rw [List.getElem?_append_left (by simpa using hi)]
  all_goals simp [hi]
private theorem bnr_get_dmisc (lanes : List BusNegateLane) (L : ℕ) :
    (busNegateDrawing lanes L true).blocks[bnrDmisc lanes true]? = some (.dmisc,.delay L false) := by
  simp [busNegateDrawing,bnrDmisc,bnrExtra,Nat.add_comm]
private theorem bnr_get_join (lanes : List BusNegateLane) (L : ℕ) (m : Bool) :
    (busNegateDrawing lanes L m).blocks[bnrJoin lanes m]? = some (.bussify,bussifyPrim lanes.length) := by
  cases m <;> simp [busNegateDrawing,bnrJoin,bnrExtra,Nat.add_comm]
private theorem bnr_get_out (lanes : List BusNegateLane) (L : ℕ) (m : Bool) :
    (busNegateDrawing lanes L m).blocks[bnrOut lanes m]? = some (.dout,.outport 1) := by
  cases m <;> simp [busNegateDrawing,bnrOut,bnrExtra,Nat.add_comm]
private theorem bnr_get_misco (lanes : List BusNegateLane) (L : ℕ) :
    (busNegateDrawing lanes L true).blocks[bnrMisco lanes true]? = some (.misco,.outport 2) := by
  simp [busNegateDrawing,bnrMisco,bnrExtra,Nat.add_comm]

private theorem bnr_nodup (lanes : List BusNegateLane) (L : ℕ) (m : Bool) :
    ((busNegateDrawing lanes L m).blocks.map Prod.fst).Nodup := by
  have hinj : Function.Injective (fun i : ℕ => BN.neg (i+1)) := by
    intro i j h
    have h' := BN.neg.inj h
    omega
  have hn : ((List.range lanes.length).map (fun i => BN.neg (i+1))).Nodup :=
    List.Nodup.map hinj List.nodup_range
  cases m <;> simp [busNegateDrawing,List.map_append,List.map_map,Function.comp_def,
    List.nodup_append,hn]

private theorem bnr_find (lanes : List BusNegateLane) (L : ℕ) (m : Bool)
    (i : ℕ) (v : BN × Prim) (hget : (busNegateDrawing lanes L m).blocks[i]? = some v) :
    (busNegateDrawing lanes L m).blocks.toArray.findIdx? (fun b => b.1 = v.1) = some i := by
  obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp hget
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simpa using hi, ?_, ?_⟩
  · simp [List.getElem_toArray,he]
  · intro j hj hjmatch
    have hj' : j < (busNegateDrawing lanes L m).blocks.length := by omega
    have hjEq : ((busNegateDrawing lanes L m).blocks[j]'hj').1 = v.1 := by
      simpa [List.getElem_toArray] using hjmatch
    have hids : (((busNegateDrawing lanes L m).blocks.map Prod.fst)[j]'(by simpa using hj')) =
        (((busNegateDrawing lanes L m).blocks.map Prod.fst)[i]'(by simpa using hi)) := by
      simpa [List.getElem_map,he] using hjEq
    have : j = i := (bnr_nodup lanes L m).getElem_inj_iff.mp hids
    omega

private theorem bnr_find_din (lanes : List BusNegateLane) (L : ℕ) (m : Bool) :
    (busNegateDrawing lanes L m).blocks.toArray.findIdx? (fun b => b.1 = .din) = some 0 := by
  exact bnr_find lanes L m 0 _ (bnr_get_din lanes L m)
private theorem bnr_find_misci (lanes : List BusNegateLane) (L : ℕ) :
    (busNegateDrawing lanes L true).blocks.toArray.findIdx? (fun b => b.1 = .misci) = some 1 := by
  exact bnr_find lanes L true 1 _ (bnr_get_misci lanes L)
private theorem bnr_find_debus (lanes : List BusNegateLane) (L : ℕ) (m : Bool) :
    (busNegateDrawing lanes L m).blocks.toArray.findIdx? (fun b => b.1 = .debus) = some (bnrDebus m) := by
  exact bnr_find lanes L m _ _ (bnr_get_debus lanes L m)
private theorem bnr_find_neg (lanes : List BusNegateLane) (L : ℕ) (m : Bool) (i : ℕ) (hi : i < lanes.length) :
    (busNegateDrawing lanes L m).blocks.toArray.findIdx? (fun b => b.1 = .neg (i+1)) = some (bnrNeg m i) := by
  exact bnr_find lanes L m _ _ (bnr_get_neg lanes L m i hi)
private theorem bnr_find_dmisc (lanes : List BusNegateLane) (L : ℕ) :
    (busNegateDrawing lanes L true).blocks.toArray.findIdx? (fun b => b.1 = .dmisc) = some (bnrDmisc lanes true) := by
  exact bnr_find lanes L true _ _ (bnr_get_dmisc lanes L)
private theorem bnr_find_join (lanes : List BusNegateLane) (L : ℕ) (m : Bool) :
    (busNegateDrawing lanes L m).blocks.toArray.findIdx? (fun b => b.1 = .bussify) = some (bnrJoin lanes m) := by
  exact bnr_find lanes L m _ _ (bnr_get_join lanes L m)

private theorem bnr_prim_din (lanes : List BusNegateLane) (L : ℕ) (m : Bool) :
    runPrim (busNegateDrawing lanes L m) 0 = .inport 1 := by
  cases m <;> simp [runPrim,busNegateDrawing]
private theorem bnr_prim_misci (lanes : List BusNegateLane) (L : ℕ) :
    runPrim (busNegateDrawing lanes L true) 1 = .inport 2 := by
  simp [runPrim,busNegateDrawing]
private theorem bnr_prim_debus (lanes : List BusNegateLane) (L : ℕ) (m : Bool) :
    runPrim (busNegateDrawing lanes L m) (bnrDebus m) = busNegateDebus lanes := by
  cases m <;> simp [runPrim,busNegateDrawing,bnrDebus,bnrExtra]
private theorem bnr_prim_neg (lanes : List BusNegateLane) (L : ℕ) (m : Bool) (i : ℕ) (hi : i < lanes.length) :
    runPrim (busNegateDrawing lanes L m) (bnrNeg m i) =
      .negate (lanes[i]'hi).width (lanes[i]'hi).bp (lanes[i]'hi).overflow L := by
  simp [runPrim,bnr_get_neg lanes L m i hi]
private theorem bnr_prim_dmisc (lanes : List BusNegateLane) (L : ℕ) :
    runPrim (busNegateDrawing lanes L true) (bnrDmisc lanes true) = .delay L false := by
  simp [runPrim,bnr_get_dmisc lanes L]
private theorem bnr_prim_join (lanes : List BusNegateLane) (L : ℕ) (m : Bool) :
    runPrim (busNegateDrawing lanes L m) (bnrJoin lanes m) = bussifyPrim lanes.length := by
  simp [runPrim,bnr_get_join lanes L m]
private theorem bnr_prim_out (lanes : List BusNegateLane) (L : ℕ) (m : Bool) :
    runPrim (busNegateDrawing lanes L m) (bnrOut lanes m) = .outport 1 := by
  simp [runPrim,bnr_get_out lanes L m]
private theorem bnr_prim_misco (lanes : List BusNegateLane) (L : ℕ) :
    runPrim (busNegateDrawing lanes L true) (bnrMisco lanes true) = .outport 2 := by
  simp [runPrim,bnr_get_misco lanes L]

private theorem bnr_drivers_din (lanes : List BusNegateLane) (L : ℕ) (m : Bool) :
    ((runDrivers (busNegateDrawing lanes L m))[0]!) = #[] := by
  cases m <;> simp [runDrivers,busNegateDrawing,Prim.arity]
private theorem bnr_drivers_misci (lanes : List BusNegateLane) (L : ℕ) :
    ((runDrivers (busNegateDrawing lanes L true))[1]!) = #[] := by
  simp [runDrivers,busNegateDrawing,Prim.arity]
private theorem bnr_drivers_debus (lanes : List BusNegateLane) (L : ℕ) (m : Bool) :
    ((runDrivers (busNegateDrawing lanes L m))[bnrDebus m]!) = #[some (0,1)] := by
  have hf : (busNegateDrawing lanes L m).blocks.findIdx? (fun b => b.1 = .din) = some 0 := by
    simpa using bnr_find_din lanes L m
  simp [runDrivers,bnr_get_debus lanes L m,bn_driver_debus lanes L m,hf,
    busNegateDebus,Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bnr_drivers_neg (lanes : List BusNegateLane) (L : ℕ) (m : Bool) (i : ℕ) (hi : i < lanes.length) :
    ((runDrivers (busNegateDrawing lanes L m))[bnrNeg m i]!) = #[some (bnrDebus m,i+1)] := by
  have hf : (busNegateDrawing lanes L m).blocks.findIdx? (fun b => b.1 = .debus) = some (bnrDebus m) := by
    simpa using bnr_find_debus lanes L m
  simp [runDrivers,bnr_get_neg lanes L m i hi,bn_driver_neg lanes L m i hi,hf,
    Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bnr_drivers_dmisc (lanes : List BusNegateLane) (L : ℕ) :
    ((runDrivers (busNegateDrawing lanes L true))[bnrDmisc lanes true]!) = #[some (1,1)] := by
  have hf : (busNegateDrawing lanes L true).blocks.findIdx? (fun b => b.1 = .misci) = some 1 := by
    simpa using bnr_find_misci lanes L
  simp [runDrivers,bnr_get_dmisc lanes L,bn_driver_dmisc lanes L,hf,
    Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bnr_drivers_join (lanes : List BusNegateLane) (L : ℕ) (m : Bool) (i : ℕ) (hi : i < lanes.length) :
    (((runDrivers (busNegateDrawing lanes L m))[bnrJoin lanes m]!)[i]?).getD none =
      some (bnrNeg m i,1) := by
  have hf : (busNegateDrawing lanes L m).blocks.findIdx? (fun b => b.1 = .neg (i+1)) = some (bnrNeg m i) := by
    simpa using bnr_find_neg lanes L m i hi
  simp [runDrivers,bnr_get_join lanes L m,bn_driver_bussify lanes L m i hi,hf,
    bussifyPrim,Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,hi]
private theorem bnr_drivers_out (lanes : List BusNegateLane) (L : ℕ) (m : Bool) :
    ((runDrivers (busNegateDrawing lanes L m))[bnrOut lanes m]!) = #[some (bnrJoin lanes m,1)] := by
  have hf : (busNegateDrawing lanes L m).blocks.findIdx? (fun b => b.1 = .bussify) = some (bnrJoin lanes m) := by
    simpa using bnr_find_join lanes L m
  simp [runDrivers,bnr_get_out lanes L m,bn_driver_dout lanes L m,hf,
    Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bnr_drivers_misco (lanes : List BusNegateLane) (L : ℕ) :
    ((runDrivers (busNegateDrawing lanes L true))[bnrMisco lanes true]!) = #[some (bnrDmisc lanes true,1)] := by
  have hf : (busNegateDrawing lanes L true).blocks.findIdx? (fun b => b.1 = .dmisc) = some (bnrDmisc lanes true) := by
    simpa using bnr_find_dmisc lanes L
  simp [runDrivers,bnr_get_misco lanes L,bn_driver_misco lanes L,hf,
    Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]

private theorem bnr_cases (lanes : List BusNegateLane) (L : ℕ) (m : Bool) (i : ℕ)
    (hi : i < (busNegateDrawing lanes L m).blocks.length) :
    i = 0 ∨ (m = true ∧ i = 1) ∨ i = bnrDebus m ∨
      (∃ q, q < lanes.length ∧ i = bnrNeg m q) ∨
      (m = true ∧ i = bnrDmisc lanes m) ∨ i = bnrJoin lanes m ∨
      i = bnrOut lanes m ∨ (m = true ∧ i = bnrMisco lanes m) := by
  rw [bnr_length] at hi
  cases m with
  | false =>
    simp only [bnrExtra,Bool.false_eq_true,ite_false,Nat.mul_zero,add_zero] at hi
    simp only [Bool.false_eq_true,false_and,false_or,bnrDebus,bnrNeg,bnrJoin,bnrOut,
      bnrExtra,ite_false,Nat.mul_zero,add_zero,or_false]
    by_cases h0 : i = 0
    · exact Or.inl h0
    · by_cases h1 : i = 1
      · exact Or.inr (Or.inl h1)
      · by_cases hq : i < 2+lanes.length
        · exact Or.inr (Or.inr (Or.inl ⟨i-2,by omega,by omega⟩))
        · have hf : i = 2+lanes.length ∨ i = 3+lanes.length := by omega
          exact Or.inr (Or.inr (Or.inr hf))
  | true =>
    simp only [bnrExtra,ite_true,Nat.mul_one] at hi
    simp only [true_and,bnrDebus,bnrNeg,bnrDmisc,bnrJoin,bnrOut,bnrMisco,bnrExtra,
      ite_true,Nat.mul_one]
    by_cases h0 : i = 0
    · exact Or.inl h0
    · by_cases h1 : i = 1
      · exact Or.inr (Or.inl h1)
      · by_cases h2 : i = 1+1
        · exact Or.inr (Or.inr (Or.inl h2))
        · by_cases hq : i < 2+1+lanes.length
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i-3,by omega,by omega⟩)))
          · have hf : i = 2+1+lanes.length ∨ i = 2+2+lanes.length ∨
                i = 3+2+lanes.length ∨ i = 4+2+lanes.length := by omega
            exact Or.inr (Or.inr (Or.inr (Or.inr hf)))

private abbrev BnrStream := Array (Option TV)
private abbrev BnrOutputs := Array BnrStream
private def bnrNone (T : ℕ) : BnrStream := Array.replicate (T+1) none
private def bnrInput (ins : Array BnrStream) (T k : ℕ) : BnrStream :=
  (List.range (T+1)).toArray.map fun t => (ins[k]?.bind (·[t]?)).getD none
private def bnrSplitStream (lanes : List BusNegateLane) (ins : Array BnrStream) (T : ℕ) : BnrOutputs :=
  runBlockStreams ins T (busNegateDebus lanes) [bnrInput ins T 0]
private def bnrPart (lanes : List BusNegateLane) (ins : Array BnrStream) (T i : ℕ) : BnrStream :=
  (bnrSplitStream lanes ins T)[i]?.getD (bnrNone T)
private def bnrNegResult (lanes : List BusNegateLane) (L : ℕ) (ins : Array BnrStream) (T i : ℕ) : BnrOutputs :=
  let l := lanes.getD i ⟨0,0,.wrap⟩
  runBlockStreams ins T (.negate l.width l.bp l.overflow L) [bnrPart lanes ins T i]
private def bnrNegStream (lanes : List BusNegateLane) (L : ℕ) (ins : Array BnrStream) (T i : ℕ) : BnrStream :=
  (bnrNegResult lanes L ins T i)[0]?.getD (bnrNone T)
private def bnrJoinResult (lanes : List BusNegateLane) (L : ℕ) (ins : Array BnrStream) (T : ℕ) : BnrOutputs :=
  runBlockStreams ins T (bussifyPrim lanes.length)
    ((List.range lanes.length).map (bnrNegStream lanes L ins T))
private def bnrJoinStream (lanes : List BusNegateLane) (L : ℕ) (ins : Array BnrStream) (T : ℕ) : BnrStream :=
  (bnrJoinResult lanes L ins T)[0]?.getD (bnrNone T)
private def bnrMiscResult (L : ℕ) (ins : Array BnrStream) (T : ℕ) : BnrOutputs :=
  runBlockStreams ins T (.delay L false) [bnrInput ins T 1]
private def bnrMiscStream (L : ℕ) (ins : Array BnrStream) (T : ℕ) : BnrStream :=
  (bnrMiscResult L ins T)[0]?.getD (bnrNone T)

private def bnrNode (lanes : List BusNegateLane) (L : ℕ) (ins : Array BnrStream) (T : ℕ) : BN → BnrOutputs
  | .din => #[bnrInput ins T 0]
  | .misci => #[bnrInput ins T 1]
  | .debus => bnrSplitStream lanes ins T
  | .neg k => bnrNegResult lanes L ins T (k-1)
  | .dmisc => bnrMiscResult L ins T
  | .bussify => bnrJoinResult lanes L ins T
  | .dout => #[bnrJoinStream lanes L ins T]
  | .misco => #[bnrMiscStream L ins T]
private def bnrTable (lanes : List BusNegateLane) (L : ℕ) (m : Bool) (ins : Array BnrStream) (T : ℕ) : Array BnrOutputs :=
  (busNegateDrawing lanes L m).blocks.toArray.map fun b => bnrNode lanes L ins T b.1
@[simp] private theorem bnrTable_size (lanes : List BusNegateLane) (L : ℕ) (m : Bool) (ins : Array BnrStream) (T : ℕ) :
    (bnrTable lanes L m ins T).size = (busNegateDrawing lanes L m).blocks.length := by
  simp [bnrTable]

private theorem bnrTable_din (lanes : List BusNegateLane) (L : ℕ) (m : Bool) (ins : Array BnrStream) (T : ℕ) :
    (bnrTable lanes L m ins T)[0]? = some #[bnrInput ins T 0] := by
  cases m <;> simp [bnrTable,bnrNode,busNegateDrawing]
private theorem bnrTable_misci (lanes : List BusNegateLane) (L : ℕ) (ins : Array BnrStream) (T : ℕ) :
    (bnrTable lanes L true ins T)[1]? = some #[bnrInput ins T 1] := by
  simp [bnrTable,bnrNode,busNegateDrawing]
private theorem bnrTable_debus (lanes : List BusNegateLane) (L : ℕ) (m : Bool) (ins : Array BnrStream) (T : ℕ) :
    (bnrTable lanes L m ins T)[bnrDebus m]? = some (bnrSplitStream lanes ins T) := by
  cases m <;> simp [bnrTable,bnrNode,busNegateDrawing,bnrDebus,bnrExtra]
private theorem bnrTable_neg (lanes : List BusNegateLane) (L : ℕ) (m : Bool) (ins : Array BnrStream) (T i : ℕ)
    (hi : i < lanes.length) : (bnrTable lanes L m ins T)[bnrNeg m i]? = some (bnrNegResult lanes L ins T i) := by
  simp [bnrTable,bnrNode,bnr_get_neg lanes L m i hi]
private theorem bnrTable_dmisc (lanes : List BusNegateLane) (L : ℕ) (ins : Array BnrStream) (T : ℕ) :
    (bnrTable lanes L true ins T)[bnrDmisc lanes true]? = some (bnrMiscResult L ins T) := by
  simp [bnrTable,bnrNode,bnr_get_dmisc lanes L]
private theorem bnrTable_join (lanes : List BusNegateLane) (L : ℕ) (m : Bool) (ins : Array BnrStream) (T : ℕ) :
    (bnrTable lanes L m ins T)[bnrJoin lanes m]? = some (bnrJoinResult lanes L ins T) := by
  simp [bnrTable,bnrNode,bnr_get_join lanes L m]
private theorem bnrTable_out (lanes : List BusNegateLane) (L : ℕ) (m : Bool) (ins : Array BnrStream) (T : ℕ) :
    (bnrTable lanes L m ins T)[bnrOut lanes m]? = some #[bnrJoinStream lanes L ins T] := by
  simp [bnrTable,bnrNode,bnr_get_out lanes L m]
private theorem bnrTable_misco (lanes : List BusNegateLane) (L : ℕ) (ins : Array BnrStream) (T : ℕ) :
    (bnrTable lanes L true ins T)[bnrMisco lanes true]? = some #[bnrMiscStream L ins T] := by
  simp [bnrTable,bnrNode,bnr_get_misco lanes L]

private theorem bnrInputs_din (lanes : List BusNegateLane) (L T : ℕ) (m : Bool) (st : RunState) :
    runInputs (busNegateDrawing lanes L m) T st 0 = some [] := by
  simp [runInputs,bnr_prim_din,Prim.arity]
private theorem bnrInputs_misci (lanes : List BusNegateLane) (L T : ℕ) (st : RunState) :
    runInputs (busNegateDrawing lanes L true) T st 1 = some [] := by
  simp [runInputs,bnr_prim_misci,Prim.arity]
private theorem bnrInputs_debus (lanes : List BusNegateLane) (L T : ℕ) (m : Bool) (st : RunState) :
    runInputs (busNegateDrawing lanes L m) T st (bnrDebus m) = (do
      let x ← st[0]!
      pure [x[0]?.getD (bnrNone T)]) := by
  simp [runInputs,bnr_prim_debus,busNegateDebus,Prim.arity,bnr_drivers_debus,
    bnrNone]
  cases st[0]! <;> rfl
private theorem bnrInputs_neg (lanes : List BusNegateLane) (L T : ℕ) (m : Bool) (i : ℕ) (hi : i < lanes.length) (st : RunState) :
    runInputs (busNegateDrawing lanes L m) T st (bnrNeg m i) = (do
      let x ← st[bnrDebus m]!
      pure [x[i]?.getD (bnrNone T)]) := by
  simp [runInputs,bnr_prim_neg lanes L m i hi,Prim.arity,bnr_drivers_neg lanes L m i hi,
    bnrNone]
  cases st[bnrDebus m]! <;> rfl
private theorem bnrInputs_dmisc (lanes : List BusNegateLane) (L T : ℕ) (st : RunState) :
    runInputs (busNegateDrawing lanes L true) T st (bnrDmisc lanes true) = (do
      let x ← st[1]!
      pure [x[0]?.getD (bnrNone T)]) := by
  simp [runInputs,bnr_prim_dmisc,Prim.arity,bnr_drivers_dmisc,bnrNone]
  cases st[1]! <;> rfl
private theorem bnrMapM_congr {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ a ∈ xs, f a = g a) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.mapM_cons,List.mapM_cons,h a (by simp),
      ih (fun x hx => h x (by simp [hx]))]

private theorem bnrInputs_join (lanes : List BusNegateLane) (L T : ℕ) (m : Bool) (st : RunState) :
    runInputs (busNegateDrawing lanes L m) T st (bnrJoin lanes m) =
      (List.range lanes.length).mapM fun i =>
        st[bnrNeg m i]!.map fun x => x[0]?.getD (bnrNone T) := by
  unfold runInputs
  rw [bnr_prim_join]
  simp only [bussifyPrim,Prim.arity]
  apply bnrMapM_congr
  intro i hi
  rw [bnr_drivers_join lanes L m i (List.mem_range.mp hi)]
  simp [bnrNone]
private theorem bnrInputs_out (lanes : List BusNegateLane) (L T : ℕ) (m : Bool) (st : RunState) :
    runInputs (busNegateDrawing lanes L m) T st (bnrOut lanes m) = (do
      let x ← st[bnrJoin lanes m]!
      pure [x[0]?.getD (bnrNone T)]) := by
  simp [runInputs,bnr_prim_out,Prim.arity,bnr_drivers_out,bnrNone]
  cases st[bnrJoin lanes m]! <;> rfl
private theorem bnrInputs_misco (lanes : List BusNegateLane) (L T : ℕ) (st : RunState) :
    runInputs (busNegateDrawing lanes L true) T st (bnrMisco lanes true) = (do
      let x ← st[bnrDmisc lanes true]!
      pure [x[0]?.getD (bnrNone T)]) := by
  simp [runInputs,bnr_prim_misco,Prim.arity,bnr_drivers_misco,bnrNone]
  cases st[bnrDmisc lanes true]! <;> rfl

private theorem bnr_topological (lanes : List BusNegateLane) (L : ℕ) (m : Bool) :
    RunTopological (busNegateDrawing lanes L m) := by
  intro i hi j hj src port hd
  rcases bnr_cases lanes L m i hi with h | ⟨hm,h⟩ | h | ⟨q,hq,h⟩ |
    ⟨hm,h⟩ | h | h | ⟨hm,h⟩
  · subst i; simp [bnr_prim_din,Prim.arity] at hj
  · subst m; subst i; simp [bnr_prim_misci,Prim.arity] at hj
  · subst i
    rw [bnr_drivers_debus lanes L m] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; cases m <;> simp [bnrDebus,bnrExtra]
    | succ j => simp at hd
  · subst i
    rw [bnr_drivers_neg lanes L m q hq] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; cases m <;> simp [bnrDebus,bnrNeg,bnrExtra] <;> omega
    | succ j => simp at hd
  · subst m; subst i
    rw [bnr_drivers_dmisc lanes L] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; simp [bnrDmisc,bnrExtra]; omega
    | succ j => simp at hd
  · subst i
    have hj' : j < lanes.length := by simpa [bnr_prim_join,bussifyPrim,Prim.arity] using hj
    rw [bnr_drivers_join lanes L m j hj'] at hd
    obtain ⟨rfl,rfl⟩ := Option.some.inj hd
    cases m <;> simp [bnrNeg,bnrJoin,bnrExtra] <;> omega
  · subst i
    rw [bnr_drivers_out lanes L m] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; cases m <;> simp [bnrJoin,bnrOut,bnrExtra]
    | succ j => simp at hd
  · subst m; subst i
    rw [bnr_drivers_misco lanes L] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; simp [bnrDmisc,bnrMisco,bnrExtra]
    | succ j => simp at hd

private def bnrState (lanes : List BusNegateLane) (L : ℕ) (m : Bool)
    (ins : Array BnrStream) (T : ℕ) : RunState := (bnrTable lanes L m ins T).map some

private theorem bnrEquations (lanes : List BusNegateLane) (L : ℕ) (m : Bool)
    (ins : Array BnrStream) (T : ℕ) :
    RunEquations (busNegateDrawing lanes L m) ins T (bnrTable lanes L m ins T) := by
  intro i hi
  have hi' : i < (busNegateDrawing lanes L m).blocks.length := by simpa using hi
  rcases bnr_cases lanes L m i hi' with h | ⟨hm,h⟩ | h | ⟨q,hq,h⟩ |
    ⟨hm,h⟩ | h | h | ⟨hm,h⟩
  · subst i
    refine ⟨[],bnrInputs_din lanes L T m _,?_⟩
    rw [bnr_prim_din]
    have hv := (Array.getElem?_eq_some_iff.mp (bnrTable_din lanes L m ins T)).choose_spec
    simpa [runBlockStreams,bnrInput] using hv
  · subst m; subst i
    refine ⟨[],bnrInputs_misci lanes L T _,?_⟩
    rw [bnr_prim_misci]
    have hv := (Array.getElem?_eq_some_iff.mp (bnrTable_misci lanes L ins T)).choose_spec
    simpa [runBlockStreams,bnrInput] using hv
  · subst i
    refine ⟨[bnrInput ins T 0],?_,?_⟩
    · rw [bnrInputs_debus]
      have hv := (Array.getElem?_eq_some_iff.mp (bnrTable_din lanes L m ins T)).choose_spec
      simp [hv]
    · rw [bnr_prim_debus]
      exact (Array.getElem?_eq_some_iff.mp (bnrTable_debus lanes L m ins T)).choose_spec
  · subst i
    refine ⟨[bnrPart lanes ins T q],?_,?_⟩
    · rw [bnrInputs_neg lanes L T m q hq]
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
        bnrTable_debus,bnrPart]
    · rw [bnr_prim_neg lanes L m q hq]
      have hv := (Array.getElem?_eq_some_iff.mp (bnrTable_neg lanes L m ins T q hq)).choose_spec
      simpa [bnrNegResult,List.getElem?_eq_getElem hq] using hv
  · subst m; subst i
    refine ⟨[bnrInput ins T 1],?_,?_⟩
    · rw [bnrInputs_dmisc]
      have hv := (Array.getElem?_eq_some_iff.mp (bnrTable_misci lanes L ins T)).choose_spec
      rw [getElem!_pos _ 1 (by simp [bnrExtra]; omega)]
      simp [hv]
    · rw [bnr_prim_dmisc]
      exact (Array.getElem?_eq_some_iff.mp (bnrTable_dmisc lanes L ins T)).choose_spec
  · subst i
    refine ⟨(List.range lanes.length).map (bnrNegStream lanes L ins T),?_,?_⟩
    · rw [bnrInputs_join]
      apply bc_mapM_some
      intro q hq
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
        bnrTable_neg lanes L m ins T q (List.mem_range.mp hq),bnrNegStream]
    · rw [bnr_prim_join]
      exact (Array.getElem?_eq_some_iff.mp (bnrTable_join lanes L m ins T)).choose_spec
  · subst i
    refine ⟨[bnrJoinStream lanes L ins T],?_,?_⟩
    · rw [bnrInputs_out]
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bnrTable_join,bnrJoinStream]
    · rw [bnr_prim_out]
      exact (Array.getElem?_eq_some_iff.mp (bnrTable_out lanes L m ins T)).choose_spec
  · subst m; subst i
    refine ⟨[bnrMiscStream L ins T],?_,?_⟩
    · rw [bnrInputs_misco]
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bnrTable_dmisc,bnrMiscStream]
    · rw [bnr_prim_misco]
      exact (Array.getElem?_eq_some_iff.mp (bnrTable_misco lanes L ins T)).choose_spec

private theorem bnrSchedule (lanes : List BusNegateLane) (L : ℕ) (m : Bool)
    (ins : Array BnrStream) (T : ℕ) :
    runSchedule (busNegateDrawing lanes L m) ins T = (bnrTable lanes L m ins T).map some := by
  let table := bnrTable lanes L m ins T
  let states : ℕ → RunState := fun i => if i = 0 then
    Array.replicate (busNegateDrawing lanes L m).blocks.length none else table.map some
  have hs := runSchedule_of_scans (busNegateDrawing lanes L m) ins T 1 states
    (by omega) (by simp [states])
    (by
      intro i hi
      have hz : i = 0 := by omega
      subst i
      simpa [states,table] using runScan_of_topological (busNegateDrawing lanes L m) ins T table
        (by simp [table]) (bnr_topological lanes L m) (bnrEquations lanes L m ins T)
        (by rw [bnr_length]; cases m <;> simp [bnrExtra]))
    (by simp [states,table])
    (by
      intro i hi
      change ((table.map some)[i]!).isSome = true
      rw [getElem!_pos _ i (by simpa [table] using hi)]
      simp)
  simpa [states,table] using hs

private theorem bnrFoldZeros (n z : ℕ) : (List.replicate n (0:ℕ)).foldl max z = z := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ] using ih

private theorem bnrCollect (lanes : List BusNegateLane) (L T : ℕ) (m : Bool) (st : RunState) :
    runCollect (busNegateDrawing lanes L m) T st =
      (if m then #[((st[bnrOut lanes m]!).bind (·[0]?)).getD (bnrNone T),
        ((st[bnrMisco lanes m]!).bind (·[0]?)).getD (bnrNone T)]
       else #[((st[bnrOut lanes m]!).bind (·[0]?)).getD (bnrNone T)]) := by
  have hn : (List.range lanes.length).findIdx? (fun _ => false) = none := by
    apply List.findIdx?_eq_none_iff.mpr
    simp
  cases m <;> simp [runCollect,busNegateDrawing,bnrOut,bnrMisco,bnrExtra,bnrNone,
    busNegateDebus,bussifyPrim,List.map_map,Function.comp_def,List.findIdx?_cons,
    bnrFoldZeros,hn,Nat.add_comm,List.range_succ]
  all_goals
    have h1 : 1+(1+(lanes.length+1)) = lanes.length+3 := by omega
    have h2 : 1+(1+(1+(lanes.length+2))) = lanes.length+5 := by omega
    have h3 : 1+(1+(1+(lanes.length+3))) = lanes.length+6 := by omega
    simp [h1,h2,h3]

/-- Exact output streams expressed by the actual nested child runners and
negation primitives. The representation preserves missing inputs and type changes. -/
def busNegateRunStreams (lanes : List BusNegateLane) (L : ℕ) (m : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) :=
  if m then #[bnrJoinStream lanes L ins T,bnrMiscStream L ins T]
  else #[bnrJoinStream lanes L ins T]

/-- The optimized runner of the drawn graph equals the stream construction;
this holds even when child streams contain absent values or changing types. -/
theorem busNegateDrawing_run (lanes : List BusNegateLane) (L : ℕ) (m : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (busNegateDrawing lanes L m).run ins T = busNegateRunStreams lanes L m ins T := by
  rw [run_eq_schedule,bnrSchedule lanes L m ins T,bnrCollect]
  cases m <;> simp [busNegateRunStreams,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    bnrTable_out,bnrTable_misco]

/-- The real generated bus_negate library uses that same actual runner. -/
theorem busNegate_sem (lanes : List BusNegateLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (fuel : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.sem fuel (busNegate (busNegateParams lanes L m)) ins T =
      busNegateRunStreams lanes L m ins T := by
  rw [busNegate_eq lanes L m hn hv]
  exact busNegateDrawing_run lanes L m ins T

private theorem bnrInput_value (ins : Array BnrStream) (T k t : ℕ) (ht : t ≤ T) :
    (bnrInput ins T k)[t]?.getD none = (ins[k]?.bind (·[t]?)).getD none := by
  simp [bnrInput,show t < T+1 by omega]

private theorem bnr_inputs_valid (lanes : List BusNegateLane) (hv : ∀ l ∈ lanes, l.Valid) :
    ∀ a ∈ busNegateInputs lanes, a.Valid := by
  intro a ha
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha
  exact hv l hl

private theorem bnrPart_value (lanes : List BusNegateLane)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (ins : Array BnrStream) (T t i : ℕ) (ht : t ≤ T) (hi : i < lanes.length)
    (ty : Ty) (x : ℕ) (hw : ty.w = (busNegateWidths lanes).sum)
    (hx : (ins[0]?.bind (·[t]?)).getD none = some ⟨ty,x⟩) :
    (bnrPart lanes ins T i)[t]?.getD none =
      some ⟨{w := (lanes[i]'hi).width,arith := .signed,bp := (lanes[i]'hi).bp},
        field (busNegateWidths lanes) x i⟩ := by
  have hin : (#[bnrInput ins T 0][0]?.bind (·[t]?)).getD none = some ⟨ty,x⟩ := by
    simpa [bnrInput_value ins T 0 t ht] using hx
  have hs := busExpand_sem_value (busNegateInputs lanes) (by simpa [busNegateInputs] using hn)
    (bnr_inputs_valid lanes hv) i 64 T t (by simpa [busNegateInputs] using hi) ht
    #[bnrInput ins T 0] ⟨ty,x⟩ (by simpa [busExpandWidths,busNegateInputs,busNegateWidths,
      List.map_map,Function.comp_def] using hw) hin
  cases he : (Netlist.sem 64 (busExpand (busExpandParams (busNegateInputs lanes)))
      #[bnrInput ins T 0] T)[i]? with
  | none => simp [he] at hs
  | some stream =>
    have hh : stream[t]?.getD none =
        some ⟨{w := (lanes[i]'hi).width,arith := .signed,bp := (lanes[i]'hi).bp},
          field (busNegateWidths lanes) x i⟩ := by
      rw [he] at hs
      simpa [busNegateInputs,busNegateWidths,busExpandWidths,BusExpandLane.ty,
        List.map_map,Function.comp_def] using hs
    have hs' : (((Netlist.sem 64 (busExpand (busExpandParams (busNegateInputs lanes)))
        #[bnrInput ins T 0] T)[i]?).getD (bnrNone T))[t]?.getD none =
          some ⟨{w := (lanes[i]'hi).width,arith := .signed,bp := (lanes[i]'hi).bp},
            field (busNegateWidths lanes) x i⟩ := by
      rw [he]
      exact hh
    simpa [bnrPart,bnrSplitStream,runBlockStreams,busNegateDebus,bnrNone,hi] using hs' 

private theorem bnrComb_neg (lanes : List BusNegateLane) (L i : ℕ) (hi : i < lanes.length) (x : ℕ) :
    (Prim.negate (lanes[i]'hi).width (lanes[i]'hi).bp (lanes[i]'hi).overflow L).evalComb
      [⟨{w := (lanes[i]'hi).width,arith := .signed,bp := (lanes[i]'hi).bp},
        field (busNegateWidths lanes) x i⟩] =
      some ⟨{w := (lanes[i]'hi).width,arith := .signed,bp := (lanes[i]'hi).bp},
        busNegateLaneBits lanes i x⟩ := by
  rw [Prim.evalComb_negate]
  simp [negateValue,TV.val,busNegateLaneBits,List.getElem?_eq_getElem hi,requant_same]

private theorem bnrNegStream_value (lanes : List BusNegateLane) (L : ℕ)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (ins : Array BnrStream) (T t i : ℕ) (ht : t ≤ T) (hi : i < lanes.length)
    (ty : Ty) (x : ℕ → ℕ) (hw : ty.w = (busNegateWidths lanes).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    (bnrNegStream lanes L ins T i)[t]?.getD none = some (busNegateLaneValue lanes L x t i) := by
  have hp : ∀ s ≤ T, (bnrPart lanes ins T i)[s]?.getD none =
      some ⟨{w := (lanes[i]'hi).width,arith := .signed,bp := (lanes[i]'hi).bp},
        field (busNegateWidths lanes) (x s) i⟩ := by
    intro s hs
    exact bnrPart_value lanes hn hv ins T s i hs hi ty (x s) hw (hx s hs)
  by_cases hl : L = 0
  · subst L
    simp [bnrNegStream,bnrNegResult,runBlockStreams,Prim.stateful,Prim.latency,
      List.getElem?_eq_getElem hi,show t < T+1 by omega,hp t ht,bnrComb_neg,
      busNegateLaneValue,delayed]
  · by_cases hle : L ≤ t
    · have hs : t-L ≤ T := by omega
      simp [bnrNegStream,bnrNegResult,runBlockStreams,Prim.stateful,Prim.latency,
        List.getElem?_eq_getElem hi,show t < T+1 by omega,
        hp t ht,hp (t-L) hs,bnrComb_neg,busNegateLaneValue,delayed,hl,hle]
    · simp [bnrNegStream,bnrNegResult,runBlockStreams,Prim.stateful,Prim.latency,
        List.getElem?_eq_getElem hi,show t < T+1 by omega,hp t ht,bnrComb_neg,
        busNegateLaneValue,delayed,hl,hle]

private theorem bnrJoin_value (lanes : List BusNegateLane) (L : ℕ)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (ins : Array BnrStream) (T t : ℕ) (ht : t ≤ T)
    (ty : Ty) (x : ℕ → ℕ) (hw : ty.w = (busNegateWidths lanes).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    (bnrJoinStream lanes L ins T)[t]?.getD none = some (busNegateOutput lanes L x t) := by
  let packedIns := ((List.range lanes.length).map (bnrNegStream lanes L ins T)).toArray
  have hs := busCreate_sem_value lanes.length hn 64 T t packedIns
    (busNegateLaneValue lanes L x t) ht (by
      intro q hq
      simpa [packedIns,hq] using bnrNegStream_value lanes L hn hv ins T t q ht hq ty x hw hx)
  have hs' : ((Netlist.sem 64 (busCreate (lanes.length : ℤ)) packedIns T)[0]?.bind (·[t]?)).getD none =
      some (busNegateOutput lanes L x t) := by
    simpa [busNegateOutput,List.map_map,Function.comp_def] using hs
  cases he : (Netlist.sem 64 (busCreate (lanes.length : ℤ)) packedIns T)[0]? with
  | none => simp [he] at hs'
  | some stream =>
    have hh : stream[t]?.getD none = some (busNegateOutput lanes L x t) := by
      simpa [he] using hs'
    have hp : (((Netlist.sem 64 (busCreate (lanes.length : ℤ)) packedIns T)[0]?).getD (bnrNone T))[t]?.getD none =
        some (busNegateOutput lanes L x t) := by rw [he]; exact hh
    simpa [bnrJoinStream,bnrJoinResult,runBlockStreams,bussifyPrim,bnrNone,packedIns] using hp

/-- On every finite fixed-width input prefix, the actual generated bus_negate
runner returns the per-lane signed negations, initialized to zero for the
requested latency. The input word's raw bits need not fit its declared width. -/
theorem busNegate_sem_value (lanes : List BusNegateLane) (L : ℕ) (m : Bool)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T) (hw : ty.w = (busNegateWidths lanes).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busNegate (busNegateParams lanes L m)) ins T)[0]?.bind (·[t]?)).getD none =
      some (busNegateOutput lanes L x t) := by
  rw [busNegate_sem lanes L m hn hv fuel ins T]
  cases m <;> simpa [busNegateRunStreams] using bnrJoin_value lanes L hn hv ins T t ht ty x hw hx

private theorem bnrMisc_value (L : ℕ) (ins : Array BnrStream) (T t : ℕ)
    (ty : Ty) (x : ℕ → ℕ) (ht : t ≤ T)
    (hx : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    (bnrMiscStream L ins T)[t]?.getD none = some ⟨ty,delayed L 0 x t⟩ := by
  have hn := bnrInput_value ins T 1 t ht
  by_cases hle : L ≤ t
  · have ht' : t-L ≤ T := by omega
    have hp := bnrInput_value ins T 1 (t-L) ht'
    simp [bnrMiscStream,bnrMiscResult,runBlockStreams,show t < T+1 by omega,
      hn,hp,hx t ht,hx (t-L) ht',delayed,hle]
  · simp [bnrMiscStream,bnrMiscResult,runBlockStreams,show t < T+1 by omega,
      hn,hx t ht,delayed,hle]

/-- The miscellaneous channel uses its own independent zero-initialized delay. -/
theorem busNegate_sem_misc_value (lanes : List BusNegateLane) (L : ℕ)
    (hn : 0 < lanes.length) (hv : ∀ l ∈ lanes, l.Valid)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T)
    (hx : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busNegate (busNegateParams lanes L true)) ins T)[1]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed L 0 x t⟩ := by
  rw [busNegate_sem lanes L true hn hv fuel ins T]
  simpa [busNegateRunStreams] using bnrMisc_value L ins T t ty x ht hx

end Casper.Blocks
