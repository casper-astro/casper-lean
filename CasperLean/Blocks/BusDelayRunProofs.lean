/- Actual optimized runner for generated synchronous bus_delay. -/
import CasperLean.Blocks.BusDelayComplexProofs
import CasperLean.Core.AcyclicRunLemmas
import CasperLean.Core.RunScheduleLemmas

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed

variable {r : Bool}

private def bdrSplit (ws : List ℕ) : Prim :=
  debusPrim (ws.map fun w => (w : ℤ)) (List.replicate ws.length 0)
    (List.replicate ws.length 0) bracketNum

private def bdrExtra (m : Bool) : ℕ := if m then 1 else 0
private def bdrDebus (m : Bool) : ℕ := 1 + bdrExtra m
private def bdrDelay (m : Bool) (i : ℕ) : ℕ := 2 + bdrExtra m + i
private def bdrDmisc (ws : List ℕ) (m : Bool) : ℕ := 2 + bdrExtra m + ws.length
private def bdrJoin (ws : List ℕ) (m : Bool) : ℕ := 2 + 2*bdrExtra m + ws.length
private def bdrOut (ws : List ℕ) (m : Bool) : ℕ := 3 + 2*bdrExtra m + ws.length
private def bdrMisco (ws : List ℕ) (m : Bool) : ℕ := 4 + 2*bdrExtra m + ws.length

@[simp] private theorem bdr_length (ws : List ℕ) (L : ℕ) (m : Bool) :
    (busDelaySyncDrawing ws L m r).blocks.length = 4 + 3*bdrExtra m + ws.length := by
  cases m <;> simp [busDelaySyncDrawing,bdrExtra] <;> omega

private theorem bdr_get_din (ws : List ℕ) (L : ℕ) (m : Bool) :
    (busDelaySyncDrawing ws L m r).blocks[0]? = some (.din,.inport 1) := by
  cases m <;> simp [busDelaySyncDrawing]
private theorem bdr_get_misci (ws : List ℕ) (L : ℕ) :
    (busDelaySyncDrawing ws L true r).blocks[1]? = some (.misci,.inport 2) := by
  simp [busDelaySyncDrawing]
private theorem bdr_get_debus (ws : List ℕ) (L : ℕ) (m : Bool) :
    (busDelaySyncDrawing ws L m r).blocks[bdrDebus m]? = some (.dinExpand,bdrSplit ws) := by
  cases m <;> simp [busDelaySyncDrawing,bdrDebus,bdrExtra] <;> rfl
private theorem bdr_get_delay (ws : List ℕ) (L : ℕ) (m : Bool) (i : ℕ)
    (hi : i < ws.length) :
    (busDelaySyncDrawing ws L m r).blocks[bdrDelay m i]? = some
      (.del (i+1),.delay L r) := by
  cases m <;> simp [busDelaySyncDrawing,bdrDelay,bdrExtra,Nat.add_comm]
  all_goals rw [List.getElem?_append_left (by simpa using hi)]
  all_goals simp [hi]
private theorem bdr_get_dmisc (ws : List ℕ) (L : ℕ) :
    (busDelaySyncDrawing ws L true r).blocks[bdrDmisc ws true]? = some (.dmisc,.delay L true) := by
  simp [busDelaySyncDrawing,bdrDmisc,bdrExtra,Nat.add_comm]
private theorem bdr_get_join (ws : List ℕ) (L : ℕ) (m : Bool) :
    (busDelaySyncDrawing ws L m r).blocks[bdrJoin ws m]? = some (.doutCompress,bussifyPrim ws.length) := by
  cases m <;> simp [busDelaySyncDrawing,bdrJoin,bdrExtra,Nat.add_comm]
private theorem bdr_get_out (ws : List ℕ) (L : ℕ) (m : Bool) :
    (busDelaySyncDrawing ws L m r).blocks[bdrOut ws m]? = some (.dout,.outport 1) := by
  cases m <;> simp [busDelaySyncDrawing,bdrOut,bdrExtra,Nat.add_comm]
private theorem bdr_get_misco (ws : List ℕ) (L : ℕ) :
    (busDelaySyncDrawing ws L true r).blocks[bdrMisco ws true]? = some (.misco,.outport 2) := by
  simp [busDelaySyncDrawing,bdrMisco,bdrExtra,Nat.add_comm]

private theorem bdr_nodup (ws : List ℕ) (L : ℕ) (m : Bool) :
    ((busDelaySyncDrawing ws L m r).blocks.map Prod.fst).Nodup := by
  have hinj : Function.Injective (fun i : ℕ => BusDelayV.del (i+1)) := by
    intro i j h
    have h' := BusDelayV.del.inj h
    omega
  have hn : ((List.range ws.length).map (fun i => BusDelayV.del (i+1))).Nodup :=
    List.Nodup.map hinj List.nodup_range
  cases m <;> simp [busDelaySyncDrawing,List.map_append,List.map_map,Function.comp_def,
    List.nodup_append,hn]

private theorem bdr_find (ws : List ℕ) (L : ℕ) (m : Bool)
    (i : ℕ) (v : BusDelayV × Prim) (hget : (busDelaySyncDrawing ws L m r).blocks[i]? = some v) :
    (busDelaySyncDrawing ws L m r).blocks.toArray.findIdx? (fun b => b.1 = v.1) = some i := by
  obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp hget
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simpa using hi, ?_, ?_⟩
  · simp [List.getElem_toArray,he]
  · intro j hj hjmatch
    have hj' : j < (busDelaySyncDrawing ws L m r).blocks.length := by omega
    have hjEq : ((busDelaySyncDrawing ws L m r).blocks[j]'hj').1 = v.1 := by
      simpa [List.getElem_toArray] using hjmatch
    have hids : (((busDelaySyncDrawing ws L m r).blocks.map Prod.fst)[j]'(by simpa using hj')) =
        (((busDelaySyncDrawing ws L m r).blocks.map Prod.fst)[i]'(by simpa using hi)) := by
      simpa [List.getElem_map,he] using hjEq
    have : j = i := (bdr_nodup ws L m).getElem_inj_iff.mp hids
    omega

private theorem bdr_find_din (ws : List ℕ) (L : ℕ) (m : Bool) :
    (busDelaySyncDrawing ws L m r).blocks.toArray.findIdx? (fun b => b.1 = .din) = some 0 := by
  exact bdr_find ws L m 0 _ (bdr_get_din ws L m)
private theorem bdr_find_misci (ws : List ℕ) (L : ℕ) :
    (busDelaySyncDrawing ws L true r).blocks.toArray.findIdx? (fun b => b.1 = .misci) = some 1 := by
  exact bdr_find ws L true 1 _ (bdr_get_misci ws L)
private theorem bdr_find_debus (ws : List ℕ) (L : ℕ) (m : Bool) :
    (busDelaySyncDrawing ws L m r).blocks.toArray.findIdx? (fun b => b.1 = .dinExpand) = some (bdrDebus m) := by
  exact bdr_find ws L m _ _ (bdr_get_debus ws L m)
private theorem bdr_find_delay (ws : List ℕ) (L : ℕ) (m : Bool) (i : ℕ) (hi : i < ws.length) :
    (busDelaySyncDrawing ws L m r).blocks.toArray.findIdx? (fun b => b.1 = .del (i+1)) = some (bdrDelay m i) := by
  exact bdr_find ws L m _ _ (bdr_get_delay ws L m i hi)
private theorem bdr_find_dmisc (ws : List ℕ) (L : ℕ) :
    (busDelaySyncDrawing ws L true r).blocks.toArray.findIdx? (fun b => b.1 = .dmisc) = some (bdrDmisc ws true) := by
  exact bdr_find ws L true _ _ (bdr_get_dmisc ws L)
private theorem bdr_find_join (ws : List ℕ) (L : ℕ) (m : Bool) :
    (busDelaySyncDrawing ws L m r).blocks.toArray.findIdx? (fun b => b.1 = .doutCompress) = some (bdrJoin ws m) := by
  exact bdr_find ws L m _ _ (bdr_get_join ws L m)

private theorem bdr_prim_din (ws : List ℕ) (L : ℕ) (m : Bool) :
    runPrim (busDelaySyncDrawing ws L m r) 0 = .inport 1 := by
  cases m <;> simp [runPrim,busDelaySyncDrawing]
private theorem bdr_prim_misci (ws : List ℕ) (L : ℕ) :
    runPrim (busDelaySyncDrawing ws L true r) 1 = .inport 2 := by
  simp [runPrim,busDelaySyncDrawing]
private theorem bdr_prim_debus (ws : List ℕ) (L : ℕ) (m : Bool) :
    runPrim (busDelaySyncDrawing ws L m r) (bdrDebus m) = bdrSplit ws := by
  cases m <;> simp [runPrim,busDelaySyncDrawing,bdrDebus,bdrExtra] <;> rfl
private theorem bdr_prim_delay (ws : List ℕ) (L : ℕ) (m : Bool) (i : ℕ) (hi : i < ws.length) :
    runPrim (busDelaySyncDrawing ws L m r) (bdrDelay m i) =
      .delay L r := by
  simp [runPrim,bdr_get_delay ws L m i hi]
private theorem bdr_prim_dmisc (ws : List ℕ) (L : ℕ) :
    runPrim (busDelaySyncDrawing ws L true r) (bdrDmisc ws true) = .delay L true := by
  simp [runPrim,bdr_get_dmisc ws L]
private theorem bdr_prim_join (ws : List ℕ) (L : ℕ) (m : Bool) :
    runPrim (busDelaySyncDrawing ws L m r) (bdrJoin ws m) = bussifyPrim ws.length := by
  simp [runPrim,bdr_get_join ws L m]
private theorem bdr_prim_out (ws : List ℕ) (L : ℕ) (m : Bool) :
    runPrim (busDelaySyncDrawing ws L m r) (bdrOut ws m) = .outport 1 := by
  simp [runPrim,bdr_get_out ws L m]
private theorem bdr_prim_misco (ws : List ℕ) (L : ℕ) :
    runPrim (busDelaySyncDrawing ws L true r) (bdrMisco ws true) = .outport 2 := by
  simp [runPrim,bdr_get_misco ws L]

private theorem bdr_mem_wires (ws : List ℕ) (L : ℕ) (m : Bool)
    (v : Wire BusDelayV) : v ∈ (busDelaySyncDrawing ws L m r).wires ↔
      v = ⟨.din,1,.dinExpand,1⟩ ∨
      (∃ q < ws.length, v = ⟨.dinExpand,q+1,.del (q+1),1⟩) ∨
      (m = true ∧ (v = ⟨.misci,1,.dmisc,1⟩ ∨ v = ⟨.dmisc,1,.misco,1⟩)) ∨
      (∃ q < ws.length, v = ⟨.del (q+1),1,.doutCompress,q+1⟩) ∨
      v = ⟨.doutCompress,1,.dout,1⟩ := by
  cases m <;> simp [busDelaySyncDrawing,List.mem_map,List.mem_range] <;> aesop

private def bdrDriverSpec : BusDelayV → ℕ → Option (BusDelayV × ℕ)
  | .dinExpand, _ => some (.din,1) | .del k, _ => some (.dinExpand,k)
  | .doutCompress, k => some (.del k,1) | .dout, _ => some (.doutCompress,1)
  | .dmisc, _ => some (.misci,1) | .misco, _ => some (.dmisc,1) | _, _ => none

private theorem bdr_wire_spec (ws : List ℕ) (L : ℕ) (m : Bool)
    (v : Wire BusDelayV) (hv : v ∈ (busDelaySyncDrawing ws L m r).wires) :
    bdrDriverSpec v.dst v.dp = some (v.src,v.sp) := by
  rcases (bdr_mem_wires ws L m v).mp hv with
    rfl|⟨q,_,rfl⟩|⟨_,rfl|rfl⟩|⟨q,_,rfl⟩|rfl <;> rfl

private theorem bdr_driver (ws : List ℕ) (L : ℕ) (m : Bool)
    (v : Wire BusDelayV) (hv : v ∈ (busDelaySyncDrawing ws L m r).wires) :
    (busDelaySyncDrawing ws L m r).driver v.dst v.dp = some (v.src,v.sp) := by
  apply Netlist.driver_of_unique _ _ _ _ _ hv
  intro v' hv' hd hp
  have h := bdr_wire_spec ws L m v' hv'
  rw [hd,hp] at h
  exact Option.some.inj (h.symm.trans (bdr_wire_spec ws L m v hv))


private theorem bdr_drivers_din (ws : List ℕ) (L : ℕ) (m : Bool) :
    ((runDrivers (busDelaySyncDrawing ws L m r))[0]!) = #[] := by
  cases m <;> simp [runDrivers,busDelaySyncDrawing,Prim.arity]
private theorem bdr_drivers_misci (ws : List ℕ) (L : ℕ) :
    ((runDrivers (busDelaySyncDrawing ws L true r))[1]!) = #[] := by
  simp [runDrivers,busDelaySyncDrawing,Prim.arity]
private theorem bdr_drivers_debus (ws : List ℕ) (L : ℕ) (m : Bool) :
    ((runDrivers (busDelaySyncDrawing ws L m r))[bdrDebus m]!) = #[some (0,1)] := by
  have hd : (busDelaySyncDrawing ws L m r).driver .dinExpand 1 = some (.din,1) := by
    cases m <;> simp [busDelaySyncDrawing,Netlist.driver]
  have hf : (busDelaySyncDrawing ws L m r).blocks.findIdx? (fun b => b.1 = .din) = some 0 := by
    simpa using bdr_find_din ws L m
  simp [runDrivers,bdr_get_debus ws L m,hd,hf,
    bdrSplit,debusPrim,Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bdr_drivers_delay (ws : List ℕ) (L : ℕ) (m : Bool) (i : ℕ) (hi : i < ws.length) :
    ((runDrivers (busDelaySyncDrawing ws L m r))[bdrDelay m i]!) = #[some (bdrDebus m,i+1)] := by
  have hd : (busDelaySyncDrawing ws L m r).driver (.del (i+1)) 1 = some (.dinExpand,i+1) := by
    apply bdr_driver ws L m ⟨.dinExpand,i+1,.del (i+1),1⟩
    simp [busDelaySyncDrawing,List.mem_map,hi]
  have hf : (busDelaySyncDrawing ws L m r).blocks.findIdx? (fun b => b.1 = .dinExpand) = some (bdrDebus m) := by
    simpa using bdr_find_debus ws L m
  simp [runDrivers,bdr_get_delay ws L m i hi,hd,hf,
    Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bdr_drivers_dmisc (ws : List ℕ) (L : ℕ) :
    ((runDrivers (busDelaySyncDrawing ws L true r))[bdrDmisc ws true]!) = #[some (1,1)] := by
  have hd : (busDelaySyncDrawing ws L true r).driver .dmisc 1 = some (.misci,1) := by
    apply bdr_driver ws L true ⟨.misci,1,.dmisc,1⟩
    simp [busDelaySyncDrawing]
  have hf : (busDelaySyncDrawing ws L true r).blocks.findIdx? (fun b => b.1 = .misci) = some 1 := by
    simpa using bdr_find_misci ws L
  simp [runDrivers,bdr_get_dmisc ws L,hd,hf,
    Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bdr_drivers_join (ws : List ℕ) (L : ℕ) (m : Bool) (i : ℕ) (hi : i < ws.length) :
    (((runDrivers (busDelaySyncDrawing ws L m r))[bdrJoin ws m]!)[i]?).getD none =
      some (bdrDelay m i,1) := by
  have hd : (busDelaySyncDrawing ws L m r).driver .doutCompress (i+1) = some (.del (i+1),1) := by
    apply bdr_driver ws L m ⟨.del (i+1),1,.doutCompress,i+1⟩
    simp [busDelaySyncDrawing,List.mem_map,hi]
  have hf : (busDelaySyncDrawing ws L m r).blocks.findIdx? (fun b => b.1 = .del (i+1)) = some (bdrDelay m i) := by
    simpa using bdr_find_delay ws L m i hi
  simp [runDrivers,bdr_get_join ws L m,hd,hf,
    bussifyPrim,Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,hi]
private theorem bdr_drivers_out (ws : List ℕ) (L : ℕ) (m : Bool) :
    ((runDrivers (busDelaySyncDrawing ws L m r))[bdrOut ws m]!) = #[some (bdrJoin ws m,1)] := by
  have hd : (busDelaySyncDrawing ws L m r).driver .dout 1 = some (.doutCompress,1) := by
    apply bdr_driver ws L m ⟨.doutCompress,1,.dout,1⟩
    simp [busDelaySyncDrawing]
  have hf : (busDelaySyncDrawing ws L m r).blocks.findIdx? (fun b => b.1 = .doutCompress) = some (bdrJoin ws m) := by
    simpa using bdr_find_join ws L m
  simp [runDrivers,bdr_get_out ws L m,hd,hf,
    Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]
private theorem bdr_drivers_misco (ws : List ℕ) (L : ℕ) :
    ((runDrivers (busDelaySyncDrawing ws L true r))[bdrMisco ws true]!) = #[some (bdrDmisc ws true,1)] := by
  have hd : (busDelaySyncDrawing ws L true r).driver .misco 1 = some (.dmisc,1) := by
    apply bdr_driver ws L true ⟨.dmisc,1,.misco,1⟩
    simp [busDelaySyncDrawing]
  have hf : (busDelaySyncDrawing ws L true r).blocks.findIdx? (fun b => b.1 = .dmisc) = some (bdrDmisc ws true) := by
    simpa using bdr_find_dmisc ws L
  simp [runDrivers,bdr_get_misco ws L,hd,hf,
    Prim.arity,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.range_succ]


private theorem bdr_cases (ws : List ℕ) (L : ℕ) (m : Bool) (i : ℕ)
    (hi : i < (busDelaySyncDrawing ws L m r).blocks.length) :
    i = 0 ∨ (m = true ∧ i = 1) ∨ i = bdrDebus m ∨
      (∃ q, q < ws.length ∧ i = bdrDelay m q) ∨
      (m = true ∧ i = bdrDmisc ws m) ∨ i = bdrJoin ws m ∨
      i = bdrOut ws m ∨ (m = true ∧ i = bdrMisco ws m) := by
  rw [bdr_length] at hi
  cases m with
  | false =>
    simp only [bdrExtra,Bool.false_eq_true,ite_false,Nat.mul_zero,add_zero] at hi
    simp only [Bool.false_eq_true,false_and,false_or,bdrDebus,bdrDelay,bdrJoin,bdrOut,
      bdrExtra,ite_false,Nat.mul_zero,add_zero,or_false]
    by_cases h0 : i = 0
    · exact Or.inl h0
    · by_cases h1 : i = 1
      · exact Or.inr (Or.inl h1)
      · by_cases hq : i < 2+ws.length
        · exact Or.inr (Or.inr (Or.inl ⟨i-2,by omega,by omega⟩))
        · have hf : i = 2+ws.length ∨ i = 3+ws.length := by omega
          exact Or.inr (Or.inr (Or.inr hf))
  | true =>
    simp only [bdrExtra,ite_true,Nat.mul_one] at hi
    simp only [true_and,bdrDebus,bdrDelay,bdrDmisc,bdrJoin,bdrOut,bdrMisco,bdrExtra,
      ite_true,Nat.mul_one]
    by_cases h0 : i = 0
    · exact Or.inl h0
    · by_cases h1 : i = 1
      · exact Or.inr (Or.inl h1)
      · by_cases h2 : i = 1+1
        · exact Or.inr (Or.inr (Or.inl h2))
        · by_cases hq : i < 2+1+ws.length
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i-3,by omega,by omega⟩)))
          · have hf : i = 2+1+ws.length ∨ i = 2+2+ws.length ∨
                i = 3+2+ws.length ∨ i = 4+2+ws.length := by omega
            exact Or.inr (Or.inr (Or.inr (Or.inr hf)))

private abbrev BdrStream := Array (Option TV)
private abbrev BdrOutputs := Array BdrStream
private def bdrNone (T : ℕ) : BdrStream := Array.replicate (T+1) none
private def bdrInput (ins : Array BdrStream) (T k : ℕ) : BdrStream :=
  (List.range (T+1)).toArray.map fun t => (ins[k]?.bind (·[t]?)).getD none
private def bdrSplitStream (ws : List ℕ) (ins : Array BdrStream) (T : ℕ) : BdrOutputs :=
  runBlockStreams ins T (bdrSplit ws) [bdrInput ins T 0]
private def bdrPart (ws : List ℕ) (ins : Array BdrStream) (T i : ℕ) : BdrStream :=
  (bdrSplitStream ws ins T)[i]?.getD (bdrNone T)
private def bdrDelayResult (ws : List ℕ) (L : ℕ) (ins : Array BdrStream) (T i : ℕ) : BdrOutputs :=
  runBlockStreams ins T (.delay L false) [bdrPart ws ins T i]
private def bdrDelayStream (ws : List ℕ) (L : ℕ) (ins : Array BdrStream) (T i : ℕ) : BdrStream :=
  (bdrDelayResult ws L ins T i)[0]?.getD (bdrNone T)
private def bdrJoinResult (ws : List ℕ) (L : ℕ) (ins : Array BdrStream) (T : ℕ) : BdrOutputs :=
  runBlockStreams ins T (bussifyPrim ws.length)
    ((List.range ws.length).map (bdrDelayStream ws L ins T))
private def bdrJoinStream (ws : List ℕ) (L : ℕ) (ins : Array BdrStream) (T : ℕ) : BdrStream :=
  (bdrJoinResult ws L ins T)[0]?.getD (bdrNone T)
private def bdrMiscResult (L : ℕ) (ins : Array BdrStream) (T : ℕ) : BdrOutputs :=
  runBlockStreams ins T (.delay L true) [bdrInput ins T 1]
private def bdrMiscStream (L : ℕ) (ins : Array BdrStream) (T : ℕ) : BdrStream :=
  (bdrMiscResult L ins T)[0]?.getD (bdrNone T)

private def bdrNode (ws : List ℕ) (L : ℕ) (ins : Array BdrStream) (T : ℕ) : BusDelayV → BdrOutputs
  | .din => #[bdrInput ins T 0]
  | .misci => #[bdrInput ins T 1]
  | .dinExpand => bdrSplitStream ws ins T
  | .del k => bdrDelayResult ws L ins T (k-1)
  | .dmisc => bdrMiscResult L ins T
  | .doutCompress => bdrJoinResult ws L ins T
  | .dout => #[bdrJoinStream ws L ins T]
  | .misco => #[bdrMiscStream L ins T]
  | _ => #[]
private def bdrTable (ws : List ℕ) (L : ℕ) (m r : Bool) (ins : Array BdrStream) (T : ℕ) : Array BdrOutputs :=
  (busDelaySyncDrawing ws L m r).blocks.toArray.map fun b => bdrNode ws L ins T b.1
@[simp] private theorem bdrTable_size (ws : List ℕ) (L : ℕ) (m : Bool) (ins : Array BdrStream) (T : ℕ) :
    (bdrTable ws L m r ins T).size = (busDelaySyncDrawing ws L m r).blocks.length := by
  simp [bdrTable]

private theorem bdrTable_din (ws : List ℕ) (L : ℕ) (m : Bool) (ins : Array BdrStream) (T : ℕ) :
    (bdrTable ws L m r ins T)[0]? = some #[bdrInput ins T 0] := by
  cases m <;> simp [bdrTable,bdrNode,busDelaySyncDrawing]
private theorem bdrTable_misci (ws : List ℕ) (L : ℕ) (ins : Array BdrStream) (T : ℕ) :
    (bdrTable ws L true r ins T)[1]? = some #[bdrInput ins T 1] := by
  simp [bdrTable,bdrNode,busDelaySyncDrawing]
private theorem bdrTable_debus (ws : List ℕ) (L : ℕ) (m : Bool) (ins : Array BdrStream) (T : ℕ) :
    (bdrTable ws L m r ins T)[bdrDebus m]? = some (bdrSplitStream ws ins T) := by
  cases m <;> simp [bdrTable,bdrNode,busDelaySyncDrawing,bdrDebus,bdrExtra]
private theorem bdrTable_delay (ws : List ℕ) (L : ℕ) (m : Bool) (ins : Array BdrStream) (T i : ℕ)
    (hi : i < ws.length) : (bdrTable ws L m r ins T)[bdrDelay m i]? = some (bdrDelayResult ws L ins T i) := by
  simp [bdrTable,bdrNode,bdr_get_delay ws L m i hi]
private theorem bdrTable_dmisc (ws : List ℕ) (L : ℕ) (ins : Array BdrStream) (T : ℕ) :
    (bdrTable ws L true r ins T)[bdrDmisc ws true]? = some (bdrMiscResult L ins T) := by
  simp [bdrTable,bdrNode,bdr_get_dmisc ws L]
private theorem bdrTable_join (ws : List ℕ) (L : ℕ) (m : Bool) (ins : Array BdrStream) (T : ℕ) :
    (bdrTable ws L m r ins T)[bdrJoin ws m]? = some (bdrJoinResult ws L ins T) := by
  simp [bdrTable,bdrNode,bdr_get_join ws L m]
private theorem bdrTable_out (ws : List ℕ) (L : ℕ) (m : Bool) (ins : Array BdrStream) (T : ℕ) :
    (bdrTable ws L m r ins T)[bdrOut ws m]? = some #[bdrJoinStream ws L ins T] := by
  simp [bdrTable,bdrNode,bdr_get_out ws L m]
private theorem bdrTable_misco (ws : List ℕ) (L : ℕ) (ins : Array BdrStream) (T : ℕ) :
    (bdrTable ws L true r ins T)[bdrMisco ws true]? = some #[bdrMiscStream L ins T] := by
  simp [bdrTable,bdrNode,bdr_get_misco ws L]

private theorem bdrInputs_din (ws : List ℕ) (L T : ℕ) (m : Bool) (st : RunState) :
    runInputs (busDelaySyncDrawing ws L m r) T st 0 = some [] := by
  simp [runInputs,bdr_prim_din,Prim.arity]
private theorem bdrInputs_misci (ws : List ℕ) (L T : ℕ) (st : RunState) :
    runInputs (busDelaySyncDrawing ws L true r) T st 1 = some [] := by
  simp [runInputs,bdr_prim_misci,Prim.arity]
private theorem bdrInputs_debus (ws : List ℕ) (L T : ℕ) (m : Bool) (st : RunState) :
    runInputs (busDelaySyncDrawing ws L m r) T st (bdrDebus m) = (do
      let x ← st[0]!
      pure [x[0]?.getD (bdrNone T)]) := by
  simp [runInputs,bdr_prim_debus,bdrSplit,debusPrim,Prim.arity,bdr_drivers_debus,
    bdrNone]
  cases st[0]! <;> rfl
private theorem bdrInputs_delay (ws : List ℕ) (L T : ℕ) (m : Bool) (i : ℕ) (hi : i < ws.length) (st : RunState) :
    runInputs (busDelaySyncDrawing ws L m r) T st (bdrDelay m i) = (do
      let x ← st[bdrDebus m]!
      pure [x[i]?.getD (bdrNone T)]) := by
  simp [runInputs,bdr_prim_delay ws L m i hi,Prim.arity,bdr_drivers_delay ws L m i hi,
    bdrNone]
  cases st[bdrDebus m]! <;> rfl
private theorem bdrInputs_dmisc (ws : List ℕ) (L T : ℕ) (st : RunState) :
    runInputs (busDelaySyncDrawing ws L true r) T st (bdrDmisc ws true) = (do
      let x ← st[1]!
      pure [x[0]?.getD (bdrNone T)]) := by
  simp [runInputs,bdr_prim_dmisc,Prim.arity,bdr_drivers_dmisc,bdrNone]
  cases st[1]! <;> rfl
private theorem bdrMapM_congr {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ a ∈ xs, f a = g a) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.mapM_cons,List.mapM_cons,h a (by simp),
      ih (fun x hx => h x (by simp [hx]))]

private theorem bdrInputs_join (ws : List ℕ) (L T : ℕ) (m : Bool) (st : RunState) :
    runInputs (busDelaySyncDrawing ws L m r) T st (bdrJoin ws m) =
      (List.range ws.length).mapM fun i =>
        st[bdrDelay m i]!.map fun x => x[0]?.getD (bdrNone T) := by
  unfold runInputs
  rw [bdr_prim_join]
  simp only [bussifyPrim,Prim.arity]
  apply bdrMapM_congr
  intro i hi
  rw [bdr_drivers_join ws L m i (List.mem_range.mp hi)]
  simp [bdrNone]
private theorem bdrInputs_out (ws : List ℕ) (L T : ℕ) (m : Bool) (st : RunState) :
    runInputs (busDelaySyncDrawing ws L m r) T st (bdrOut ws m) = (do
      let x ← st[bdrJoin ws m]!
      pure [x[0]?.getD (bdrNone T)]) := by
  simp [runInputs,bdr_prim_out,Prim.arity,bdr_drivers_out,bdrNone]
  cases st[bdrJoin ws m]! <;> rfl
private theorem bdrInputs_misco (ws : List ℕ) (L T : ℕ) (st : RunState) :
    runInputs (busDelaySyncDrawing ws L true r) T st (bdrMisco ws true) = (do
      let x ← st[bdrDmisc ws true]!
      pure [x[0]?.getD (bdrNone T)]) := by
  simp [runInputs,bdr_prim_misco,Prim.arity,bdr_drivers_misco,bdrNone]
  cases st[bdrDmisc ws true]! <;> rfl

private theorem bdr_topological (ws : List ℕ) (L : ℕ) (m : Bool) :
    RunTopological (busDelaySyncDrawing ws L m r) := by
  intro i hi j hj src port hd
  rcases bdr_cases ws L m i hi with h | ⟨hm,h⟩ | h | ⟨q,hq,h⟩ |
    ⟨hm,h⟩ | h | h | ⟨hm,h⟩
  · subst i; simp [bdr_prim_din,Prim.arity] at hj
  · subst m; subst i; simp [bdr_prim_misci,Prim.arity] at hj
  · subst i
    rw [bdr_drivers_debus ws L m] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; cases m <;> simp [bdrDebus,bdrExtra]
    | succ j => simp at hd
  · subst i
    rw [bdr_drivers_delay ws L m q hq] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; cases m <;> simp [bdrDebus,bdrDelay,bdrExtra] <;> omega
    | succ j => simp at hd
  · subst m; subst i
    rw [bdr_drivers_dmisc ws L] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; simp [bdrDmisc,bdrExtra]; omega
    | succ j => simp at hd
  · subst i
    have hj' : j < ws.length := by simpa [bdr_prim_join,bussifyPrim,Prim.arity] using hj
    rw [bdr_drivers_join ws L m j hj'] at hd
    obtain ⟨rfl,rfl⟩ := Option.some.inj hd
    cases m <;> simp [bdrDelay,bdrJoin,bdrExtra] <;> omega
  · subst i
    rw [bdr_drivers_out ws L m] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; cases m <;> simp [bdrJoin,bdrOut,bdrExtra]
    | succ j => simp at hd
  · subst m; subst i
    rw [bdr_drivers_misco ws L] at hd
    cases j with
    | zero => simp at hd; obtain ⟨rfl,rfl⟩ := hd; simp [bdrDmisc,bdrMisco,bdrExtra]
    | succ j => simp at hd

private def bdrState (ws : List ℕ) (L : ℕ) (m : Bool)
    (ins : Array BdrStream) (T : ℕ) : RunState := (bdrTable ws L m r ins T).map some

private theorem bdrEquations (ws : List ℕ) (L : ℕ) (m : Bool)
    (ins : Array BdrStream) (T : ℕ) :
    RunEquations (busDelaySyncDrawing ws L m r) ins T (bdrTable ws L m r ins T) := by
  intro i hi
  have hi' : i < (busDelaySyncDrawing ws L m r).blocks.length := by simpa using hi
  rcases bdr_cases ws L m i hi' with h | ⟨hm,h⟩ | h | ⟨q,hq,h⟩ |
    ⟨hm,h⟩ | h | h | ⟨hm,h⟩
  · subst i
    refine ⟨[],bdrInputs_din ws L T m _,?_⟩
    rw [bdr_prim_din]
    have hv := (Array.getElem?_eq_some_iff.mp (bdrTable_din (r:=r) ws L m ins T)).choose_spec
    simpa [runBlockStreams,bdrInput] using hv
  · subst m; subst i
    refine ⟨[],bdrInputs_misci ws L T _,?_⟩
    rw [bdr_prim_misci]
    have hv := (Array.getElem?_eq_some_iff.mp (bdrTable_misci (r:=r) ws L ins T)).choose_spec
    simpa [runBlockStreams,bdrInput] using hv
  · subst i
    refine ⟨[bdrInput ins T 0],?_,?_⟩
    · rw [bdrInputs_debus]
      have hv := (Array.getElem?_eq_some_iff.mp (bdrTable_din (r:=r) ws L m ins T)).choose_spec
      simp [hv]
    · rw [bdr_prim_debus]
      exact (Array.getElem?_eq_some_iff.mp (bdrTable_debus (r:=r) ws L m ins T)).choose_spec
  · subst i
    refine ⟨[bdrPart ws ins T q],?_,?_⟩
    · rw [bdrInputs_delay ws L T m q hq]
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
        bdrTable_debus,bdrPart]
    · rw [bdr_prim_delay ws L m q hq]
      have hv := (Array.getElem?_eq_some_iff.mp (bdrTable_delay (r:=r) ws L m ins T q hq)).choose_spec
      simpa [bdrDelayResult,runBlockStreams,List.getElem?_eq_getElem hq] using hv
  · subst m; subst i
    refine ⟨[bdrInput ins T 1],?_,?_⟩
    · rw [bdrInputs_dmisc]
      have hv := (Array.getElem?_eq_some_iff.mp (bdrTable_misci (r:=r) ws L ins T)).choose_spec
      rw [getElem!_pos _ 1 (by simp [bdrExtra]; omega)]
      simp [hv]
    · rw [bdr_prim_dmisc]
      exact (Array.getElem?_eq_some_iff.mp (bdrTable_dmisc (r:=r) ws L ins T)).choose_spec
  · subst i
    refine ⟨(List.range ws.length).map (bdrDelayStream ws L ins T),?_,?_⟩
    · rw [bdrInputs_join]
      apply bc_mapM_some
      intro q hq
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
        bdrTable_delay ws L m ins T q (List.mem_range.mp hq),bdrDelayStream]
    · rw [bdr_prim_join]
      exact (Array.getElem?_eq_some_iff.mp (bdrTable_join (r:=r) ws L m ins T)).choose_spec
  · subst i
    refine ⟨[bdrJoinStream ws L ins T],?_,?_⟩
    · rw [bdrInputs_out]
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bdrTable_join,bdrJoinStream]
    · rw [bdr_prim_out]
      exact (Array.getElem?_eq_some_iff.mp (bdrTable_out (r:=r) ws L m ins T)).choose_spec
  · subst m; subst i
    refine ⟨[bdrMiscStream L ins T],?_,?_⟩
    · rw [bdrInputs_misco]
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,bdrTable_dmisc,bdrMiscStream]
    · rw [bdr_prim_misco]
      exact (Array.getElem?_eq_some_iff.mp (bdrTable_misco (r:=r) ws L ins T)).choose_spec

private theorem bdrSchedule (ws : List ℕ) (L : ℕ) (m : Bool)
    (ins : Array BdrStream) (T : ℕ) :
    runSchedule (busDelaySyncDrawing ws L m r) ins T = (bdrTable ws L m r ins T).map some := by
  let table := bdrTable ws L m r ins T
  let states : ℕ → RunState := fun i => if i = 0 then
    Array.replicate (busDelaySyncDrawing ws L m r).blocks.length none else table.map some
  have hs := runSchedule_of_scans (busDelaySyncDrawing ws L m r) ins T 1 states
    (by omega) (by simp [states])
    (by
      intro i hi
      have hz : i = 0 := by omega
      subst i
      simpa [states,table] using runScan_of_topological (busDelaySyncDrawing ws L m r) ins T table
        (by simp [table]) (bdr_topological ws L m) (bdrEquations ws L m ins T)
        (by rw [bdr_length]; cases m <;> simp [bdrExtra]))
    (by simp [states,table])
    (by
      intro i hi
      change ((table.map some)[i]!).isSome = true
      rw [getElem!_pos _ i (by simpa [table] using hi)]
      simp)
  simpa [states,table] using hs


private theorem bdrFoldZeros (n z : ℕ) : (List.replicate n (0:ℕ)).foldl max z = z := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ] using ih

private def bdrBlocks (ws : List ℕ) (L : ℕ) (m r : Bool) : List (BusDelayV × Prim) :=
  [(.din,.inport 1)] ++ (if m then [(.misci,.inport 2)] else []) ++
    [(.dinExpand,bdrSplit ws)] ++
    (List.range ws.length).map (fun q => (.del (q+1),.delay L r)) ++
    (if m then [(.dmisc,.delay L true)] else []) ++
    [(.doutCompress,bussifyPrim ws.length),(.dout,.outport 1)] ++
    (if m then [(.misco,.outport 2)] else [])

private def bdrDrawing (ws : List ℕ) (L : ℕ) (m r : Bool) : Netlist BusDelayV :=
  {busDelaySyncDrawing ws L m r with blocks := bdrBlocks ws L m r}

private theorem bdrDrawing_eq (ws : List ℕ) (L : ℕ) (m r : Bool) :
    bdrDrawing ws L m r = busDelaySyncDrawing ws L m r := by rfl

private theorem bdrCollect (ws : List ℕ) (L T : ℕ) (m : Bool) (st : RunState) :
    runCollect (busDelaySyncDrawing ws L m r) T st =
      (if m then #[((st[bdrOut ws m]!).bind (·[0]?)).getD (bdrNone T),
        ((st[bdrMisco ws m]!).bind (·[0]?)).getD (bdrNone T)]
       else #[((st[bdrOut ws m]!).bind (·[0]?)).getD (bdrNone T)]) := by
  rw [← bdrDrawing_eq ws L m r]
  have hn : (List.range ws.length).findIdx? (fun _ => false) = none := by
    apply List.findIdx?_eq_none_iff.mpr
    simp
  cases m <;> simp [runCollect,bdrDrawing,bdrBlocks,bdrOut,bdrMisco,bdrExtra,bdrNone,
    bdrSplit,debusPrim,bussifyPrim,List.map_map,Function.comp_def,List.findIdx?_cons,
    bdrFoldZeros,Nat.add_comm]
  all_goals
    have h1 : 1+(1+(ws.length+1)) = ws.length+3 := by omega
    have h2 : 1+(1+(1+(ws.length+2))) = ws.length+5 := by omega
    have h3 : 1+(1+(1+(ws.length+3))) = ws.length+6 := by omega
    have hz : Array.range 0 = #[] := by decide
    simp [h1,h2,h3,hz,Array.range_succ]

/-- Exact output streams expressed by the actual splitter, lane delays, and
packer runners. The representation preserves missing inputs and type changes. -/
def busDelayRunStreams (ws : List ℕ) (L : ℕ) (m : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Array (Option TV)) :=
  if m then #[bdrJoinStream ws L ins T,bdrMiscStream L ins T]
  else #[bdrJoinStream ws L ins T]

/-- The optimized runner of the drawn graph equals the stream construction;
this holds even when child streams contain absent values or changing types. -/
theorem busDelaySyncDrawing_run (ws : List ℕ) (L : ℕ) (m : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (busDelaySyncDrawing ws L m r).run ins T = busDelayRunStreams ws L m ins T := by
  rw [run_eq_schedule,bdrSchedule ws L m ins T,bdrCollect]
  cases m <;> simp [busDelayRunStreams,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    bdrTable_out,bdrTable_misco]

/-- The generated real synchronous bus delay uses the actual optimized runner
for every lane list, latency, misc mode and retiming setting. -/
theorem busDelaySync_sem (ws : List ℕ) (L : ℕ) (m r : Bool)
    (fuel : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.sem fuel (busDelay (busDelaySyncParams ws L m r)) ins T =
      busDelayRunStreams ws L m ins T := by
  rw [busDelaySync_generate ws L m r]
  exact busDelaySyncDrawing_run (r:=r) ws L m ins T

/-- The complex source doubles each field width and shares the same actual runner. -/
theorem busDelayComplex_sem (ws : List ℕ) (L : ℕ) (m r : Bool)
    (fuel : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.sem fuel (busDelay (busDelayComplexParams ws L m r)) ins T =
      busDelayRunStreams (busDelayComplexWidths ws) L m ins T := by
  rw [busDelayComplex_eq_real]
  exact busDelaySync_sem (busDelayComplexWidths ws) L m r fuel ins T

private def bdrLanes (ws : List ℕ) : List BusExpandLane :=
  ws.map fun w => ⟨w,0,false⟩

private theorem bdrLanes_valid (ws : List ℕ) (hw : ∀ w ∈ ws, 0 < w) :
    ∀ a ∈ bdrLanes ws, a.Valid := by
  intro a ha
  obtain ⟨w,hw',rfl⟩ := List.mem_map.mp ha
  exact ⟨hw w hw',by simp⟩

private theorem bdrInput_value (ins : Array BdrStream) (T k t : ℕ) (ht : t ≤ T) :
    (bdrInput ins T k)[t]?.getD none = (ins[k]?.bind (·[t]?)).getD none := by
  simp [bdrInput,show t < T+1 by omega]

private theorem bdrPart_value (ws : List ℕ) (hn : 0 < ws.length)
    (hw : ∀ w ∈ ws, 0 < w) (ins : Array BdrStream) (T t i : ℕ)
    (ht : t ≤ T) (hi : i < ws.length) (ty : Ty) (x : ℕ)
    (hwidth : ty.w = ws.sum)
    (hx : (ins[0]?.bind (·[t]?)).getD none = some ⟨ty,x⟩) :
    (bdrPart ws ins T i)[t]?.getD none =
      some ⟨{w := ws[i]'hi},field ws x i⟩ := by
  have hin : (#[bdrInput ins T 0][0]?.bind (·[t]?)).getD none = some ⟨ty,x⟩ := by
    simpa [bdrInput_value ins T 0 t ht] using hx
  have hs := busExpand_sem_value (bdrLanes ws) (by simpa [bdrLanes] using hn)
    (bdrLanes_valid ws hw) i 64 T t (by simpa [bdrLanes] using hi) ht
    #[bdrInput ins T 0] ⟨ty,x⟩
    (by simpa [busExpandWidths,bdrLanes,List.map_map,Function.comp_def] using hwidth) hin
  cases he : (Netlist.sem 64 (busExpand (busExpandParams (bdrLanes ws)))
      #[bdrInput ins T 0] T)[i]? with
  | none => simp [he] at hs
  | some stream =>
    have hh : stream[t]?.getD none = some ⟨{w := ws[i]'hi},field ws x i⟩ := by
      rw [he] at hs
      simpa [bdrLanes,busExpandWidths,BusExpandLane.ty,
        List.map_map,Function.comp_def] using hs
    have hs' : (((Netlist.sem 64 (busExpand (busExpandParams (bdrLanes ws)))
        #[bdrInput ins T 0] T)[i]?).getD (bdrNone T))[t]?.getD none =
          some ⟨{w := ws[i]'hi},field ws x i⟩ := by
      rw [he]
      exact hh
    simpa [bdrPart,bdrSplitStream,runBlockStreams,bdrSplit,debusPrim,bdrLanes,
      busExpandParams,bdrNone,hi,← List.map_eq_flatMap,
      List.map_map,Function.comp_def] using hs'

private def bdrLaneValue (ws : List ℕ) (L : ℕ) (x : ℕ → ℕ) (t q : ℕ) : TV :=
  ⟨{w := ws.getD q 0},delayed L 0 (fun s => field ws (x s) q) t⟩

private theorem bdrDelayStream_value (ws : List ℕ) (L : ℕ)
    (hn : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w)
    (ins : Array BdrStream) (T t i : ℕ) (ht : t ≤ T) (hi : i < ws.length)
    (ty : Ty) (x : ℕ → ℕ) (hwidth : ty.w = ws.sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    (bdrDelayStream ws L ins T i)[t]?.getD none = some (bdrLaneValue ws L x t i) := by
  have hp : ∀ s ≤ T, (bdrPart ws ins T i)[s]?.getD none =
      some ⟨{w := ws[i]'hi},field ws (x s) i⟩ := by
    intro s hs
    exact bdrPart_value ws hn hw ins T s i hs hi ty (x s) hwidth (hx s hs)
  by_cases hle : L ≤ t
  · have hs : t-L ≤ T := by omega
    simp [bdrDelayStream,bdrDelayResult,runBlockStreams,
      show t < T+1 by omega,hp t ht,hp (t-L) hs,
      bdrLaneValue,List.getElem?_eq_getElem hi,delayed,hle]
  · simp [bdrDelayStream,bdrDelayResult,runBlockStreams,
      show t < T+1 by omega,hp t ht,
      bdrLaneValue,List.getElem?_eq_getElem hi,delayed,hle]

private theorem bdrWidths (ws : List ℕ) (L : ℕ) (x : ℕ → ℕ) (t : ℕ) :
    (List.range ws.length).map (fun q => (bdrLaneValue ws L x t q).ty.w) = ws := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'; simp [bdrLaneValue,List.getElem?_eq_getElem hi']

private theorem bdrFields (ws : List ℕ) (x : ℕ) :
    (List.range ws.length).map (fun q => (field ws x q,ws.getD q 0)) = busFields ws x := by
  apply List.ext_getElem
  · simp [busFields]
  · intro i hi hi'
    simp only [List.length_map,List.length_range] at hi
    simp [busFields,List.getElem?_eq_getElem hi]

private theorem bdrConcat (ws : List ℕ) (L : ℕ) (x : ℕ → ℕ) (t : ℕ) :
    concat ((List.range ws.length).map (fun q =>
      ((bdrLaneValue ws L x t q).bits,(bdrLaneValue ws L x t q).ty.w))) =
      delayed L 0 (fun s => x s % 2 ^ ws.sum) t := by
  by_cases ht : L ≤ t
  · simp only [bdrLaneValue,delayed,ht,↓reduceIte]
    rw [bdrFields,concat_busFields]
  · have he : (List.range ws.length).map (fun q => (0,ws.getD q 0)) = busFields ws 0 := by
      simpa [field] using bdrFields ws 0
    simp only [bdrLaneValue,delayed,ht,↓reduceIte]
    rw [he,concat_busFields]
    simp

/-- The source's packed physical output erases input arithmetic metadata and
delays exactly its low declared-width bits. -/
def busDelayRunOutput (ws : List ℕ) (L : ℕ) (x : ℕ → ℕ) (t : ℕ) : TV :=
  ⟨{w := ws.sum},delayed L 0 (fun s => x s % 2 ^ ws.sum) t⟩

private theorem bdrJoin_value (ws : List ℕ) (L : ℕ)
    (hn : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w)
    (ins : Array BdrStream) (T t : ℕ) (ht : t ≤ T)
    (ty : Ty) (x : ℕ → ℕ) (hwidth : ty.w = ws.sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    (bdrJoinStream ws L ins T)[t]?.getD none = some (busDelayRunOutput ws L x t) := by
  let packedIns := ((List.range ws.length).map (bdrDelayStream ws L ins T)).toArray
  have hs := busCreate_sem_value ws.length hn 64 T t packedIns
    (bdrLaneValue ws L x t) ht (by
      intro q hq
      simpa [packedIns,hq] using bdrDelayStream_value ws L hn hw ins T t q ht hq ty x hwidth hx)
  have hs' : ((Netlist.sem 64 (busCreate (ws.length : ℤ)) packedIns T)[0]?.bind (·[t]?)).getD none =
      some (busDelayRunOutput ws L x t) := by
    simpa [busDelayRunOutput,List.map_map,Function.comp_def,bdrWidths,bdrConcat] using hs
  cases he : (Netlist.sem 64 (busCreate (ws.length : ℤ)) packedIns T)[0]? with
  | none => simp [he] at hs'
  | some stream =>
    have hh : stream[t]?.getD none = some (busDelayRunOutput ws L x t) := by
      simpa [he] using hs'
    have hp : (((Netlist.sem 64 (busCreate (ws.length : ℤ)) packedIns T)[0]?).getD (bdrNone T))[t]?.getD none =
        some (busDelayRunOutput ws L x t) := by rw [he]; exact hh
    simpa [bdrJoinStream,bdrJoinResult,runBlockStreams,bussifyPrim,bdrNone,packedIns] using hp

/-- Bit-exact finite-prefix data value of the actual generated real runner. -/
theorem busDelaySync_sem_value (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T) (hwidth : ty.w = ws.sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busDelay (busDelaySyncParams ws L m r)) ins T)[0]?.bind (·[t]?)).getD none =
      some (busDelayRunOutput ws L x t) := by
  rw [busDelaySync_sem ws L m r fuel ins T]
  cases m <;> simpa [busDelayRunStreams] using
    bdrJoin_value ws L hn hw ins T t ht ty x hwidth hx

private theorem bdrMisc_value (L : ℕ) (ins : Array BdrStream) (T t : ℕ)
    (ty : Ty) (x : ℕ → ℕ) (ht : t ≤ T)
    (hx : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    (bdrMiscStream L ins T)[t]?.getD none = some ⟨ty,delayed L 0 x t⟩ := by
  have hn := bdrInput_value ins T 1 t ht
  by_cases hle : L ≤ t
  · have ht' : t-L ≤ T := by omega
    have hp := bdrInput_value ins T 1 (t-L) ht'
    simp [bdrMiscStream,bdrMiscResult,runBlockStreams,show t < T+1 by omega,
      hn,hp,hx t ht,hx (t-L) ht',delayed,hle]
  · simp [bdrMiscStream,bdrMiscResult,runBlockStreams,show t < T+1 by omega,
      hn,hx t ht,delayed,hle]

/-- Misc preserves metadata and uses its independent source delay. -/
theorem busDelaySync_sem_misc_value (ws : List ℕ) (L : ℕ) (r : Bool)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T)
    (hx : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busDelay (busDelaySyncParams ws L true r)) ins T)[1]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed L 0 x t⟩ := by
  rw [busDelaySync_sem ws L true r fuel ins T]
  simpa [busDelayRunStreams] using bdrMisc_value L ins T t ty x ht hx

private theorem bdrComplex_valid (ws : List ℕ) (hw : ∀ w ∈ ws, 0 < w) :
    ∀ w ∈ busDelayComplexWidths ws, 0 < w := by
  intro w h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  have := hw v hv
  omega

/-- Bit-exact finite-prefix data value of the actual generated complex runner. -/
theorem busDelayComplex_sem_value (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T) (hwidth : ty.w = (busDelayComplexWidths ws).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busDelay (busDelayComplexParams ws L m r)) ins T)[0]?.bind (·[t]?)).getD none =
      some (busDelayRunOutput (busDelayComplexWidths ws) L x t) := by
  rw [busDelayComplex_eq_real]
  exact busDelaySync_sem_value _ L m r (by simpa [busDelayComplexWidths] using hn)
    (bdrComplex_valid ws hw) fuel T t ins ty x ht hwidth hx

/-- Optional complex-mode misc output has the same independent source delay. -/
theorem busDelayComplex_sem_misc_value (ws : List ℕ) (L : ℕ) (r : Bool)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T)
    (hx : ∀ s ≤ T, (ins[1]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busDelay (busDelayComplexParams ws L true r)) ins T)[1]?.bind (·[t]?)).getD none =
      some ⟨ty,delayed L 0 x t⟩ := by
  rw [busDelayComplex_eq_real]
  exact busDelaySync_sem_misc_value _ L r fuel T t ins ty x ht hx

private theorem bdrFieldMask (ws : List ℕ) (x q : ℕ) (hq : q < ws.length) :
    field ws (x % 2 ^ ws.sum) q = field ws x q := by
  have h := field_concat (busFields ws x) (busFields_fits ws x) q
    (by simpa [busFields] using hq)
  rw [busFields_widths,concat_busFields] at h
  simpa [busFields] using h

/-- Every physical real field retains its location and the source clock offset. -/
theorem busDelaySync_sem_field (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w)
    (fuel T t q : ℕ) (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T) (hq : q < ws.length) (hwidth : ty.w = ws.sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    (((Netlist.sem fuel (busDelay (busDelaySyncParams ws L m r)) ins T)[0]?.bind (·[t]?)).getD none).map
      (fun v => field ws v.bits q) =
      some (delayed L 0 (fun s => field ws (x s) q) t) := by
  rw [busDelaySync_sem_value ws L m r hn hw fuel T t ins ty x ht hwidth hx]
  by_cases hle : L ≤ t
  · simp [busDelayRunOutput,delayed,hle,bdrFieldMask ws _ q hq]
  · simp [busDelayRunOutput,delayed,hle,field]

/-- Each complex pair is one doubled-width field with the same delay. -/
theorem busDelayComplex_sem_field (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w)
    (fuel T t q : ℕ) (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T) (hq : q < ws.length)
    (hwidth : ty.w = (busDelayComplexWidths ws).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    let widths := busDelayComplexWidths ws
    (((Netlist.sem fuel (busDelay (busDelayComplexParams ws L m r)) ins T)[0]?.bind (·[t]?)).getD none).map
      (fun v => field widths v.bits q) =
      some (delayed L 0 (fun s => field widths (x s) q) t) := by
  dsimp only
  rw [busDelayComplex_eq_real]
  exact busDelaySync_sem_field _ L m r (by simpa [busDelayComplexWidths] using hn)
    (bdrComplex_valid ws hw) fuel T t q ins ty x ht
    (by simpa [busDelayComplexWidths] using hq) hwidth hx

/-- The parent packer emits zero bits until the lane delay fills. -/
theorem busDelaySync_sem_startup (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T) (hstart : t < L) (hwidth : ty.w = ws.sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busDelay (busDelaySyncParams ws L m r)) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w := ws.sum},0⟩ := by
  rw [busDelaySync_sem_value ws L m r hn hw fuel T t ins ty x ht hwidth hx]
  simp [busDelayRunOutput,delayed,show ¬L ≤ t by omega]

/-- The complex parent packer has the same zero startup at doubled widths. -/
theorem busDelayComplex_sem_startup (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T) (hstart : t < L)
    (hwidth : ty.w = (busDelayComplexWidths ws).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busDelay (busDelayComplexParams ws L m r)) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w := (busDelayComplexWidths ws).sum},0⟩ := by
  rw [busDelayComplex_eq_real]
  exact busDelaySync_sem_startup _ L m r (by simpa [busDelayComplexWidths] using hn)
    (bdrComplex_valid ws hw) fuel T t ins ty x ht hstart hwidth hx

/-- A source latency of zero passes the low declared-width bits in the same cycle. -/
theorem busDelaySync_sem_zero (ws : List ℕ) (m r : Bool)
    (hn : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T) (hwidth : ty.w = ws.sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busDelay (busDelaySyncParams ws 0 m r)) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w := ws.sum},x t % 2 ^ ws.sum⟩ := by
  rw [busDelaySync_sem_value ws 0 m r hn hw fuel T t ins ty x ht hwidth hx]
  simp [busDelayRunOutput,delayed]

/-- Complex source latency zero passes the low doubled-width bits immediately. -/
theorem busDelayComplex_sem_zero (ws : List ℕ) (m r : Bool)
    (hn : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (ty : Ty) (x : ℕ → ℕ)
    (ht : t ≤ T) (hwidth : ty.w = (busDelayComplexWidths ws).sum)
    (hx : ∀ s ≤ T, (ins[0]?.bind (·[s]?)).getD none = some ⟨ty,x s⟩) :
    ((Netlist.sem fuel (busDelay (busDelayComplexParams ws 0 m r)) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w := (busDelayComplexWidths ws).sum},
        x t % 2 ^ (busDelayComplexWidths ws).sum⟩ := by
  rw [busDelayComplex_eq_real]
  exact busDelaySync_sem_zero _ m r (by simpa [busDelayComplexWidths] using hn)
    (bdrComplex_valid ws hw) fuel T t ins ty x ht hwidth hx

/-- Exact physical input array supplied by the public output interface. -/
def busDelayRunOutInputs (m : Bool) (inp : ℕ → ℕ → Option TV) (T : ℕ) :
    Array (Array (Option TV)) :=
  if m then #[(List.range (T+1)).toArray.map (inp 1),
    (List.range (T+1)).toArray.map (inp 2)]
  else #[(List.range (T+1)).toArray.map (inp 1)]

/-- The physical output interface selects the proven actual runner streams. -/
theorem busDelaySyncDrawing_out (ws : List ℕ) (L : ℕ) (m r : Bool)
    (inp : ℕ → ℕ → Option TV) (fuel n t : ℕ) :
    (busDelaySyncDrawing ws L m r).out inp fuel n t =
      ((busDelayRunStreams ws L m (busDelayRunOutInputs m inp t) t)[n-1]?.bind
        (·[t]?)).getD none := by
  have h : (busDelaySyncDrawing ws L m r).out inp fuel n t =
      (((busDelaySyncDrawing ws L m r).run (busDelayRunOutInputs m inp t) t)[n-1]?.bind
        (·[t]?)).getD none := by
    rw [← bdrDrawing_eq ws L m r]
    cases m <;> simp [Netlist.out,bdrDrawing,bdrBlocks,bdrSplit,debusPrim,
      bussifyPrim,busDelayRunOutInputs,
      show List.range 1 = [0] from rfl,show List.range 2 = [0,1] from rfl]
  rw [h,busDelaySyncDrawing_run]

/-- Public output port value under a present finite fixed-width input prefix. -/
theorem busDelaySync_out_value (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hwidth : ty.w = ws.sum)
    (hx : ∀ s ≤ t, inp 1 s = some ⟨ty,x s⟩)
    (nl : Netlist BusDelayV)
    (hg : busDelay (busDelaySyncParams ws L m r) = .ok nl) :
    nl.out inp fuel 1 t = some (busDelayRunOutput ws L x t) := by
  rw [busDelaySync_generate ws L m r] at hg
  cases Except.ok.inj hg
  rw [busDelaySyncDrawing_out]
  have hp : ∀ s ≤ t, ((busDelayRunOutInputs m inp t)[0]?.bind (·[s]?)).getD none =
      some ⟨ty,x s⟩ := by
    intro s hs
    cases m <;> simpa [busDelayRunOutInputs,show s < t+1 by omega] using hx s hs
  have h := bdrJoin_value ws L hn hw (busDelayRunOutInputs m inp t)
    t t (Nat.le_refl t) ty x hwidth hp
  cases m <;> simpa [busDelayRunStreams,bdrNone] using h

/-- Complex public output uses doubled field widths and the same physical runner. -/
theorem busDelayComplex_out_value (ws : List ℕ) (L : ℕ) (m r : Bool)
    (hn : 0 < ws.length) (hw : ∀ w ∈ ws, 0 < w)
    (inp : ℕ → ℕ → Option TV) (fuel t : ℕ) (ty : Ty) (x : ℕ → ℕ)
    (hwidth : ty.w = (busDelayComplexWidths ws).sum)
    (hx : ∀ s ≤ t, inp 1 s = some ⟨ty,x s⟩)
    (nl : Netlist BusDelayV)
    (hg : busDelay (busDelayComplexParams ws L m r) = .ok nl) :
    nl.out inp fuel 1 t = some (busDelayRunOutput (busDelayComplexWidths ws) L x t) := by
  apply busDelaySync_out_value _ L m r (by simpa [busDelayComplexWidths] using hn)
    (bdrComplex_valid ws hw) inp fuel t ty x hwidth hx nl
  rw [← busDelayComplex_eq_real]
  exact hg


/-- Empty lane sets have an absent data word at every clock; this follows from
actual zero-input bus_create execution, not a width-zero identity convention. -/
theorem busDelayRunStreams_empty_sample (L T t : ℕ) (m : Bool)
    (ins : Array (Array (Option TV))) :
    ((busDelayRunStreams [] L m ins T)[0]?.bind (·[t]?)).getD none = none := by
  have hz : Netlist.sem 64 (busCreate 0) (#[] : Array (Array (Option TV))) T = #[] := by
    rw [show busCreate (0 : ℤ) = .ok ((bcBase 0).clean) by rfl]
    simp [bcBase,Netlist.clean,Netlist.remove,Netlist.driver,Prim.arity,Prim.outPorts,
      Netlist.sem,Netlist.run]
  cases m <;> simp [busDelayRunStreams,bdrJoinStream,bdrJoinResult,bdrNone,
    runBlockStreams,bussifyPrim,hz]
  all_goals by_cases ht : t<T+1 <;> simp [Array.getElem?_replicate,ht]

end Casper.Blocks
