import CasperLean.Blocks.BusConstant
import CasperLean.Blocks.BusCreateComplete
import CasperLean.Core.AddSubProofs

namespace Casper.Blocks
open Casper.HW Casper.HW.Netlist Casper.Fixed
set_option maxHeartbeats 1000000

private abbrev Stream := Array (Option TV)
private abbrev Outputs := Array Stream

theorem busConstant_code_fit (l : BusConstantLane) :
    busConstantCode l = fit .saturate (l.ty.arith = .signed ∧ ¬ l.ty.bool)
      l.numeric.width l.numeric.raw := by
  cases hk : l.request.kind <;>
    simp [busConstantCode, busConstantSigned, BusConstantLane.ty, hk, fit, lo, hi]

theorem busConstant_primitive_value (l : BusConstantLane) :
    (Prim.constant l.ty l.numeric.raw l.request.valueText
      (some l.request.kind.text)).evalComb [] = some (busConstantValue l) := by
  simp [Prim.evalComb, busConstantValue, busConstantBits, busConstant_code_fit,
    toBits, BusConstantLane.ty]

theorem busConstant_primitive_run (l : BusConstantLane) (ins : Array Stream) (T : ℕ) :
    runBlockStreams ins T (busConstantPrimitive l) [] =
      #[Array.replicate (T+1) (some (busConstantValue l))] := by
  simp [busConstantPrimitive, busConstantCore, runBlockStreams, Prim.stateful, Prim.latency,
    busConstant_primitive_value, show List.range 1 = [0] from rfl,
    Array.map_const']

theorem busConstant_bits_lt (l : BusConstantLane) :
    busConstantBits l < 2^l.numeric.width := by
  exact toBits_lt _ _

theorem busConstant_decoded (l : BusConstantLane) (hw : 0 < l.numeric.width) :
    (busConstantValue l).val = busConstantCode l := by
  change ofBits (l.ty.arith = .signed ∧ ¬l.ty.bool) l.numeric.width
    (toBits l.numeric.width (busConstantCode l)) = busConstantCode l
  rw [busConstant_code_fit]
  exact ofBits_toBits_fit .saturate _ _ _ hw

theorem busConstant_zero_width (l : BusConstantLane) (hw : l.numeric.width = 0) :
    busConstantBits l = 0 := by
  simp [busConstantBits, hw]

private theorem bconst_map_range (ls : List BusConstantLane) :
    (List.range ls.length).map (busConstantLaneAt ls) = ls := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [busConstantLaneAt, List.getD_eq_getElem?_getD, hj]

private def bconstStream (l : BusConstantLane) (T : ℕ) : Stream :=
  Array.replicate (T+1) (some (busConstantValue l))

private def bconstOut (ls : List BusConstantLane) (T : ℕ) : Stream :=
  Array.replicate (T+1) (some (busConstantOutput ls))

private theorem bconst_child (ls : List BusConstantLane) (hn : 0 < ls.length) (T : ℕ) :
    Netlist.sem 64 (busCreate ls.length) ((ls.map (fun l => bconstStream l T)).toArray) T =
      #[bconstOut ls T] := by
  obtain ⟨stream, hs, hsize⟩ := busCreate_output_shape ls.length hn 64 T
    ((ls.map (fun l => bconstStream l T)).toArray)
  have hmap : ∀ (f : BusConstantLane → ℕ),
      (List.range ls.length).map (fun q => f (busConstantLaneAt ls q)) = ls.map f := by
    intro f
    change (List.range ls.length).map (f ∘ busConstantLaneAt ls) = _
    rw [← List.map_map, bconst_map_range]
  have hwidth := hmap (fun l => l.numeric.width)
  have hpair : (List.range ls.length).map (fun q =>
      (busConstantBits (busConstantLaneAt ls q),
       (busConstantLaneAt ls q).numeric.width)) =
      ls.map (fun l => (busConstantBits l, l.numeric.width)) := by
    change (List.range ls.length).map
      ((fun l : BusConstantLane => (busConstantBits l, l.numeric.width)) ∘ busConstantLaneAt ls) = _
    rw [← List.map_map, bconst_map_range]
  have he : stream = bconstOut ls T := by
    apply Array.ext
    · simp [bconstOut, hsize]
    · intro t ht ht'
      have htT : t ≤ T := by simpa [hsize, Nat.lt_succ_iff] using ht
      have hv := busCreate_sem_value ls.length hn 64 T t
        ((ls.map (fun l => bconstStream l T)).toArray)
        (fun q => busConstantValue (busConstantLaneAt ls q)) htT (by
          intro q hq
          simp [bconstStream, busConstantLaneAt, List.getD_eq_getElem?_getD,
            hq, show t < T+1 by omega])
      rw [hs] at hv
      simpa [Array.getElem?_eq_getElem ht, bconstOut, busConstantOutput,
        hwidth, hpair, busConstantValue, BusConstantLane.ty] using hv
  rw [hs, he]

@[simp] theorem busConstant_prims_size (ls : List BusConstantLane) :
    (busConstantPrims ls).size = ls.length+2 := by simp [busConstantPrims]

private theorem bconst_prim_lane (ls : List BusConstantLane) (i : ℕ) (hi : i < ls.length) :
    indexedPrim (busConstantPrims ls) i = busConstantPrimitive (busConstantLaneAt ls i) := by
  simp [indexedPrim, busConstantPrims, busConstantLaneAt,
    List.getD_eq_getElem?_getD, List.getElem?_append, hi]

private theorem bconst_prim_join (ls : List BusConstantLane) :
    indexedPrim (busConstantPrims ls) ls.length = bussifyPrim ls.length := by
  simp [indexedPrim, busConstantPrims]

private theorem bconst_prim_out (ls : List BusConstantLane) :
    indexedPrim (busConstantPrims ls) (ls.length+1) = .outport 1 := by
  simp [indexedPrim, busConstantPrims]

/-- The i-th source Constant is the i-th actual graph node, with its original
zero-based source name. This is not a statement about an arbitrary callback. -/
theorem busConstant_lane_node (ls : List BusConstantLane) (i : ℕ) (hi : i < ls.length) :
    (busConstantCircuit ls).blocks[i]? =
      some (i, busConstantPrimitive (busConstantLaneAt ls i)) ∧
    (busConstantCircuit ls).name i = s!"constant{i}" := by
  constructor
  · simp [busConstantCircuit, indexedDrawing, show i < ls.length+2 by omega,
      bconst_prim_lane ls i hi]
  · simp [busConstantCircuit, indexedDrawing, busConstantName, hi]

theorem busConstant_join_driver (ls : List BusConstantLane) (i : ℕ) (hi : i < ls.length) :
    (busConstantCircuit ls).driver ls.length (i+1) = some (i,1) := by
  rw [busConstantCircuit, indexedDrawing_driver _ _ _ ls.length (by simp) i
    (by simpa [bconst_prim_join, bussifyPrim, Prim.arity] using hi)]
  simp [busConstantDrivers, hi]

theorem busConstant_output_driver (ls : List BusConstantLane) :
    (busConstantCircuit ls).driver (ls.length+1) 1 = some (ls.length,1) := by
  change (indexedDrawing _ _ _).driver (ls.length+1) (0+1) = _
  rw [indexedDrawing_driver _ _ _ (ls.length+1) (by simp) 0
    (by simp [bconst_prim_out, Prim.arity])]
  simp [busConstantDrivers]

theorem busConstant_topological (ls : List BusConstantLane) :
    IndexedTopological (busConstantPrims ls) (busConstantDrivers ls.length) := by
  intro i hi j hj s q hd
  unfold busConstantDrivers at hd
  split_ifs at hd <;> cases hd <;> omega

private def bconstTable (ls : List BusConstantLane) (T : ℕ) : Array Outputs :=
  (ls.map (fun l => #[bconstStream l T])).toArray ++ #[#[bconstOut ls T], #[bconstOut ls T]]

@[simp] private theorem bconstTable_size (ls : List BusConstantLane) (T : ℕ) :
    (bconstTable ls T).size = ls.length+2 := by simp [bconstTable]

private theorem bconstTable_lane (ls : List BusConstantLane) (T i : ℕ) (hi : i < ls.length) :
    (bconstTable ls T)[i]? = some #[bconstStream (busConstantLaneAt ls i) T] := by
  simp [bconstTable, busConstantLaneAt, List.getD_eq_getElem?_getD,
    List.getElem?_append, hi]

private theorem bconstTable_join (ls : List BusConstantLane) (T : ℕ) :
    (bconstTable ls T)[ls.length]? = some #[bconstOut ls T] := by
  simp [bconstTable]

private theorem bconstTable_out (ls : List BusConstantLane) (T : ℕ) :
    (bconstTable ls T)[ls.length+1]? = some #[bconstOut ls T] := by
  simp [bconstTable]

private theorem bconst_drivers (ls : List BusConstantLane) (i j : ℕ)
    (hi : i < ls.length+2) (hj : j < (indexedPrim (busConstantPrims ls) i).arity) :
    ((runDrivers (busConstantCircuit ls))[i]!)[j]?.getD none =
      busConstantDrivers ls.length i j := by
  apply runDrivers_indexedDrawing
  · simpa using hi
  · exact hj
  · intro s q h
    exact Nat.lt_trans (busConstant_topological ls i (by simpa using hi) j hj s q h)
      (by simpa using hi)

private theorem bconst_inputs_lane (ls : List BusConstantLane) (T i : ℕ)
    (hi : i < ls.length) (st : RunState) :
    runInputs (busConstantCircuit ls) T st i = some [] := by
  simp [runInputs, busConstantCircuit, bconst_prim_lane ls i hi,
    busConstantPrimitive, Prim.arity]

private theorem bconst_inputs_join (ls : List BusConstantLane) (T : ℕ) :
    runInputs (busConstantCircuit ls) T ((bconstTable ls T).map some) ls.length =
      some (ls.map (fun l => bconstStream l T)) := by
  unfold runInputs
  rw [show runPrim (busConstantCircuit ls) ls.length = bussifyPrim ls.length by
    simp [busConstantCircuit, bconst_prim_join]]
  change (List.range ls.length).mapM _ = _
  have hm := bc_mapM_some (List.range ls.length)
    (fun j => match ((runDrivers (busConstantCircuit ls))[ls.length]!)[j]?.getD none with
      | some (s,q) => (((bconstTable ls T).map some)[s]!).map
          (fun o => o[q-1]?.getD (Array.replicate (T+1) none))
      | none => some (Array.replicate (T+1) none))
    (fun j => bconstStream (busConstantLaneAt ls j) T) (by
      intro j hj
      have hj' := List.mem_range.mp hj
      rw [bconst_drivers ls ls.length j (by omega)
        (by simpa [bconst_prim_join, bussifyPrim, Prim.arity] using hj')]
      simp [busConstantDrivers, hj', Array.getElem!_eq_getD,
        Array.getD_eq_getD_getElem?, bconstTable_lane ls T j hj'])
  refine hm.trans ?_
  apply congrArg some
  change (List.range ls.length).map
    ((fun l => bconstStream l T) ∘ busConstantLaneAt ls) = _
  rw [← List.map_map, bconst_map_range]

private theorem bconst_inputs_out (ls : List BusConstantLane) (T : ℕ) :
    runInputs (busConstantCircuit ls) T ((bconstTable ls T).map some) (ls.length+1) =
      some [bconstOut ls T] := by
  unfold runInputs
  rw [show runPrim (busConstantCircuit ls) (ls.length+1) = .outport 1 by
    simp [busConstantCircuit, bconst_prim_out]]
  simp only [Prim.arity, List.range_succ, List.range_zero, List.nil_append,
    List.mapM_cons, List.mapM_nil]
  rw [bconst_drivers ls (ls.length+1) 0 (by omega)
    (by simp [bconst_prim_out, Prim.arity])]
  simp [busConstantDrivers, bconstTable]

private theorem bconst_equations (ls : List BusConstantLane) (hn : 0 < ls.length)
    (ins : Array Stream) (T : ℕ) :
    RunEquations (busConstantCircuit ls) ins T (bconstTable ls T) := by
  intro i hi
  have hib : i < ls.length+2 := by simpa using hi
  by_cases hl : i < ls.length
  · refine ⟨[], bconst_inputs_lane ls T i hl _, ?_⟩
    have hget := bconstTable_lane ls T i hl
    rw [Array.getElem?_eq_getElem hi] at hget
    rw [Option.some.inj hget]
    simp [busConstantCircuit, bconst_prim_lane ls i hl, busConstant_primitive_run, bconstStream]
  · have hc : i = ls.length ∨ i = ls.length+1 := by omega
    rcases hc with rfl | rfl
    · refine ⟨ls.map (fun l => bconstStream l T), bconst_inputs_join ls T, ?_⟩
      have hget := bconstTable_join ls T
      rw [Array.getElem?_eq_getElem hi] at hget
      rw [Option.some.inj hget]
      simp [busConstantCircuit, bconst_prim_join, bussifyPrim, runBlockStreams,
        bconst_child ls hn T]
    · refine ⟨[bconstOut ls T], bconst_inputs_out ls T, ?_⟩
      have hget := bconstTable_out ls T
      rw [Array.getElem?_eq_getElem hi] at hget
      rw [Option.some.inj hget]
      simp [busConstantCircuit, bconst_prim_out, runBlockStreams]

private theorem bconst_schedule (ls : List BusConstantLane) (hn : 0 < ls.length)
    (ins : Array Stream) (T : ℕ) :
    runSchedule (busConstantCircuit ls) ins T = (bconstTable ls T).map some := by
  let states := fun k => if k = 0 then Array.replicate (ls.length+2) none
    else (bconstTable ls T).map some
  apply runSchedule_of_scans (busConstantCircuit ls) ins T 1 states
  · simp [busConstantCircuit]
  · simp [states, busConstantCircuit]
  · intro i hi
    have hz : i = 0 := by omega
    subst i
    simpa [states, busConstantCircuit] using
      runScan_of_topological (busConstantCircuit ls) ins T (bconstTable ls T)
        (by simp [busConstantCircuit])
        (indexedDrawing_topological _ _ _ (busConstant_topological ls))
        (bconst_equations ls hn ins T) (by simp [busConstantCircuit])
  · simp [states, busConstantCircuit]
  · intro i hi
    simp only [states, Nat.one_ne_zero, ↓reduceIte, Array.getElem!_eq_getD,
      Array.getD_eq_getD_getElem?, Array.getElem?_map]
    have hit : i < (bconstTable ls T).size := by simpa [busConstantCircuit] using hi
    simp [Array.getElem?_eq_getElem hit]

private def bconstOutNum : Prim → ℕ
  | .outport k => k
  | .tap b _ _ nin _ => b+nin-1
  | _ => 0

private def bconstIsOut : Prim → Bool
  | .outport k => k = 1
  | _ => false

private theorem bconst_primArray (ls : List BusConstantLane) :
    (busConstantCircuit ls).blocks.toArray.map Prod.snd = busConstantPrims ls := by
  apply Array.ext_getElem?
  intro i
  by_cases hi : i < (busConstantPrims ls).size
  · have hi' : i < ls.length+2 := by simpa using hi
    simp [busConstantCircuit, indexedDrawing, indexedPrim, hi', Function.comp_def]
  · have hi' : ¬i < ls.length+2 := by simpa using hi
    simp [busConstantCircuit, indexedDrawing, indexedPrim, hi', Function.comp_def]

private theorem bconst_outNums (ls : List BusConstantLane) :
    (busConstantPrims ls).toList.map bconstOutNum = List.replicate (ls.length+1) 0 ++ [1] := by
  simp [busConstantPrims, bconstOutNum, busConstantPrimitive, bussifyPrim,
    List.map_map, Function.comp_def, List.replicate_add]

private theorem bconst_findOut (ls : List BusConstantLane) :
    (busConstantPrims ls).findIdx? bconstIsOut = some (ls.length+1) := by
  have h : ∀ (xs : List BusConstantLane) (n : ℕ),
      ((xs.map busConstantPrimitive) ++ [bussifyPrim n, .outport 1]).findIdx? bconstIsOut =
        some (xs.length+1) := by
    intro xs
    induction xs with
    | nil => intro n; rfl
    | cons l xs ih =>
      intro n
      simp [List.findIdx?_cons, busConstantPrimitive, bconstIsOut, ih, Nat.add_assoc]
  simpa [busConstantPrims, List.append_toArray, List.findIdx?_toArray] using h ls ls.length

private theorem bconst_zeroFold (n : ℕ) : (List.replicate n 0).foldl max 0 = 0 := by
  induction n <;> simp [List.replicate_succ, *]

private theorem bconst_collect (ls : List BusConstantLane) (T : ℕ) (st : RunState) :
    runCollect (busConstantCircuit ls) T st =
      #[((st[ls.length+1]!).bind (·[0]?)).getD (Array.replicate (T+1) none)] := by
  dsimp only [runCollect]
  rw [bconst_primArray]
  change (List.range (((busConstantPrims ls).toList.map bconstOutNum).foldl max 0)).toArray.map _ = _
  rw [bconst_outNums, List.foldl_append, bconst_zeroFold]
  simp only [List.foldl_cons, List.foldl_nil, Nat.max_eq_right (by omega : 0 ≤ 1)]
  rw [show (List.range 1).toArray = #[0] from rfl, Array.map_singleton]
  change #[match (busConstantPrims ls).findIdx? bconstIsOut with
    | some i => _
    | none => _] = _
  rw [bconst_findOut]

/-- The actual optimized runner, including the actual hierarchical bus_create
execution, equals the independent constant-word specification at every horizon. -/
theorem busConstant_circuit_run (ls : List BusConstantLane) (hn : 0 < ls.length)
    (ins : Array Stream) (T : ℕ) :
    (busConstantCircuit ls).run ins T = #[Array.replicate (T+1) (some (busConstantOutput ls))] := by
  rw [run_eq_schedule, bconst_schedule ls hn ins T, bconst_collect]
  simp [bconstTable, bconstOut]

theorem busConstant_run (ls : List BusConstantLane) (ins : Array Stream) (T : ℕ) :
    (busConstantDrawing ls).run ins T = busConstantSpec ls T := by
  cases ls with
  | nil => simp [busConstantDrawing, busConstantEmpty, Netlist.run, busConstantSpec]
  | cons l ls =>
    simpa [busConstantDrawing, busConstantSpec] using
      busConstant_circuit_run (l::ls) (by simp) ins T


/-- Complete parent node and wire lists. Equality includes order and
multiplicity, so additional disconnected blocks or duplicate lines fail. -/
theorem busConstant_inventory (ls : List BusConstantLane) :
    (busConstantCircuit ls).blocks =
      (List.range ls.length).map (fun i => (i,busConstantPrimitive (busConstantLaneAt ls i))) ++
      [(ls.length,bussifyPrim ls.length), (ls.length+1,.outport 1)] ∧
    (busConstantCircuit ls).wires =
      (List.range ls.length).map (fun i => ⟨i,1,ls.length,i+1⟩) ++
      [⟨ls.length,1,ls.length+1,1⟩] ∧
    (busConstantCircuit ls).name ls.length = "bus_create" ∧
    (busConstantCircuit ls).name (ls.length+1) = "dout" := by
  let atNode := indexedPrim (busConstantPrims ls)
  let edges := fun i => (List.range (atNode i).arity).filterMap fun j =>
    (busConstantDrivers ls.length i j).map fun (s,q) => (⟨s,q,i,j+1⟩ : Wire ℕ)
  have he : (List.range ls.length).flatMap edges = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro i hi
    simp [edges, atNode, bconst_prim_lane ls i (List.mem_range.mp hi),
      Prim.arity, busConstantPrimitive]
  have hj : edges ls.length =
      (List.range ls.length).map (fun i => ⟨i,1,ls.length,i+1⟩) := by
    unfold edges atNode
    rw [bconst_prim_join]
    apply List.filterMap_eq_map_iff_forall_eq_some.mpr
    intro i hi
    change i ∈ List.range ls.length at hi
    simp [busConstantDrivers, List.mem_range.mp hi]
  have ho : edges (ls.length+1) = [⟨ls.length,1,ls.length+1,1⟩] := by
    simp [edges, atNode, bconst_prim_out, Prim.arity, busConstantDrivers,
      show List.range 1 = [0] from rfl]
  refine ⟨?_,?_,?_,?_⟩
  · change (List.range (busConstantPrims ls).size).map (fun i => (i, atNode i)) = _
    rw [busConstant_prims_size, List.range_succ, List.range_succ]
    have h : (List.range ls.length).map (fun i => (i,atNode i)) =
        (List.range ls.length).map (fun i => (i,busConstantPrimitive (busConstantLaneAt ls i))) := by
      exact List.map_congr_left fun i hi =>
        congrArg (Prod.mk i) (bconst_prim_lane ls i (List.mem_range.mp hi))
    simp only [List.map_append, h, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append, atNode, bconst_prim_join, bconst_prim_out]
  · change (List.range (busConstantPrims ls).size).flatMap edges = _
    rw [busConstant_prims_size, List.range_succ, List.range_succ]
    simp [he,hj,ho]
  · simp [busConstantCircuit, indexedDrawing, busConstantName]
  · simp [busConstantCircuit, indexedDrawing, busConstantName]

theorem busConstant_driver_table (n i j : ℕ) :
    busConstantDrivers n i j =
      if i = n then (if j < n then some (j,1) else none)
      else if i = n+1 ∧ j = 0 then some (n,1) else none := rfl

theorem busConstant_label (n i : ℕ) :
    busConstantName n i =
      if i < n then "constant" ++ toString i else if i = n then "bus_create" else "dout" := rfl

/-- The actual runner's complete child graph, including singleton bypass. -/
theorem busConstant_child_inventory (n : ℕ) (hn : 0 < n) :
    busCreate (n : ℤ) = .ok (bcBase n) ∧
    (bcBase n).blocks = [(.busOut,.outport 1)] ++
      (if 1 < n then [(.concat,.concat n)] else []) ++
      (List.range n).flatMap (fun i =>
        [(.inp (i+1),.inport (i+1)),(.reint (i+1),.reinterpret .unsigned 0)]) ∧
    (bcBase n).wires = (if 1 < n then [⟨.concat,1,.busOut,1⟩] else []) ++
      (List.range n).flatMap (fun i =>
        [⟨.inp (i+1),1,.reint (i+1),1⟩,
          if 1 < n then ⟨.reint (i+1),1,.concat,i+1⟩ else ⟨.reint (i+1),1,.busOut,1⟩]) ∧
    (bcBase n).name .busOut = "bus_out" ∧ (bcBase n).name .concat = "concatenate" ∧
    ∀ i, (bcBase n).name (.inp i) = s!"in{i}" ∧
      (bcBase n).name (.reint i) = s!"reinterpret{i}" := by
  exact ⟨by rw [busCreate_eq, bc_clean n hn],rfl,rfl,rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩

theorem busConstant_child_parameters (n i : ℕ) :
    bussifyPrim n = .lib "casper_library_flow_control/bus_create" [("inputNum",toString n)] n 1
      (Netlist.sem 64 (busCreate n)) ∧
    (Prim.inport i).params = [("Port",toString i)] ∧
    (Prim.outport 1).params = [("Port","1")] ∧
    (Prim.concat n).kind = "xbsIndex_r4/Concat" ∧
    (Prim.concat n).params = [("num_inputs",toString n)] ∧
    (Prim.reinterpret .unsigned 0).kind = "xbsIndex_r4/Reinterpret" ∧
    (Prim.reinterpret .unsigned 0).params =
      [("force_arith_type","on"),("arith_type","Unsigned"),("force_bin_pt","on"),("bin_pt","0")] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
end Casper.Blocks
