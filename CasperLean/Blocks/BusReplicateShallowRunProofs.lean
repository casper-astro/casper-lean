/- Actual optimized runner for all shallow generated bus_replicate drawings. -/
import CasperLean.Blocks.BusReplicateRunProofs
import CasperLean.Core.RunScheduleLemmas

namespace Casper.Blocks
open Casper.HW

private theorem brs_findIdx_din (R j : ℕ) (beh : Bool) (hj : j < R) :
    ((List.range R).map fun i => (BR.din 0 i, Prim.delay 1 beh)).findIdx?
      (fun b => b.1 = .din 0 j) = some j := by
  apply List.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simp [hj], ?_, ?_⟩
  · simp
  · intro k hk
    have hkj : k ≠ j := by omega
    simp [hkj]


private def brsPack (R : ℕ) : Prim :=
  .lib "casper_library_flow_control/bus_create" [("inputNum", toString R)] R 1
    (Netlist.sem 64 (busCreate R))

private def br1 (R : ℕ) (beh : Bool) : Netlist BR :=
  busReplicateShallowDrawing ⟨R,1,false,beh⟩

private theorem br1_blocks (R : ℕ) (beh : Bool) :
    (br1 R beh).blocks = [(.inp,.inport 1)] ++
      (List.range R).map (fun i => (.din 0 i,.delay 1 beh)) ++
      [(.bussify,brsPack R),(.out,.outport 1)] := by
  simp [br1, busReplicateShallowDrawing, brsPack]
  rfl

private theorem br1_idx_inp (R : ℕ) (beh : Bool) :
    (br1 R beh).blocks.toArray.findIdx? (fun b => b.1 = .inp) = some 0 := by
  simp [br1_blocks, List.findIdx?_cons]

private theorem br1_idx_din (R j : ℕ) (beh : Bool) (hj : j < R) :
    (br1 R beh).blocks.toArray.findIdx? (fun b => b.1 = .din 0 j) = some (1+j) := by
  simp [br1_blocks, List.findIdx?_cons, brs_findIdx_din R j beh hj]
  omega

private theorem br1_idx_pack (R : ℕ) (beh : Bool) :
    (br1 R beh).blocks.toArray.findIdx? (fun b => b.1 = .bussify) = some (R+1) := by
  have hn : ((List.range R).map (fun i => (BR.din 0 i,Prim.delay 1 beh))).findIdx?
      (fun b => b.1 = .bussify) = none := by
    apply List.findIdx?_eq_none_iff.mpr
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    rfl
  simp [br1_blocks, List.findIdx?_cons, hn]


private def br1Input (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (List.range (T+1)).toArray.map fun t => (ins[0]?.bind (·[t]?)).getD none
private def br1Delay (beh : Bool) (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (Netlist.runBlockStreams ins T (.delay 1 beh) [br1Input ins T])[0]!
private def br1Packed (R : ℕ) (beh : Bool) (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (Netlist.sem 64 (busCreate R) (Array.replicate R (br1Delay beh ins T)) T)[0]?.getD
    (Array.replicate (T+1) none)
private def br1Table (R : ℕ) (beh : Bool) (ins : Array (Array (Option TV))) (T : ℕ) :
    Array (Array (Array (Option TV))) :=
  #[#[br1Input ins T]] ++ Array.replicate R #[br1Delay beh ins T] ++
    #[#[br1Packed R beh ins T],#[br1Packed R beh ins T]]

private theorem br1_runPrim_inp (R : ℕ) (beh : Bool) :
    Netlist.runPrim (br1 R beh) 0 = .inport 1 := by
  simp [Netlist.runPrim, br1_blocks]
private theorem br1_runPrim_din (R j : ℕ) (beh : Bool) (hj : j < R) :
    Netlist.runPrim (br1 R beh) (1+j) = .delay 1 beh := by
  simp [Netlist.runPrim, br1_blocks, Nat.add_comm 1 j, List.getElem?_append, hj]
private theorem br1_runPrim_pack (R : ℕ) (beh : Bool) :
    Netlist.runPrim (br1 R beh) (R+1) = brsPack R := by
  simp [Netlist.runPrim, br1_blocks]
private theorem br1_runPrim_out (R : ℕ) (beh : Bool) :
    Netlist.runPrim (br1 R beh) (R+2) = .outport 1 := by
  simp [Netlist.runPrim, br1_blocks]


private theorem br1_runDrivers_inp (R : ℕ) (beh : Bool) :
    (Netlist.runDrivers (br1 R beh))[0]? = some #[] := by
  simp [Netlist.runDrivers, br1_blocks, Prim.arity]

private theorem br1_runDrivers_din (R j : ℕ) (beh : Bool) (hj : j < R) :
    (Netlist.runDrivers (br1 R beh))[1+j]? = some #[some (0,1)] := by
  have hget : (br1 R beh).blocks.toArray[1+j]? =
      some (.din 0 j,.delay 1 beh) := by
    simp [br1_blocks, Nat.add_comm 1 j, List.getElem?_append, hj]
  have hd : (br1 R beh).driver (.din 0 j) 1 = some (.inp,1) := by
    simpa [br1] using br_driver_din ⟨R,1,false,beh⟩ j hj (by simp)
  unfold Netlist.runDrivers
  rw [Array.getElem?_map, hget]
  have hf : (br1 R beh).blocks.findIdx? (fun b => b.1 = .inp) = some 0 := by
    simpa using br1_idx_inp R beh
  simp [Prim.arity, hd, hf]

private theorem br1_runDrivers_out (R : ℕ) (beh : Bool) :
    (Netlist.runDrivers (br1 R beh))[R+2]? = some #[some (R+1,1)] := by
  have hget : (br1 R beh).blocks.toArray[R+2]? = some (.out,.outport 1) := by
    simp [br1_blocks]
  have hd : (br1 R beh).driver .out 1 = some (.bussify,1) := by
    simpa [br1] using br_driver_out ⟨R,1,false,beh⟩
  unfold Netlist.runDrivers
  rw [Array.getElem?_map, hget]
  have hf : (br1 R beh).blocks.findIdx? (fun b => b.1 = .bussify) = some (R+1) := by
    simpa using br1_idx_pack R beh
  simp [Prim.arity, hd, hf]


private theorem br1_runDrivers_pack (R : ℕ) (beh : Bool) :
    (Netlist.runDrivers (br1 R beh))[R+1]? =
      some (((List.range R).map fun j => some (1+j,1)).toArray) := by
  have hget : (br1 R beh).blocks.toArray[R+1]? = some (.bussify,brsPack R) := by
    simp [br1_blocks]
  unfold Netlist.runDrivers
  rw [Array.getElem?_map, hget]
  simp only [Option.map_some]
  change some (((List.range (brsPack R).arity).map fun j => do
    let (s,q) ← (br1 R beh).driver .bussify (j+1)
    let k ← (br1 R beh).blocks.toArray.findIdx? (fun x : BR × Prim => x.1 = s)
    pure (k,q)).toArray) = _
  have hmap : ((List.range R).map fun j => do
      let (s,q) ← (br1 R beh).driver .bussify (j+1)
      let k ← (br1 R beh).blocks.toArray.findIdx? (fun x : BR × Prim => x.1 = s)
      pure (k,q)) = (List.range R).map fun j => some (1+j,1) := by
    apply List.map_congr_left
    intro j hj
    have hjR : j < R := List.mem_range.mp hj
    have hd : (br1 R beh).driver .bussify (j+1) = some (.din 0 j,1) := by
      simpa [br1] using br_driver_pack ⟨R,1,false,beh⟩ j hjR
    have hf : (br1 R beh).blocks.toArray.findIdx? (fun b => b.1 = .din 0 j) =
        some (1+j) := br1_idx_din R j beh hjR
    have hf' : (br1 R beh).blocks.findIdx? (fun b => b.1 = .din 0 j) =
        some (1+j) := by simpa using hf
    simp [hd, hf']
  simpa [brsPack, Prim.arity] using congrArg (fun x => some x.toArray) hmap


private def br1State (R : ℕ) (beh : Bool) (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.RunState := (br1Table R beh ins T).map some

private theorem br1_state_inp (R : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (br1State R beh ins T)[0]! = some #[br1Input ins T] := by
  simp [br1State, br1Table]

private theorem br1_state_din (R j : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) (hj : j < R) :
    (br1State R beh ins T)[1+j]! = some #[br1Delay beh ins T] := by
  simp [br1State, br1Table, Array.getElem!_eq_getD,
    Array.getElem?_append, hj]

private theorem br1_state_pack (R : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (br1State R beh ins T)[R+1]! = some #[br1Packed R beh ins T] := by
  simp [br1State, br1Table, Array.getElem!_eq_getD,
    Array.getElem?_append]

private theorem br1_runInputs_inp (R : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.runInputs (br1 R beh) T (br1State R beh ins T) 0 = some [] := by
  simp [Netlist.runInputs, br1_runPrim_inp, Prim.arity]

private theorem br1_runInputs_din (R j : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) (hj : j < R) :
    Netlist.runInputs (br1 R beh) T (br1State R beh ins T) (1+j) =
      some [br1Input ins T] := by
  simp [Netlist.runInputs, br1_runPrim_din R j beh hj, Prim.arity,
    br1_runDrivers_din R j beh hj, br1State, br1Table,
    Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]

private theorem br1_runInputs_out (R : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.runInputs (br1 R beh) T (br1State R beh ins T) (R+2) =
      some [br1Packed R beh ins T] := by
  simp [Netlist.runInputs, br1_runPrim_out, Prim.arity,
    br1_runDrivers_out, br1State, br1Table, Array.getElem?_append,
    Array.getElem!_eq_getD,
    Array.getD_eq_getD_getElem?]


private theorem brs_mapM_const {α β : Type} (xs : List α) (f : α → Option β) (v : β)
    (h : ∀ x ∈ xs, f x = some v) :
    xs.mapM f = some (List.replicate xs.length v) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [List.mapM_cons, h x (by simp)]
      rw [ih (fun y hy => h y (by simp [hy]))]
      rfl

private theorem br1_runInputs_pack (R : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.runInputs (br1 R beh) T (br1State R beh ins T) (R+1) =
      some (List.replicate R (br1Delay beh ins T)) := by
  simp [Netlist.runInputs, br1_runPrim_pack, brsPack, Prim.arity,
    br1_runDrivers_pack, br1State, br1Table,
    Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_append]
  refine (brs_mapM_const (List.range R) _ (br1Delay beh ins T) ?_).trans ?_
  · intro j hj
    have hjR : j < R := List.mem_range.mp hj
    simp [hjR, show 1+j-1 = j by omega]
  · simp


private theorem br1_table_size (R : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (br1Table R beh ins T).size = R+3 := by simp [br1Table]; omega

private theorem br1_blocks_length (R : ℕ) (beh : Bool) :
    (br1 R beh).blocks.length = R+3 := by simp [br1_blocks]

private theorem br1_topology (R : ℕ) (beh : Bool) : (br1 R beh).RunTopological := by
  intro i hi j hj s q hd
  have hi' : i < R+3 := by simpa [br1_blocks_length] using hi
  by_cases h0 : i = 0
  · subst i
    simp [br1_runPrim_inp, Prim.arity] at hj
  by_cases hmid : i < R+1
  · have hk : i = 1 + (i-1) := by omega
    have hkR : i-1 < R := by omega
    rw [hk] at hj hd ⊢
    have hj0 : j = 0 := by simpa [br1_runPrim_din R (i-1) beh hkR, Prim.arity] using hj
    subst j
    simp [Array.getElem!_eq_getD, br1_runDrivers_din R (i-1) beh hkR] at hd
    omega
  by_cases hpack : i = R+1
  · subst i
    have hjR : j < R := by simpa [br1_runPrim_pack, brsPack, Prim.arity] using hj
    simp [Array.getElem!_eq_getD, br1_runDrivers_pack, hjR] at hd
    omega
  · have hout : i = R+2 := by omega
    subst i
    have hj0 : j = 0 := by simpa [br1_runPrim_out, Prim.arity] using hj
    subst j
    simp [Array.getElem!_eq_getD, br1_runDrivers_out] at hd
    omega

private theorem br1_block_inp (_R T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.runBlockStreams ins T (.inport 1) [] = #[br1Input ins T] := by rfl
private theorem br1_block_din (_R T : ℕ) (beh : Bool) (ins : Array (Array (Option TV))) :
    Netlist.runBlockStreams ins T (.delay 1 beh) [br1Input ins T] =
      #[br1Delay beh ins T] := by rfl
private theorem br1_block_pack (R T : ℕ) (beh : Bool) (ins : Array (Array (Option TV))) :
    Netlist.runBlockStreams ins T (brsPack R) (List.replicate R (br1Delay beh ins T)) =
      #[br1Packed R beh ins T] := by
  simp [Netlist.runBlockStreams, brsPack, br1Packed]
private theorem br1_block_out (R T : ℕ) (beh : Bool) (ins : Array (Array (Option TV))) :
    Netlist.runBlockStreams ins T (.outport 1) [br1Packed R beh ins T] =
      #[br1Packed R beh ins T] := by rfl

private theorem br1_equations (R : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (br1 R beh).RunEquations ins T (br1Table R beh ins T) := by
  intro i hi
  have hi' : i < R+3 := by simpa [br1_table_size] using hi
  by_cases h0 : i = 0
  · subst i
    refine ⟨[],br1_runInputs_inp R beh ins T,?_⟩
    simpa [br1Table,br1_runPrim_inp] using (br1_block_inp R T ins).symm
  by_cases hmid : i < R+1
  · obtain ⟨k,rfl⟩ : ∃ k, i = 1+k := ⟨i-1,by omega⟩
    have hkR : k < R := by omega
    refine ⟨[br1Input ins T],br1_runInputs_din R k beh ins T hkR,?_⟩
    simpa [br1Table,br1_runPrim_din R k beh hkR,hkR] using
      (br1_block_din R T beh ins).symm
  by_cases hpack : i = R+1
  · subst i
    refine ⟨List.replicate R (br1Delay beh ins T),br1_runInputs_pack R beh ins T,?_⟩
    simp [br1Table,br1_runPrim_pack,br1_block_pack]
  · have hout : i = R+2 := by omega
    subst i
    refine ⟨[br1Packed R beh ins T],br1_runInputs_out R beh ins T,?_⟩
    simp [br1Table,br1_runPrim_out,br1_block_out]


private theorem br1_schedule (R : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (br1 R beh).runSchedule ins T = br1State R beh ins T := by
  let nl := br1 R beh
  let initial : Netlist.RunState := Array.replicate nl.blocks.length none
  let states : ℕ → Netlist.RunState := fun k => if k = 0 then initial else br1State R beh ins T
  have hn : 0 < nl.blocks.length := by simp [nl, br1_blocks_length]
  have hsize : (br1Table R beh ins T).size = nl.blocks.length := by
    simp [nl,br1_table_size,br1_blocks_length]
  have hscan : nl.runScan ins T initial = (br1State R beh ins T,true) := by
    exact Netlist.runScan_of_topological nl ins T (br1Table R beh ins T) hsize
      (br1_topology R beh) (br1_equations R beh ins T) hn
  have hc : ∀ i < nl.blocks.length, ((br1State R beh ins T)[i]!).isSome = true := by
    intro i hi
    have hiT : i < (br1Table R beh ins T).size := by simpa [hsize] using hi
    simp [br1State, hiT]
  have h := Netlist.runSchedule_of_scans nl ins T 1 states (by omega)
    (by simp [states, initial])
    (by
      intro i hi
      have hz : i = 0 := by omega
      subst i
      simpa [states] using hscan)
    (by simp [states, br1State, hsize])
    (by simpa [states] using hc)
  simpa [states] using h

private theorem br1_state_out (R : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (br1State R beh ins T)[R+2]! = some #[br1Packed R beh ins T] := by
  simp [br1State, br1Table]

private theorem br1_collect (R : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.runCollect (br1 R beh) T (br1State R beh ins T) =
      #[br1Packed R beh ins T] := by
  have hfold : (List.replicate R 0).foldl max 0 = 0 := by
    induction R with
    | zero => rfl
    | succ n ih => simpa [List.replicate_succ] using ih
  simp [Netlist.runCollect, br1_blocks, brsPack,
    List.findIdx?_cons, List.findIdx?_append, Function.comp_def]
  simp only [hfold]
  refine ⟨0, rfl, ?_⟩
  simp only [↓reduceIte]
  rw [show 1+R+1 = R+2 by omega, br1_state_out]
  rfl

private theorem br1_run (R : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (br1 R beh).run ins T = #[br1Packed R beh ins T] := by
  rw [Netlist.run_eq_schedule, br1_schedule, br1_collect]


/-- Exact packed stream for the one-stage, non-misc generated replicator. -/
def busReplicateOneStagePackedStream (R : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  br1Packed R beh ins T

/-- Actual optimized runner of every positive one-stage non-misc replicator,
for arbitrary input streams, including missing and changing typed samples. -/
theorem busReplicate_oneStage_sem (R : ℕ) (hR : 0 < R) (beh : Bool)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (busReplicate ⟨R,1,false,beh⟩) ins T =
      #[busReplicateOneStagePackedStream R beh ins T] := by
  rw [busReplicate_shallow_eq ⟨R,1,false,beh⟩ hR (by simp)]
  simpa [busReplicateOneStagePackedStream, br1, Netlist.sem] using br1_run R beh ins T



private def b0m (R : ℕ) (beh : Bool) : Netlist BR :=
  busReplicateShallowDrawing ⟨R,0,true,beh⟩
private def b0mPack (R : ℕ) : Prim :=
  .lib "casper_library_flow_control/bus_create" [("inputNum", toString R)] R 1
    (Netlist.sem 64 (busCreate R))
private def b0mInput (ins : Array (Array (Option TV))) (T q : ℕ) : Array (Option TV) :=
  (List.range (T+1)).toArray.map fun t => (ins[q]?.bind (·[t]?)).getD none
private def b0mPacked (R : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  (Netlist.sem 64 (busCreate R) (Array.replicate R (b0mInput ins T 0)) T)[0]?.getD
    (Array.replicate (T+1) none)
private def b0mTable (R : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Array (Array (Array (Option TV))) :=
  #[#[b0mInput ins T 0],#[b0mInput ins T 1],#[b0mPacked R ins T],
    #[b0mPacked R ins T],#[b0mInput ins T 1]]
private def b0mState (R : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.RunState := (b0mTable R ins T).map some

private theorem b0m_blocks (R : ℕ) (beh : Bool) :
    (b0m R beh).blocks =
      [(.inp,.inport 1),(.misci,.inport 2),(.bussify,b0mPack R),
       (.out,.outport 1),(.misco,.outport 2)] := by
  simp [b0m,busReplicateShallowDrawing,b0mPack]
  constructor

private theorem b0m_runPrim_0 (R : ℕ) (beh : Bool) :
    Netlist.runPrim (b0m R beh) 0 = .inport 1 := by
  simp [Netlist.runPrim,b0m_blocks]
private theorem b0m_runPrim_1 (R : ℕ) (beh : Bool) :
    Netlist.runPrim (b0m R beh) 1 = .inport 2 := by
  simp [Netlist.runPrim,b0m_blocks]
private theorem b0m_runPrim_2 (R : ℕ) (beh : Bool) :
    Netlist.runPrim (b0m R beh) 2 = b0mPack R := by
  simp [Netlist.runPrim,b0m_blocks]
private theorem b0m_runPrim_3 (R : ℕ) (beh : Bool) :
    Netlist.runPrim (b0m R beh) 3 = .outport 1 := by
  simp [Netlist.runPrim,b0m_blocks]
private theorem b0m_runPrim_4 (R : ℕ) (beh : Bool) :
    Netlist.runPrim (b0m R beh) 4 = .outport 2 := by
  simp [Netlist.runPrim,b0m_blocks]

private theorem b0m_runDrivers_0 (R : ℕ) (beh : Bool) :
    (Netlist.runDrivers (b0m R beh))[0]? = some #[] := by
  simp [Netlist.runDrivers,b0m_blocks,Prim.arity]
private theorem b0m_runDrivers_1 (R : ℕ) (beh : Bool) :
    (Netlist.runDrivers (b0m R beh))[1]? = some #[] := by
  simp [Netlist.runDrivers,b0m_blocks,Prim.arity]
private theorem b0m_runDrivers_2 (R : ℕ) (beh : Bool) :
    (Netlist.runDrivers (b0m R beh))[2]? =
      some (((List.range R).map fun _ => some (0,1)).toArray) := by
  have hget : (b0m R beh).blocks.toArray[2]? = some (.bussify,b0mPack R) := by
    simp [b0m_blocks]
  unfold Netlist.runDrivers
  rw [Array.getElem?_map,hget]
  simp only [Option.map_some]
  change some (((List.range (b0mPack R).arity).map fun j => do
    let (s,q) ← (b0m R beh).driver .bussify (j+1)
    let k ← (b0m R beh).blocks.toArray.findIdx? (fun x : BR × Prim => x.1 = s)
    pure (k,q)).toArray) = _
  have hmap : ((List.range R).map fun j => do
      let (s,q) ← (b0m R beh).driver .bussify (j+1)
      let k ← (b0m R beh).blocks.toArray.findIdx? (fun x : BR × Prim => x.1 = s)
      pure (k,q)) = (List.range R).map fun _ => some (0,1) := by
    apply List.map_congr_left
    intro j hj
    have hd : (b0m R beh).driver .bussify (j+1) = some (.inp,1) := by
      simpa [b0m] using br_driver_pack ⟨R,0,true,beh⟩ j (List.mem_range.mp hj)
    have hf : (b0m R beh).blocks.findIdx? (fun b => b.1 = .inp) = some 0 := by
      simp [b0m_blocks,List.findIdx?_cons]
    simp [hd,hf]
  simpa [b0mPack,Prim.arity] using congrArg (fun x => some x.toArray) hmap
private theorem b0m_runDrivers_3 (R : ℕ) (beh : Bool) :
    (Netlist.runDrivers (b0m R beh))[3]? = some #[some (2,1)] := by
  have hd : (b0m R beh).driver .out 1 = some (.bussify,1) :=
    br_driver_out ⟨R,0,true,beh⟩
  simp [Netlist.runDrivers,b0m_blocks,Prim.arity,hd,List.findIdx?_cons]
private theorem b0m_runDrivers_4 (R : ℕ) (beh : Bool) :
    (Netlist.runDrivers (b0m R beh))[4]? = some #[some (1,1)] := by
  have hd : (b0m R beh).driver .misco 1 = some (.misci,1) := by
    simpa [b0m] using br_driver_misco ⟨R,0,true,beh⟩ (by simp)
  simp [Netlist.runDrivers,b0m_blocks,Prim.arity,hd,List.findIdx?_cons]


private theorem b0m_mapM_const {α β : Type} (xs : List α) (f : α → Option β) (v : β)
    (h : ∀ x ∈ xs, f x = some v) :
    xs.mapM f = some (List.replicate xs.length v) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [List.mapM_cons,h x (by simp)]
      rw [ih (fun y hy => h y (by simp [hy]))]
      rfl

private theorem b0m_runInputs_0 (R : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.runInputs (b0m R beh) T (b0mState R ins T) 0 = some [] := by
  simp [Netlist.runInputs,b0m_runPrim_0,Prim.arity]
private theorem b0m_runInputs_1 (R : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.runInputs (b0m R beh) T (b0mState R ins T) 1 = some [] := by
  simp [Netlist.runInputs,b0m_runPrim_1,Prim.arity]
private theorem b0m_runInputs_2 (R : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.runInputs (b0m R beh) T (b0mState R ins T) 2 =
      some (List.replicate R (b0mInput ins T 0)) := by
  simp [Netlist.runInputs,b0m_runPrim_2,b0mPack,Prim.arity,
    b0m_runDrivers_2,b0mState,b0mTable,
    Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]
  refine (b0m_mapM_const (List.range R) _ (b0mInput ins T 0) ?_).trans ?_
  · intro j hj
    have hjR : j < R := List.mem_range.mp hj
    simp [hjR]
  · simp
private theorem b0m_runInputs_3 (R : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.runInputs (b0m R beh) T (b0mState R ins T) 3 =
      some [b0mPacked R ins T] := by
  simp [Netlist.runInputs,b0m_runPrim_3,Prim.arity,
    b0m_runDrivers_3,b0mState,b0mTable,
    Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]
private theorem b0m_runInputs_4 (R : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.runInputs (b0m R beh) T (b0mState R ins T) 4 =
      some [b0mInput ins T 1] := by
  simp [Netlist.runInputs,b0m_runPrim_4,Prim.arity,
    b0m_runDrivers_4,b0mState,b0mTable,
    Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]


private theorem b0m_topology (R : ℕ) (beh : Bool) : (b0m R beh).RunTopological := by
  intro i hi j hj s q hd
  have hi5 : i < 5 := by simpa [b0m_blocks] using hi
  interval_cases i
  · simp [b0m_runPrim_0,Prim.arity] at hj
  · simp [b0m_runPrim_1,Prim.arity] at hj
  · have hjR : j < R := by simpa [b0m_runPrim_2,b0mPack,Prim.arity] using hj
    simp [Array.getElem!_eq_getD,b0m_runDrivers_2,hjR] at hd
    omega
  · have hj0 : j = 0 := by simpa [b0m_runPrim_3,Prim.arity] using hj
    subst j
    simp [Array.getElem!_eq_getD,b0m_runDrivers_3] at hd
    omega
  · have hj0 : j = 0 := by simpa [b0m_runPrim_4,Prim.arity] using hj
    subst j
    simp [Array.getElem!_eq_getD,b0m_runDrivers_4] at hd
    omega

private theorem b0m_equations (R : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (b0m R beh).RunEquations ins T (b0mTable R ins T) := by
  intro i hi
  have hi5 : i < 5 := by simpa [b0mTable] using hi
  interval_cases i
  · refine ⟨[],b0m_runInputs_0 R beh ins T,?_⟩
    simp [b0mTable,b0m_runPrim_0,Netlist.runBlockStreams,b0mInput]
  · refine ⟨[],b0m_runInputs_1 R beh ins T,?_⟩
    simp [b0mTable,b0m_runPrim_1,Netlist.runBlockStreams,b0mInput]
  · refine ⟨List.replicate R (b0mInput ins T 0),b0m_runInputs_2 R beh ins T,?_⟩
    simp [b0mTable,b0m_runPrim_2,Netlist.runBlockStreams,b0mPack,b0mPacked]
  · refine ⟨[b0mPacked R ins T],b0m_runInputs_3 R beh ins T,?_⟩
    simp [b0mTable,b0m_runPrim_3,Netlist.runBlockStreams]
  · refine ⟨[b0mInput ins T 1],b0m_runInputs_4 R beh ins T,?_⟩
    simp [b0mTable,b0m_runPrim_4,Netlist.runBlockStreams]

private theorem b0m_schedule (R : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (b0m R beh).runSchedule ins T = b0mState R ins T := by
  let nl := b0m R beh
  let initial : Netlist.RunState := Array.replicate nl.blocks.length none
  let states : ℕ → Netlist.RunState := fun k => if k = 0 then initial else b0mState R ins T
  have hn : 0 < nl.blocks.length := by simp [nl,b0m_blocks]
  have hscan : nl.runScan ins T initial = (b0mState R ins T,true) := by
    exact Netlist.runScan_of_topological nl ins T (b0mTable R ins T)
      (by simp [nl,b0m_blocks,b0mTable]) (b0m_topology R beh)
      (b0m_equations R beh ins T) hn
  have hc : ∀ i < nl.blocks.length, ((b0mState R ins T)[i]!).isSome = true := by
    intro i hi
    have hi5 : i < 5 := by simpa [nl,b0m_blocks] using hi
    interval_cases i <;> simp [b0mState,b0mTable]
  have h := Netlist.runSchedule_of_scans nl ins T 1 states (by omega)
    (by simp [states,initial])
    (by
      intro i hi
      have hz : i = 0 := by omega
      subst i
      simpa [states] using hscan)
    (by simp [states,b0mState,b0mTable,nl,b0m_blocks])
    (by simpa [states] using hc)
  simpa [states] using h


private theorem b0m_collect (R : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.runCollect (b0m R beh) T (b0mState R ins T) =
      #[b0mPacked R ins T,b0mInput ins T 1] := by
  simp [Netlist.runCollect,b0m_blocks,b0mState,b0mTable,b0mPack,
    List.findIdx?_cons, Array.range_succ, show (Array.range 0 : Array ℕ) = #[] by rfl]

private theorem b0m_run (R : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (b0m R beh).run ins T = #[b0mPacked R ins T,b0mInput ins T 1] := by
  rw [Netlist.run_eq_schedule,b0m_schedule,b0m_collect]


/-- Exact packed data stream of zero-latency replication with misc. -/
def busReplicateZeroMiscDataStream (R : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  b0mPacked R ins T
/-- The undelayed miscellaneous stream of zero-latency replication. -/
def busReplicateZeroMiscStream (ins : Array (Array (Option TV))) (T : ℕ) :
    Array (Option TV) := b0mInput ins T 1

theorem busReplicate_zero_misc_sem (R : ℕ) (hR : 0 < R) (beh : Bool)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (busReplicate ⟨R,0,true,beh⟩) ins T =
      #[busReplicateZeroMiscDataStream R ins T,busReplicateZeroMiscStream ins T] := by
  rw [busReplicate_shallow_eq ⟨R,0,true,beh⟩ hR (by simp)]
  simpa [busReplicateZeroMiscDataStream,busReplicateZeroMiscStream,b0m,Netlist.sem] using
    b0m_run R beh ins T



private def b1m (R : ℕ) (beh : Bool) : Netlist BR :=
  busReplicateShallowDrawing ⟨R,1,true,beh⟩
private def b1mPack (R : ℕ) : Prim :=
  .lib "casper_library_flow_control/bus_create" [("inputNum", toString R)] R 1
    (Netlist.sem 64 (busCreate R))
private def b1mInput (ins : Array (Array (Option TV))) (T q : ℕ) : Array (Option TV) :=
  (List.range (T+1)).toArray.map fun t => (ins[q]?.bind (·[t]?)).getD none
private def b1mDelayData (beh : Bool) (ins : Array (Array (Option TV))) (T : ℕ) :
    Array (Option TV) :=
  (Netlist.runBlockStreams ins T (.delay 1 beh) [b1mInput ins T 0])[0]!
private def b1mDelayMisc (ins : Array (Array (Option TV))) (T : ℕ) :
    Array (Option TV) :=
  (Netlist.runBlockStreams ins T (.delay 1 true) [b1mInput ins T 1])[0]!
private def b1mPacked (R : ℕ) (beh : Bool) (ins : Array (Array (Option TV))) (T : ℕ) :
    Array (Option TV) :=
  (Netlist.sem 64 (busCreate R) (Array.replicate R (b1mDelayData beh ins T)) T)[0]?.getD
    (Array.replicate (T+1) none)
private def b1mTable (R : ℕ) (beh : Bool) (ins : Array (Array (Option TV))) (T : ℕ) :
    Array (Array (Array (Option TV))) :=
  #[#[b1mInput ins T 0],#[b1mInput ins T 1]] ++
    Array.replicate R #[b1mDelayData beh ins T] ++
    #[#[b1mDelayMisc ins T],#[b1mPacked R beh ins T],
      #[b1mPacked R beh ins T],#[b1mDelayMisc ins T]]
private def b1mState (R : ℕ) (beh : Bool) (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.RunState := (b1mTable R beh ins T).map some

private theorem b1m_blocks (R : ℕ) (beh : Bool) :
    (b1m R beh).blocks = [(.inp,.inport 1),(.misci,.inport 2)] ++
      (List.range R).map (fun j => (.din 0 j,.delay 1 beh)) ++
      [(.dmisc,.delay 1 true),(.bussify,b1mPack R),(.out,.outport 1),(.misco,.outport 2)] := by
  simp [b1m,busReplicateShallowDrawing,b1mPack]
  rfl

private theorem b1m_findIdx_din (R j : ℕ) (beh : Bool) (hj : j < R) :
    ((List.range R).map fun i => (BR.din 0 i,Prim.delay 1 beh)).findIdx?
      (fun b => b.1 = .din 0 j) = some j := by
  apply List.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simp [hj],?_,?_⟩
  · simp
  · intro k hk
    have hkj : k ≠ j := by omega
    simp [hkj]
private theorem b1m_idx_inp (R : ℕ) (beh : Bool) :
    (b1m R beh).blocks.toArray.findIdx? (fun b => b.1 = .inp) = some 0 := by
  simp [b1m_blocks,List.findIdx?_cons]
private theorem b1m_idx_misci (R : ℕ) (beh : Bool) :
    (b1m R beh).blocks.toArray.findIdx? (fun b => b.1 = .misci) = some 1 := by
  simp [b1m_blocks,List.findIdx?_cons]
private theorem b1m_idx_din (R j : ℕ) (beh : Bool) (hj : j < R) :
    (b1m R beh).blocks.toArray.findIdx? (fun b => b.1 = .din 0 j) = some (2+j) := by
  simp [b1m_blocks,List.findIdx?_cons,b1m_findIdx_din R j beh hj]
  omega
private theorem b1m_idx_dmisc (R : ℕ) (beh : Bool) :
    (b1m R beh).blocks.toArray.findIdx? (fun b => b.1 = .dmisc) = some (R+2) := by
  have hn : ((List.range R).map (fun i => (BR.din 0 i,Prim.delay 1 beh))).findIdx?
      (fun b => b.1 = .dmisc) = none := by
    apply List.findIdx?_eq_none_iff.mpr
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    rfl
  simp [b1m_blocks,List.findIdx?_cons,hn]
private theorem b1m_idx_pack (R : ℕ) (beh : Bool) :
    (b1m R beh).blocks.toArray.findIdx? (fun b => b.1 = .bussify) = some (R+3) := by
  have hn : ((List.range R).map (fun i => (BR.din 0 i,Prim.delay 1 beh))).findIdx?
      (fun b => b.1 = .bussify) = none := by
    apply List.findIdx?_eq_none_iff.mpr
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    rfl
  simp [b1m_blocks,List.findIdx?_cons,hn]
  omega


private theorem b1m_runPrim_inp (R : ℕ) (beh : Bool) :
    Netlist.runPrim (b1m R beh) 0 = .inport 1 := by simp [Netlist.runPrim,b1m_blocks]
private theorem b1m_runPrim_misci (R : ℕ) (beh : Bool) :
    Netlist.runPrim (b1m R beh) 1 = .inport 2 := by simp [Netlist.runPrim,b1m_blocks]
private theorem b1m_runPrim_din (R j : ℕ) (beh : Bool) (hj : j < R) :
    Netlist.runPrim (b1m R beh) (2+j) = .delay 1 beh := by
  simp [Netlist.runPrim,b1m_blocks,Nat.add_comm 2 j,List.getElem?_append,hj]
private theorem b1m_runPrim_dmisc (R : ℕ) (beh : Bool) :
    Netlist.runPrim (b1m R beh) (R+2) = .delay 1 true := by
  simp [Netlist.runPrim,b1m_blocks]
private theorem b1m_runPrim_pack (R : ℕ) (beh : Bool) :
    Netlist.runPrim (b1m R beh) (R+3) = b1mPack R := by
  simp [Netlist.runPrim,b1m_blocks]
private theorem b1m_runPrim_out (R : ℕ) (beh : Bool) :
    Netlist.runPrim (b1m R beh) (R+4) = .outport 1 := by
  simp [Netlist.runPrim,b1m_blocks]
private theorem b1m_runPrim_misco (R : ℕ) (beh : Bool) :
    Netlist.runPrim (b1m R beh) (R+5) = .outport 2 := by
  simp [Netlist.runPrim,b1m_blocks]


private theorem b1m_runDrivers_inp (R : ℕ) (beh : Bool) :
    (Netlist.runDrivers (b1m R beh))[0]? = some #[] := by
  simp [Netlist.runDrivers,b1m_blocks,Prim.arity]
private theorem b1m_runDrivers_misci (R : ℕ) (beh : Bool) :
    (Netlist.runDrivers (b1m R beh))[1]? = some #[] := by
  simp [Netlist.runDrivers,b1m_blocks,Prim.arity]
private theorem b1m_runDrivers_din (R j : ℕ) (beh : Bool) (hj : j < R) :
    (Netlist.runDrivers (b1m R beh))[2+j]? = some #[some (0,1)] := by
  have hget : (b1m R beh).blocks.toArray[2+j]? = some (.din 0 j,.delay 1 beh) := by
    simp [b1m_blocks,Nat.add_comm 2 j,List.getElem?_append,hj]
  have hd : (b1m R beh).driver (.din 0 j) 1 = some (.inp,1) := by
    simpa [b1m] using br_driver_din ⟨R,1,true,beh⟩ j hj (by simp)
  unfold Netlist.runDrivers
  rw [Array.getElem?_map,hget]
  have hf : (b1m R beh).blocks.findIdx? (fun b => b.1 = .inp) = some 0 := by
    simpa using b1m_idx_inp R beh
  simp [Prim.arity,hd,hf]
private theorem b1m_runDrivers_dmisc (R : ℕ) (beh : Bool) :
    (Netlist.runDrivers (b1m R beh))[R+2]? = some #[some (1,1)] := by
  have hget : (b1m R beh).blocks.toArray[R+2]? = some (.dmisc,.delay 1 true) := by
    simp [b1m_blocks]
  have hd : (b1m R beh).driver .dmisc 1 = some (.misci,1) := by
    simpa [b1m] using br_driver_dmisc ⟨R,1,true,beh⟩ (by simp) (by simp)
  unfold Netlist.runDrivers
  rw [Array.getElem?_map,hget]
  have hf : (b1m R beh).blocks.findIdx? (fun b => b.1 = .misci) = some 1 := by
    simpa using b1m_idx_misci R beh
  simp [Prim.arity,hd,hf]
private theorem b1m_runDrivers_out (R : ℕ) (beh : Bool) :
    (Netlist.runDrivers (b1m R beh))[R+4]? = some #[some (R+3,1)] := by
  have hget : (b1m R beh).blocks.toArray[R+4]? = some (.out,.outport 1) := by
    simp [b1m_blocks]
  have hd : (b1m R beh).driver .out 1 = some (.bussify,1) := by
    simpa [b1m] using br_driver_out ⟨R,1,true,beh⟩
  unfold Netlist.runDrivers
  rw [Array.getElem?_map,hget]
  have hf : (b1m R beh).blocks.findIdx? (fun b => b.1 = .bussify) = some (R+3) := by
    simpa using b1m_idx_pack R beh
  simp [Prim.arity,hd,hf]
private theorem b1m_runDrivers_misco (R : ℕ) (beh : Bool) :
    (Netlist.runDrivers (b1m R beh))[R+5]? = some #[some (R+2,1)] := by
  have hget : (b1m R beh).blocks.toArray[R+5]? = some (.misco,.outport 2) := by
    simp [b1m_blocks]
  have hd : (b1m R beh).driver .misco 1 = some (.dmisc,1) := by
    simpa [b1m] using br_driver_misco ⟨R,1,true,beh⟩ (by simp)
  unfold Netlist.runDrivers
  rw [Array.getElem?_map,hget]
  have hf : (b1m R beh).blocks.findIdx? (fun b => b.1 = .dmisc) = some (R+2) := by
    simpa using b1m_idx_dmisc R beh
  simp [Prim.arity,hd,hf]


private theorem b1m_runDrivers_pack (R : ℕ) (beh : Bool) :
    (Netlist.runDrivers (b1m R beh))[R+3]? =
      some (((List.range R).map fun j => some (2+j,1)).toArray) := by
  have hget : (b1m R beh).blocks.toArray[R+3]? = some (.bussify,b1mPack R) := by
    simp [b1m_blocks]
  unfold Netlist.runDrivers
  rw [Array.getElem?_map,hget]
  simp only [Option.map_some]
  change some (((List.range (b1mPack R).arity).map fun j => do
    let (s,q) ← (b1m R beh).driver .bussify (j+1)
    let k ← (b1m R beh).blocks.toArray.findIdx? (fun x : BR × Prim => x.1 = s)
    pure (k,q)).toArray) = _
  have hmap : ((List.range R).map fun j => do
      let (s,q) ← (b1m R beh).driver .bussify (j+1)
      let k ← (b1m R beh).blocks.toArray.findIdx? (fun x : BR × Prim => x.1 = s)
      pure (k,q)) = (List.range R).map fun j => some (2+j,1) := by
    apply List.map_congr_left
    intro j hj
    have hjR : j < R := List.mem_range.mp hj
    have hd : (b1m R beh).driver .bussify (j+1) = some (.din 0 j,1) := by
      simpa [b1m] using br_driver_pack ⟨R,1,true,beh⟩ j hjR
    have hf : (b1m R beh).blocks.findIdx? (fun b => b.1 = .din 0 j) =
        some (2+j) := by simpa using b1m_idx_din R j beh hjR
    simp [hd,hf]
  simpa [b1mPack,Prim.arity] using congrArg (fun x => some x.toArray) hmap


private theorem b1m_state_din (R j : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) (hj : j < R) :
    (b1mState R beh ins T)[2+j]! = some #[b1mDelayData beh ins T] := by
  simp [b1mState,b1mTable,Array.getElem!_eq_getD,Array.getElem?_append,hj,
    show ¬2+j ≤ 1 by omega]
private theorem b1m_state_dmisc (R : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (b1mState R beh ins T)[R+2]! = some #[b1mDelayMisc ins T] := by
  simp [b1mState,b1mTable,Array.getElem!_eq_getD,Array.getElem?_append]
private theorem b1m_state_pack (R : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (b1mState R beh ins T)[R+3]! = some #[b1mPacked R beh ins T] := by
  simp [b1mState,b1mTable,Array.getElem!_eq_getD,Array.getElem?_append]
private theorem b1m_state_out (R : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (b1mState R beh ins T)[R+4]! = some #[b1mPacked R beh ins T] := by
  simp [b1mState,b1mTable]
private theorem b1m_state_misco (R : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (b1mState R beh ins T)[R+5]! = some #[b1mDelayMisc ins T] := by
  simp [b1mState,b1mTable,Array.getElem!_eq_getD,Array.getElem?_append]

private theorem b1m_runInputs_inp (R : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.runInputs (b1m R beh) T (b1mState R beh ins T) 0 = some [] := by
  simp [Netlist.runInputs,b1m_runPrim_inp,Prim.arity]
private theorem b1m_runInputs_misci (R : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.runInputs (b1m R beh) T (b1mState R beh ins T) 1 = some [] := by
  simp [Netlist.runInputs,b1m_runPrim_misci,Prim.arity]
private theorem b1m_runInputs_din (R j : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) (hj : j < R) :
    Netlist.runInputs (b1m R beh) T (b1mState R beh ins T) (2+j) =
      some [b1mInput ins T 0] := by
  simp [Netlist.runInputs,b1m_runPrim_din R j beh hj,Prim.arity,
    b1m_runDrivers_din R j beh hj,b1mState,b1mTable,
    Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]
private theorem b1m_runInputs_dmisc (R : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.runInputs (b1m R beh) T (b1mState R beh ins T) (R+2) =
      some [b1mInput ins T 1] := by
  simp [Netlist.runInputs,b1m_runPrim_dmisc,Prim.arity,
    b1m_runDrivers_dmisc,b1mState,b1mTable,Array.getElem?_append,
    Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]
private theorem b1m_runInputs_out (R : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.runInputs (b1m R beh) T (b1mState R beh ins T) (R+4) =
      some [b1mPacked R beh ins T] := by
  simp [Netlist.runInputs,b1m_runPrim_out,Prim.arity,
    b1m_runDrivers_out,b1mState,b1mTable,Array.getElem?_append,
    Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]
private theorem b1m_runInputs_misco (R : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.runInputs (b1m R beh) T (b1mState R beh ins T) (R+5) =
      some [b1mDelayMisc ins T] := by
  simp [Netlist.runInputs,b1m_runPrim_misco,Prim.arity,
    b1m_runDrivers_misco,b1mState,b1mTable,Array.getElem?_append,
    Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]


private theorem b1m_mapM_const {α β : Type} (xs : List α) (f : α → Option β) (v : β)
    (h : ∀ x ∈ xs, f x = some v) :
    xs.mapM f = some (List.replicate xs.length v) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [List.mapM_cons,h x (by simp)]
      rw [ih (fun y hy => h y (by simp [hy]))]
      rfl

private theorem b1m_runInputs_pack (R : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.runInputs (b1m R beh) T (b1mState R beh ins T) (R+3) =
      some (List.replicate R (b1mDelayData beh ins T)) := by
  simp [Netlist.runInputs,b1m_runPrim_pack,b1mPack,Prim.arity,
    b1m_runDrivers_pack,b1mState,b1mTable,Array.getElem?_append,
    Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]
  refine (b1m_mapM_const (List.range R) _ (b1mDelayData beh ins T) ?_).trans ?_
  · intro j hj
    have hjR : j < R := List.mem_range.mp hj
    simp [hjR, show 2+j-2 = j by omega, show ¬2+j ≤ 1 by omega]
  · simp


private theorem b1m_table_size (R : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (b1mTable R beh ins T).size = R+6 := by simp [b1mTable]; omega
private theorem b1m_blocks_length (R : ℕ) (beh : Bool) :
    (b1m R beh).blocks.length = R+6 := by simp [b1m_blocks]

private theorem b1m_topology (R : ℕ) (beh : Bool) : (b1m R beh).RunTopological := by
  intro i hi j hj s q hd
  have hi' : i < R+6 := by simpa [b1m_blocks_length] using hi
  by_cases h0 : i = 0
  · subst i
    simp [b1m_runPrim_inp,Prim.arity] at hj
  by_cases h1 : i = 1
  · subst i
    simp [b1m_runPrim_misci,Prim.arity] at hj
  by_cases hmid : i < R+2
  · have hk : i = 2+(i-2) := by omega
    have hkR : i-2 < R := by omega
    rw [hk] at hj hd ⊢
    have hj0 : j = 0 := by simpa [b1m_runPrim_din R (i-2) beh hkR,Prim.arity] using hj
    subst j
    simp [Array.getElem!_eq_getD,b1m_runDrivers_din R (i-2) beh hkR] at hd
    omega
  by_cases hdm : i = R+2
  · subst i
    have hj0 : j = 0 := by simpa [b1m_runPrim_dmisc,Prim.arity] using hj
    subst j
    simp [Array.getElem!_eq_getD,b1m_runDrivers_dmisc] at hd
    omega
  by_cases hpk : i = R+3
  · subst i
    have hjR : j < R := by simpa [b1m_runPrim_pack,b1mPack,Prim.arity] using hj
    simp [Array.getElem!_eq_getD,b1m_runDrivers_pack,hjR] at hd
    omega
  by_cases hout : i = R+4
  · subst i
    have hj0 : j = 0 := by simpa [b1m_runPrim_out,Prim.arity] using hj
    subst j
    simp [Array.getElem!_eq_getD,b1m_runDrivers_out] at hd
    omega
  · have hmisco : i = R+5 := by omega
    subst i
    have hj0 : j = 0 := by simpa [b1m_runPrim_misco,Prim.arity] using hj
    subst j
    simp [Array.getElem!_eq_getD,b1m_runDrivers_misco] at hd
    omega

private theorem b1m_block_data (T : ℕ) (beh : Bool) (ins : Array (Array (Option TV))) :
    Netlist.runBlockStreams ins T (.delay 1 beh) [b1mInput ins T 0] =
      #[b1mDelayData beh ins T] := by rfl
private theorem b1m_block_misc (T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.runBlockStreams ins T (.delay 1 true) [b1mInput ins T 1] =
      #[b1mDelayMisc ins T] := by rfl
private theorem b1m_block_pack (R T : ℕ) (beh : Bool) (ins : Array (Array (Option TV))) :
    Netlist.runBlockStreams ins T (b1mPack R) (List.replicate R (b1mDelayData beh ins T)) =
      #[b1mPacked R beh ins T] := by
  simp [Netlist.runBlockStreams,b1mPack,b1mPacked]

private theorem b1m_equations (R : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (b1m R beh).RunEquations ins T (b1mTable R beh ins T) := by
  intro i hi
  have hi' : i < R+6 := by simpa [b1m_table_size] using hi
  by_cases h0 : i = 0
  · subst i
    refine ⟨[],b1m_runInputs_inp R beh ins T,?_⟩
    simp [b1mTable,b1m_runPrim_inp,Netlist.runBlockStreams,b1mInput]
  by_cases h1 : i = 1
  · subst i
    refine ⟨[],b1m_runInputs_misci R beh ins T,?_⟩
    simp [b1mTable,b1m_runPrim_misci,Netlist.runBlockStreams,b1mInput]
  by_cases hmid : i < R+2
  · obtain ⟨k,rfl⟩ : ∃ k, i = 2+k := ⟨i-2,by omega⟩
    have hkR : k < R := by omega
    refine ⟨[b1mInput ins T 0],b1m_runInputs_din R k beh ins T hkR,?_⟩
    simpa [b1mTable,b1m_runPrim_din R k beh hkR,hkR,
      Array.getElem?_append,show ¬2+k ≤ 1 by omega] using
      (b1m_block_data T beh ins).symm
  by_cases hdm : i = R+2
  · subst i
    refine ⟨[b1mInput ins T 1],b1m_runInputs_dmisc R beh ins T,?_⟩
    simpa [b1mTable,b1m_runPrim_dmisc,Array.getElem?_append] using
      (b1m_block_misc T ins).symm
  by_cases hpk : i = R+3
  · subst i
    refine ⟨List.replicate R (b1mDelayData beh ins T),b1m_runInputs_pack R beh ins T,?_⟩
    simp [b1mTable,b1m_runPrim_pack,b1m_block_pack]
  by_cases hout : i = R+4
  · subst i
    refine ⟨[b1mPacked R beh ins T],b1m_runInputs_out R beh ins T,?_⟩
    simp [b1mTable,b1m_runPrim_out,Netlist.runBlockStreams]
  · have hmisco : i = R+5 := by omega
    subst i
    refine ⟨[b1mDelayMisc ins T],b1m_runInputs_misco R beh ins T,?_⟩
    simp [b1mTable,b1m_runPrim_misco,Netlist.runBlockStreams]


private theorem b1m_schedule (R : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (b1m R beh).runSchedule ins T = b1mState R beh ins T := by
  let nl := b1m R beh
  let initial : Netlist.RunState := Array.replicate nl.blocks.length none
  let states : ℕ → Netlist.RunState := fun k => if k = 0 then initial else b1mState R beh ins T
  have hn : 0 < nl.blocks.length := by simp [nl,b1m_blocks_length]
  have hsize : (b1mTable R beh ins T).size = nl.blocks.length := by
    simp [nl,b1m_table_size,b1m_blocks_length]
  have hscan : nl.runScan ins T initial = (b1mState R beh ins T,true) := by
    exact Netlist.runScan_of_topological nl ins T (b1mTable R beh ins T) hsize
      (b1m_topology R beh) (b1m_equations R beh ins T) hn
  have hc : ∀ i < nl.blocks.length, ((b1mState R beh ins T)[i]!).isSome = true := by
    intro i hi
    have hiT : i < (b1mTable R beh ins T).size := by simpa [hsize] using hi
    simp [b1mState,hiT]
  have h := Netlist.runSchedule_of_scans nl ins T 1 states (by omega)
    (by simp [states,initial])
    (by
      intro i hi
      have hz : i = 0 := by omega
      subst i
      simpa [states] using hscan)
    (by simp [states,b1mState,hsize])
    (by simpa [states] using hc)
  simpa [states] using h

private theorem b1m_collect (R : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.runCollect (b1m R beh) T (b1mState R beh ins T) =
      #[b1mPacked R beh ins T,b1mDelayMisc ins T] := by
  have hfold : (List.replicate R 0).foldl max 0 = 0 := by
    induction R with
    | zero => rfl
    | succ n ih => simpa [List.replicate_succ] using ih
  simp [Netlist.runCollect,b1m_blocks,b1mPack,
    List.findIdx?_cons,List.findIdx?_append,Function.comp_def,hfold,
    Array.range_succ,show (Array.range 0 : Array ℕ) = #[] by rfl]
  constructor
  · rw [show 2+R+1+1 = R+4 by omega, b1m_state_out]
    rfl
  · rw [show 3+R+1+1 = R+5 by omega, b1m_state_misco]
    rfl

private theorem b1m_run (R : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (b1m R beh).run ins T = #[b1mPacked R beh ins T,b1mDelayMisc ins T] := by
  rw [Netlist.run_eq_schedule,b1m_schedule,b1m_collect]


/-- Exact packed data stream of one-stage replication with misc. -/
def busReplicateOneStageMiscDataStream (R : ℕ) (beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  b1mPacked R beh ins T
/-- Exact one-stage miscellaneous delay stream. -/
def busReplicateOneStageMiscStream (ins : Array (Array (Option TV))) (T : ℕ) :
    Array (Option TV) := b1mDelayMisc ins T

theorem busReplicate_oneStage_misc_sem (R : ℕ) (hR : 0 < R) (beh : Bool)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (busReplicate ⟨R,1,true,beh⟩) ins T =
      #[busReplicateOneStageMiscDataStream R beh ins T,
        busReplicateOneStageMiscStream ins T] := by
  rw [busReplicate_shallow_eq ⟨R,1,true,beh⟩ hR (by simp)]
  simpa [busReplicateOneStageMiscDataStream,busReplicateOneStageMiscStream,b1m,Netlist.sem] using
    b1m_run R beh ins T


/-- Data output stream of the generated shallow replicator. The definition
retains the exact delay and nested bus_create behavior for absent inputs and
cycle-to-cycle type changes. -/
def busReplicateShallowDataStream (R L : ℕ) (misc beh : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  if L = 0 then
    if misc then busReplicateZeroMiscDataStream R ins T
    else busReplicateZeroPackedStream R ins T
  else
    if misc then busReplicateOneStageMiscDataStream R beh ins T
    else busReplicateOneStagePackedStream R beh ins T

/-- Miscellaneous output stream, when the generated drawing has one. -/
def busReplicateShallowMiscStream (L : ℕ)
    (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  if L = 0 then busReplicateZeroMiscStream ins T
  else busReplicateOneStageMiscStream ins T

/-- Exact actual optimized runner semantics for every legal shallow
bus_replicate: any positive copy count, zero or one delay stage, either misc
setting and behavioral flag, arbitrary input arrays and every horizon. -/
theorem busReplicate_shallow_sem (p : BusReplicateP)
    (hR : 0 < p.replication) (hL : p.latency ≤ 1)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (busReplicate p) ins T =
      if p.misc then
        #[busReplicateShallowDataStream p.replication p.latency p.misc p.behavioral ins T,
          busReplicateShallowMiscStream p.latency ins T]
      else #[busReplicateShallowDataStream p.replication p.latency p.misc p.behavioral ins T] := by
  rcases p with ⟨R,L,m,beh⟩
  change 0 < R at hR
  change L ≤ 1 at hL
  have hL' : L = 0 ∨ L = 1 := by omega
  rcases hL' with rfl | rfl
  · cases m
    · simpa [busReplicateShallowDataStream] using
        busReplicate_zero_sem R hR beh fuel T ins
    · simpa [busReplicateShallowDataStream,busReplicateShallowMiscStream] using
        busReplicate_zero_misc_sem R hR beh fuel T ins
  · cases m
    · simpa [busReplicateShallowDataStream] using
        busReplicate_oneStage_sem R hR beh fuel T ins
    · simpa [busReplicateShallowDataStream,busReplicateShallowMiscStream] using
        busReplicate_oneStage_misc_sem R hR beh fuel T ins

/-- Exact data sample at any horizon; missing inputs remain represented by
`none` in the stream definition. -/
theorem busReplicate_shallow_sem_data (p : BusReplicateP)
    (hR : 0 < p.replication) (hL : p.latency ≤ 1)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) :
    ((Netlist.sem fuel (busReplicate p) ins T)[0]?.bind (·[t]?)).getD none =
      (busReplicateShallowDataStream p.replication p.latency p.misc p.behavioral ins T)[t]?.getD none := by
  rw [busReplicate_shallow_sem p hR hL fuel T ins]
  cases p.misc <;> rfl

/-- Exact miscellaneous sample when that output port is generated. -/
theorem busReplicate_shallow_sem_misc (p : BusReplicateP)
    (hR : 0 < p.replication) (hL : p.latency ≤ 1) (hm : p.misc = true)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) :
    ((Netlist.sem fuel (busReplicate p) ins T)[1]?.bind (·[t]?)).getD none =
      (busReplicateShallowMiscStream p.latency ins T)[t]?.getD none := by
  rw [busReplicate_shallow_sem p hR hL fuel T ins, hm]
  rfl

/-- One-stage generated delay sample. At startup it uses the current input
type with zero bits; after startup the current input must still be present
before the previous input is emitted. -/
def busReplicateShallowDelaySample (ins : Array (Array (Option TV)))
    (q t : ℕ) : Option TV := do
  let now ← (ins[q]?.bind (·[t]?)).getD none
  if 1 ≤ t then (ins[q]?.bind (·[t-1]?)).getD none
  else pure {now with bits := 0}

private theorem brs_delay_at (ins : Array (Array (Option TV)))
    (T q t : ℕ) (beh : Bool) (ht : t ≤ T) :
    (((Netlist.runBlockStreams ins T (.delay 1 beh) [b1mInput ins T q])[0]!)[t]?.getD none) =
      busReplicateShallowDelaySample ins q t := by
  simp [Netlist.runBlockStreams,b1mInput,busReplicateShallowDelaySample,
    show t < T+1 by omega,show t-1 < T+1 by omega]

/-- Exact one-stage data-delay sample, including current-sample gating. -/
theorem busReplicateOneStageDataDelay_at (beh : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T) :
    (br1Delay beh ins T)[t]?.getD none =
      busReplicateShallowDelaySample ins 0 t := by
  simpa [br1Delay,br1Input,b1mInput] using brs_delay_at ins T 0 t beh ht

/-- Exact one-stage miscellaneous delay sample. -/
theorem busReplicateOneStageMiscDelay_at
    (ins : Array (Array (Option TV))) (T t : ℕ) (ht : t ≤ T) :
    (busReplicateOneStageMiscStream ins T)[t]?.getD none =
      busReplicateShallowDelaySample ins 1 t := by
  simpa [busReplicateOneStageMiscStream,b1mDelayMisc] using
    brs_delay_at ins T 1 t true ht

/-- Miscellaneous output sample of the generated shallow drawing. At latency
one, output still requires a present current input before it can emit the
previous sample. -/
theorem busReplicate_shallow_misc_sample (p : BusReplicateP)
    (hR : 0 < p.replication) (hL : p.latency ≤ 1) (hm : p.misc = true)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (ht : t ≤ T) :
    ((Netlist.sem fuel (busReplicate p) ins T)[1]?.bind (·[t]?)).getD none =
      if p.latency = 0 then (ins[1]?.bind (·[t]?)).getD none
      else busReplicateShallowDelaySample ins 1 t := by
  rw [busReplicate_shallow_sem_misc p hR hL hm fuel T t ins]
  have hL' : p.latency = 0 ∨ p.latency = 1 := by omega
  rcases hL' with h0 | h1
  · rw [h0]
    simp [busReplicateShallowMiscStream,busReplicateZeroMiscStream,b0mInput,
      show t < T+1 by omega]
  · rw [h1]
    simpa [busReplicateShallowMiscStream] using
      busReplicateOneStageMiscDelay_at ins T t ht

private theorem brs_onePacked_value (R : ℕ) (hR : 0 < R) (beh : Bool)
    (ins : Array (Array (Option TV))) (T t : ℕ) (v : TV)
    (ht : t ≤ T) (hv : (br1Delay beh ins T)[t]?.getD none = some v) :
    (br1Packed R beh ins T)[t]?.getD none =
      some ⟨{w := R*v.ty.w},replicatedBits R v.ty.w v.bits⟩ := by
  have h := busCreate_sem_value R (by omega) 64 T t
    (Array.replicate R (br1Delay beh ins T)) (fun _ => v) ht
    (by
      intro q hq
      simpa [hq] using hv)
  cases hs : (Netlist.sem 64 (busCreate R)
      (Array.replicate R (br1Delay beh ins T)) T)[0]? with
  | none => simp [hs] at h
  | some stream =>
      simpa [br1Packed,hs,replicatedBits,List.map_const'] using h

/-- Every present delayed data sample is replicated and packed by the actual
one-stage generator, for both misc settings and behavioral flags. -/
theorem busReplicate_oneStage_data_value (R : ℕ) (hR : 0 < R)
    (misc beh : Bool) (fuel T t : ℕ) (ins : Array (Array (Option TV)))
    (v : TV) (ht : t ≤ T)
    (hv : busReplicateShallowDelaySample ins 0 t = some v) :
    ((Netlist.sem fuel (busReplicate ⟨R,1,misc,beh⟩) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w := R*v.ty.w},replicatedBits R v.ty.w v.bits⟩ := by
  rw [busReplicate_shallow_sem_data ⟨R,1,misc,beh⟩ hR (by simp) fuel T t ins]
  have heq : busReplicateShallowDataStream R 1 misc beh ins T = br1Packed R beh ins T := by
    cases misc <;> rfl
  rw [heq]
  exact brs_onePacked_value R hR beh ins T t v ht
    ((busReplicateOneStageDataDelay_at beh ins T t ht).trans hv)

/-- At cycle zero a present data input produces zero bits with the packed
unsigned width derived from that input's current type. -/
theorem busReplicate_oneStage_startup (R : ℕ) (hR : 0 < R)
    (misc beh : Bool) (fuel T : ℕ) (ins : Array (Array (Option TV)))
    (v : TV) (hv : (ins[0]?.bind (·[0]?)).getD none = some v) :
    ((Netlist.sem fuel (busReplicate ⟨R,1,misc,beh⟩) ins T)[0]?.bind (·[0]?)).getD none =
      some ⟨{w := R*v.ty.w},0⟩ := by
  have hdel : busReplicateShallowDelaySample ins 0 0 = some {v with bits := 0} := by
    simp [busReplicateShallowDelaySample,hv]
  have h := busReplicate_oneStage_data_value R hR misc beh fuel T 0 ins
    {v with bits := 0} (Nat.zero_le T) hdel
  simpa [replicatedBits_zero] using h

/-- Runner contract for any netlist returned by the shallow generator. -/
theorem busReplicate_shallow_run (p : BusReplicateP)
    (hR : 0 < p.replication) (hL : p.latency ≤ 1)
    (nl : Netlist BR) (hgen : busReplicate p = .ok nl)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    nl.run ins T =
      if p.misc then
        #[busReplicateShallowDataStream p.replication p.latency p.misc p.behavioral ins T,
          busReplicateShallowMiscStream p.latency ins T]
      else #[busReplicateShallowDataStream p.replication p.latency p.misc p.behavioral ins T] := by
  have he := busReplicate_shallow_sem p hR hL 0 T ins
  rw [hgen] at he
  exact he

/-- At cycle zero a present misc input retains its current type and emits
zero bits through the generated one-stage delay. -/
theorem busReplicate_oneStage_misc_startup (R : ℕ) (hR : 0 < R)
    (beh : Bool) (fuel T : ℕ) (ins : Array (Array (Option TV)))
    (v : TV) (hv : (ins[1]?.bind (·[0]?)).getD none = some v) :
    ((Netlist.sem fuel (busReplicate ⟨R,1,true,beh⟩) ins T)[1]?.bind (·[0]?)).getD none =
      some {v with bits := 0} := by
  have h := busReplicate_shallow_misc_sample ⟨R,1,true,beh⟩ hR (by simp) (by simp)
    fuel T 0 ins (Nat.zero_le T)
  simpa [busReplicateShallowDelaySample,hv] using h

end Casper.Blocks
