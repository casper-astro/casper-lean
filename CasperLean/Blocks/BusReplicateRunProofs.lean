/- Actual optimized runner for generated shallow bus replication. -/
import CasperLean.Blocks.BusReplicateProofs
import CasperLean.Core.AcyclicRunLemmas
import CasperLean.Core.RunScheduleLemmas

namespace Casper.Blocks
open Casper.HW

private def brPrefix (T : ℕ) (f : ℕ → Option TV) : Array (Option TV) :=
  (List.range (T+1)).toArray.map f

/-- The generated one-copy zero-latency drawing. -/
def busReplicateOneDrawing : Netlist BR where
  blocks := [(.inp,.inport 1),
    (.bussify,.lib "casper_library_flow_control/bus_create" [("inputNum", "1")] 1 1
      (Netlist.sem 64 (busCreate 1))),
    (.out,.outport 1)]
  wires := [⟨.inp,1,.bussify,1⟩,⟨.bussify,1,.out,1⟩]
  name
    | .inp => "in" | .misci => "misci" | .din s r => s!"din{s}_{r}" | .dmisc => "dmisc"
    | .bussify => "bussify" | .out => "out" | .misco => "misco"

theorem busReplicate_one_eq (behavioral : Bool) :
    busReplicate ⟨1,0,false,behavioral⟩ = .ok busReplicateOneDrawing := by
  have hR : 0 < (⟨1,0,false,behavioral⟩ : BusReplicateP).replication := by simp
  have hL : (⟨1,0,false,behavioral⟩ : BusReplicateP).latency ≤ 1 := by simp
  have hd : busReplicateShallowDrawing ⟨1,0,false,behavioral⟩ =
      busReplicateOneDrawing := by
    simp [busReplicateShallowDrawing, busReplicateOneDrawing]
    constructor <;> rfl
  rw [busReplicate_shallow_eq ⟨1,0,false,behavioral⟩ hR hL, hd]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem busReplicateOne_run_shape (T : ℕ) (ins : Array (Array (Option TV))) :
    busReplicateOneDrawing.run ins T =
      #[(Netlist.sem 64 (busCreate 1)
        #[brPrefix T fun t => (ins[0]?.bind (·[t]?)).getD none] T)[0]?.getD
          (Array.replicate (T+1) none)] := by
  have hf : ∀ (i : ℕ) (h : i < 3), [false,false,false][i] = false := by
    intro i hi
    interval_cases i <;> rfl
  simp (maxSteps := 1000000) [hf, Netlist.run, busReplicateOneDrawing, Netlist.driver,
    Prim.arity, Prim.outPorts, List.range_succ, List.findIdx?_cons,
    Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, brPrefix]

theorem busReplicate_one_sem (behavioral : Bool) (fuel T : ℕ)
    (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (busReplicate ⟨1,0,false,behavioral⟩) ins T =
      #[(Netlist.sem 64 (busCreate 1)
        #[brPrefix T fun t => (ins[0]?.bind (·[t]?)).getD none] T)[0]?.getD
          (Array.replicate (T+1) none)] := by
  rw [busReplicate_one_eq]
  exact busReplicateOne_run_shape T ins

/-- The nested generated one-copy replicator keeps the raw word and erases its tags. -/
theorem busReplicate_one_sem_value (behavioral : Bool) (fuel T t : ℕ)
    (ins : Array (Array (Option TV))) (v : TV) (ht : t ≤ T)
    (hv : (ins[0]?.bind (·[t]?)).getD none = some v) :
    ((Netlist.sem fuel (busReplicate ⟨1,0,false,behavioral⟩) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w := v.ty.w},v.bits⟩ := by
  rw [busReplicate_one_sem]
  have h := busCreate_sem_value 1 (by omega) 64 T t
    #[brPrefix T fun s => (ins[0]?.bind (·[s]?)).getD none] (fun _ => v) ht
    (by
      intro q hq
      have hq0 : q = 0 := by omega
      subst q
      simp [brPrefix, show t < T+1 by omega, hv])
  have hsem : Netlist.sem 64 (busCreate 1)
      #[brPrefix T fun s => (ins[0]?.bind (·[s]?)).getD none] T =
      busCreateRunStreams 1 #[brPrefix T fun s => (ins[0]?.bind (·[s]?)).getD none] T := by
    simpa using busCreate_sem 1 (by omega) 64 T
      #[brPrefix T fun s => (ins[0]?.bind (·[s]?)).getD none]
  rw [busCreate_sem 1 (by omega) 64 T] at h
  rw [hsem]
  simpa [busCreateRunStreams, Casper.concat] using h

private def br0 (R : ℕ) (behavioral : Bool) : Netlist BR :=
  busReplicateShallowDrawing ⟨R,0,false,behavioral⟩

private def br0Pack (R : ℕ) : Prim :=
  .lib "casper_library_flow_control/bus_create" [("inputNum", toString R)] R 1
    (Netlist.sem 64 (busCreate R))

private def br0Input (ins : Array (Array (Option TV))) (T : ℕ) : Array (Option TV) :=
  brPrefix T fun t => (ins[0]?.bind (·[t]?)).getD none

private def br0Packed (R : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Array (Option TV) :=
  (Netlist.sem 64 (busCreate R) (Array.replicate R (br0Input ins T)) T)[0]?.getD
    (Array.replicate (T+1) none)

private def br0Table (R : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Array (Array (Array (Option TV))) :=
  #[#[br0Input ins T],#[br0Packed R ins T],#[br0Packed R ins T]]

private theorem br0_blocks (R : ℕ) (behavioral : Bool) :
    (br0 R behavioral).blocks =
      [(.inp,.inport 1),(.bussify,br0Pack R),(.out,.outport 1)] := by
  simp [br0, busReplicateShallowDrawing, br0Pack]
  constructor

private theorem br0_block_input (_R T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.runBlockStreams ins T (.inport 1) [] = #[br0Input ins T] := by rfl

private theorem br0_block_pack (R T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.runBlockStreams ins T (br0Pack R) (List.replicate R (br0Input ins T)) =
      #[br0Packed R ins T] := by
  simp [Netlist.runBlockStreams, br0Pack, br0Packed]

private theorem br0_block_out (R T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.runBlockStreams ins T (.outport 1) [br0Packed R ins T] =
      #[br0Packed R ins T] := by rfl

private theorem br0_runPrim_0 (R : ℕ) (behavioral : Bool) :
    Netlist.runPrim (br0 R behavioral) 0 = .inport 1 := by
  simp [Netlist.runPrim, br0_blocks]

private theorem br0_runPrim_1 (R : ℕ) (behavioral : Bool) :
    Netlist.runPrim (br0 R behavioral) 1 = br0Pack R := by
  simp [Netlist.runPrim, br0_blocks]

private theorem br0_runPrim_2 (R : ℕ) (behavioral : Bool) :
    Netlist.runPrim (br0 R behavioral) 2 = .outport 1 := by
  simp [Netlist.runPrim, br0_blocks]

private theorem br0_runDrivers_0 (R : ℕ) (behavioral : Bool) :
    (Netlist.runDrivers (br0 R behavioral))[0]? = some #[] := by
  simp [Netlist.runDrivers, br0_blocks, Prim.arity]

private theorem br0_runDrivers_1 (R : ℕ) (behavioral : Bool) :
    (Netlist.runDrivers (br0 R behavioral))[1]? =
      some (((List.range R).map fun _ => some (0,1)).toArray) := by
  have hget : (br0 R behavioral).blocks.toArray[1]? = some (.bussify,br0Pack R) := by
    simp [br0_blocks]
  unfold Netlist.runDrivers
  rw [Array.getElem?_map, hget]
  simp only [Option.map_some]
  change some (((List.range (br0Pack R).arity).map fun j => do
    let (s,q) ← (br0 R behavioral).driver .bussify (j+1)
    let k ← (br0 R behavioral).blocks.toArray.findIdx? (fun x : BR × Prim => x.1 = s)
    pure (k,q)).toArray) = _
  have hmap : ((List.range R).map fun j => do
      let (s,q) ← (br0 R behavioral).driver .bussify (j+1)
      let k ← (br0 R behavioral).blocks.toArray.findIdx? (·.1 = s)
      pure (k,q)) = (List.range R).map fun _ => some (0,1) := by
    apply List.map_congr_left
    intro j hj
    have hd : (br0 R behavioral).driver .bussify (j+1) = some (.inp,1) := by
      simpa [br0] using br_driver_pack ⟨R,0,false,behavioral⟩ j (List.mem_range.mp hj)
    have hf : (br0 R behavioral).blocks.toArray.findIdx? (fun b => b.1 = .inp) = some 0 := by
      simp [br0_blocks, List.findIdx?_cons]
    have hf' : (br0 R behavioral).blocks.findIdx? (fun b => b.1 = .inp) = some 0 := by
      simpa using hf
    simp [hd, hf']
  simpa [br0Pack, Prim.arity] using congrArg (fun x => some x.toArray) hmap

private theorem br0_runDrivers_2 (R : ℕ) (behavioral : Bool) :
    (Netlist.runDrivers (br0 R behavioral))[2]? = some #[some (1,1)] := by
  have hd : (br0 R behavioral).driver .out 1 = some (.bussify,1) :=
    br_driver_out ⟨R,0,false,behavioral⟩
  simp [Netlist.runDrivers, br0_blocks, Prim.arity, hd, List.findIdx?_cons]

private theorem br_mapM_const {α β : Type} (xs : List α) (f : α → Option β) (v : β)
    (h : ∀ x ∈ xs, f x = some v) :
    xs.mapM f = some (List.replicate xs.length v) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [List.mapM_cons, h x (by simp)]
      rw [ih (fun y hy => h y (by simp [hy]))]
      rfl

private def br0State (R : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.RunState := (br0Table R ins T).map some

private theorem br0_runInputs_0 (R : ℕ) (behavioral : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.runInputs (br0 R behavioral) T (br0State R ins T) 0 = some [] := by
  simp [Netlist.runInputs, br0_runPrim_0, Prim.arity]

private theorem br0_runInputs_1 (R : ℕ) (behavioral : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.runInputs (br0 R behavioral) T (br0State R ins T) 1 =
      some (List.replicate R (br0Input ins T)) := by
  simp [Netlist.runInputs, br0_runPrim_1, br0Pack, Prim.arity,
    br0_runDrivers_1, br0State, br0Table,
    Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
  have hconst : List.mapM
      (fun j =>
        match (Array.replicate R (some (0,1)))[j]?.getD none with
        | some (s,q) => Option.map
            (fun o => o[q-1]?.getD (Array.replicate (T+1) none))
            ([some #[br0Input ins T],some #[br0Packed R ins T],some #[br0Packed R ins T]][s]?.getD default)
        | none => some (Array.replicate (T+1) none)) (List.range R) =
      some (List.replicate (List.range R).length (br0Input ins T)) := by
    apply br_mapM_const
    intro j hj
    have hj' : j < R := List.mem_range.mp hj
    simp [hj']
  rw [List.length_range] at hconst
  exact hconst

private theorem br0_runInputs_2 (R : ℕ) (behavioral : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.runInputs (br0 R behavioral) T (br0State R ins T) 2 =
      some [br0Packed R ins T] := by
  simp [Netlist.runInputs, br0_runPrim_2, Prim.arity,
    br0_runDrivers_2, br0State, br0Table,
    Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]


private theorem br0_topology (R : ℕ) (behavioral : Bool) :
    (br0 R behavioral).RunTopological := by
  intro i hi j hj s q hd
  have hi3 : i < 3 := by simpa [br0_blocks] using hi
  interval_cases i
  · simp [br0_runPrim_0, Prim.arity] at hj
  · have hjR : j < R := by simpa [br0_runPrim_1, br0Pack, Prim.arity] using hj
    simp [Array.getElem!_eq_getD, br0_runDrivers_1, hjR] at hd
    omega
  · have hj0 : j = 0 := by simpa [br0_runPrim_2, Prim.arity] using hj
    subst j
    simp [Array.getElem!_eq_getD, br0_runDrivers_2] at hd
    omega

private theorem br0_equations (R : ℕ) (behavioral : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (br0 R behavioral).RunEquations ins T (br0Table R ins T) := by
  intro i hi
  have hi3 : i < 3 := by simpa [br0Table] using hi
  interval_cases i
  · refine ⟨[], br0_runInputs_0 R behavioral ins T, ?_⟩
    simpa [br0Table, br0_runPrim_0] using (br0_block_input R T ins).symm
  · refine ⟨List.replicate R (br0Input ins T), br0_runInputs_1 R behavioral ins T, ?_⟩
    simp [br0Table, br0_runPrim_1, br0_block_pack]
  · refine ⟨[br0Packed R ins T], br0_runInputs_2 R behavioral ins T, ?_⟩
    simp [br0Table, br0_runPrim_2, br0_block_out]


private theorem br0_schedule (R : ℕ) (behavioral : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (br0 R behavioral).runSchedule ins T = br0State R ins T := by
  let nl := br0 R behavioral
  let initial : Netlist.RunState := Array.replicate nl.blocks.length none
  let states : ℕ → Netlist.RunState := fun k => if k = 0 then initial else br0State R ins T
  have hn : 0 < nl.blocks.length := by simp [nl, br0_blocks]
  have hscan : nl.runScan ins T initial = (br0State R ins T,true) := by
    exact Netlist.runScan_of_topological nl ins T (br0Table R ins T)
      (by simp [nl, br0_blocks, br0Table]) (br0_topology R behavioral)
      (br0_equations R behavioral ins T) hn
  have hc : ∀ i < nl.blocks.length, ((br0State R ins T)[i]!).isSome = true := by
    intro i hi
    have hi3 : i < 3 := by simpa [nl, br0_blocks] using hi
    interval_cases i <;> simp [br0State, br0Table]
  have h := Netlist.runSchedule_of_scans nl ins T 1 states (by omega)
    (by simp [states, initial])
    (by
      intro i hi
      have hz : i = 0 := by omega
      subst i
      simpa [states] using hscan)
    (by simp [states, br0State, br0Table, nl, br0_blocks])
    (by simpa [states] using hc)
  simpa [states] using h

private theorem br0_collect (R : ℕ) (behavioral : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    Netlist.runCollect (br0 R behavioral) T (br0State R ins T) =
      #[br0Packed R ins T] := by
  simp [Netlist.runCollect, br0_blocks, br0State, br0Table, br0Pack,
    List.findIdx?_cons]

private theorem br0_run (R : ℕ) (behavioral : Bool)
    (ins : Array (Array (Option TV))) (T : ℕ) :
    (br0 R behavioral).run ins T = #[br0Packed R ins T] := by
  rw [Netlist.run_eq_schedule, br0_schedule, br0_collect]

/-- Full actual runner behavior of arbitrary positive-count zero-latency,
non-misc bus replication, including absent inputs at every cycle. -/
private theorem br0_sem (R : ℕ) (hR : 0 < R) (behavioral : Bool)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (busReplicate ⟨R,0,false,behavioral⟩) ins T =
      #[br0Packed R ins T] := by
  rw [busReplicate_shallow_eq ⟨R,0,false,behavioral⟩ hR (by simp)]
  exact br0_run R behavioral ins T

/-- The complete output stream produced by the nested bus_create. -/
def busReplicateZeroPackedStream (R : ℕ) (ins : Array (Array (Option TV))) (T : ℕ) :
    Array (Option TV) := br0Packed R ins T

/-- Full generated runner output for arbitrary positive zero-latency,
non-misc replication, including missing input samples. -/
theorem busReplicate_zero_sem (R : ℕ) (hR : 0 < R) (behavioral : Bool)
    (fuel T : ℕ) (ins : Array (Array (Option TV))) :
    Netlist.sem fuel (busReplicate ⟨R,0,false,behavioral⟩) ins T =
      #[busReplicateZeroPackedStream R ins T] := by
  simpa [busReplicateZeroPackedStream] using br0_sem R hR behavioral fuel T ins

/-- Every present input word is copied into all R lanes, with the generated
bus_create's unsigned output type and concatenated raw bits. -/
theorem busReplicate_zero_sem_value (R : ℕ) (hR : 0 < R) (behavioral : Bool)
    (fuel T t : ℕ) (ins : Array (Array (Option TV))) (v : TV) (ht : t ≤ T)
    (hv : (ins[0]?.bind (·[t]?)).getD none = some v) :
    ((Netlist.sem fuel (busReplicate ⟨R,0,false,behavioral⟩) ins T)[0]?.bind (·[t]?)).getD none =
      some ⟨{w := ((List.range R).map fun _ => v.ty.w).sum},
        Casper.concat ((List.range R).map fun _ => (v.bits,v.ty.w))⟩ := by
  rw [br0_sem R hR behavioral fuel T ins]
  have h := busCreate_sem_value R (by omega) 64 T t
    (Array.replicate R (br0Input ins T)) (fun _ => v) ht
    (by
      intro q hq
      simp [br0Input, brPrefix, show t < T+1 by omega, hv, hq])
  cases hs : (Netlist.sem 64 (busCreate R)
      (Array.replicate R (br0Input ins T)) T)[0]? with
  | none => simp [hs] at h
  | some stream => simpa [br0Packed, hs] using h

end Casper.Blocks
